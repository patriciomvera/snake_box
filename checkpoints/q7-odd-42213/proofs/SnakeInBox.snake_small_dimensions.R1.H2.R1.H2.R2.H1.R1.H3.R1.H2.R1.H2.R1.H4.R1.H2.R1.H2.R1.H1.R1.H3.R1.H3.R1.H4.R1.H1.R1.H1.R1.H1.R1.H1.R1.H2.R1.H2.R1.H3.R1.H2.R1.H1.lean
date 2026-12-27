import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2739531 : Store4 := (node (node (node (node (node (lf 57349) (lf 10847144912193109417990) (lf 7315497029) (lf 131957436039342)) (node (lf 756688309946753156) (lf 15906349229) (lf 14564352197) (lf 2056315)) (node (lf 10256632912558071889926) (lf 103916265447589) (lf 16980386013) (lf 3326247)) (node (lf 14966841505) (lf 16980091067) (lf 1062977070777794724) (lf 98966247473176))) (node (node (lf 9463472261) (lf 26940786663433) (lf 6375989319) (lf 141303419314385)) (node (lf 13892706439) (lf 12819226767) (lf 47834259308566) (lf 141304224768221)) (node (lf 14429905047) (lf 101717107957927) (lf 123710025162959) (lf 3342661)) (node (lf 6509830161) (lf 4161241136) (lf 9076870067985174806694) (lf 131952670539816))) (node (node (lf 4765048839) (lf 128104447385737) (lf 7583965263) (lf 2056439)) (node (lf 12013756563) (lf 7583703057) (lf 136904298930391) (lf 141304157569248)) (node (lf 101715631349909) (lf 136901614297241) (lf 123710025179345) (lf 3342685)) (node (lf 55528088969221) (lf 6912925767) (lf 68727060930661) (lf 138550679928886))) (node (node (lf 22541666164741) (lf 12483674284) (lf 132506252353681) (lf 16577650871)) (node (lf 1253525) (lf 11289668611578937106450) (lf 16846151899) (lf 3293461)) (node (lf 12684845197) (lf 16845873339) (lf 55531981545509) (lf 3252619)) (node (lf 125906229436549) (lf 4698177544) (lf 139104127590605) (lf 131956697071716)))) (node (node (node (lf 1106053) (lf 100616656707719) (lf 14832771277) (lf 62129789829200)) (node (lf 11611021453) (lf 3288719399) (lf 14564237461) (lf 16980598971)) (node (lf 118207768879251) (lf 846777897163571364) (lf 16980386013) (lf 3260715)) (node (lf 14966546575) (lf 16980091053) (lf 60480052543526) (lf 125354526933016))) (node (node (lf 11074117765) (lf 22542538801160) (lf 14966989007) (lf 9445818464107210014896)) (node (lf 114908697043081) (lf 1450033) (lf 119311441649815) (lf 141304224653501)) (node (lf 13745439023113) (lf 101717107859607) (lf 14967038159) (lf 3162443)) (node (lf 10805780625) (lf 1613893) (lf 136905372803303) (lf 100067638165556))) (node (node (lf 11208351879) (lf 8560118009301034123428) (lf 7583965261) (lf 2056419)) (node (lf 29138736029701) (lf 132503030849681) (lf 15101272217) (lf 3195139)) (node (lf 119309428007049) (lf 136901614182553) (lf 141302345441489) (lf 3293535)) (node (lf 10773132750418941878276) (lf 56630687883271) (lf 68727060930605) (lf 126458199326806))) (node (node (lf 2751602697) (lf 7315267629) (lf 1728595) (lf 141303956299961)) (node (lf 12147925125) (lf 12550856883) (lf 1810525) (lf 3277079)) (node (lf 14832607393) (lf 16845856923) (lf 55531914428452) (lf 92368640737296)) (node (lf 1026919682362613892) (lf 745549) (lf 1080994217999302828) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 127005875364007) (lf 13758931085) (lf 62129655382064)) (node (lf 918828891648401540) (lf 7449468967) (lf 120960373522580) (lf 68727732019293)) (node (lf 100615582834823) (lf 846777897163456660) (lf 16980353229) (lf 3211569)) (node (lf 999903581619568790) (lf 4228309039) (lf 128108608413863) (lf 138548666662936))) (node (node (lf 13221798021) (lf 128104447402149) (lf 16040714439) (lf 9445818463007429755056)) (node (lf 7674638256168252850316) (lf 7583703087) (lf 8191327264458147414166) (lf 1139548160517701820)) (node (lf 17593863946260) (lf 9076626847213796245654) (lf 53332690051105) (lf 3293515)) (node (lf 15100813465) (lf 1459221259950268420) (lf 132506789388457) (lf 136351522422836))) (node (node (lf 13356032135) (lf 8560118009301034107016) (lf 6510223377) (lf 1859763)) (node (lf 10268876947) (lf 132503030800529) (lf 1794139) (lf 3293443)) (node (lf 7969822186296669536392) (lf 1116994424628641944) (lf 9445746397716005126304) (lf 3244397)) (node (lf 95119098552453) (lf 127007486173319) (lf 13429734148748914294828) (lf 1753174))) (node (node (lf 92918464454791) (lf 11879686309) (lf 1522266157846519826) (lf 141303956185273)) (node (lf 1237015) (lf 33538661720085) (lf 1567320846287716428) (lf 3227941)) (node (lf 990895282853200012) (lf 8389107771) (lf 130307766132933) (lf 123154966773776)) (node (lf 56628003282983) (lf 1794253) (lf 62129856897103) (lf 138554572243056)))) (node (node (node (lf 2483200005) (lf 1035923583082487942) (lf 1695823) (lf 141303419363505)) (node (lf 11745239183) (lf 16040468655) (lf 47834326425623) (lf 68727664902204)) (node (lf 14429642899) (lf 34088551858214) (lf 1576312652513886286) (lf 3350935)) (node (lf 1318945) (lf 105015844192430) (lf 9076870068535266394278) (lf 117659019165736))) (node (node (lf 2617319431) (lf 101716705222821) (lf 16040714383) (lf 811091)) (node (lf 1543675923) (lf 7583703085) (lf 9076798001593970114710) (lf 141304224686305)) (node (lf 101715094462613) (lf 101717107974297) (lf 53332622934048) (lf 3195229)) (node (lf 29140078370853) (lf 125358017388676) (lf 1117020816129425576) (lf 125356540198966))) (node (node (lf 22541666164743) (lf 163831125229612) (lf 132505178595473) (lf 16712130775)) (node (lf 1220755) (lf 3959857203) (lf 6376087635) (lf 3211529)) (node (lf 1532059) (lf 8254890043) (lf 6913040483) (lf 3211631)) (node (lf 125905424130181) (lf 126457663250566) (lf 132507057823949) (lf 136354475212896))) (node (node (lf 92919001325701) (lf 12684992677) (lf 14698602707) (lf 1153058410315186360)) (node (lf 47830433718279) (lf 32988905898004) (lf 16980353243) (lf 3211559)) (node (lf 10805797007) (lf 8389107757) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 56628540203047) (lf 5436448837) (lf 132507192058063) (lf 56628540203047))))) (node (node (node (node (lf 155653) (lf 100617059377319) (lf 7315628109) (lf 131407076245678)) (node (lf 9731940485) (lf 15906218125) (lf 14161584277) (lf 8389615707)) (node (lf 10256777044238822162438) (lf 103916265447573) (lf 1843421) (lf 3162411)) (node (lf 10403111055) (lf 12685058221) (lf 1892455) (lf 100065759117336))) (node (node (lf 10000343173) (lf 26940786647049) (lf 7449731143) (lf 141303419314353)) (node (lf 13892968591) (lf 16040583343) (lf 51682885550102) (lf 141304224768189)) (node (lf 118209782145159) (lf 101717107957911) (lf 15101321431) (lf 3162439)) (node (lf 1319065) (lf 4161241120) (lf 132506789404901) (lf 136350717116456))) (node (node (lf 10134560903) (lf 128105521225897) (lf 62128917192783) (lf 2023651)) (node (lf 7748434236364146507923) (lf 91882494582086001678942224) (lf 123709622509721) (lf 141303889133792)) (node (lf 101715631349897) (lf 101716973658265) (lf 141302345490649) (lf 3211615)) (node (lf 29140078338053) (lf 5839052807) (lf 62129722662989) (lf 1490998))) (node (node (lf 1677795333) (lf 1417261) (lf 1080987069898670284) (lf 1117028512710705334)) (node (lf 99516071190661) (lf 12282405043) (lf 14967070875) (lf 3326229)) (node (lf 14832328845) (lf 12819325083) (lf 59930162274341) (lf 3187075)) (node (lf 810742502202318980) (lf 5369282568) (lf 139104127590573) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 127005875314855) (lf 15906513101) (lf 62129789829168)) (node (lf 13758505101) (lf 4228259887) (lf 120960776290500) (lf 16846119099)) (node (lf 10268893319) (lf 846777897163571348) (lf 16980353229) (lf 3309867)) (node (lf 14966841499) (lf 1135011022429913260) (lf 56631426072614) (lf 126454038577176))) (node (node (lf 13221601413) (lf 26391030841352) (lf 16040730831) (lf 8892402629997261095088)) (node (lf 6493974569610265067656) (lf 3288719401) (lf 135804250415255) (lf 141304224522429)) (node (lf 18143619768329) (lf 7010591510958326464662) (lf 1008928926708973774) (lf 3195211)) (node (lf 15100813465) (lf 6778626117) (lf 132506789404841) (lf 123157382692916))) (node (node (lf 13355835527) (lf 8560081976655523119240) (lf 62128917192781) (lf 2056403)) (node (lf 1243006692703223812) (lf 97318390276241) (lf 16711884953) (lf 3227907)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 9445746397716005191888) (lf 3318163)) (node (lf 10773348923201055662084) (lf 12027736550504854511622) (lf 68726792429645) (lf 131955757547606))) (node (node (lf 2751668233) (lf 4094009381) (lf 6107619411) (lf 136905775456473)) (node (lf 1220741) (lf 12282388627) (lf 68725987057755) (lf 3293463)) (node (lf 846764701211852940) (lf 9224227824150620029082) (lf 59380406452260) (lf 98965710602256)) (node (lf 1026919682631049348) (lf 745551) (lf 1135039063399170220) (lf 138553901154406)))) (node (node (node (lf 1409359877) (lf 127005338427527) (lf 15906611405) (lf 141303419363565)) (node (lf 1171471) (lf 7449600047) (lf 120960776175764) (lf 68727731888189)) (node (lf 118207768879239) (lf 1499191) (lf 1826911) (lf 3227955)) (node (lf 999903581619568782) (lf 1432179320012849198) (lf 127008828350631) (lf 1245208))) (node (node (lf 7231862348606289805445) (lf 101716705222823) (lf 13893165199) (lf 1007715)) (node (lf 7674638256168252850312) (lf 3288703017) (lf 9076798002144061571222) (lf 1153060608667254972)) (node (lf 13745371906056) (lf 9076653869361651826838) (lf 53332689952801) (lf 3342667)) (node (lf 15100813457) (lf 15369609413) (lf 136904835899561) (lf 1474612))) (node (node (lf 7305658333200028598407) (lf 385069) (lf 7583965201) (lf 1728691)) (node (lf 99516071190675) (lf 1080961229026328744) (lf 6376104027) (lf 3318163)) (node (lf 7969822190145161576584) (lf 1116994424494424216) (lf 9445746397715736690848) (lf 3309933)) (node (lf 125905692598437) (lf 127008023044231) (lf 13429788193594314162220) (lf 125359358771296))) (node (node (lf 92919001325703) (lf 12685025453) (lf 1761491) (lf 141303956054201)) (node (lf 30238247673875) (lf 32988906012708) (lf 15101305051) (lf 3309861)) (node (lf 990895282450497676) (lf 68723570860085) (lf 130307766132901) (lf 125353990062096)) (node (lf 30239321546759) (lf 1794255) (lf 62129856897071) (lf 1966192)))) (node (node (node (lf 4630683653) (lf 1384489) (lf 5436465223) (lf 132507191877809)) (node (lf 13892722831) (lf 12819226791) (lf 52232641372183) (lf 68727664771132)) (node (lf 118209782145171) (lf 34088551858198) (lf 1576312102422495310) (lf 3178821)) (node (lf 2214797329) (lf 4228358177) (lf 8781695141208057757862) (lf 123156577386536))) (node (node (lf 4764803079) (lf 128104984289445) (lf 8781650092566125265038) (lf 811059)) (node (lf 3422724115) (lf 3288670225) (lf 15101272279) (lf 141303956250849)) (node (lf 101715094462601) (lf 136901614297269) (lf 53332622835744) (lf 3244381)) (node (lf 55528357437477) (lf 1630279) (lf 1117024664621465768) (lf 126456051843126))) (node (node (lf 1677795335) (lf 1433773) (lf 132506252353741) (lf 16712130743)) (node (lf 12147925139) (lf 3557187603) (lf 8255168603) (lf 3326217)) (node (lf 1794203) (lf 4228341811) (lf 15504023779) (lf 3244399)) (node (lf 99517413499013) (lf 4765294601) (lf 132507057823917) (lf 138553498501216))) (node (node (lf 92919001391241) (lf 11611185293) (lf 14430134419) (lf 1153058410315055288)) (node (lf 47832447000599) (lf 103916265447603) (lf 1810651) (lf 3227943)) (node (lf 10805764239) (lf 68723570810925) (lf 1062977070778040484) (lf 138548129792016)) (node (lf 56628540137479) (lf 6241787981) (lf 132507192058031) (lf 56628540137479))))) (node (node (node (node (lf 155655) (lf 96218610196615) (lf 7315496973) (lf 1974385)) (node (lf 95117487743109) (lf 8707709976289488437388) (lf 14832836805) (lf 8389615675)) (node (lf 10268893331) (lf 101716973625493) (lf 139103322218701) (lf 3195179)) (node (lf 14966546583) (lf 139100905971885) (lf 56631493189671) (lf 117657945423896))) (node (node (lf 11074084997) (lf 216195324652584968) (lf 7449862223) (lf 141303419117745)) (node (lf 2951695242168969052168) (lf 16040452239) (lf 135804653084887) (lf 139105067180253)) (node (lf 1253401) (lf 105015777091751) (lf 15101321423) (lf 3227975)) (node (lf 1319057) (lf 4161142816) (lf 136904835916005) (lf 138549740404776))) (node (node (lf 11208302727) (lf 128105521160329) (lf 53331750412305) (lf 2023635)) (node (lf 1220629) (lf 97318524493969) (lf 136903762043033) (lf 3162371)) (node (lf 119307817394313) (lf 136901614280873) (lf 141302345490593) (lf 3244383)) (node (lf 55528894341157) (lf 6912794631) (lf 62129722662957) (lf 123159664394326))) (node (node (lf 2751537157) (lf 3288703013) (lf 1008921229322190992) (lf 2039929)) (node (lf 10268876933) (lf 12550840499) (lf 16846119067) (lf 3162391)) (node (lf 12684894357) (lf 16845889723) (lf 59380406698052) (lf 3219847)) (node (lf 1026919682631073957) (lf 5369266184) (lf 130307497500845) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 127004935774343) (lf 14832738501) (lf 508967238280806448)) (node (lf 11610988677) (lf 7449485359) (lf 120960776290452) (lf 138555311210682)) (node (lf 12282175639) (lf 828761849185206420) (lf 1810637) (lf 3326251)) (node (lf 855771900466610318) (lf 1564735) (lf 60480052314150) (lf 131951596797976))) (node (node (lf 11074183301) (lf 26391030824968) (lf 14027448463) (lf 9445818464107209818288)) (node (lf 7674566190327676371080) (lf 62125695688745) (lf 122609976631495) (lf 1153060609606910172)) (node (lf 18143619751945) (lf 9076653869361651925158) (lf 1843297) (lf 3244363)) (node (lf 15100813457) (lf 5167947781) (lf 136904835915945) (lf 126455917625396))) (node (node (lf 11208417415) (lf 8560118005452542083208) (lf 53331750395921) (lf 2056371)) (node (lf 1243022086067363858) (lf 132503030833321) (lf 136904298930329) (lf 3252619)) (node (lf 7969714099905612644488) (lf 1116994424628740264) (lf 8302034753247350751392) (lf 3342687)) (node (lf 10773348927599370608644) (lf 127008023109831) (lf 68726792429613) (lf 136353804124246))) (node (node (lf 79790579942186610048679940) (lf 7315234853) (lf 5839151123) (lf 136905775325369)) (node (lf 1482901) (lf 837769598330101906) (lf 68725987057741) (lf 3178789)) (node (lf 990879889287708812) (lf 1548349) (lf 128108474425509) (lf 100065222246416)) (node (lf 1368103) (lf 181425459019852) (lf 1135037413527748780) (lf 1884262)))) (node (node (node (lf 2483101701) (lf 127005875298439) (lf 15906480269) (lf 132507192107185)) (node (lf 9731956871) (lf 11879702695) (lf 1761367) (lf 68726792364093)) (node (lf 118209782161559) (lf 34638307680295) (lf 53332690034775) (lf 3211583)) (node (lf 999903581619536014) (lf 12819325111) (lf 131407143297191) (lf 98967321215016))) (node (node (lf 1105927) (lf 97318121824393) (lf 16040845519) (lf 1007699)) (node (lf 7674638256168252833928) (lf 62125695672361) (lf 9076770979996205891734) (lf 141304224751857)) (node (lf 17593863946248) (lf 9076653868811560468630) (lf 53332555735073) (lf 3277139)) (node (lf 123705863905425) (lf 13758931077) (lf 136905372803241) (lf 117659958689846))) (node (node (lf 1122313) (lf 483373) (lf 132506252353743) (lf 1126035161941164210)) (node (lf 10268876947) (lf 1466419) (lf 6241869907) (lf 3326211)) (node (lf 7969822190145161560200) (lf 1531963) (lf 9445746396616225063072) (lf 3342701)) (node (lf 99517145063557) (lf 126458200178887) (lf 13429788191944442740780) (lf 126458870415456))) (node (node (lf 84122371432581) (lf 11879686285) (lf 1794259) (lf 136904835801273)) (node (lf 47830433718291) (lf 32988906012692) (lf 139103322218715) (lf 3326245)) (node (lf 990895282853150860) (lf 4094074925) (lf 128108474179749) (lf 126453501706256)) (node (lf 56628540153895) (lf 14631420108) (lf 1648379043718479918) (lf 2031736)))) (node (node (node (lf 4630814725) (lf 26940786663461) (lf 6376005711) (lf 132507057856721)) (node (lf 113811198713999) (lf 11745419407) (lf 51682885648454) (lf 68726725247036)) (node (lf 12282159239) (lf 30239925518358) (lf 123710025195735) (lf 3227973)) (node (lf 53328528744465) (lf 4228259873) (lf 9076843046387410583718) (lf 125355600674856))) (node (node (lf 2617434119) (lf 101716168319113) (lf 1712209) (lf 679987)) (node (lf 10134659219) (lf 7583703081) (lf 16711885015) (lf 141304157634800)) (node (lf 119307280507017) (lf 101717107875993) (lf 53332488618016) (lf 3277149)) (node (lf 29139809902597) (lf 5839118407) (lf 1117024664621449384) (lf 131953610063926))) (node (node (lf 2751537159) (lf 1532077) (lf 123709085556881) (lf 16577781975)) (node (lf 10268876933) (lf 3959873587) (lf 14967087323) (lf 3178773)) (node (lf 14698373275) (lf 12819341499) (lf 1876069) (lf 3285391)) (node (lf 125906229502117) (lf 5436383241) (lf 139104396091597) (lf 1835104))) (node (node (lf 756688309476966532) (lf 15906218149) (lf 14698569875) (lf 1121531562716496056)) (node (lf 47832446984211) (lf 101716973740197) (lf 16980353243) (lf 3260711)) (node (lf 14966595735) (lf 12685107381) (lf 1044961022799544484) (lf 1179664)) (node (lf 10846928735012546469894) (lf 7315529805) (lf 132507191861423) (lf 10846928735012546469894))))) (node (node (node (node (lf 141838207991812) (lf 127005338443943) (lf 14027432133) (lf 62129722499121)) (node (lf 112709673787525) (lf 1433647) (lf 14832836757) (lf 16980599003)) (node (lf 100615582834835) (lf 103915996881045) (lf 15101305037) (lf 3244331)) (node (lf 12819062927) (lf 16980091061) (lf 60480052543558) (lf 123155503644696))) (node (node (lf 13221568645) (lf 26391030841380) (lf 14027448519) (lf 9445818464107210014928)) (node (lf 114910844559503) (lf 8781505959783715618958) (lf 122610110881943) (lf 141304224653533)) (node (lf 18143619768341) (lf 105015777091735) (lf 14967070935) (lf 3293511)) (node (lf 1843361) (lf 4026925088) (lf 128108608659625) (lf 1376296))) (node (node (lf 13355786375) (lf 6789194545579406164104) (lf 6510223437) (lf 2023603)) (node (lf 29138736029715) (lf 132503030849705) (lf 16711950553) (lf 3187075)) (node (lf 119309428072601) (lf 136901614280857) (lf 141302345474209) (lf 3277151)) (node (lf 55528894275589) (lf 56630687948871) (lf 68727060930637) (lf 125358687682646))) (node (node (lf 1677860873) (lf 4094042157) (lf 1080978823360118928) (lf 141303956299993)) (node (lf 12147957909) (lf 12148170899) (lf 9224371956933029675162) (lf 3211543)) (node (lf 14832377997) (lf 12550824091) (lf 59380406698020) (lf 83572547584016)) (node (lf 1026915284316102788) (lf 647245) (lf 139104127393965) (lf 1867876)))) (node (node (node (lf 9798992004) (lf 100617059360903) (lf 15906480325) (lf 62129789599792)) (node (lf 13758734477) (lf 4228243495) (lf 118761350267028) (lf 2072701)) (node (lf 14429659287) (lf 846776247694688404) (lf 2072797) (lf 3178801)) (node (lf 999887088542466190) (lf 4228341815) (lf 131407277777063) (lf 136349643374616))) (node (node (lf 13221666949) (lf 92919941079177) (lf 14966972615) (lf 9445818464106941382832)) (node (lf 7674638247921714299016) (lf 3288719377) (lf 9076798002144061571270) (lf 1153060609606779068)) (node (lf 144128933447761928) (lf 9076653869361651925142) (lf 53332690051153) (lf 3260747)) (node (lf 10805780625) (lf 6778560517) (lf 136905372803301) (lf 131953475846196))) (node (node (lf 13355901063) (lf 8560118009301034123400) (lf 7584096337) (lf 1859795)) (node (lf 1243022085866012676) (lf 132503030833297) (lf 1117015867454570648) (lf 3260675)) (node (lf 7969822190145161576596) (lf 1116994424628740248) (lf 9445746397716005191840) (lf 3178861)) (node (lf 99517413531813) (lf 118211393151111) (lf 68726792233005) (lf 138552827412566))) (node (node (lf 84122371432583) (lf 7315365933) (lf 6107586579) (lf 141303956185305)) (node (lf 12147925125) (lf 1482805) (lf 1567305453124927564) (lf 3195173)) (node (lf 990895282853200020) (lf 4094124085) (lf 125909316706469) (lf 117657408552976)) (node (lf 30239724216359) (lf 1695949) (lf 1957999) (lf 136355548954736)))) (node (node (node (lf 4630585349) (lf 819750800968704134) (lf 8707854109071898083468) (lf 141303419363537)) (node (lf 96216999387271) (lf 12819243183) (lf 52232641470535) (lf 68727664902236)) (node (lf 12282159251) (lf 34638307581975) (lf 53332690001999) (lf 3277119)) (node (lf 999903581216882830) (lf 12819292335) (lf 9076870068535266394310) (lf 100066832859176))) (node (node (lf 1543577607) (lf 128105521160359) (lf 14966972559) (lf 1007667)) (node (lf 1204243) (lf 3288702993) (lf 9076798002144061472918) (lf 141304224751841)) (node (lf 17593863929864) (lf 101717107974313) (lf 53332622934096) (lf 3178845)) (node (lf 1351717) (lf 15369543813) (lf 1080992019110461608) (lf 123157516910646))) (node (node (lf 13745036271623) (lf 483375) (lf 123709085573265) (lf 16712130791)) (node (lf 12147925139) (lf 3691421747) (lf 8255152219) (lf 3350935)) (node (lf 1269907) (lf 4228358203) (lf 1859683) (lf 3162479)) (node (lf 125906229469349) (lf 117661570228358) (lf 139104396091621) (lf 131956428636256))) (node (node (lf 92918464454789) (lf 15906250925) (lf 1728659) (lf 1153058410315186392)) (node (lf 30238247673863) (lf 29140413874196) (lf 15101305051) (lf 3162407)) (node (lf 10805797015) (lf 8389107765) (lf 130307497435301) (lf 131951059927056)) (node (lf 56627600613383) (lf 1679437) (lf 1648378493358686254) (lf 2064508)))) (node (node (node (lf 2508919334607006007301) (lf 22542605918217) (lf 7449747535) (lf 141303419347153)) (node (lf 11745222791) (lf 16040452263) (lf 51682885648406) (lf 141304224768237)) (node (lf 14429642887) (lf 34088551759894) (lf 15101321435) (lf 3293509)) (node (lf 6509830169) (lf 4094042145) (lf 9076870068535266164902) (lf 126455112319016))) (node (node (lf 4764917767) (lf 128105521160357) (lf 6510223439) (lf 67076786634802)) (node (lf 12013723795) (lf 62125695639569) (lf 14564384921) (lf 141304157634784)) (node (lf 119309428007063) (lf 136901614297257) (lf 141302345490653) (lf 3293533)) (node (lf 55528894308389) (lf 6912860231) (lf 1941613) (lf 136351656640566))) (node (node (lf 1140924421) (lf 1532079) (lf 132505178579089) (lf 16577781943)) (node (lf 12147957909) (lf 3691405331) (lf 16846135515) (lf 3227925)) (node (lf 12684845205) (lf 12685107355) (lf 59930162520101) (lf 3342703)) (node (lf 125905692565637) (lf 5369282628) (lf 139104396091565) (lf 126459138850916))) (node (node (lf 756688309946753158) (lf 12684992653) (lf 14832836819) (lf 1153058409375531192)) (node (lf 47832446984199) (lf 103915996995749) (lf 15101305037) (lf 3309863)) (node (lf 14966595727) (lf 139100906021045) (lf 1062975421309026468) (lf 92369177608216)) (node (lf 10847144907794660253702) (lf 6241755205) (lf 131407143362735) (lf 10847144907794660253702))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ac23fcc3c10939 0x191c19947fb8a1e 0xb8c197432b8656 0x3a40ea83108667) (w 0x9e413d816a8ffb 0x200620880908fff 0x200e2c5863b0639 0x1662402c3c10945)) (q (w 0xee2403c6470ca2 0x122c24685d7005e 0x202623a86870d5a 0xc6a405c0670269) (w 0x147c1fa480d8c6e 0x18f424f480f8a4a 0x204e06c800e9023 0x2056245848d005e))) (q (q (w 0x1ab440bc64b0919 0x206e16b831a9033 0x2076082810b001d 0x12c62588645096d) (w 0x1ab225bc75d0df9 0x15642c346fd8c82 0x2086073848c903f 0x532411c7650e55)) (q (w 0x148c25948258356 0x20a61068052904f 0x632080c6e70201 0x191c18546e78346) (w 0x20b60d1818e9057 0xbda417c4150d61 0x19643e8483185ae 0x20d62eb86b29067)))) (q (q (q (w 0x1eca369c6d30dd5 0x1d2c39846eb81ce 0x20de12c83ed0e16 0x19ea41cc2090661) (w 0xb9c185483b8cb6 0x36c007483d81b6 0x96436b870c907f 0x2106070814c8e1b)) (q (w 0xcaa421c4730919 0x18ec2b448458412 0x21261c386ae908f 0x532425c68904c1) (w 0x143c246484d8346 0x13ec28683f4909f 0x1e5419e87a890a3 0xd0c19c879690a7))) (q (q (w 0x9c4130485390a6 0x82c32f859e90ab 0x3b41c3830a90af 0x216e101832a90b3) (w 0x124242ec2d505ed 0xd1433c485f8ca6 0x218e2df86b290c3 0xcc2432c5230961)) (q (w 0x152a433c6450ca6 0x1c2c12c48698a0a 0x21ae21886028e17 0x1374436c40d07e9) (w 0x21c6330833090df 0x21ce0888107001d 0x214440a48758f86 0x21de077883e902b))))) (q (q (q (q (w 0xf5c40ac4731029 0x21ee2e0869c90f3 0x3a43ec2d705e9 0x2206072887f81aa) (w 0x1232441c4730965 0x21be440848f10de 0x220612f84e10d19 0x11cc437c86f0965)) (q (w 0x1e0419d8782910b 0xd041a387a8910f 0x1a8432a4887910e 0x4e4084848d05da) (w 0x85c12f8473110a 0x1a860df82f28273 0x10bc442c4e30a55 0xe9a444c195031a))) (q (q (w 0x1952445c2c10342 0x223e23a888d8d16 0x1a6a448c0c505f1 0x113c29d48938c6e) (w 0x65e1928196912b 0xc961f688230eb1 0xf7a43cc05110f1 0x68429d48978752)) (q (w 0x226e16b83189133 0x1b2a3b3c0690ecd 0x227600387070ec2 0x15e42be827d0bd5) (w 0x22863468654913f 0x89a451c38504c1 0x13a424848a5837e 0x228e1bf88a2914f)))) (q (q (q (w 0x1a62454c3bb07bd 0x7b418e48ab86ee 0x22be1db889e915b 0xbca458c5c10c21) (w 0x1d8439648b385ae 0x22de3198566916b 0x184245cc2e30619 0x13f427348bb857a)) (q (w 0xe2413048bd82b6 0x6fc2b448bf8702 0x63c1b183989183 0x1b5c36a4363832a) (w 0x1b5e17380c28dab 0xc2c1ca827904c1 0x230e1718333061a 0x982462c2e90ca9))) (q (q (w 0x1a1c32a48c785d2 0x1ee42e087bc9193 0x2336227853c9197 0x233e31782770c4d) (w 0xe8a468c4bd0ced 0x23560cf88d386ee 0x235e14a8233042d 0x8aa46cc377074d)) (q (w 0x237603588db857a 0x237e035844f07c5 0x128a470c06b07c5 0xb5c18e48e381f6) (w 0x1a62473c0fb11cb 0xaa41d348e98b92 0x23b60ac826091d7 0x23be31788cf052a)))))) (q (q (q (q (q (w 0xa5410b8329032d 0x236c3f9862f11de 0x10cc213842f00d6 0x1440f687a707ae) (w 0x1fca0cbc5910b2a 0x23be1eb84270c5e 0xd143e188e70f65 0x1f440cb88e78416)) (q (w 0x164432b88d103da 0x23c615e88d8832f 0x4d20cbc1970f25 0x65c33c48f381e2) (w 0x1a0cbc5910cae 0x30a365c6cd0d96 0x23743f046cd89ca 0x5640c848f58f3a))) (q (q (w 0x23e601881e291ef 0x4c247dc06b07c1 0x100434b48fd81e2 0x240621e862a91ff) (w 0x240e10888c7065d 0x3a482c2e30611 0x241e18587fd05ce 0x962484c20704c1)) (q (w 0xcec45c489d913a 0x1ddc15d82249217 0x14f2112c06b11b6 0x113c1ef490d88a2) (w 0x1c1e3838258921f 0xfb2488c6330ac9 0xdf4130472d8e5a 0xd1448389138706)))) (q (q (q (w 0x1fdc35a87f2922b 0x85c34488c4922f 0x233c14a823304c2 0x56c27342338c5e) (w 0x233e15e88a4918b 0x1f248cc02d0615 0x9e4185491b804a 0x30606082ec923b)) (q (w 0x241248fc19f0a75 0xcec19949218676 0x24962f1857a9247 0x1b1636386c5000d) (w 0x2484185802d107d 0x1b1e171833b1226 0x1b1a41fc0fb0941 0x245410b46c78422))) (q (q (w 0x249e07b8134922b 0x4c2494c15b07e9 0x23743e5492b818a 0x109c1e6862f0f32) (w 0x24be46883d6925b 0x165402881ed125a 0x24b63c985910cae 0x7b4498c8dd0f4d)) (q (w 0x18bc49ac7f31267 0x24b424a83d7084e 0x16540288295040e 0x1aba496c5910f26) (w 0x11fe32a847f117e 0x1644028849511dd 0x32409b48ef8b2a 0x7b449888ee926f))))) (q (q (q (q (w 0x24cc3c948ef8f26 0x249445288f49267 0xaa416987af04e2 0x8cc325847e914b) (w 0x85c19081ed114a 0x12541eb84270f4e 0x19dc3c9859300a2 0x14449682170676)) (q (w 0x195c2ca85910cf2 0xf5a119c93311de 0x239c119447f884e 0x195c33c879303da) (w 0x12f43e842338b22 0x164432b86770466 0x314274848c8467 0x239e27c83f4914b))) (q (q (w 0x23be247848d081a 0x122c473c50b11cd 0x23bc05e800f005e 0xf3425e84730966) (w 0x2252477c0510cae 0x6940ba48f5833e 0x1f4407d831c925b 0xb5c47a851311de)) (q (w 0x1ecc48b81ed0f86 0x23be3c982330d1e 0x245c477820b1261 0x8cc347879303da) (w 0xd14451890691df 0x7b448b8931040e 0x23bc02888770d1e 0x2452119c7930466)))) (q (q (q (w 0x14443b820b040e 0x128431e831c91df 0x245647787a6920f 0x1a32498c0fb120d) (w 0x1441eb83f30466 0x24e61db857c9267 0x17b431586c1032d 0x195423b800f1272)) (q (w 0x195c17d83011266 0x8cc2c985950b22 0xa5412f825b0a5a 0x1441eb842707de) (w 0x17b431586c085f7 0xb9c00789391267 0x21dc296830d1277 0x19e41eb842707de))) (q (q (w 0x24ce0f08932927b 0x195423b893f801e 0x19e41eb842707de 0xa5417d893d05fe) (w 0x164c119852d04b6 0x195c02885910b2a 0xfcc12f82330d1a 0x205217dc05107ae)) (q (w 0xbec40ac3cd097a 0x14440a42fb80a2 0x24f63398196902b 0xc3c4a0c031001d) (w 0x1234249865308ee 0x2504248494390ee 0xc2c188865305ce 0x14443b8943127a))))))) (q (q (q (q (q (q (w 0xb9c49f494385f6 0x24fe33c830b0622 0x2ba49dc2fd1275 0x18ac11280b302ce) (w 0x79c23b848f0aee 0x6dc48d8933001e 0x24f433b893b061e 0x7b432b8943127e)) (q (w 0x1e4c2c985950b22 0x14b411988ef10ee 0xa5414e825b122a 0xf5c21383ef05f6) (w 0x4d20b3c051102a 0x1b1c10b422580d6 0x59e02888ef02ce 0xf5a17dc1bf0451))) (q (q (w 0x55c0b746c780a2 0x23be1c683a2902b 0x2c248ac2c1074d 0x224c17a49338112) (w 0x24f61bb82f49277 0x1b1e36384bd10f1 0x1b1c1e689310fa1 0x1e4c3e181ed0776)) (q (w 0x24fe274853c90f3 0x22624a1c2cf0161 0xedc249489988a2 0x7b446e8916928b) (w 0x21e410587a50f26 0xaf41d342338466 0x25260358136928f 0x6544a5c1a50ef9)))) (q (q (q (w 0xe8c1d3838d0576 0x2cc010800e929b 0x25340d281170162 0xe9c15d877d0552) (w 0x25360cf83770f4e 0x21e24a7c0c50921 0x10bc2138433129a 0x8ce11980510f26)) (q (w 0x19524a6c06b05f5 0x30a4a8c47705d6 0x255606c895382ae 0x1eca4abc47705d6) (w 0x21e20b3c1670466 0x1b1c0cb81670416 0x65e1a387b282cf 0x164432b84cb0cfa))) (q (q (w 0x22c231423382ce 0x21e60d780ab0166 0x236a4acc0750159 0x132c33e495b80d2) (w 0x195c4afc34112bb 0x4e24b0c1670b22 0xf3433e86770692 0x16440288657098a)) (q (w 0x8cc17781670b26 0x1ec059413992c2 0x258e1a4895c8467 0x25960b385910cae) (w 0x18ba4b3c1a90165 0x11dc42749698d6a 0x25b6265867692d7 0x1a44b3c9670ef9))))) (q (q (q (q (w 0x1e9c14a88db00aa 0x7b448b8965042e 0x10cc213896102ce 0x1df24b2c05107ae) (w 0x25a405987f312b6 0x235c0a381490f4e 0x259433c86770692 0x4e41eb84270866)) (q (w 0x1644028865703da 0x4e64b081670b2a 0x1fda0a3c15b02dd 0x170434b41398272) (w 0x256e0d1819491af 0x1952176c2ed1141 0xe9a1b3c36906ce 0x6a43be83698576))) (q (q (w 0x3c425048a186ee 0x25861dd87d11112 0x30425688810ca9 0x97c087818d032a) (w 0xbb41f983d68183 0x22244b0810508d2 0x14b42c980510182 0xa6c14e825f05de)) (q (w 0xbb40cc88a085db 0xd041a482170f4e 0x1a3c0b380510cae 0x164432b895d0272) (w 0x208c3a1413982ce 0x2562176c51b07da 0xd7c1c544ad8106 0x22061a3867c9047)))) (q (q (q (w 0x4e609c819702cd 0x2572119c2d10465 0x59c2c886570272 0x59e32b86768273) (w 0x164409c87dd098e 0x256619d86789143 0x24a24b0c4c70ced 0x203c0ca81910866)) (q (w 0x25be035822a92cb 0x4e43ee86bb1269 0x20fc3e849359142 0x1b1c24683cd08d2) (w 0xeec17a80c50a06 0x1f7435b87f706ee 0x1f0c16b88a10272 0x1f7426389350416))) (q (q (w 0x66406046c78272 0xbbc1f783d7074e 0xd0435b87f706ee 0x19f41a487a7057a) (w 0x30635d87f3099a 0x17ac44f88f90af5 0x233c3f380c1126b 0x1e9c12d829d0536)) (q (w 0x19f41a08349042e 0x1fcc35b805103da 0x1e4c26682ef0d76 0x164c2c886570d8e) (w 0x30645081390fba 0x124a2c9c4cd1101 0x7b44b746c78752 0x1e9c15e85930f26)))))) (q (q (q (q (q (w 0x164432b867d068a 0x1aec3f980c10f66 0x131c45081390fba 0x123a060c1390fba) (w 0x18ec2b3459388e6 0x19f24b8c2f71143 0x131c33d4973897a 0x25de31c858692eb)) (q (w 0x114c1f149798942 0x25f604c80b292f7 0x195c2d486bb0cf1 0x16942ad859c92ff) (w 0x148425749818cae 0xb8c48c89209307 0x11e428e84ae9233 0x261e23984b4930b))) (q (q (w 0xcc24c4c5590b11 0x18024c5c04f00a2 0x9ec0ba498d8862 0x264631c858a931f) (w 0x8624c9c55b0b31 0x194c433832f0536 0x554012830c932b 0x39c186499781c6)) (q (w 0x266e22a85529333 0x153a4cec5070aa9 0x170434c499f89ee 0x268e1dd85a09343) (w 0x269625a85910661 0x269e0a98023029d 0x26a632b85a50cf9 0xf924d5c0e70615)))) (q (q (q (w 0xa9a4d6c06908a6 0x84419649af8132 0x26ce4c884a09363 0xdaa4dac5010d5d) (w 0x1404359436b82b2 0x26e625d8882936f 0x5ba4ddc3a90ad1 0xa5c42a49bd82b2)) (q (w 0x26fe023859c90ab 0xc224e0c0e7091d 0x194418649c38ca2 0x271e23989c0938b) (w 0x1a4e4c40b0aa9 0x19742ce46d58daa 0xf924e5c55b0b46 0x85419849cd80d2))) (q (q (w 0x27461e0858c939f 0xc324e9c0990329 0xa7c19649d583c2 0xccc14d833093af) (w 0x2474186433385c6 0xaf415d8776923b 0x276e2a3815493b3 0xe5c195829d0329)) (q (w 0x277e229861093bb 0x5d24f0c4610169 0x15642c549e38052 0xb4a4f3c3c113cb) (w 0xccc46149e984e2 0x27ae026832c9187 0x165a4f6c5010919 0x4340a749ef8ab6))))) (q (q (q (q (w 0x27ce2b886ac93e3 0x22d61f688b50e39 0x27d635686490afd 0x27de014827b03cd) (w 0x248a400c02b1001 0x196446849238cb6 0x256632d895891a3 0x271a4b9c65912e5)) (q (w 0xcec48c49c7897e 0x12b60d784ac9233 0x2592481c65f1205 0x19144ca4965834e) (w 0x1b463688006932b 0x1a364c6c9000d 0x1c0c12c40078d9e 0x1c0e38282588d9f))) (q (q (w 0xb8212cc70904b1 0x1ca41f642e18e26 0x1c2639583ec8e0b 0xfb2389c72f07d9) (w 0x1ccc1f647298e62 0x11c639a847087db 0x1bda372c7630dc9 0x1d8c39146f78ec6)) (q (w 0x1cae3b187568e47 0x1c12367c7630d9d 0x1d9437747058ec6 0x1cbe3b287388ddf) (w 0x1c0a364c7650d91 0x1d9438447038eca 0x1b7e3b086de8e13 0x1bea378c7610de1)))) (q (q (q (w 0x1d8438e46fb8ec2 0x1c963b087248e3b 0x1a170c76105c1 0x1d7412c40078eba) (w 0x1c4e3ae871284b3 0x1c7a370c74b0dc1 0x1d2c393471f8e96 0x1cc63a5873e8e4f)) (q (w 0x1b42399c74b0e91 0x1d2c39446d18e96 0x1bd638c86f48e53 0x1b6a380c7190e01) (w 0x1c6437146db8e32 0x1c66481832a8dc7 0xbda39ac3f11011 0x6fc4b847398c76))) (q (q (w 0x1a742df857e8e7f 0x124c24784e90c9e 0x1d2e0df856a8e93 0x1d5e0df884705e5) (w 0x1d7616d82d91139 0x1d8617c82f5037a 0xc3448e802503cd 0x1d9645082f28ec7)) (q (w 0x82c404c65f0b39 0x17a414086ae9207 0x124c207864b12e3 0x14044fcc819091a) (w 0x75c173830c93f7 0x27fe072800e93fb 0x280616085c113bd 0x11b4501c3c30d95)))))))) (q (q (q (q (q (q (q (w 0xe92502c49f0946 0x7541864a078582 0x219c104800e9413 0x25c64b886ac9417) (w 0x3a506c4550a95 0x28464108a0f88ee 0x284e245840f12e1 0x124250ac50f0d65)) (q (w 0x67c4784a178752 0x268431b86a091e3 0x286e0cf88cc9433 0x2aa50ec0f10969) (w 0x1a5a50fc2970542 0xf92510c5670c66 0x9f42f44a23889e 0x1abc13b884a944b))) (q (q (w 0x12f433d484b8d66 0x7dc44e4a278cb2 0x17bc3054a2983e2 0x28b607986ca9457) (w 0xfb2517c6010b41 0x1ac2518c4430896 0x170c3044a338c9a 0x28de32584b4946b)) (q (w 0x8aa51cc1f51311 0x227251dc135062e 0x8a418c81c105ba 0x149c23c88bc947b) (w 0x46406148bd8d0e 0x35c0ab82e708f6 0x290600386e8947f 0x1d4c2ea4a438206)))) (q (q (q (w 0xb7c18d45d58e52 0x18fa523c0f3148b 0x17bc30745618ac2 0x292e31e831a9493) (w 0x13c2526c0550459 0x134c527c7050e6e 0x294e01883b894a3 0x156452ac1f50b15)) (q (w 0x2966076848c94af 0x158c3084a5b8a1e 0x1ac22783e5045a 0x297e0f9831c94bb) (w 0x298604a80890155 0x28b2531c5670fcd 0x3144534a2d81ee 0x4dc29e83a9114f))) (q (q (w 0x2996035844f07ca 0x159250eca1d0269 0x60c0b54a678b82 0xac1dc4a698156) (w 0x5d4248841114d7 0xb7431f4a6d81da 0x29c6342869a94df 0x2996239819f14c9)) (q (w 0x1f1c52ec2bd14b9 0x1622532ca6514e7 0x4da53ac5f303e2 0xb8c1a84a77818a) (w 0x8a253cc311061e 0x29ee02c8135007a 0x29f6382874f0ba5 0x29f253fc3bb07c5))))) (q (q (q (q (w 0x6c2b54a7d84d2 0x2a0e13485d29503 0x2a1636286dd019d 0xc724d7c397135d) (w 0x4da110c1350442 0xebc5424a878036 0xfc2b188fa9513 0x1d3c372810314f6)) (q (w 0x4dc05c82690ba6 0x2902372c06b026a 0x29ec2b58103075e 0x1ac09a81370172) (w 0xd6c17087069483 0xfc2b088fa9517 0xdb41d18a8b1486 0x29040db81c114f2))) (q (q (w 0xacc17684d909b6 0x31405c86e50556 0x1ac2238137026a 0x299410d82ef024a) (w 0xebc36244db883a 0x17d451c83cb11f6 0x1d3c391872b0556 0x2e420e82690ba6)) (q (w 0x1ac09a80f7026e 0x2e4544856a8ac3 0x1b441c7870a8dcb 0x1b9410e81c1147a) (w 0x3dc2b082ab0566 0x111c09b81350172 0x299417784db00d6 0x136e0cf853d0a72)))) (q (q (q (w 0x15861458289063d 0x1734372c2670d39 0x29061b88a70947b 0x40c47d8a390795) (w 0x2e40678001075e 0x33e0358137026a 0x172c1fc89110d2d 0x1d7c2fa80ce9473)) (q (w 0x1c3437086d30e4e 0x290429e841d0e16 0x67c51e82ef0556 0x157e2af863e819f) (w 0x33e26d8a65019d 0x14e226dc1b714f1 0x162a067c0cf033e 0xa244c44727807e))) (q (q (w 0x15642b34a3d851a 0x108421285869513 0x2a3e5428948951b 0x1c9a543c061150d) (w 0x15642b24727807a 0x2a4e03582289523 0x15aa540c1c11501 0x1aba54ac3ff0806)) (q (w 0x1d5254bc30f0c9a 0x2a6e5418a998e1a 0x13c254ec4030ac9 0x15643934a9f8e76) (w 0x2a8e23984909543 0x2a9601f88fb0752 0x2e406284e91486 0x88c09a81370382)))))) (q (q (q (q (q (w 0x802553c0cf033e 0x1d5437c8a831512 0x4dc05c86d50d92 0x2a5453d806b0452) (w 0x2aa60cf82ab044a 0x15643a786f70401 0x8a42b585691506 0x2a545548061150e)) (q (w 0x33c5328aa714f6 0x1c1a37bc2ab033e 0xdb41d18aa7871e 0x3dc06286cb0622) (w 0x70409a813701e6 0xacc15581b70446 0xfac1e588fa9553 0x1d4c391873109e2))) (q (q (w 0x15ac0fa8a830e9e 0x2a3c0308a870452 0x29ec54a822501e6 0x1bdc18983511552) (w 0x299410d82ef024a 0x40a1f5c19f019e 0x156410086ff0da6 0x99c34c46d38ad2)) (q (w 0x1a442af46f78b9a 0x1a4648886988abf 0x2a12391c43f07c5 0x4dc06280b9154a) (w 0x88c0e0819f026a 0x2a12111c4e905de 0x1b4c1144a658172 0xe0018061150e)))) (q (q (q (w 0xbbc0018a651291 0x67c112819f14f6 0x1b4e0798a8e8007 0x15ac18b86950745) (w 0x1b4c0308a870452 0xaac53d8003044a 0xfac11182ef033e 0x11441f24003819e)) (q (w 0x8a40fa8102819f 0x1ba439280190796 0x1cb401f80b914ca 0x10fc09a81370e26) (w 0x1ac1f283e10a6a 0x13ac0768aa30752 0x40e27482ef09da 0x29b2111c2110669))) (q (q (w 0xf2e2398387034a 0xfae27482bb0ee6 0x1f9229ac059124d 0x40e001810307d6) (w 0x111c1f08a870761 0x11cc25c83bb00d6 0x1b4e078822487d7 0x2e40e68a7b0da9)) (q (w 0x1bd409a8137150e 0xeec390806b07c2 0x198436984b907d6 0x8a2374c47305de) (w 0x4dc0fa87258032 0x1b4432e80610fbe 0x14d407880f307d6 0xb7c03086d087d7))))) (q (q (q (q (w 0x1c841f58221026a 0x88629a870d0e16 0xdc43f2850f0795 0x1ee4110838f0746) (w 0xacc155819f0dd2 0x14f428982bb0ee6 0xc081819f0a72 0x40e13486e48007)) (q (w 0x8860e080610459 0xcd21e5c1b70459 0x31426d43eb842a 0x124226dc137045a) (w 0x12c2372c47301da 0x49426d46e98a26 0xeec37444db8436 0x26c22c80b08dd3))) (q (q (w 0x17e41e6843a94f7 0x10ee294809b08b2 0xe9c1b6806b09b5 0x1742001c003033e) (w 0x1f4226dc7290ea6 0xacc38540038006 0xe1c53c4a838556 0x8442cc4a8781da)) (q (w 0x1c5c1c94a8f8bf6 0x2a9603583e48e2f 0x2aa61b8838f0745 0x122a555c6890d61) (w 0xebc1f04aad8c96 0x2ac62ac8568955f 0xfd2559c1f50451 0x5ec0574ab58d0e)))) (q (q (q (w 0xa7c130417b816a 0x1924344859d0b2e 0x2ade35986af0bbe 0xee255cc5a912e5) (w 0x2aee246848f081a 0x2b2005c00b01b6 0x2af604d8459034a 0xf8255fc5fb0b3d)) (q (w 0x23cc2594ac18752 0x1ac32c8473097a 0x13a429c48f38006 0x21b42474ac38916) (w 0x10fc29d486d891a 0x11cc25e8ac2958b 0x11cc25e848c9587 0x2b262d488d0958f))) (q (q (w 0xea447d83bb1439 0x196423984bd1586 0x23cc03585130006 0x23ce077890a8007) (w 0x113c50ec5130a75 0x2b2e21384629587 0xc32226c44d0a79 0xeec25c4acd8c9a)) (q (w 0x67c0014acf81e2 0x2b4616480b08007 0x1a5a569c0ed061d 0xde41d34ad58d06) (w 0x165c14f821695af 0x36c24742178b3a 0x2b6e23d800e95b3 0x247a56ec11f001d))))))) (q (q (q (q (q (q (w 0x22c0ba491f88a2 0xb2404c80b095bf 0x2b8e1d48ab095c3 0x26c2572c44f1161) (w 0x244c18549b1872e 0xc3e84ae781da 0x2ba604a80aa8007 0x180252bc3bb14ad)) (q (w 0x19c0674aeb8856 0xf7c210853a95db 0x16c09a4aef887e 0x28f651e83a495e3) (w 0x2bce1d585cb0ac9 0xf7a57ac40f0771 0x14ea57bc43f077e 0x1541254af9951a))) (q (q (w 0xe440fc831895f7 0x2bfe0fd831c95fb 0x1c2c38386d1145a 0x107c20d85869603) (w 0x17d257ccaf91607 0x840584b058eb2 0xadc1d340218166 0x2c262df869c960f)) (q (w 0x1662585c6350d35 0x15dc24840c18182 0x2c3e35b867a961b 0x124a588c5c10c15) (w 0x1ae43564b138a8e 0x133432d8b0e962b 0x2c3e2808492899b 0x25c258bc5d70d59)))) (q (q (q (w 0x197c4e74b198ae2 0x2c6e2e08690939f 0x209e261810f104d 0x5424dfc045137d) (w 0x2c6a58ec331008a 0xddc43d4b1b86ee 0x2c862df8564963f 0x552591c20f0655)) (q (w 0x10bc1ec4b2580ea 0x11ec593c4b50966 0x42c0a94b298cb2 0x161a595c06f0352) (w 0x54a596c5f1077e 0x15d40f34b2f8226 0x10c0aa4b318062 0x24740f34b33829e))) (q (q (w 0x124259bc30d166b 0x26443fc4b3988ea 0x176c0ee857a9323 0x2cf632b86789677) (w 0x2cfe32b85a90cf1 0x4e62cb81390b31 0x19e25a0c55b0af5 0x1d40a54b438b5e)) (q (w 0x156c2bc4b4581ba 0xa8c4eb4b478b4a 0x2d2608e800e93af 0x8544c04b4b822e) (w 0x196c4f58922969b 0x1ad45a149eb85c6 0x2b961548ae4969f 0x195c2d2855b0271))))) (q (q (q (q (w 0x195c2d2867896a3 0x3d407c86d496a7 0x1cb41f68a0516ab 0x175c37e8b4e96af) (w 0x2d662ac8a66969f 0xf8a5adc3a90915 0x24745984b5d8782 0x2d8625d884296bf)) (q (w 0x27524bdc06712f5 0x48c4c34b6381d2 0x2d9e13980aa96cb 0x5f60be818502d9) (w 0x61627585150a71 0xe9a5b4c4ed1199 0x1952081c3790206 0xddc50c4b6b8ab6))) (q (q (w 0x2db625e84b29433 0x2dbe245802f0919 0xc4418582e71281 0x2dce0cf813096e3) (w 0x19ea5bacb710921 0xa940ca4b778996 0x2dee264882096f3 0x2df635c84610aa1)) (q (w 0xc425bfc0a30329 0x29ba5c0c34303ae 0xb24055435986b2 0x2e0e02a83e094df) (w 0x78a5c2c65d0969 0x14945bf4b8784fa 0x12cc21784b496ff 0x2db632c8b6c9713)))) (q (q (q (w 0x27b25c5c3470615 0x1ec0a54b8d898e 0x10342474b8f8352 0x17ec3154b91891a) (w 0x2e561bb82f29727 0x209a5cbc2bb0749 0x16a433b482788e6 0x16940b34b998cae)) (q (w 0x2e7627f84929737 0x12ca5cfc473095d 0x12c25d0c4af009e 0x2e9608f8ba3879e) (w 0x196423984bd1741 0x84c21a8600974f 0x12e25d4c59d0b2e 0x175c2bd4bab823e))) (q (q (w 0x2ebe292854a975b 0x2c3c32285710ced 0x3ec18d4bb19032 0x2ed607d81349767) (w 0xbd40db80c50e91 0x1aac185474985e6 0x2ede4e084930ca6 0x12e25dcc0f11099)) (q (w 0x3844274bbb879e 0x2efe23984bf177b 0x2f060d1810b1081 0x12324e4c9c90d65) (w 0x140c2a84bc38a06 0x2f1e23b848c978b 0x15f25e4c2830bd5 0x192c3564bcb8ab6)))))) (q (q (q (q (q (w 0x101c205848b179b 0x2f460d58554979f 0x23a25e9c08b02e1 0x69c2a648e986f2) (w 0x2f5e281855497ab 0x2f6616084530c1d 0x2e825edc2810bd5 0x16b433e4bdd88f2)) (q (w 0x10262048bce97bf 0x2d25e7c2bd0c1d 0x20d25f0c45f0116 0x31443e4be3870e) (w 0x2f9e2fe862897cb 0x210e07384bf1085 0x12ca5f4c3410cf9 0x4544414beb88f2))) (q (q (w 0x38424748838cc2 0x15f45c3857897db 0x3840a74b878c9e 0x82c1264bef8356) (w 0x2c760888b1c97e3 0xcd25f9c6b91069 0xa442fa4bf58cc2 0x2fe635a867897ef)) (q (w 0x122a5fdc5a912b9 0x82c1984bfd8a02 0x30060d5814e97ff 0x300e013802f02a1) (w 0x15324afc65b12bd 0x16a45fc4c058a26 0x301e13d81e297f3 0x22e2604c3370615)))) (q (q (q (w 0x15f2605c33703ae 0xf4c56d4c0d8912 0x2b6e32e84b10966 0x20a61e980951051) (w 0x141e283808b02d9 0xc741c780b91139 0x1802607c31915fa 0xb1c3144c118532)) (q (w 0x304e35988bf0bf6 0x305610382c7049d 0xfb260bc65f0659 0x23e260cc40309a6) (w 0x15ec60dc57904f2 0x175c41a86ad0c92 0xa440fe4c1d8d6a 0x240a60fc5870b16))) (q (q (w 0xffc1ef4c218ab6 0x308e2e384490d2e 0xb8c19d80ed0619 0x98445f8aaa984b) (w 0x11dc06d86d69557 0x30a6408831a984f 0xa04615c35d04c1 0xcaa616c6af0d5a)) (q (w 0x13ec1fa4c2f821a 0x1d763ae82f49863 0x1a6a426c10b1099 0xb2c1254c3386f6) (w 0x15fa61ac07703a2 0x169c61045e58bca 0x3fc52f81ca9843 0x1c2c38386d10de2))))) (q (q (q (q (w 0xbcc136869c986f 0x1042504c3986f6 0x159a61dc0ff063a 0x132c4e04c3d8b82) (w 0x28260778a08987f 0x17d241cc1231071 0xb8c42c472b8e56 0x197c4d84859866e)) (q (w 0x31061cb832a9363 0x26ec2484c438406 0xcdc1718a089377 0x264e1088992988b) (w 0x159a623c4690c7d 0x194c1864c498b7e 0xe1c0738b809897 0x16fc1b686b09703))) (q (q (w 0x20a60388828989b 0x2ea63388ba9042d 0x8a2627c71308e1 0xd1c5bb4c5180aa) (w 0x2574323899898a7 0x2afe1038abe98ab 0xf5a192c3250be9 0x52a62bc5990862)) (q (w 0x240a62cc11100e6 0x195c5fd4c5b98ae 0x196c19f867c97f7 0x218e1b6886298bb) (w 0x317e20a82830bd1 0x237a266c3410999 0x12145a34c618782 0x3196325849098c7)))) (q (q (q (w 0x2fa2633c0c50d8d 0xdb41794be98cb6 0x31ae162897c98d3 0x10a42aa4c6d80f6) (w 0x31c61fd84f098df 0xdaa4c9c65f1325 0x67c1d34c7385d2 0x18c4215860298eb)) (q (w 0x116c3184c778c52 0x14144e44c798bba 0x11cc25d89ec9393 0xf9263ec0c518f7) (w 0x10545e44c7f8802 0x27ae19d89ea9793 0x4e25b6c47316d9 0x195c5b541398cae))) (q (q (w 0x2d963308b6496d7 0x20e25a7c6b5169d 0x47c41448398cc2 0x30562d58c149053) (w 0x3152283c1b30a0d 0x16ac55f4c55868e 0x316619e8c58957f 0x2ca239ac4f90e69)) (q (w 0x66c5cb4b29801a 0x269632f89a49903 0x202609c5ab1825 0x167a03fc07f0012) (w 0x2a040c59b0c86 0x16bc60e400b88ee 0x167e1fd8a388b37 0x230251cc1bf1061))))))))) (q (q (q (q (q (q (q (q (w 0x192c58648c18ab2 0x143c35786b3152e 0x2bd260ec0ed070e 0x1acc32584910062) (w 0x3b41c38849152e 0x1ac3b348498a1e 0x2a5e20a85e88ecf 0x1acc62fcc5f02e9)) (q (w 0x32160e382f69907 0x321e0fb80590451 0x322632d833f0cf1 0x1aca645c1f50639) (w 0x7d44f34c8d881e 0x20ee19d883a991f 0x191c4e08b5f1331 0xd1c073867b0c8a))) (q (q (w 0x3d42504b5f8996 0x3222648c3c108da 0xd5c5804c938b6a 0x325618e831b03f2) (w 0x325e01885750771 0x156464cc3c10b0d 0x32762348a169937 0x4ca64fc49d07be)) (q (w 0xa645754ca181f6 0x329601c81fc9947 0x329e0898109001d 0x32a638487430a31) (w 0x1592655c3c10941 0x18e42e1c3ab0b86 0x3f416f831c995b 0x32c614885f6995f)))) (q (q (q (w 0x732659c2650399 0x38c5924cb58dda 0x39c59a8998964b 0x32de085814a966b) (w 0x22de2e088b71341 0x1ac2637cc6f0a9d 0xa443074cb98a12 0x12ec5fe4cbb8512)) (q (w 0x183c13485d4997b 0x136423845d58c12 0x13661718c0888e3 0x2dda604c19b160d) (w 0x9fc6154cbf8d82 0x20b40b6816f0542 0x27f4005427f8322 0x6b40c742a181b6))) (q (q (w 0x117422b83f493fb 0x330632784909857 0x330e29d83fb0a71 0x331632c86b50ced) (w 0x1f32663c5b318b9 0x1e123e6c78f097e 0x1f34664c4bd0996 0x1b4437f81fe8f9b)) (q (w 0x31c4389873c9997 0x1b4437f81fc8e27 0x333e1e2858a999b 0x1662668c8070661) (w 0x334e2ad820b0b4e 0x1e62480c2a91201 0x1b0a66ac7c7037e 0x1b443794cd78bae))))) (q (q (q (q (w 0x1bec0fe4cd98396 0x113c3074cdb8e0e 0x337e32b87ec99bb 0x2a0a670c6d507d9) (w 0x338e1d183a7071e 0x339621f83bd07bd 0xbda206c40d1919 0x941244c8d837e)) (q (w 0x19343564ce7849e 0xa0c140817499d3 0x33b6484808099d7 0x13ba199c3390665) (w 0x3362677c7050e6e 0x336617982f50032 0x1c5a080c6c90201 0x714179425984b2))) (q (q (w 0x33c619b89048e2f 0x33ce28b85150e59 0xcac1978203118d 0x2752463c33f0cb6) (w 0x2ffa67ac0e30672 0xb5c5d94bff8cbe 0x33de0df822c9767 0x197c6694cf980d6)) (q (w 0x33f602383d699f7 0x33fe2cc80510b2d 0x2eaa680c06b1941 0x2f40aa4bab87a6) (w 0x7d41154d0382a6 0x341e2e488369a0b 0x19fa684c1f511c9 0xf041ef4b5f96be)))) (q (q (q (w 0xc7431e883e9a17 0x15ec47c85789a1b 0x343e06e814a91f3 0x344604183b70065) (w 0x127a689c3b70afd 0xce44cc4d1581fa 0xce459a4d1785c6 0x292c41f4b3585c6)) (q (w 0x11cc65e4d1981f6 0x14042398b6e997b 0x1c5e1ba87169a37 0x20da617c33d185d) (w 0xb8c1964d1d8722 0x34861bb83a09a3f 0x1c32691c33f12e5 0x28a2692c36f06ea))) (q (q (w 0xe92693c2d905b6 0xddc17c4d29833e 0x26461e089909a57 0x26ce1e480ff1365) (w 0x124a696c1f51321 0x1ac1164d2f81da 0x11411a82189a63 0x34ce386875e846b)) (q (w 0xbca69ac05107b1 0xbc41d34d37836e 0x196c1a08b769a73 0x17040df8a889a77) (w 0x34fe15e8d289a7b 0x1bfa6a0c0fb12f1 0xbe26a1cc1f0da2 0x18e464c4d45836e)))))) (q (q (q (q (q (w 0x18f43fc4d478ff2 0x7041d785689a93 0x353602583d89a97 0x3246a7c0c71601) (w 0x354e01681e29aa3 0x32526aac4eb0a6d 0x34da64ac0c706f6 0x31c6704d3785aa)) (q (w 0x356616c82f29aaf 0x29926adc0f1093d 0x1c841d84d5d8036 0x12ec2a64d5f8daa) (w 0x2a843684d618a46 0x35962818d609ac7 0x8b26b3c2db1485 0x25526b4c1bb0566))) (q (q (w 0x255623b82eb022e 0x111c1f283ff0a79 0xeac54e853c9ad7 0x1b243884a9d888e) (w 0x35b6161806300b6 0x1b2a05dc0bb0261 0xf2a0f9c70703e6 0x134c34b43cb80d6)) (q (w 0x13ac5184d6f8d06 0x1a626b8c5390a76 0x26e26b9c68506e6 0x35d633081210a46) (w 0x2aa6bbc04f07ad 0xeac1ef4d79830e 0xec01c8d0c9af7 0x133c4274d0d81f6)))) (q (q (q (w 0x35fe38186f89afb 0x543654d8183fe 0x32bc113822b01fe 0x361601381549b07) (w 0x361e17c81b90ec1 0x21326c4c0eb1289 0x19145e14d8b80de 0x363e28184929b1b)) (q (w 0x16226c8c26505e5 0x1b7c0654d938c66 0x1e468746df8e0e 0x365628a88369a1f) (w 0x1b2a226c4ed0899 0x1b740654d9781fe 0x7ec4d94d998d8a 0xa3c14985889367))) (q (q (w 0x226c10e82f28b13 0x53a10ec2d70742 0x1545604d9b897e 0x367e13786109b3b) (w 0x254a6d0c44f0a6d 0x6845cb4da385d6 0x16407c8132972f 0x109420e860e80b3)) (q (w 0x369e0cd8a069b4b 0x2d5436a83c90941 0x36ae26b863e9b53 0x1fb26d6c1ad0ef9) (w 0xa241004daf8cbe 0x8a26d8c229045a 0x1a1434c4db38082 0x94e12982009b6b))))) (q (q (q (q (w 0x32ce1148cb30455 0xbe26dbcdaf0661 0x8b26dcc375038a 0xdc46da4dbb857a) (w 0x36fe10a859c9b7b 0x8b2392c0130e49 0x36c26e0c0130032 0xdd417c4dc38df2)) (q (w 0x2540294dc58372 0x8ac148860c9b8f 0xab4383460d855a 0xdcc6ac42ad856a) (w 0xdb46a289f49ab3 0x36ca4fac5d7106a 0xdc1144db38076 0x36ce6d984a1007a))) (q (q (w 0x1282603c029180d 0x1741f04dc981fa 0x19242bc4dcb8786 0x373e2d185789b9b) (w 0x373a522c0fd1489 0xa342fb4dcf8ab6 0x4026e8c6090c22 0x41400741018172)) (q (w 0x375615482269ba7 0x1c2a6ebc11d0655 0x33ac2f44dd98722 0x26ba6edc6b1082a) (w 0x8441648ddd8bf6 0x376e6ed81749bbf 0x30ea6f0c3bb0941 0x176c2bd4c3b85ae)))) (q (q (q (w 0x14626f1c5b103a6 0x307a1f4c3e707d2 0x20c0194de58e4e 0x37a61bb869c9bcf) (w 0x2f2a6f5c63705e5 0x158c66c4bcb8b4e 0x336413283a09bdb 0xdd43854def85e6)) (q (w 0x37ac34d4df186de 0x37d61e184a09be7 0x1ac4044808b0bd1 0x2340074df782ea) (w 0x5bc0ac815704c2 0x3fc6fa4df982ea 0x37ee1b883a29beb 0x2aa5e5c1d71795))) (q (q (w 0x5d40c188bf058a 0x2aa0c1c08302da 0x15c09a4dfd8132 0x2116088884480af) (w 0x37fe16382cd04c1 0x23b26fcc8bf1bf1 0x22fc0ba816f0112 0x380e37681ca9c03)) (q (w 0x982678c1d719e1 0x307a702c397072a 0x30843f64e078ab2 0x19340eb8df69c13) (w 0x382e1c3830b0622 0x1ac2703c6f91c0d 0x9e43594e0d99d6 0x38460ab827e9c1f))))))) (q (q (q (q (q (q (w 0xfd2709c2eb17fd 0xb8c5ff4e1588ba 0xe4415883a49c2f 0x22fc4de82609c33) (w 0x2ffc3288902937b 0x387614781fe9c37 0x20ba70fccaf148a 0x382c0e780910c9a)) (q (w 0x1ff418881750616 0x20be1048dd68ffb 0x384265bc073196d 0xdc1f04dd7820a) (w 0xf92705c3c30942 0x26346694e1187f6 0x37e2669c65f1842 0xbca6fcc207041a))) (q (q (w 0x11542a84e2184da 0x23dc1304e238d72 0x22fc70648f79c0a 0x194419a83971c0a) (w 0xe5c5bc4e0d8c92 0x2de64818599131a 0x373270dc5ab1c35 0x373658b85b10bae)) (q (w 0x72a712c6fb0e59 0x389e17b82f504d6 0x3002714c3fb07bd 0x45c0074c01821a) (w 0x16b462b859c9c57 0x4c00d8a2298af 0x38be0d18c589c5b 0x93a4dac6b71369)))) (q (q (q (w 0x9841668e3199fa 0x240c151898d0862 0x194419585ad100e 0x38ce32d833105d2) (w 0x249271ac5ad1679 0x17ec2cc4e3783a6 0x38ee0d0890c9c73 0xfd271ec0fb0261)) (q (w 0x14947114e3f8a4a 0x29860388a609c83 0x982721c6b9162d 0x244446b4e458bc6) (w 0x244628987f891af 0x17aa723c073001d 0xc42724c57b081e 0x2f4206fc0df1226))) (q (q (w 0x2f464b886ad0816 0x392e2da86b50cfd 0x9825efc65717bd 0xc2c18882e5039e) (w 0x29861658a609c9b 0x393e28b83c70945 0x182a683c5c71a0d 0x2ca305c611083e)) (q (w 0x202a728c2450486 0x10f44544e538336 0x10c46ff8e309153 0x2ffc70d82e9100e) (w 0x28ac2cc4e1b8416 0x38c61058e329457 0x338272acb5507d9 0x1b2c3a24e578786))))) (q (q (q (q (w 0x82c62b47458a32 0x396670288c698af 0x3a72dc6430af9 0xe3c68e4e5d9316) (w 0x397e0d18d0e9a3b 0x19f2730cbc902e9 0x2a642e84e638b66 0x39962188cfc9533)) (q (w 0xcd248ac19b1229 0x82c6698e67872e 0x39ae22d85549cd3 0x322262bc65b18ad) (w 0x56c0b64e6d8b66 0x39c60e88e049cdf 0x2272739c6fb19e5 0xb14130489d83f6))) (q (q (w 0x1bbc36c4e758596 0x39a632f8e689cef 0x39e627a850507e9 0x168273dc8bf1905) (w 0xe3c6ec4e7d87ae 0x39fe1b681749bb3 0x19441748e3904c1 0x3a0632f8e05066a)) (q (w 0x60a718c33f1c61 0x3a0e03d881d01ba 0x2ade55f88bf156d 0x1f4a55fc1a50155) (w 0x165a742c7d516a6 0x10e41b14de19bc2 0x27321b1c5ff086a 0x16bc3ef4e8788a2)))) (q (q (q (w 0x16bc3de4e898b52 0xa7c4c04e8b8f72 0x2602746c60107ae 0xbe2747c3bb03da) (w 0x55c3ff4e9186da 0xbe4431873e9d27 0xdae1b582608e7f 0x5de0ba817702e5)) (q (w 0x1672431c2a51111 0x26c056404d809a 0xcd4108836a9d2b 0x218c2ce436b8cbe) (w 0xba4190880704c2 0x23e434f836b10c7 0x1ac274bc55b0cbe 0x7b46ea4e998bd2))) (q (q (w 0x3a6e2fc83f49bab 0x9821b5ce0506d5 0x2a3c3598e9d8bbe 0x3a7e35786490d12) (w 0xf5a4bec2c912f9 0x39040408e81023a 0x3a8645f81a70422 0x139a668c65f19a1)) (q (w 0x31cc1304ea382ba 0x23e4138857a98e7 0x1a1c27e86b09d4b 0x3a9e0f6808089fb) (w 0x19243448a8f04c1 0xe242fd8ea09d53 0x2645374ea1917e 0x3aae702819494df)))))) (q (q (q (q (q (w 0x2d02756c10d0299 0xd0433d4b418b46 0x38141114eaf8cb6 0x18040448e949d63) (w 0x2bae0d28aeb04c2 0x218a74ace050e31 0x218e74a8e050ca2 0x54a222c4450a75)) (q (w 0x1b446f84eb3821a 0x27c61a089f09d6b 0x31ca722c6891c89 0x31ce35885e31c0a) (w 0x14462f085110d59 0x20da75bc19f1291 0x102c4b84eb985b2 0x1abc72286b29d77))) (q (q (w 0x3aec3564e45917e 0x9842f386b29d77 0x8447334ebd917e 0x17fc08e8e8c9ccf) (w 0x8441cb8993066a 0x2492746c5a50cae 0x15fa707c5e31c1e 0xac46f84ebf84f2)) (q (w 0x3b0e2848e449d83 0x3ac2762c1b905e5 0x156c7078e4510c6 0x88c55548638cbe) (w 0x399a111c65f1c0a 0x399e3268e0f8cbe 0x39f2758c06f001d 0x3b1e051809f054a)))) (q (q (q (w 0x220a11ac2950469 0xb8c67a4883897e 0x346e25d8d1a99eb 0x385a422c33d1089) (w 0x1ae463c4e17866e 0x35960d38d6498f3 0x2a6a547c65f151d 0xa747634a9b84d2)) (q (w 0x9fe0d1827e9d8f 0x387a3fec3870ff9 0x16ac70d4e1f800a 0x3a0e0d28e829c37) (w 0x2ada706c6431c19 0x2457a4ab78b56 0x194c248857716ea 0x143c185864d0d62))) (q (q (w 0x2dd61c380ed0622 0x19fc2b88b6f0771 0x131c322848b081e 0x25d432085010d5a) (w 0x30744244ec98d6e 0x29860d28a609093 0x31ca068c0d11bad 0x6940c14c1d917e)) (q (w 0x2fe632b8bf88307 0x3382639c98b1699 0x1a2474e4dd780ca 0x3a7645f86af0d66) (w 0x19243448e3704c1 0x19c09b4ecb983a 0x26d2767c19b1d9b 0x197c5bc49b586da))))) (q (q (q (q (w 0x193419a4b798416 0x10c46bb4ed18c82 0x33ec6108e1b1aef 0x3b564a487a29da7) (w 0x23de70289d311ed 0xbda4e9cd330bed 0x1d40a64d33837a 0x3b660d385509daf)) (q (w 0x266a76dc4570aa1 0x14162828e79101e 0x15542a7845b101d 0x2e62282c5051337) (w 0xac43864e798d6a 0x228c7264edd8572 0x3b7e2ff83d69c9b 0x3b8627a851f0a9d))) (q (q (w 0x3b8e3218651065d 0x306e2ad8c1b1681 0x1aba70dc33d1c35 0xa8c6694ee58c92) (w 0x9541b78cd89dcf 0x3a467488e9e9dd3 0x67c775c9490f4d 0x197c2878e909ddb)) (q (w 0x3bbe4a4879a9d23 0x3bbc32f89611da9 0x3a867508e9e9ddf 0x1dc42878ddf1d39) (w 0x377c2808ea09bbf 0x1254777865f0336 0x1ad435c87d89ddf 0x4da777ceed1dde)))) (q (q (q (w 0x6fc39f4ef1833e 0x1ae4779c5010e7f 0x1e8c3f18eb70fb2 0x3bbe77785a90f62) (w 0x16a435a81bf1d21 0x1e3c3c0877f0f12 0xd2c5fc47819dde 0xbda3c0c7810f7e)) (q (w 0x11dc4a94e9185b6 0xbe40e3875c92a7 0x1adc4b04db99b72 0x3bd63f787d71ddf) (w 0x1f4a67cc2bd19f1 0x3bd277bc7e31dde 0x3bde32f8ef719f2 0x3be63d18eef0f35))) (q (q (w 0x3bdc3d88eef0f55 0x197c3c08eed1df2 0x31bc20483f49def 0x3bca770cee10aaa) (w 0x3bce3f087d70d6e 0x3bca77cc2bd1a61 0x6647704cf999f2 0x1ac09b8ee18a02)) (q (w 0x1f4c779c4c70d6e 0x33e677685bd19f2 0x3ac24589c90771 0xdb44da864b0366) (w 0x26d628086b7098e 0x4dc0338769074e 0x4dc02d8db89393 0xac41608769136a)))))))) (q (q (q (q (q (q (q (w 0x27ec770879d1392 0x1e6c3d084c70d6e 0x26d67768cf90f46 0x1ec43ca8ef30f55) (w 0x1e0477b8eed136a 0x26d601c82008f03 0x1e4a4e4c68712e1 0x3adc3db47818f02)) (q (w 0x1e5c3c1834b1d92 0x166a3c0c7810f7e 0x318e73c85d718c6 0xaf446f8e8f12dd) (w 0x218c1918e8c99f3 0xc8e2d28b3d1c8a 0x38145a58e970e31 0x6dc492893910c7))) (q (q (w 0x156c24a836d1a62 0x218a59ec1990b4a 0x15ec49289390d52 0xc8c59e82f9036e) (w 0x16942ad87b70a1e 0x125415e89490332 0x3adc6318ef51dde 0xc8e3c085a50cae)) (q (w 0x168c2eb8c1b17e5 0x26f432989b090c7 0x2d2c1db80eb0922 0x115c2a64b3d9d2a) (w 0x3a3640783f508af 0x15fc0ba83b30912 0x178c1c4808909fa 0x1de477c81b7167a)))) (q (q (q (w 0x1fbc76a81990336 0x3adc3ec850110c6 0xc8c1a987bf0ab6 0x142c1fa43238f02) (w 0xc8e19187a68ef3 0x318c3d58cf90f5d 0x1e5432b85a51dde 0xc8e3c083230f62)) (q (w 0x2d4415e844f1491 0x318c3c3878d0fdf 0x1dfc32b85a51dde 0xc8e3c083230f1e) (w 0x18ba3c0c0d912d5 0xb4249478f8bf6 0x25ae1db893910c7 0x85400784cf16dd))) (q (q (w 0xcbc195865305d6 0x292633283530cbe 0x1ac259ec36f1505 0x33e674a88bf0bbe) (w 0x1e4a747c21104c1 0x1ae43ee4e979dda 0xe8c76083a49dab 0x1cfc2f187e69d83)) (q (w 0x3bb628089b71d2a 0x36dc3f382111c89 0xbd417c82d5037e 0x1f742808eed06da) (w 0x39143e94eed8b06 0x19941a98eec9de7 0xcc43268c1c9ddb 0x192431089be9deb))))) (q (q (q (q (w 0xb3c00780ab0162 0x1b0c075818719f2 0xe2412d817502e2 0x143c52489570112) (w 0x19941a987711d2a 0x3bd43f34a498cbe 0x8b411581bf03da 0x1fcc74a82bd04b6)) (q (w 0x140435c8ef58cbe 0xd4c0cc819b1492 0x6f46d84a498cca 0x12545248eec9def) (w 0x3c4775812b1d2e 0x22fa191c7b30646 0x3ac0ba4a499362 0x1ac0994e978106))) (q (q (w 0x1b42191c7a70646 0xc8c3e14eeb837a 0x149404d81948647 0x65421480b29ddb) (w 0xecc2bf4efb8136 0x9943084efd8bc2 0xc8c3c94eff84da 0x3c062d68c888647)) (q (w 0x16b462b804f1205 0x339c13e81ea98af 0x9dc7024f038492 0x156c358832d1e06) (w 0x38c462b86490ca2 0x197c24a85ad067e 0xc8c28787f50416 0x23be47783349e07)))) (q (q (q (w 0x3c1617a82d511fa 0x3c12783cc110495 0x3c16105865f033e 0x3c1214bc29704c1) (w 0x3c0e1918f0306da 0x1dc45a58c351c09 0x3c4328832d1ca6 0x16b419f8e3318ae)) (q (w 0x197c24a8f030fb2 0x1f0c3d983230416 0x30d635b8f008fb3 0x16644818e0f1319) (w 0x197c3578ee50c9a 0x197c62d4e338416 0x30d43fa4c5b8416 0x2347028ed0986b))) (q (q (w 0x3ac62f81750d62 0x1ac40158c649e07 0x69c0758c5f02ea 0x3ac0c14f058a02) (w 0x195c2d68eee8307 0xc8c3ec8c350f7e 0x197c2878e9e8fb3 0x4dc1548afa986b)) (q (w 0x66c6ef4afb874e 0xbe40db8afb033e 0x30d41b687b30416 0x377e0cf87dc986b) (w 0xa8c76880f10262 0x3b942cc8903131a 0x82c32f850f0d5e 0x92c03b8b4a9e13)))))) (q (q (q (q (q (w 0x1dc445f82c51c1e 0x6dc57d819f0336 0xdb417a82f905aa 0x30d43d9820b1e12) (w 0xabc54d8566986b 0x3a6c694877d07ee 0x3c2cc838d14c2 0x7443248ed10e72)) (q (w 0x1ac427e87e7036e 0xb342ef8ecb0496 0x1a3c740895704b6 0x143c302820b0cbe) (w 0x15409880f106de 0x2bea54dc19f026e 0x67c54d8d459a8a 0x377254dced50416))) (q (q (w 0x66c3b888bf05a2 0xbe40db8afb033e 0x1ecc1058a9b06da 0x156c0ec89389537) (w 0x199454d86c295f7 0x2a6e19187d9186a 0x263432f85011d3d 0x3b442cc89030546)) (q (w 0x82c32f86af1dca 0x19245bc4c358a02 0x9f40b886b10316 0xaa412581eb04f6) (w 0x39a41c68f05074a 0x69c105865f066a 0x6dc2188f068317 0x194440382f71206)))) (q (q (q (w 0x62a6eec20b05aa 0x1ae402a8ddd0a02 0x3c46a2836d186a 0x62e1058131026e) (w 0x3b94481804f18b5 0x30d62808495186a 0x240a6a2c6491859 0x92c6a285991cca)) (q (w 0x383c1c683a10552 0x3516105865f066a 0x1544040861b1945 0x15428983bb0496) (w 0x18f409988110942 0x186c0788d448c37 0xbd417c82d5036e 0x140424a8c3506da))) (q (q (w 0x2984007461b8416 0x1df47818e0512ae 0x140419a8e69186b 0x316a651c65f0416) (w 0x197c3288ddd137e 0x383c45f8ca29a8b 0x3a651c4951a8a 0x3c126a2c77d0306)) (q (w 0x45c08e800f15f6 0x38140e88bf09bbb 0x47408b800f064e 0x20414c88be9ccb) (w 0x6dc250824b0776 0xdb417a82f90c7a 0x3c409980551bba 0x33ea651c20b1946))))) (q (q (q (q (w 0x35dc67d4ddd9dce 0x1ae46514d779842 0x62c0cc819b0c36 0x197c35c8ea08317) (w 0x57c248461b8a02 0xa944b2818d081e 0x194c4038ce91206 0x22fc7028e0f0ca2)) (q (w 0x140410581a70712 0x328e2808e3312cb 0x3c02a81830ed5 0x47408b81330336) (w 0x1daa47ec0f111fa 0x3c146d3800f14c2 0xcd4734838d1c0a 0x255c3d7820b0cbe))) (q (q (w 0x203c2078bfc9c67 0x194c3588b790a86 0x1404719864d0ca2 0x57c4f6480f834e) (w 0x2de41528543031a 0x88c3288653100e 0x1aa41c488bf1c0a 0x140410581a7101e)) (q (w 0x140430d88fd1946 0x1e3a0afc18b092a 0x1ae474e82d108c2 0x2a6c0af83228317) (w 0x2dbc75e83b882bf 0xe54616864b0916 0x88e32f83351c1e 0x19343298a1319d1)))) (q (q (q (w 0x199428786c30446 0x1dc428781828447 0x67c0cd8055001e 0x47408b81310266) (w 0x133c105822301e2 0x5c2111c665092a 0x91445f80891af2 0xcc47078e050486)) (q (w 0xa96105865f066a 0x3b3c28081a70efa 0x1524058877c8c37 0xee40b88bfd030e) (w 0x381413b85e70506 0x28ba2f3c1a70ca6 0x3c050804b1d8e 0x197c24a85e7032a))) (q (q (w 0xbac32885ab0416 0x2bd45fe8543034e 0x3c1476786530b4e 0xbd41b686b10d5e) (w 0x16ac30d82d50c9a 0x36e22f3c5010b4e 0x1546a2461b8736 0x45c09881330336)) (q (w 0x14042f380f1023a 0x150c47b45e78646 0x3c57a8a6117fa 0x14047828cb90d5e) (w 0x2aa354c957035a 0x2640c6824502c2 0x22fc1cb885b058a 0xa9432686530d52))))))) (q (q (q (q (q (q (w 0x6b428085a70b56 0x3c02a8182854b 0x3c408e81170266 0x3b3c3b58501054a) (w 0x16ac11183230bce 0x1f640af83230b4e 0x32141d7884682bf 0x101c1dc4183838e)) (q (w 0xa9600b85688447 0x383a0afc15f0f85 0x57c3c94323823a 0x179e16c82f482bf) (w 0xc6c098839b10f9 0x1ecc354c0fb05ae 0x2f4c2f4415f82be 0xb141308aab02b2))) (q (q (w 0x36440a476b8596 0xbe413283a68f1f 0x23b40c947d986ea 0x118c2158429054e) (w 0x205622788ba901f 0x128a423c37510f9 0x23b607f831d0082 0x1e4a47ec0650d95)) (q (w 0x30ac233415f82be 0x3b62509c407084e 0x25c635689710816 0x24241fa842b0b41) (w 0x15441c484071426 0x192c34384911906 0x320c75d83810c92 0x2de21c0c5010aa2)))) (q (q (q (w 0x156c6108c5b009e 0x10c41fa4a138b4e 0x24241d9859d0b32 0x192c34486870922) (w 0x2a6e2d3855b0c82 0x11fa4fcc50f13f1 0x17ec740862f023a 0x2adc74e8389058e)) (q (w 0x82c32f85ab1d3e 0x140454d447f8a1e 0x92c23a8b0c96f3 0x10c414c89bf07ea) (w 0x308467d8cd318b6 0x2c362d3855b0cbe 0x2f4e28081a71905 0xdb43ab8a490f2d))) (q (q (w 0x69c73d4a4997a6 0xea452487b91362 0x25c4325864d0922 0x6b45be49718a02) (w 0x1d960df87649493 0x33da5bec2bb0459 0xecc1fa4bd3857a 0x192c28883f49947)) (q (w 0x147c651849119d3 0x3a726a2c5010a4a 0x47473e4d798422 0x26c474a8e410ca2) (w 0x84412d865f034e 0x67c1d14e338bf6 0x152436383e49cd3 0x330448146c7887a))))) (q (q (q (q (w 0xf941f183a90776 0xf841d48cc09cf7 0x1b5401a83c318b6 0x125473d844907da) (w 0xf8c1d58e5698b7 0x32741f04e5787ca 0x39f61dc8c64993b 0x317c0ba808f1972)) (q (w 0x69c45f89bd1e0a 0x6542a189ec98bf 0x32e67078ec70ca6 0x201c08e8edf0b39) (w 0x8444d889dd0ca2 0x4740294e9f8cbe 0x1fc1e880a1042a 0x2340448ca3001e))) (q (q (w 0x1a1c0ba878f0922 0x307445f89bd0c96 0x2361db800e80ff 0x194c175811d0922) (w 0x1fe03f89b113ba 0x1fc2de8e9f18bd 0x26c462f407f834e 0x213c24986531946)) (q (w 0x1fc2a185250a3e 0x1f4c0df8db08143 0x26c43648c1d0df2 0x192c32984691c16) (w 0x1ac249884f0752 0x143c2c18495099e 0x184c35845438f36 0x193c71c8599117e)))) (q (q (q (w 0x1b246e149dd8c96 0x388e0d38e229b87 0xf8274fc71b0761 0x284c1c04ea187f2) (w 0x38ca509c1a70cbe 0x38ce74e847f06a6 0x143c34384751189 0x6fc0dc8c369d7b)) (q (w 0xee4004892e986f 0x175c4b48cc1084e 0x25a61638e390bba 0x1adc2638b9b13f5) (w 0x34e669c822c9d97 0x1ab4590c3a91641 0x3b7e75485571982 0x304c55b820712d1))) (q (q (w 0x3a742fd85a90cae 0x25a61a586b50a1e 0x2ade2638e791d95 0x11ac65683bd0e59) (w 0x127c2518a051827 0x133c1c08ecb8a26 0x12542d387e713f2 0x127c2358c5a9dcb)) (q (w 0x10f42208bc50a26 0x3b943ee850f1cf6 0xbac0074ee58cbe 0x2cc72889d700e2) (w 0x26436389af0042 0x197c3be8c5f058a 0x1b0c2d3820b0a1e 0x316c26883f49dcf)))))) (q (q (q (q (q (w 0x2c422085ff0116 0x26473d86c7135e 0x143c3be8e01058a 0x3b9477386c30416) (w 0x12546a2807e8d8f 0x25c203fc7dd0a1e 0x1f9c4fc84cf1d96 0x57c062849500fe)) (q (w 0x143c050407f86a6 0x1b1c1a9807f0a86 0x12540cc812d0336 0x57c06380c9018a) (w 0x127c60984a280ff 0xe0428987e70d96 0x36b42d380a18cbe 0x144458686ac8703))) (q (q (w 0x143c2ad8e3716f2 0x36b405045438416 0x19c02d83810a86 0x4d403587a7092a) (w 0xee424940a18fba 0x2ac2a4845d0106 0x317c162809918d6 0x3a1c0c1b30a1e)) (q (w 0x12445558477012e 0x22404183b90bd2 0x90c72880b50116 0x22c73e40978a1e) (w 0x143c0ba8e971bee 0x92c6f88d368487 0x10c46088287066a 0x33ec6698ddd1aee)))) (q (q (q (w 0x82c1c085a71842 0x16c3d3877d0da2 0x4d402a806b00ce 0x284361865f092a) (w 0x31c06480c500fe 0x25a03fc7c302be 0x3a54160877d048a 0xdb41c48965074e)) (q (w 0x143c4fc8c830a82 0x2de42884097834e 0xfd404b85a71c6e 0x284c70685250a3e) (w 0x25e0d3850f0416 0x2861a98ef50f4d 0x91632f83971971 0x38341228cd318bd))) (q (q (w 0x69c050820b012e 0x31424a850f0fe6 0x49c3e187dd02be 0x1fcc03f80f10252) (w 0xb5c61b407f82be 0x30ec1e18c9c812f 0xe6c17980971996 0x31c06480c5025a)) (q (w 0xe3c16b80fb063a 0x332a04bcbb30722 0x25c09a806b00b6 0x3245d9831d0722) (w 0x143c16b80fb018e 0x1fe03f815f0b06 0x38ca050cdf119c5 0x16ac0c542458a1e))))) (q (q (q (q (w 0x1ac03387a70efa 0x3ec04b81348317 0x160c24a82450f86 0x1fc76a850f0316) (w 0x374203fc7dd02be 0x127c46687591832 0x4a409686c90daa 0xea45118ce51c16)) (q (w 0x133c427849308d2 0x3240628495089e 0x1fcc287852d018e 0x25e03f815f0b06) (w 0x35f20c5c2bd1a71 0xb5c456424588d2 0x11fc4ee8d7c8703 0x143c32f85ab0416))) (q (q (w 0x194c4d88cf888ff 0x4d442780f10c96 0x67c287806b099e 0x14b423f87a706a6) (w 0x12540af80c500fe 0x106c5274097812e 0x12541228c3a88ff 0x67c05042458a5a)) (q (w 0xa3c12286d11996 0x3ec16b8bb3063a 0x32406285830f86 0x25c03f815f018e) (w 0xc40138bf080ff 0x315c08e800f1982 0x16b419f8e31022e 0x1ac0cf818a812f)))) (q (q (q (w 0x25c0c5c7a70143 0x143c55b87dd092a 0x3b7c3f34245818a 0x35e4631825b1c72) (w 0x245c3f985a91d3a 0x1a3c24a8097048a 0x31403f850f0cae 0xe34407409782be)) (q (w 0x81c0558bb30116 0x26412d82c518d6 0x19c3be81a51c02 0x67c07d813500aa) (w 0x62c2878ab70fba 0x1fc55b87dd0fe6 0x25c3e1815f018a 0x62c4b48bf88317))) (q (q (w 0x57c062807f012e 0x2b204bc7b300ff 0x57e1dc802b004e 0x62e2d082370b2d) (w 0x101c2058bcd0921 0x916235849e846f 0x15066cc801905e5 0x38022a1c46d1a29)) (q (w 0x18f41794549834a 0x25e04b87928bd3 0x174251803d11b5 0x11b424f46c78786) (w 0x3662080cd990202 0x38404b480f8172 0x25a619e8c0092cb 0x10f465184350a99)))))))))) (q (q (q (q (q (q (w 0x11c1f285bd0b42 0x8540a68055137e 0x124c1d4865f0222 0x9c75645bd8992) (w 0x193c2de8a0e92e3 0x11d40d8897112d2 0x14042648493091a 0xcf40838e1292d3)) (q (w 0xe34503877093bb 0x31644228199035e 0x211472f800e908b 0x21163eb833d13ba) (w 0x1abc72283971da1 0x10d42954a079906 0x1b9c0ca85a102b6 0x22fc7028ec71112))) (q (q (w 0x197c7068a070712 0x8444678ef28dcf 0x1e6c0d186e703da 0x1f5c24a850f108a) (w 0x25c4b486c3021a 0x9c41246e792ca 0x2c3c4f68477001e 0x16f2422c0970992)) (q (w 0xe3415e83a50332 0x2c7419a8853067a 0x193c23a8845042a 0xc4c4b289ed0ca6) (w 0x132428087af0cbe 0x43437387ab012e 0x25405645bd812e 0x132403c88248dcf)))) (q (q (q (w 0x3c0398824908b 0x13244f68477108a 0x16f41a68965012e 0x211604b84c917de) (w 0x554215818b0699 0x101c007802707ea 0x128428983bb0a9a 0x3c428081ab093e)) (q (w 0x193c2348645161e 0x3844f6847508ee 0xfd20c5c0970992 0x62a444c4070856) (w 0x211404b85bd0216 0x16f607f8a5e8317 0xfd20c5c18b0fb9 0x1324282484588b6))) (q (q (w 0x25a60d589658d72 0x3a720c5c0970316 0x285a4f6c6af1cce 0x1cfc3ab8a07818a) (w 0x1d5c63382f89427 0x150443e4a17837e 0x175c5a0454185ae 0x62e0c587dc94bf)) (q (w 0x192c586c3b917f9 0x16942aa8bd10812 0x140435b80e50282 0x195c55b8ec91dde) (w 0x54a0a0c4cb1cf2 0xd245ef4a4d949a 0x62c0a087dc956f 0x143c6414141812e))))) (q (q (q (q (w 0xb5c350418b81c2 0x2f3623a848a96f3 0x168c60d4bd189f2 0x18e424e4bef8bae) (w 0x281e503874a97e3 0x26ee23486391375 0x3bec0c688850329 0x21243d948858132)) (q (w 0x2dbc57a848a97f3 0x31a43574c118d5a 0xe5c19a8ed105aa 0x4d4078850f1d3a) (w 0x279c0f6819f037e 0x12142bc4c1380d6 0x392a5a7c5d7169e 0x304260dc4cb0692))) (q (q (w 0x304632086450cda 0x2c5c6e686871945 0x328c3438b16986f 0x2d445a385f9090a) (w 0x167261dce790bae 0xd1c5af48ad915a 0xea43a54b5f8996 0x316632585bf0922)) (q (w 0x2c5262dc6af0d66 0x1a84325863b1892 0x317e0df85011426 0xdb44db8c590d5d) (w 0x140439f80c518be 0x124406289f498b3 0x15fc6a9849093eb 0x1e9c62c87e698bf)))) (q (q (q (w 0x2c3c018899898c7 0x13241718339166a 0x11ac3fc4b3581ce 0x37fc5f3826098cf) (w 0x175c32486891c6e 0x17741fa4be78b62 0x1b42634c7351032 0x320e06380c91a1a)) (q (w 0x1a1c23a851f1189 0x326c3f648c58a02 0x31e431685ab0bde 0x116c58a86891bfe) (w 0x1f9c46283f50bba 0xf0468c462d8a02 0xe3c641870a918b 0x1c5c09881350722))) (q (q (w 0x2c5616b80fb1766 0x140463cc5251c45 0x14045b78b0c9907 0x1244535816c961b) (w 0x2f9e5f38c3694d7 0x32760fa83c11261 0x17fc10983d10b41 0x2cb42358ce09973)) (q (w 0x2c32669ccab1922 0x192c5fe4b0d8c96 0x26dc3578af519c7 0xc4c4b4834a99f3) (w 0x2c845874cfb9d92 0xfd2590c5011032 0x14042ee861d175e 0x5944db45dd8e6a)))))) (q (q (w 0x15642828b210bba 0x3b242808c110cee 0x31643cf4505898e 0x14162638e790a0a) (w 0x11a422a89110a95 0x131c2808b8d18d2 0x27643b3822c8bbb 0x1d9e22a8bae8c3b)) (q (w 0x17723cfc4690ff1 0x1776770806b14ee 0x19dc74489690f12 0x131c76485011822) (w 0xa778f3a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(3,220453289377796),(5,125358822563987),(16,7674638256168252850309),(38,74357498236005667501695111),(43,144128933447737351),(44,391835709247488007),(63,76473081297118850762317849),(64,1071984270166769830),(70,125907303022726),(75,1139537711398584407),(80,4169401038962023407637),(93,229701174859841555),(96,75264709141079201391853767),(103,53330877489160),(104,999920074293977235),(111,828761848916770969),(128,28412966737620186494451716),(129,68725651120160),(156,9187550532977523703905),(160,1139537711398125655),(163,990912327162527892),(175,68916446482411162749247630),(179,1153058409375654104),(187,990895282249171084),(189,7674638251220450508936),(190,1004423673317326988),(193,55528894136325),(194,563003285842878496),(197,77380587588826831726575769),(203,136901614051380),(249,143617668984422448746939432964),(267,609136625549358428175966994566),(270,279256165937225769),(272,454889953395154949),(273,125358352932996),(274,22542136057878),(281,72845455238512379174199438),(282,126455716831369),(283,9445872497405321650324),(289,76473413554704755757056145),(290,51683154124822),(297,10847144912193042309126),(300,283758665985802284),(319,8191345245317726650516),(331,105015844151468),(336,972878686729871507),(338,454917440850173957),(342,1783487578738401321),(368,14646976032994075500562),(374,427891448395448396),(381,454892702174330888),(401,1040432131183337607),(402,4132570621552836050990),(405,855785096552431766),(409,9076622342514455814294),(428,441397847553171511),(433,8818584112558756855958),(435,1108009767241474203),(436,32988100558865),(437,75566386968453724438364310),(448,91812912341014),(485,90712930852889),(500,192420978090061),(501,74357461157846294518218887),(502,224306412503116),(516,1153060607324987597),(518,1153060606586691772),(541,1085494518219399313),(546,436900846203306001),(550,563003284902903825),(555,68010268698602297288294545),(568,1801492083522560018),(575,4575211414528773947463),(598,936832844864536709),(600,999917878962077846),(603,3285287),(614,1139547610023387289),(620,846777347407683732),(621,33853944789827131569438764),(638,139104060399804),(642,5192923331459230659548210789130293),(643,1013422626436186257),(648,1153060609606852813),(666,247720521641435143),(672,2213857015963320467462),(673,51682885427219),(676,1139531663681945745),(687,37782953708079925550268453),(688,30239858483222),(708,56631426015279),(713,118761685811348),(717,76473745654667421699965096),(719,68726255394893),(734,391843407506776071),(737,62129185767501),(746,307043285955912527111399260236),(750,42540427931314017452297910210584191001),(754,8449626711987856973988),(755,32989308690452),(756,45633759518756),(773,62129655373872),(774,4169450593401734242312),(781,30527701473738745297666054),(782,1080947483116642340),(790,633901773564562913995580055639),(840,563009333827764284),(848,454896551270432809),(852,391843407707971604),(866,213856219611140),(867,508958440778178567),(868,216055242866692),(869,218254266122244),(870,75868175800576053846638739),(871,213858904293420),(872,222652312633348),(873,83015879622681),(874,224851335888900),(875,7748447747163028619411),(877,3350793),(879,17531121683038483465256964),(880,3318037),(881,3350805),(882,120960709066933),(883,7674566190327542120583),(884,972895727079120967),(885,10268876852),(887,3219749),(888,3252517),(890,3350821),(891,563017030409003053),(893,3252519),(894,1153060609405583580),(896,3350823),(897,216057927548972),(898,213861052039244),(899,217707194990636),(900,216060075294796),(901,222105241501740),(902,224854020571180),(905,4575211414528773963852),(907,55528894382125),(908,8523251547150365327510),(910,3252549),(911,3318085),(913,53331616120840),(914,22542538678277),(915,56631425687559),(916,222657145061452),(917,1751961835148001326),(918,217709342736460),(919,3219805),(920,3318109),(921,3318111),(922,1153060609002791128),(924,54429382639636),(927,77380587498685011130130452),(930,29017724957491953632591876),(932,69218973049151613246545970),(933,486444289657053225),(939,454900949786730537),(942,18135842856281024290144260),(944,18135842856281025699545094),(945,68915560935102388437680265),(946,486444289120182313),(947,9445818456959310561487),(949,5132043909859618731990949383372945),(956,139103053758670),(960,16980312211),(967,120958896832659),(975,116005389713495),(998,119305065381912),(1004,29140078297108),(1015,9187519006122944765993),(1020,56631157776466),(1021,139105000063164),(1022,626470203544975451130223132820),(1023,779213455983067284),(1024,108313439240333),(1025,463909248217432086),(1026,56631157776406),(1027,1071984270166614182),(1028,8560329705973257527462),(1029,17593863946257),(1030,67624126308374),(1031,108099036849946628),(1032,51682885394454),(1033,10000318596),(1034,62129655521321),(1035,138003475005588),(1036,9445872506202152960148),(1037,34088551882774),(1038,10268893316),(1039,60480052568134),(1040,990910679371653273),(1041,1135011022027194523),(1042,8302007694811517321352),(1043,135255031472281),(1044,1040449722765156487),(1045,1112492474403037332),(1046,999883789940473998),(1047,855785096552456327),(1048,30240126828564),(1049,16712130646),(1050,9445872508951536042172),(1051,3320765255823988736044),(1052,7932928714643804070023),(1053,1153058408301519029),(1054,103366442524819),(1055,391858252256043033),(1056,972865490711134344),(1057,120960708944025),(1058,1085491219885859022),(1059,30240126902292),(1060,17181941941),(1061,9445872497403912134830),(1062,972861642084778119),(1063,139102718148756),(1064,1810638),(1065,833250047327371304),(1066,105015844151461),(1067,8781695141206178586793),(1068,139100503318697),(1069,7010591510958125162646),(1070,98409847750676),(1071,120959433859220),(1072,9445854497302006636713),(1073,990910678431998085),(1074,1013428677844189334),(1075,950360688727212182),(1076,77380587521269540660576461),(1077,131407076188334),(1078,981903480117117076),(1079,609131789255712106102624796806),(1080,7932928714643804045462),(1081,100615582834820),(1082,84122774044726),(1083,12147925126),(1084,594278926303732227210487120008),(1085,563012082607030332),(1086,32989040254996),(1087,84122639843460),(1088,9187586561773535666329),(1089,122060220588185),(1090,4543789646985258791548578461524104),(1091,1121498015665127448),(1092,131406270963909),(1093,62128917020689),(1094,9076816018191502762162),(1095,1108009767845454002),(1096,81917643235364),(1097,68725651243059),(1098,62128917299232),(1099,13221101638),(1100,6510329873),(1101,34088551882790),(1102,255033179546521786635035754500),(1103,76171182117838041390874820),(1104,59380406312996),(1105,139100905971886),(1106,118761349423125),(1107,115461875015701),(1108,14027382852),(1109,68727664902197),(1110,609136625549358428167443202070),(1111,76171182117838041390874757),(1112,563012082606932016),(1113,32989040255012),(1114,178676679950412),(1115,563012082606768164),(1116,828762948898160788),(1117,62129655382057),(1118,16980336855),(1119,16980091054),(1120,463926291520200745),(1121,9076626847213997441172),(1122,463918594536169497),(1123,9187334333253415149718),(1124,9335160511064878760114),(1125,8855464076159572877366),(1126,62128917282848),(1127,508962286787174438),(1128,140754200363223),(1129,68723637919776),(1130,563003283896442905),(1131,4612194984565687418948),(1132,68723033899040),(1133,62125158744072),(1134,62125158744089),(1135,508960088904769561),(1136,43985163067417),(1137,423386198426705945),(1138,30240126844950),(1139,16980353230),(1140,68727664943149),(1141,11878760480),(1142,423386197420032007),(1143,74355690216362675144196128),(1144,4612194978515151822873),(1145,1121496924677243013),(1146,62128917299225),(1147,8191178622027588354193),(1148,71335183677961894102401192),(1149,38487470710809),(1150,1787951593262489606),(1151,563017029805252677),(1152,8892402629997260054577),(1153,8560329705973257527465),(1154,846777897297813668),(1155,391851654179504150),(1156,1040433780048076967),(1157,1121496924677243028),(1158,53332488224785),(1159,62128917102660),(1160,122602459422802),(1161,12685058222),(1162,62126433706001),(1163,141303955292272),(1164,1121499673590669445),(1165,756695457309204614),(1166,828761849185280148),(1167,53332622385169),(1168,1121499673590669476),(1169,1121500773102297238),(1170,9335097462319832473764),(1171,247715573369208839),(1172,13826097307),(1173,81915763957782),(1174,990895282047819916),(1175,77380440041898040045920390),(1176,391851654179504153),(1177,7674638263316085088398),(1178,5111761501465225093726588064071848),(1179,238708374114467845),(1180,1044961022799282309),(1181,563000534983155732),(1182,68723033915412),(1183,121502545084448),(1184,108312969494662),(1185,72845455256526777146785932),(1186,1031445275443626117),(1187,62126433837088),(1188,22542136057876),(1189,1318928),(1190,454892702174330905),(1191,120960373522453),(1192,1126035161940942995),(1193,97866602414227),(1194,1499283),(1195,12282151059),(1196,1153058409375260853),(1197,999903581149773966),(1198,1121531562716233881),(1199,136904768413849),(1200,1153058410315186401),(1201,1121531562716111001),(1202,1139543211976687769),(1203,7674638252319760777232),(1204,139104395993241),(1205,8560320698775479451781),(1206,1153058410315186329),(1207,26391030841369),(1208,65289263100601720005361797),(1209,136904768676024),(1210,1153058410315129016),(1211,60480052420678),(1212,495452589698629654),(1213,62127104794641),(1214,8892267488468502978696),(1215,1121528813870391480),(1216,1121523316177813670),(1217,74357239914028594649227462),(1218,9076811514592278274246),(1219,1108004270018969750),(1220,60480052568102),(1221,9076694401758298259591),(1222,131957435981998),(1223,8117414164280978440340),(1224,56631157776422),(1225,8781695141208258961583),(1226,69521019982603231002017926),(1227,65288783476258500376731781),(1228,828761849185206425),(1229,9445818456959310561440),(1230,9445746394416664912032),(1231,9445746397715938082976),(1232,563017031214735420),(1233,9076870067985174544455),(1234,4726373431238916359465472586301590),(1235,7969822190145161576581),(1236,1121523316177961144),(1237,846777897163571353),(1238,62126970707985),(1239,8781474434586324025489),(1240,1040432681274720431),(1241,56630687752199),(1242,10847144912193109417993),(1243,1153060608667295932),(1244,1108009218291196054),(1245,990873288660639780),(1246,9335043388884110278804),(1247,9076843046387410083975),(1248,972892981387763865),(1249,1022420481855627428),(1250,1022418282630906004),(1251,118210654806169),(1252,77380587588826833874542796),(1253,8892371100950437871782),(1254,43985028849681),(1255,8523224525002509566087),(1256,60480052453414),(1257,4095636594410358423596),(1258,8449437547608159715461),(1259,9076874545743393079471),(1260,131951059410985),(1261,636369190424472543453699539080),(1262,1040432130579177619),(1263,62129655119889),(1264,72846082459336082153635976),(1265,8117414159882596286597),(1266,56631627399206),(1267,56631627538470),(1268,1080961229026295973),(1269,1121500773102297223),(1270,633901773564576422044475252886),(1271,9076870068535266418886),(1272,9187451426842921345172),(1273,77380587633865579531305157),(1274,633901773564567414846697013301),(1275,125355601207437),(1276,9445872508401713086612),(1277,77380587588826834210062484),(1278,8302034716959037333646),(1279,84122639941766),(1280,68727060865041),(1281,1787976885586771972),(1282,1787980734951243780),(1283,66498668197759851270840341),(1284,828761849185247365),(1285,63777626210742464689619076),(1286,77380144799411771899838671),(1287,14161068164),(1288,8117540269467785805956),(1289,633901772789718529926966452265),(1290,140754468831420),(1291,8117540225481078906921),(1292,563012082606710825),(1293,62128917282841),(1294,122602056712224),(1295,7047444454062500708488),(1296,563009333827960868),(1297,62128917086216),(1298,1080994217999302821),(1299,140754200223928),(1300,31131979875570177766735876),(1301,609136625549358410579149946928),(1302,1787959290313760772),(1303,609139043400997661833436709030),(1304,1837530776884428881),(1305,1139540462862303411),(1306,508967237811044429),(1307,9261373529272213880982),(1308,454893802491289620),(1309,19042611016973841802141704),(1310,463926291117498400),(1311,14429888659),(1312,8389361723),(1313,3173083187703512612868),(1314,47832917008403),(1315,34088551653395),(1316,9335137992517187502225),(1317,45633893752854),(1318,534845713462633788495095996452),(1319,558497487125069900),(1320,558498586838024268),(1321,125358017388709),(1322,463924642386993193),(1323,896272957474005033),(1324,120960776290485),(1325,139102718148789),(1326,508962289739964441),(1327,1139543212379906212),(1328,95119098388615),(1329,125351574126628),(1330,234199826416320516),(1331,563012082607079492),(1332,465518653411004255550139629704),(1333,68916889231294377833480340),(1334,8412706204990915911840),(1335,8892118861433455870088),(1336,68725651243067),(1337,68916667433457500624855065),(1338,508963389318750249),(1339,5192923331459230659548210789122135),(1340,74960337607122626161082516),(1341,8892262985418631422092),(1342,37480832969667857997201457),(1343,13355319304),(1344,486444287844851717),(1345,222105241526313),(1346,234198726703366148),(1347,9335169493521698947224),(1348,59380540940324),(1349,19042574141505591390339090),(1350,56631426277455),(1351,8892375605650314944687),(1352,59380540940356),(1353,22542538801177),(1354,55531578957860),(1355,1080994217999040653),(1356,33853944789819433645621292),(1357,626473528497010444405973524628),(1358,454917444944371744),(1359,1783493628401500236),(1360,56631627014151),(1361,120960709066900),(1362,43985028849689),(1363,1783460090746355756),(1364,68723436609568),(1365,1139540462862188716),(1366,138003475005636),(1367,55530034888709),(1368,56631627382820),(1369,463901000940683272),(1370,139105066926284),(1371,1121523315305160857),(1372,1121528813870309560),(1373,1026939476390346884),(1374,1085481319381696648),(1375,792713258540826760),(1376,13221019656),(1377,122603130593312),(1378,53332622827552),(1379,136903963369620),(1380,1153058409979633879),(1381,1080987069898653895),(1382,1130504673687797908),(1383,9076798001593969074199),(1384,72845455265533976401526924),(1385,103366241173668),(1386,68726725247067),(1387,68722698330144),(1388,972892981387763859),(1389,8523395679932774531204),(1390,118207634620548),(1391,8117490733720645304465),(1392,8892267488468502978700),(1393,108308808376356),(1394,797205861105442913),(1395,101167217918126),(1396,6493974569610130817159),(1397,8855513617957785837704),(1398,53330877554705),(1399,53331616104480),(1400,17593863946247),(1401,68726255534157),(1402,130307430326404),(1403,56631359037508),(1404,463924644199129120),(1405,1044962122512277637),(1406,56628540227631),(1407,463901001544548359),(1408,2089231806845254059076751080964100),(1409,56631426162767),(1410,1765472634030112814),(1411,32988368994321),(1412,130300517253180),(1413,68725651431484),(1414,9335183030162929942732),(1415,1139534415279980692),(1416,563012083211083824),(1417,9482639882563278348436),(1418,3726634146297037455385),(1419,9445872513900143747292),(1420,5192923331761425261500518847054021),(1421,563012082606833717),(1422,609131788111892360949530787975),(1423,563012082607030325),(1425,7010591510958125006983),(1426,65288783476248604302254213),(1427,74357424381469331744276614),(1428,9187514495383337353363),(1429,972878684850626695),(1430,62129319985231),(1431,65289927187891973176492167),(1432,1049447026616762533),(1433,7969822190145161560199),(1434,76472970819333440476086425),(1435,68915560935102388437680260),(1436,120960977502356),(1437,8892375604550803300525),(1438,1819487788119498793),(1439,1153058409979633848),(1440,1085497268072390820),(1441,9445854497302611009720),(1442,6789122479188201316485),(1443,1121526065091354820),(1444,100615448576132),(1445,12282159236),(1446,9187519006128649724039),(1447,626472924403049034315885912248),(1448,1121527164602982497),(1449,1153058409308528824),(1450,1842020078028251140),(1451,28413077566733106960080900),(1452,563012082741321796),(1453,120960776290373),(1454,56630687957000),(1455,1153058405952585881),(1456,123709823836308),(1457,1031425481885761669),(1458,972895730301067399),(1459,57128128270896396512624776),(1460,563012082338471968),(1461,9224493560170953719986),(1462,136904097587350),(1463,120960776290437),(1464,7268863942938726662278),(1465,53327991848980),(1466,16980050101),(1467,1153058410314793113),(1468,454896551404675113),(1469,1013430876531761305),(1470,22542404427784),(1471,8301967182757513920662),(1472,1139536611954204825),(1473,9194487876),(1474,8523368657784919343254),(1475,70126147096801536703266948),(1476,9076770979996205965462),(1477,9187325324955051303060),(1478,1139547610023608468),(1479,6789163011584847675537),(1480,118761350340756),(1481,72846488539946319787458735),(1482,68723033915428),(1483,53330475032593),(1484,1153058409979633880),(1485,1153058409308528856),(1486,1013428677173084308),(1487,1108007568621101254),(1488,9076798002144061571207),(1489,8191327264457945694343),(1490,999917878962151559),(1491,136904097587335),(1492,349851650406160589487866149735316871102632),(1493,9076838537839242788999),(1494,9335137996365948010660),(1496,5192923331458787924176897320837268),(1497,391847256133115929),(1498,391843406298685448),(1499,636377652720652333130158645396),(1500,972861642084778007),(1501,74357129229057803783684231),(1502,139102718148761),(1503,16980304025),(1504,118757524570247),(1505,123709555359892),(1506,1153045214564843680),(1507,120960775782547),(1508,138554573168781),(1509,1040457421158785193),(1510,120960977666244),(1511,62129789599785),(1512,139102919524548),(1513,508962286787174408),(1514,1013431976714764496),(1515,1153045214162190496),(1516,7584202769),(1517,1135039063399170237),(1518,9076798003793396162695),(1519,1121523315305283753),(1520,8892253978219376681096),(1521,9445872508951536042165),(1522,81917643251765),(1523,77380587638373577205186729),(1524,1121523865061089433),(1525,9076798003793396162710),(1526,118761350267033),(1527,76473450461726243993059496),(1528,54432134520902),(1529,9335137994716412084412),(1530,7932955736241568268438),(1531,1648379043718479911),(1532,17181941812),(1533,1121528813870055577),(1534,1139534415280095428),(1535,8523224525002509721750),(1536,8302007711856162185364),(1537,7969880750134456926341),(1538,8302025743848535490655),(1539,98967322140813),(1540,32988368936977),(1541,1031424932129874068),(1542,8560320698775277699221),(1543,255032272667680624427061526532),(1544,77380587629369676418220217),(1545,2854839792045893136059427963349406813201440793),(1546,8892371076208741654664),(1547,8523251547150365376678),(1548,1837528577726980174),(1549,1139547611097014425),(1550,9335178527112722571438),(1551,88859848212345678522023942),(1552,1040457421293019305),(1553,563017031214538822),(1554,136901480063140),(1555,99516138307731),(1556,423386197889835030),(1557,123709689569425),(1558,9445872513898734149806),(1559,855784545857093785),(1560,14832746700),(1561,563017029805056045),(1562,2821370976573828411262020219171605008864165904),(1563,77380587593330983257620649),(1564,563000534513369133),(1565,77380587629366378084737121),(1566,563012082607079460),(1567,1121511769090990233),(1568,828762948495523990),(1569,828762948495548566),(1570,100617462030469),(1571,116006664814642),(1572,130298906689572),(1573,950360688592978068),(1574,1139548159443050557),(1575,3320801288470640820242),(1576,75319298277412),(1577,1153058410314768537),(1578,1121523862712123545),(1579,75264155684703895750516887),(1580,77380587593328776247156777),(1581,633901772789619476576439017513),(1582,1121523865061089449),(1583,4787215711312213245700121644335272),(1584,4169428084752130580505),(1585,77380587593330433837039669),(1586,138003474841748),(1587,56631157809239),(1589,7674633757517434462344),(1590,7674633757517434527889),(1591,9445746396616225054880),(1592,1567320846287716433),(1593,616568497025452864129841119367),(1594,53330340872217),(1595,77380144848956866029813934),(1596,1139543211977179343),(1597,139103322169492),(1598,139103322169365),(1599,59928753053704),(1600,34087612129297),(1601,139104395993295),(1602,454892702778163205),(1603,463893304023654407),(1604,1153058409375260841),(1605,463901001544704022),(1606,454892702778335252),(1607,463926292795285545),(1608,56630687506451),(1609,1153058409979240617),(1610,20771276673373796114591812112561119236),(1611,128106796458149),(1612,60480052543575),(1613,60480052568151),(1614,463918594066292761),(1615,8117233976859939176518),(1616,391843405828882440),(1617,125908712800453),(1618,10846928735012546469897),(1619,118207768879236),(1620,432397797070323788),(1621,56630687973398),(1622,62129185644621),(1623,47832447107091),(1624,1648378493358686247),(1625,88255274414892394825711620),(1626,14315123789751604518916),(1627,6789163015433339699335),(1628,9076838540037728886919),(1629,62127776063527),(1630,139103322169540),(1631,76171514222287810125562009),(1632,124809335308436),(1633,53332622811168),(1634,9335174030110970544343),(1635,1121522215793647785),(1636,136903760986136),(1637,30829305680793252013326340),(1638,16322195845417701916852228),(1639,56631425810439),(1640,71939646596753318401589398),(1641,2292167330482624202557225909141508),(1642,8412679160296561352741),(1643,9482766000947782787296),(1644,247606143699950350403966746630),(1645,17531416839961858464342022),(1646,62129789739056),(1647,16712130662),(1648,3320765255821304053764),(1649,1139548709535285444),(1650,53332153065540),(1651,8560118009301034123397),(1652,9445872502353728004302),(1653,1067474069577007252),(1654,71939646596761015184359593),(1655,432396697558696012),(1656,1031427681043259561),(1657,1783478785128718412),(1658,1031424932129742981),(1659,454892702644117512),(1660,633901773084934054532141777028),(1661,76473745654665219992256567),(1662,117661570228361),(1663,9076870068535266394247),(1664,391843406902665236),(1665,7969822190145161552008),(1666,463901001410486280),(1667,37783101318059662709833774),(1668,463901001746030614),(1669,56630687957060),(1670,391843405828792327),(1671,6789163015433339715717),(1672,8449347457471455756421),(1673,1062975421308764293),(1675,100617461989529),(1676,391851654649405465),(1677,139103322169477),(1678,3320765255824324354092),(1679,9076653869361651949734),(1680,68723637919792),(1681,1121523864993980585),(1682,224854221955118),(1683,31131795439656287464644612),(1684,53330475089945),(1685,68723033800724),(1686,463922444504588329),(1687,120960776175797),(1688,26391030824985),(1689,238718270792957957),(1690,126457663250599),(1692,1955571067137462280200),(1693,140754199961753),(1694,4612194981816908029993),(1695,508960088367898649),(1696,4058747614811174395929),(1697,255045269358156281734655688708),(1699,60480052510807),(1700,56631157776435),(1701,55531914207237),(1702,126457663250575),(1703,17114986961677228093904426061900455940),(1704,2089231806845364757556692634509333),(1706,563003286044237904),(1707,222852783928994738480156295172),(1708,68723436593188),(1709,83019436843090),(1710,310776963134562310),(1711,3689691126247949647876),(1712,1013430876867526816),(1713,14942326625993236824068),(1714,15101255888),(1715,25993897608793307228454916),(1716,55528357437448),(1717,53331481591816),(1718,2271751207637107473953484406128649),(1719,68726725271643),(1720,15053106176229332729888),(1721,68726724976693),(1722,15101255863),(1725,55530706542662),(1727,162181857787948),(1728,30829748429675369062522886),(1729,119989097577945141587787799),(1730,65289263105105319632732293),(1731,2213848004916915896326),(1732,125908847100037),(1733,972861642084851847),(1734,135804787294356),(1735,123709555245204),(1736,270245118056210477),(1737,67627347927078),(1738,240189082819664412155060797484),(1739,14647106637931078631428),(1740,108097937136992260),(1741,7932928701997742473364),(1742,13221568582),(1743,508950742452011053),(1744,62128917299292),(1745,945856537129287827),(1746,62128782958640),(1747,62126567923729),(1748,123616465476733266517180420),(1749,441403896880578610),(1750,15100813328),(1751,16577388646),(1752,88859811120683203371794438),(1753,391858250309730311),(1754,68726724984891),(1755,6789226075724599967846),(1756,3726512548007116963846),(1757,62125158727688),(1758,8389492795),(1759,74357498236005667501957255),(1760,26391030702085),(1761,252556090025577527100190015492),(1762,29140078370836),(1763,7305658333200229924999),(1764,391858252256043027),(1765,47833319546887),(1767,1085497268072390852),(1769,84122774061188),(1770,97317986574372),(1771,27203708975700767997501446),(1772,222105577119788),(1773,626473226597592430476898074772),(1775,15032655897),(1776,609138438975003871652071751702),(1777,1085493419445690537),(1778,88859848212345678522023959),(1779,7231862348606625349765),(1780,68726725247029),(1781,67623992074276),(1782,18112131077400955559801738128393388038),(1783,247606748421128088847904817158),(1784,222105442885678),(1785,563000534983155748),(1786,47834259185671),(1788,76473081477272187075559572),(1789,68723637968928),(1790,6494042131851214160008),(1791,132503634845865),(1792,9335043388883304874129),(1793,14315123785353289572356),(1794,12819292332),(1795,118478530806414892184436742),(1796,1031433178601300070),(1797,47834259292167),(1799,1040432131183337622),(1800,51132458631176),(1802,1013429776953229457),(1803,1040432131384615062),(1804,62126098341920),(1805,72846303991414398502772886),(1806,10847144917140509089798),(1807,10847144930335655264275),(1808,490925348289396781),(1810,162184005533772),(1811,88255274419400942389723140),(1812,51132458647620),(1813,100615448477828),(1814,62128916701189),(1815,824251650810216583),(1816,9187518997881305768086),(1818,1153058409308160169),(1819,9335097462319832473769),(1820,74357830281905344559308966),(1821,6510313489),(1822,391843406298685460),(1823,123710025187532),(1824,9335137992517053178016),(1825,9335178533710396661980),(1826,1153060608197492910),(1827,761192459464155268),(1828,623994323909329235073576566948),(1830,9334881263145949929620),(1831,463924093772226582),(1833,1677901841),(1834,27204041026120535947534340),(1835,250091091976681944363867111428),(1836,1121496924073304214),(1837,1112516666678870180),(1838,74356280539203979342659716),(1840,76171182140351089174904980),(1841,9187586560124268249257),(1842,70126220793698691430146184),(1844,53330475188249),(1845,77380144799410672119685280),(1846,1153058409173934249),(1847,990912325283381388),(1848,860288145484456069),(1849,1328615222764298316),(1850,102266461036689),(1851,2400521),(1852,1139547611097522392),(1855,990879888884990013),(1856,72846340961463739788607638),(1857,9335043386134056067217),(1858,77380439942792452984569952),(1859,53330877685777),(1861,9187527987483609169974),(1862,68010194902618802994020497),(1863,1040433780786299047),(1864,29139474219027),(1865,779213455983018131),(1866,1040432681274671254),(1867,990895282853126277),(1868,626473226597592430477972045996),(1869,1085498917339742412),(1870,1153060609002799278),(1871,1747451636101980164),(1872,44535388880904),(1873,9224371956933029675195),(1874,71335183677961894102442152),(1875,1071984270166769703),(1876,626473529050466816413817823404),(1877,8191178622027588354190),(1879,1153058408301519001),(1880,689131017068421252),(1881,7969822202790015082632),(1882,2250741493062791380996),(1883,53329065615380),(1884,27203708975707367282163756),(1885,77380587633869427754893521),(1886,16980361435),(1887,8707894651363545030829),(1888,1819516376025833504),(1889,1153060608197533870),(1890,270245118056177705),(1891,9076838540038198648975),(1892,139104932864184),(1894,17593863929873),(1895,1677885457),(1896,1130507972356915350),(1897,72846304058985436350439593),(1898,141304224686176),(1899,65287897906426778783719557),(1900,1153045214564942032),(1901,77379554490089513927573649),(1902,224857711657009),(1905,1022421581367271574),(1908,30225322444884697820577798),(1909,14942101413027458990086),(1910,8301967182756507205777),(1911,1139547611433074913),(1912,53327991832584),(1915,727939572700690847966047551493),(1916,62125158727705),(1917,62568921720526574835605640),(1918,1139536614974398628),(1919,62127776047141),(1920,1153058409308151977),(1922,9335133490567028637829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739531,get4 s2739531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140475d84091619 0x2ebe3208eee9643 0x131c2808bb11719 0x1a1c4f98bd0971b) (w 0x1abc2b88ce293e7 0x2ff22b8c501136e 0x2eba5d8cca319d2 0x131c28086af0ae2)) (q (w 0x2ebe168824e8ae3 0x1b423d5c8490f55 0xb6c00d8a831b66 0x1d5c17c863d05b2) (w 0x316a5e8c1bf0d42 0x1a84062836d0a1e 0x28e616b87a71472 0x38140c684e30329))) (q (q (w 0xb3c053845f07ea 0x1df408681a908b2 0x8b447080690f26 0x18a431382a9087a) (w 0x326c54485ef0b7e 0x1e9c3e181bf0782 0x29e33285830b72 0x383c1b682d50d41)) (q (w 0x143c74e810d13da 0x1e9c3f687c3012e 0x1f9c51c80a705de 0x1a45be40a797f2) (w 0x1ab40628c6489c7 0x156457c49ed8e7e 0x316e6e081009473 0x26443fc821f0bd1)))) (q (q (q (w 0x26c15480b28bd3 0x17a429983a70352 0x10f402a806b0f26 0x3a1c1ef83e10efa) (w 0x328c3d387ed0782 0xbbc5f789f50752 0xdb458b86870c96 0x2f8c3d945e9906a)) (q (w 0x17a6053850f0bd2 0x9cc5f1c2c904c1 0x1dc404d81a90166 0x15403580690f0e) (w 0xf041ef83e1087a 0x1f544fa83a91946 0x17a43cd82ef17de 0x2c5c34386890c96))) (q (q (w 0x143c2f487ab014e 0x17a428788348bd3 0x284c3d940a7814e 0x1cfa2f4c7e70f4e) (w 0x1eca3d5cbf9140e 0xdb42df87e70eca 0x1ab432585e88ecb 0x1e9c424836d0eca)) (q (w 0x1eac3f345e98a1e 0x1acc35785bf0c96 0x1e4a3b2c7a70a1e 0x17a43b2418b8316) (w 0x1d962a18d988bd3 0x1aba3d5c849012d 0x3bac17949f5955a 0x37642a182d711da))))) (q (q (q (q (w 0x29e05387f2940f 0x29c1b689470f4d 0x281c16b8ec49427 0x1b1c62d8d86940f) (w 0x143c15e8e45050e 0x1ecc15e83a1140e 0x42c0468c5e8d8f 0x2644ad86490c96)) (q (w 0xe2472280d10d5a 0x18442df877d0a1e 0x66436385130a66 0xe841c681a1033e) (w 0x67c3c9836d057a 0x29c50987a71092 0xa4c12c45e98bd2 0x1acc2df88148d8f))) (q (q (w 0x29c2f487a70a1e 0x17a60738490814f 0x3762053c0a70fb9 0x20561d383a30572) (w 0x52a503ca95149d 0x143c6ed4a1380de 0x2fbe0308936955b 0x316e2f883c7103d)) (q (w 0x7041108a7d0ad5 0x12420e0cb57075e 0x2cc0af806f141e 0x2b8404c808b0106) (w 0x143c0708e010592 0x338e21e8c698efa 0x14e429b81990342 0xfd2674c68f149e)))) (q (q (q (w 0x34de22f8d1588b2 0x6846a2c77d18d2 0x31a26a9c53b0332 0x10f4228877d035e) (w 0x33a42688d531aef 0x35e61c387b299d3 0x354c20184fd0e96 0x111c1d5861f0a6e)) (q (w 0x330c0d0819918d2 0x14b405387a719d2 0x11d40ad8a6a8c3f 0x14ec6a9819907e2) (w 0x10fc535c0e10a1e 0x29c33286c30c3e 0x293c486461f8a5a 0x35140d080691ad6))) (q (q (w 0x144c34781a31d7a 0x187c36185150a2e 0x1e9c29680a70cca 0xfb45aa82248c3f) (w 0x2e4e1648b92921b 0x1e4a634c46d0941 0x187c3d3868f0382 0x67c3c941c18c0a)) (q (w 0x354e30f879299d3 0x380404b82e31c1d 0x3143f687c3034a 0x247c4a487f90efa) (w 0x3ec29c84e901e2 0x7042358d53093e 0x187c67487a70c3e 0x70630f8ce9158a)))))) (q (q (q (q (q (w 0x187c0e08ce91985 0x4dc53e8a808383 0x88648680610442 0x6dc0df8a870f65) (w 0xff41fc856a921b 0x8844868a070a7a 0x145c28a8793033e 0x199434786050382)) (q (w 0x1994361861f0f4e 0x7063f3852d014e 0x16ea110cb870915 0x6dc2bf85810ab6) (w 0x184411683a90b7e 0xafe15f8069139a 0xf042348b5b07c1 0x379425145818ff2))) (q (q (w 0x187e3fc83c10c72 0x3842a485a31725 0x27362eb877d0fda 0x10fc389846b0ff2) (w 0x1b0c0e0868f08a2 0x330c29680a70cca 0x14ec21e853909d2 0x8475880b2940f)) (q (w 0x1df42a482c90132 0x860d1843d08a2 0x1df41e084591399 0xffc1fa806907be) (w 0x14f452783f71ad6 0x143c07080d10042 0x14543d381a31d7a 0x1b0c50385130a2e)))) (q (q (q (w 0x14b405386650d1e 0x8d419a4a078382 0x1a3c21f8a4e846b 0x3a53eccc30a76) (w 0x1e046c48ca31972 0x124c2a4855b0cbe 0x3143be87ed0f86 0x14ec4a484510ff2)) (q (w 0x127c07d853909d2 0x199424a84cf0f26 0x29f423584d10a5a 0x281c0e087a70a72) (w 0x126c560849294fb 0x1ac4a48135018a 0x14b43328495099e 0x29f43d3850f0f26))) (q (q (w 0x1743624a07940e 0x12741f1801708da 0x13c41de8ce50e6e 0xc743e144f1949e) (w 0x1524040899303da 0x1df43f686170c42 0xeec31e8499139a 0x20239bc0e10782)) (q (w 0x18842a488850536 0x1df43f686250c2e 0x127c07880e1139a 0xeec1e080550e6e) (w 0x13c41ff83df07ca 0x66424a868f0a6e 0x7043d38a070342 0x2732278c52d014e))))) (q (q (q (q (w 0xf82312c43d0782 0x12441d48dcb11fa 0x189424e846908da 0x10fc223872d01c2) (w 0x1e9c50381a109e2 0x34dc3be44f18382 0x11ac3fc8625939a 0x6840e084f109a2)) (q (w 0x1994361850f140e 0x281c674852d014e 0x3304310857889e3 0xf7c02a83a90166) (w 0xf0404c82c907c6 0x143c07086250a92 0x144c2eb877d1d7a 0x14b405386650d86))) (q (q (w 0x14cc0d081990382 0x67c3c98a0709e2 0xc9464c41c1940e 0x1fe40fc863908d6) (w 0x35dc29d42c99322 0x6846718a6a89e3 0x3802278c4f10332 0x31c239bc0e118da)) (q (w 0x187c23586f90e5e 0x3842a4472f8ff2 0x1ddc03d81a918d6 0x13c40e0889508a2) (w 0x14e4274853b087a 0x11ac6ad814a91fb 0x1ec52780e1035e 0x11443de8777067a)))) (q (q (q (w 0x9fa4c8c895087e 0x584068800f0216 0x21e405584290106 0x90c6358099058a) (w 0x3843bb807b0a92 0x66429681a10a1e 0x9fe7168d988487 0x21f41b686c30315)) (q (w 0x62e0cc852d0cca 0x1ecc3fec3430ff9 0xf0c13f818b10f3 0x150c0cc8125193e) (w 0x90c227853709d2 0x38447e81c109e2 0x70419e87c28317 0x281e7418b8e939b))) (q (q (w 0x4344ee8d0f001d 0x32dc503876d0eea 0x113c29b84e90332 0x327c1e089cd0342) (w 0x113c29b84e90382 0x7040c5824301c2 0x180a0c5c8fd09e2 0x1ec1198c6b0136)) (q (w 0x1892119c62b0352 0x1a3c38984d10592 0x10fc0c588951986 0x14e4274853b08a2) (w 0x90c39b87768487 0x10f422884e90346 0x70429d8539112a 0x185c67687ec8487))))))) (q (q (q (q (q (q (w 0x327c61b83bb0782 0x97c635843d08b2 0x38403d854904b6 0x68428785b10efa) (w 0x6640c581c10593 0x1b0c35944f18486 0xdb41cf86110b7e 0x9fc29b887d09d2)) (q (w 0xb5c47687f3089e 0x150c092852d0cca 0x1ff213fc24309e2 0x21e230bc7af0a1e) (w 0x185c227853709d2 0x664278827f01c2 0x1fb2121c1c10486 0x3c413fc7c31c36))) (q (q (w 0x1cbc527846b093e 0x14ec29c8cc3087e 0x13c610d84950d1e 0xb2230bca070ee9) (w 0x62c0e084f10332 0x330c4c842c98486 0x1f0a278c53b0a72 0x38450347139c12)) (q (w 0x1ddc19e87378a1e 0xa8c44247af8f7a 0x15247418081058a 0x1db42d38df900f6) (w 0x185a3b6c0e10f76 0xf043b6833d1842 0x13a40708c9f0776 0x6843d7844f0a6e)))) (q (q (q (w 0x90c16484f10332 0x70429684950d1e 0xb44119418b8316 0x90e07e8d968467) (w 0xb263948dd90745 0x16ac74d8ea70639 0xf7c3f683bb0936 0xfdc54e83ab0ab2)) (q (w 0x145428b853d149e 0x68c0688ebd0042 0x70434787e701c2 0x143c0c582d70a26) (w 0xe441c78d8089e3 0x126c30bc81b063a 0x18e42ac83df1c16 0x1c5c5278a9d0756))) (q (q (w 0x14f416b85150a2e 0x13c43f987e7089e 0x62c0e0821b0d1e 0x1c241488b0489e3) (w 0x2dd23b6cc9b13ce 0x13c43d7c7b30686 0x3a6c04044f18382 0xf0418e87ed03da)) (q (w 0xffc1ef83bb0936 0x145c29e8a4f07ee 0x34401047fd8a2a 0x68c75e87fd0a1e) (w 0x70434785b101c2 0xb5c278818b0a26 0xf7c00b83b08043 0x32c418e47fd87c6))))) (q (q (q (q (w 0x17543fe849b0782 0x33cc384871d0eb2 0x175622785150a2e 0x206c3ac838f0e05) (w 0xae424d83c10bee 0x182430883df0562 0x145c2ea840307fe 0x1fcc227853d05ae)) (q (w 0x15740c5868f0042 0xf0444b402189e2 0x845c087b28bab 0x3292010c1c109e2) (w 0x17cc1f18a9d1ce6 0xf0464d89e70ab2 0x156454e44f1889e 0x1254302827f0eda))) (q (q (w 0x96c3268c2c8bef 0x82c74a8bff185e 0x13c429e87ed09d2 0x17dc3f986c3089e) (w 0x1f0c3f3833d021a 0x70410d852d0cca 0x840c585150a2e 0x1ff438e8cf28bef)) (q (w 0x14f41ef83ff0e3b 0x1144119877c90f3 0x9fc1e08879087a 0x15742d885d71da6) (w 0x12543e1810d067a 0xeec1e087128467 0x21e422787f284ff 0x17dc13f855d0466)))) (q (q (q (w 0x860c581c10042 0x8ce1e08d7b0ed9 0x33cc365824318d1 0x26cc1ef83af0756) (w 0x11b46e4427f8782 0xf044d98d990bef 0x1b642fb86c8912f 0x126c45645f780da)) (q (w 0x39dc71346d98776 0xf8c00b889700da 0xb5c1e089b307be 0xf8c00b85f6912f) (w 0x17de1e089b307be 0x10ac32086490b41 0x8dc2318acb1d76 0x351463582070d86))) (q (q (w 0x38475e807b0a92 0x1fb40d0877d0a1e 0x14b433287e704fe 0x14cc0cc85130382) (w 0x20213fc18b0042 0x8dc2318acb0856 0x169c63582070d86 0x1fb403d85490c4a)) (q (w 0x1df428780e11d7a 0x9fc2ae81a1112e 0x70410d852d0cca 0x14cc0cc8513024a) (w 0x7043d7818b0042 0x68439b877c8317 0x840e087c3067a 0x31c36a40218316)))))) (q (q (q (q (q (w 0x11ac23f418b8192 0x127c29d85391986 0x843c942378946 0x37c46c883a684ff) (w 0xe443688ccb1602 0x2ecc063831d1dd2 0x3ec0cf82d7162a 0x1c241fb8e9a88ff)) (q (w 0x387c2d586f90102 0x7b41dd8c910fda 0x11b465786c3107e 0x11fc3d98a851092) (w 0x144c28b85151d7a 0x4d46868013046e 0x9fc0cf80fb16e6 0x86c29686650d1e))) (q (q (w 0x13c443c42378382 0x161a23fc44f0782 0xa92278c639092e 0x3a152c937038e) (w 0x1a3c3974625812a 0x14ec11b81c10436 0x8404b87ed0a72 0x5439c8de48e5f)) (q (w 0x4c409b849b16aa 0x31c6d4449b8e02 0x162a24dc49b0192 0x18e424b84f117ee) (w 0x1c241f687590936 0xf041198878892f 0x111c39785150a2e 0x8dc0e0821b092e)))) (q (q (q (w 0x9fc39785150a2e 0x70410d847e8467 0x1ecc119872f046e 0x11fe75c82f48467) (w 0x8404b82330fd9 0xe3442d88a28043 0x8ce19b836d1cd2 0x125e0078e05105d)) (q (w 0x136448280db039e 0xcdc6228b4b0466 0x9fc11b81c10f86 0x8613f819f0042) (w 0x29a0e0ccc10af1 0x2122119c0211daa 0x390465142378d72 0x126e1e088fa84ff))) (q (q (w 0x318a278c50f0925 0x1cbe11987b30d72 0x328a39bcebf18bd 0x192c343873718f2) (w 0x175c5f98e430c92 0x212411985010e5e 0x29a119c2330d72 0x29e33282330d86)) (q (w 0x3232204c4091569 0x17145878d27018a 0x23046a58a890752 0x13244678559037e) (w 0x1fcc3c987e70f66 0x1c8448683b08b8b 0x8b40fb801d0daa 0x1fcc1fc82bd12de))))) (q (q (q (q (w 0x3244035849b11c2 0xf043d385c5024a 0x171605382330cca 0x1e4c035890d0459) (w 0x1f9c64787c3166a 0x17143f982bd0cca 0x171611980a70f4e 0x10f40da8c050ff1)) (q (w 0x32645e7877d0c72 0x193c5fe46d597b2 0xf7c2df83a90af2 0x1c9c6eb472f9176) (w 0x160431c846b08da 0x153428987f9100a 0x1124229877d036a 0x1b542f8872f087a))) (q (q (w 0x6d61e085010992 0x11240fb801d1abd 0x126c470896f045a 0x16061e08c9100d6) (w 0xaf42c081b50f25 0x17143d3855d0fe6 0x29c33282330b76 0x38424640a78fda)) (q (w 0x8ce0708788836b 0xcd22c0c6eb0f25 0x11419a45c5823a 0x1cbe5258caa8dab) (w 0x32a239cc0210fb9 0x32ac3d7c46b195a 0x2bfa43cc317100a 0x376438386d10486)))) (q (q (q (w 0x21e44f34897871e 0x2ab243cc7f318b6 0x213c2a0864b06da 0x8443c8a4501c2) (w 0x25a426481ab1366 0x3c46ce8150915b 0xf043978343161e 0x21e426487b30b02)) (q (w 0x29c4b488ad0042 0x1cbe3c987e70e72 0x54c456c0d51c8d 0x6ac0868c01134e) (w 0x29c3e1833d0992 0x1cbe3c9872f0e72 0x216e42d80db1c99 0x1ce435c8c830c59))) (q (q (w 0x18c557462d814e 0xdd406482f491fb 0x18f437c87030d92 0x20143fc861f01f2) (w 0xf24666461f9922 0x128a482c989103e 0x186a486c0f90792 0x350a152c2a50192)) (q (w 0x21e230dc3c11922 0x186a43cc62d0042 0x1ebc25049918ab2 0x8407c83c9121a) (w 0x1ebc15289908f5f 0x15642c4821b18b6 0x1fcc39780a710f2 0x216c00742a58c5a)))))))) (q (q (q (q (q (q (q (w 0xcdc622882f1696 0x21e415287c30f66 0x2412152c0a7071a 0x31c06489af0bde) (w 0x22fc6dc8203058a 0x2aa417c21b06da 0x1c404a8a61152e 0x1e3c3fd876b001e)) (q (w 0x1dae0d985011e0a 0x20be45f8287105d 0x2ecc3e187af0ed6 0x1fcc6d3877d18b6) (w 0x82461a8ed08ed7 0x3c143c78b4b001e 0x20bc3be81b30a02 0x369c3be876b0f5e))) (q (q (w 0x2ecc3f987c318b6 0x1cbc31680a70e72 0x21643d9462d854a 0x18b4462876b8f86) (w 0x1f9c39780a7054a 0x14045f38e42854b 0x3c039884c8c5b 0x132407087811b12)) (q (w 0x29c15285010f26 0xc5c2c6472f8e72 0x18cc64c47af92f2 0x18b635c862c905f) (w 0x32423584250e89 0x26cc41f880512f2 0x32441e080fb0d52 0x18e448888f68d53)))) (q (q (q (w 0x25e464c877d01e2 0x3ba23a2c3c117b2 0xe24142484d85b2 0x74c2f182cb0112) (w 0x1d165ec87450efa 0x1d1c1f184b71949 0x162c65485190892 0x2014655863908d6)) (q (w 0x114c05244b78782 0x24c0cd82c100ce 0x381447b81950efa 0x15fc0318ac08127) (w 0x307438386490d96 0x96c13181d30bc6 0x213430f85130126 0x17c425b80f101f2))) (q (q (w 0x1f0c0d387450be6 0xf0464886a90fe6 0x1ce431685010042 0x29c397821b0aba) (w 0x18c1f04093854a 0x32a43a186c9075a 0x128c23584250a32 0x3ec4d9883f12f2)) (q (w 0x1dac052cc910782 0x1cbc05380930042 0x192c53640938fda 0x2dd2053c1a7155a) (w 0xa96332831306a2 0x8601081410125 0x5063ab8c4d0e95 0xb063588a25061d))))) (q (q (q (q (w 0x8de39c82370041 0x1ac21d6cb4b1c1d 0x1712160c2c1081e 0x140405344b7842a) (w 0x8dc0108739070e 0xcdc32f8d1e814f 0x3b405342378416 0x15dc18740a78042)) (q (w 0x32e445145c58d62 0xedc65185c5001e 0x192c329847708ea 0x39c5bd8b0f0c8a) (w 0x187e280855b0992 0x1aa61db885f13a9 0x24c053861f0549 0x344a152c7390042))) (q (q (w 0xb8c1d6472f83c2 0xc8c00743ad8f2e 0x1d161c380208647 0x2d2c4a883eb001d) (w 0xb8c1308689072a 0x156c3cb83ad0cbe 0xc8a1d6c093014e 0x26d437c86c9016e)) (q (w 0xc8e3c18583050e 0x1ac42df85731455 0x7b419182610d12 0x8b4113806500ba) (w 0x1e0c15e865f05c6 0x2fcc049855b0f1a 0x7841d681b70a02 0xc8e01080a703ba)))) (q (q (q (w 0x6b419a878f1691 0x1ef432f82e31c0a 0x8b411482bd03da 0xeb430e832300d6) (w 0x29e40db81dd03c2 0x1994152874517e6 0x1ce4010861f0a02 0x840768093014e)) (q (w 0x201c14c824a854b 0xa664848261137e 0x3a191c3870b89 0x191c17382e50532) (w 0x140454d83228533 0x75c5e582990e72 0x169c57d8e370042 0x24c053855b054a))) (q (q (w 0x1f9a010c02101da 0x24e3d387ed191e 0xea42df850f13d9 0x6fc2ac85691512) (w 0xa6601087f4814f 0xa64152c95f0f85 0x29c3cb43238126 0x24c74587bb0f52)) (q (w 0x1ad42658eaf0c0a 0xc8e19185b90b6e 0x1e221d6c6cf0e1d 0x143c40c40a7814e) (w 0x3adc54480c50b7e 0x12543f184cf037e 0x1f9a1f5c0a70042 0xfac3e1865b1826)))))) (q (q (q (q (q (w 0x29e3d387ed014e 0x1e4c1f5c8df0fe5 0x29c3d387ed0782 0x29e04983230fba) (w 0x7b40788867109d 0x25244f380c5026a 0x133c3df835300d6 0x125435a87e30f46)) (q (w 0x15ce0108793033e 0x1e4c2b983eb0f4d 0x29c04983230782 0x24e3d987dd0fda) (w 0x19da053c6b70fe9 0xc8e2638ec91822 0x843d185050f39 0x31643f145058d72))) (q (q (w 0x29da2b9c6b90042 0x14142b986b918b2 0xc8c14c45058126 0x14142db80a70a02) (w 0x221a191c0930042 0x3bbc2db8cfb0bba 0x1adc2638ec91822 0xc8c3d887ad0f2a)) (q (w 0x24e01080930a02 0x1ad43fa43239092 0xc8a282c0210646 0x12322b9c5050d86) (w 0x2204322882b0d56 0x16e607384cb068e 0x1e4c3ee83c107d5 0x16dc2b987a70b72)))) (q (q (q (w 0x1fb404983230a0a 0x24c05383228127 0x67c09a40938042 0x67c5da40a780d6) (w 0x25b43d5432380d6 0xa6432b86b50b52 0x1ac5da45058126 0x17163d580928ae7)) (q (w 0x171426580e113f1 0x294a2e2c5050532 0x2e2c32989c11722 0x177607384cb0622) (w 0x124c3298b311331 0x17741c286ab1042 0xb0230ec4cb01ce 0x296c249864b0ca6))) (q (q (w 0x3b45ba83870ce6 0x24c04b82c18a1e 0x187e0d181548127 0x5043d9470f80aa) (w 0x124c32583a90fce 0x143c07082c1177a 0x18742dc41418996 0x5043d3461d868e)) (q (w 0xa642e285050126 0x1c0c1b782f28127 0x7fc66586f9038e 0x291418d80ff0e2e) (w 0xcaa0a0c2d71136 0x12ec25741ff9a6a 0x17e44f7429988e6 0x171607888c28a0b))))) (q (q (q (q (w 0x1b2a39cc6b51875 0x7bc0f947458192 0x1f6c35d87f083e7 0x147c279854c8e8f) (w 0x43c2918b6c8e97 0x115e29284568ed7 0x1076581841d17e1 0x17e4254898b07ad)) (q (w 0x1e362cc859d0662 0x3240f98a2d0639 0x119a3c7c2d7018e 0x152c1f883f30e6a) (w 0x13d627a854f035a 0x152e09a8acf07c5 0xdc03182d71acd 0x1cd6098813705ea))) (q (q (w 0xa9a028c0510669 0x9ec47c42a78862 0x3a3c2d047958af6 0x193c2d047978ab6) (w 0x13d628e84f48f47 0x3a3d4c641146d 0x4c23d5c1230236 0x24c23d6c1350026)) (q (w 0x2b5a1e4c1fb0792 0x37641d047b18566 0x156c2d285968fc7 0xdec76248498cae) (w 0x4063b2810090b3 0x1d960f089c51271 0x15fc274836d1611 0xedc35489c50622)))) (q (q (q (w 0x13ac1f646a983c2 0xe401d858a90b7 0x2d8242fcaa1026a 0x299409b487981da) (w 0x15a41d783dd026a 0x18c2440c55910be 0x237e2d588878d7e 0x28d215fc453057d)) (q (w 0x16942be444b8896 0x1c641518cd088a7 0xda238cc25b0422 0xb3470249058336) (w 0x1aec5cc490d99ce 0xb5c1bb86a09223 0x2646281848a9317 0x269e23584d30939))) (q (q (w 0x1ff24d7c3ff1c51 0x2c42303c5c10c0e 0x13a434e49b5857a 0x27061d485630926) (w 0xf624e6cb910771 0x13a40da43d9884e 0x109e2758ad4836b 0x32124eac38d11a9)) (q (w 0x228606481c71142 0x27765d8816518dd 0x2c842aa816519f1 0x21e24f6c50113f6) (w 0x197441348798a06 0x27b625d89ec904f 0x16fc5e48e7f0d31 0x27e609088f693df))))))) (q (q (q (q (q (q (w 0x130e261810f10c9 0x1802432c5230531 0xa7e2ce8597053e 0x263a503c4bd091d) (w 0x33ac2bf898f84f2 0x28ae2658bec944b 0x28824c8c4c71321 0x35bc24e4a3589d2)) (q (w 0x145429b4a3788d6 0x13246c74a4b889e 0x29962908ba094a7 0x1282535c51d1741) (w 0x13941fa4a778c6a 0x29f62ad83cd0caa 0x2a0609a8d5d026d 0x29e42be85a317b5))) (q (q (w 0x302c1db81e10e5e 0x11dc1b34a878ab6 0x94c0e64a97984e 0x1b1436886ed0dfe) (w 0xf400c80fb01ea 0x25bc1168137026a 0x3ac20e6c2bd00d6 0x31c364425380ea)) (q (w 0x15642c48a3c8d93 0x28f669787b28b13 0x337c54dcc9d0f85 0x2abe32d88331543) (w 0x2ad65c88c97091d 0x224c3504ac18622 0xda60d083689127 0xe9c1d1828b0725)))) (q (q (q (w 0x2dca1c9c6850d26 0x2e344fd469381f6 0x2c6433b4acb898e 0x2064322864b081e) (w 0x1cb240cc48d0926 0x201436585150b86 0x2d74094805b1c9e 0x1fc06487ed0ab2)) (q (w 0x1e4c3e8844f018e 0x1a3c48b84cb097a 0x2b3e3d986b70fba 0x16e4120881d02a1) (w 0x1f4401087f50996 0x7541a186ab1086 0x142c1dc8c3e95ab 0x2b5462988190c8a))) (q (q (w 0x306c0eb81d50bba 0x18722eec4cb068e 0x2d7c2dc8bb70aea 0x16e626583470bba) (w 0x20ac3298ac10cf9 0x177626583471356 0x2fec30eccab0fd9 0x3c436084690fa2)) (q (w 0x5442a3848f138e 0x2cdc3b189970062 0x2d7c2dc84cb068e 0x1b023b1c5dd05fe) (w 0x3c2d78b330a8e 0x132c32284770cfa 0x20746288150932f 0x2cc44af87c303ea))))) (q (q (q (q (w 0x7843f68997187e 0xd1c0db87631352 0x2d7c3d385b90996 0x19f23b1c5dd04f2) (w 0x123424986451662 0xd1c2ee82790ec6 0x273461f45dd8996 0xd1c33e86450ec7)) (q (w 0x132c3b149978996 0x16d461e87f28ec7 0x1f9c3f68559132e 0x17740eb81d517be) (w 0xd1c26585b90fee 0x16e63d981b70dd6 0x1f74249844f0ba9 0x17043fb8ec90d56))) (q (q (w 0x11cc18587d10ace 0x191433d85590ca6 0x1f9c2da87f31576 0x17561a28bdf0fda) (w 0x19f43228ae3091d 0xd145ef87ed0baa 0x2d2c19845d58fce 0x6dc07685d48bbb)) (q (w 0x1f722eac1d703aa 0x1e4c26386938d26 0x2eba4cbc4bd0fa2 0x170c66949ab8b6a) (w 0x1fcc2e1c0fb0ab2 0x19c3be89ab139b 0x7b409a80550026 0x265c0cf89310792)))) (q (q (q (w 0x1ecc1a2879301f6 0xf043f384c70fba 0x186a009c4bd0fa2 0x396230dc06300b6) (w 0x26ae3e189979696 0xb9457340138026 0xd141278e75058a 0x2b5e72686c095ab)) (q (w 0x2b9a571cbb50fa1 0x1fcc5718055182a 0x2bee3c987f5068a 0x81c56a805515c5) (w 0xbfc57d860515ae 0x175425e84c7060e 0x16b41a28e350f26 0x2b5256bc77d0fea))) (q (q (w 0x20f40078071041a 0xd140ea877d15ae 0x67c40587f50b5a 0x4c3f689ab01f6) (w 0x131c25e87dd0fa2 0x75c0ea81cf0baa 0x1fd42dc87930f66 0x12f42b987d08027)) (q (w 0xa2eac7f51352 0x17544d5c06b176a 0x1fca2eac7a70602 0x17543ee897f128e) (w 0x1e9c18087f506da 0x25fe11287a68bab 0x195c461879301e2 0x17543e18301060e)))))) (q (q (q (q (q (w 0x363a2eac7f50f26 0x2b56263867d1662 0x195c2ea819f0fba 0xc0413c87930fea) (w 0x363456a45d5860e 0x9e40cf87dd098e 0x1f0a56ac3070602 0x1ac64e81350b8a)) (q (w 0x11cc56bc7d10b8b 0x2b8e3c9848f0c8a 0x2cc457dcaaf0cf9 0x1e4c56a87a715c6) (w 0x2b8e13c8301060e 0x2b8c25e866715ad 0x1fb43c98ad50f4e 0x1fd418083070baa))) (q (q (w 0x2abc2e287ec8ccf 0x2b543338a270fa2 0x1fd418083070baa 0x1f0a183c7a70f26) (w 0x1ac19d85c5976a 0xc2c17185c48bab 0x1ac25e87d10baa 0x17163c980ed0f4e)) (q (w 0x111c2eac4ed0a79 0x1f740cf85c48ccf 0x14122e2c793098e 0x2e9c0074aaf879a) (w 0x137c6518a3f0a52 0x784247856f0caa 0x20cc0018ac708e6 0x25fa56ac7a70fa2)))) (q (q (q (w 0x2ac43f6497f81f6 0xcec4bf87c29563 0x2b5617e830515aa 0x2e6456bcc9d0fd9) (w 0x2c0e496877c95c7 0x96c138827d18ed 0x2c2615e8226960b 0x16e42e28ad50f25)) (q (w 0x3144a44ad58f66 0x1f444b984731582 0xe3469f87a69583 0x11402480ae961f) (w 0x27dc64085dd0efa 0x1fcc2d786210c46 0x3c4f5838d161e 0xb8c48c883b0cfa))) (q (q (w 0x2b044bf87c30cb6 0x20f42e287a70f26 0x16e4009830715aa 0x1e4c0cf87f50f66) (w 0x337a4bfc7f50b72 0x2a843e84ac1993a 0x2a8651389751076 0x1aec56acef90fe5)) (q (w 0x2a863d38aa1161f 0x11cc3e88ae315a9 0x19c43e181b7156a 0x6dc550833b060a) (w 0x2b044194aa18f4e 0x2b566dd87f29583 0x2b044b08ae38d76 0x1ac57d833b0f86))))) (q (q (q (q (w 0x17144bf87dd1542 0x1e4c00987a7060e 0x1fd40db87b30b72 0x7a40188d8e8027) (w 0x1f4464e87ed0b4a 0xbbc4b08ab508e6 0xc1e3d38ac1098e 0x7a42d28ab30fd9)) (q (w 0x2b8c4b08307005a 0x1ac17781b71582 0x16bc56a43078f4e 0x7a4571865b12c2) (w 0x1e9c17781b7005a 0xc42ba81e88b73 0x2c3c4b08d8f0b8b 0xc1c3e1865b0b72))) (q (q (w 0x1e9c17781b700d6 0xbda183c793098e 0x143c3fb45b9818a 0x2a861bb8df292ff) (w 0x2b06274850f0fee 0x3147784ad5836e 0x2c3e0508ef095f7 0x1e9c18387dd00d6)) (q (w 0x218a588c7f50f26 0x24143be48638062 0x120c1bb8175034a 0x123258ac7930f4e) (w 0x1fdc1108b1515f6 0x2c443f9859b0b5e 0x78c13c827b00d6 0xbbc56a886303d2)))) (q (q (q (w 0xc1c3ee87930f4e 0x2bec3ee42218fea 0x1e9c3c9806b060e 0x1fcc2d78b0495ab) (w 0x2bee0358ef10142 0x19bc2bc8ac11981 0x1e4c0db8b4715f6 0x126c3c94b0584fa)) (q (w 0x2c560ad8e9a9623 0x1b0458887ed0272 0x245a588c7dd0d1e 0x1ac3ee8b11161e) (w 0x2c543f94b118f26 0x2bec09c8ef10142 0x15bc1d981731622 0x2c141d484850b8a))) (q (q (w 0xbbc0f1827904f6 0x12f43e883070fba 0x1e9c3c9806b15aa 0x241455e877c82e7) (w 0x11d42bc85d907ea 0xedc3c984911982 0x2843f98ac10b5e 0x1ac3ee8ef106ee)) (q (w 0x2c3c3f940a18f26 0x143c2cd85c580d6 0x9401480a10fee 0xc1c3ee82ef02e6) (w 0x1e9c3c981b715aa 0x5ce55e83f48143 0x1df449684fb0a1a 0x28641bb87f3120a))))))))) (q (q (q (q (q (q (q (q (w 0x7a43fb8279004a 0x1f9c4fb809303ca 0x12f43e882ef0142 0x28656a87a70f26) (w 0xc1e05a842d0155 0x16bc216c5d90af1 0x1fd405082208b37 0x181428786c08143)) (q (w 0x2a8448b42218a5a 0x13a43228b770442 0x3940188863091e 0x2652110c4cb036e) (w 0x257c55a8653163a 0x15455987c30cb6 0x1fb40db881d02a2 0x1e9c11081e91352))) (q (q (w 0x1df2110c4cb05de 0x384110492d8352 0x26561bb88b28443 0x28561bb8a150fed) (w 0x285456ac1b71165 0xbbc0f1827d04f2 0x7d458487f2942b 0x3543124afb8f4e)) (q (w 0x18960d4814d0156 0x2bec3028995122d 0x2c162938bea95f7 0xd8c10b8ca319fa) (w 0x50e2ad8143137e 0x50c0d184cb1081 0x19c433483410996 0x1fb45a3881d16a2)))) (q (q (q (w 0x78c13e8a1515f6 0x1f0c17781b703d2 0x1fb20a1c2210682 0x14e42508cab0db2) (w 0x5cc36046d985ae 0x6843be850f0a1a 0x2ee436c41738a5a 0xd043e1867102e6)) (q (w 0x193c234864509d2 0x123c23987d108ea 0x1fda0b9c0e50996 0x1f9c36cc0931432) (w 0x2e642d287f31083 0x5340788c8b0fda 0x1e9c0b9896d0346 0x19141a087c305ae))) (q (q (w 0x132c24784730fa2 0xc4014886301ca 0x132c1108143004a 0x1a4312877c8287) (w 0x9c413d8ae300aa 0x218c0f18a15103a 0x132c3d382ef036e 0x1f7428181430fba)) (q (w 0x276c43141738286 0x2932110c0e5004a 0xaf411088750356 0x34ec1a086bb0fe6) (w 0x132c3d381b70f86 0x34820a1c1430fba 0x5cc0a14625857a 0x53a050c7f50142))))) (q (q (q (q (w 0x50e40e8153115a 0x50c072802502a9 0xd2426581738356 0x114449f848c915b) (w 0x1df423b80d50332 0x9403d800f0286 0x50e1a484cb00e6 0x54424780311039)) (q (w 0x132c4ae864501c2 0x22b43ee81430692 0x3c465587d0927f 0x2ad40a8846908e6) (w 0x2f7c3f6893f01c2 0x1f740a183490996 0x50e05087f5115a 0x6dc33585b91569))) (q (q (w 0x196c3e182d70c8a 0x19ae4ca87f682a3 0x6dc24885770dfa 0x143c33548ad8c8a) (w 0x2732456c1b7115a 0x19c127877d05a2 0x4d41e481ed00aa 0x32445687e713ce)) (q (w 0x6dc0a882f7018a 0x1f0c07d82d719be 0x1fda0a8c8330cb6 0x6dc4278833972a) (w 0x19b42dc864505ae 0x196c3e182d702a2 0x20c20a8c793036e 0x39c419645b9836e)))) (q (q (q (w 0x186c5ae45dd8bba 0x1f442ac844f0cdb 0x1fb43f387f30fba 0x39b46498975144e) (w 0x86c3e1833f1e02 0x1f441e485c2915b 0x1fcc3f387ed144e 0x16d42d985ad047e)) (q (w 0x1b446f888b2847f 0x170e4f383c903f2 0x19aa49fc5170945 0x1fcc2f786290bae) (w 0xf042e187e71a82 0x1b4457e8df1102a 0x170e07d82d715e2 0x170c3f680971065))) (q (q (w 0x19e446882390fa2 0x16e406380c9047e 0x6dc0a888ad05ae 0x1df20a8c79305de) (w 0x155428f8c2b0336 0x1f7426381990a9e 0x67c3ee8503033e 0x3a4a0a8c79302a2)) (q (w 0x8e6530800f01b2 0xddc4cb88b30f85 0x1adc43187f70472 0x1f743be84c70a06) (w 0x6dc0cc819f0336 0x8fe2398a068473 0x281a2dcc11915b9 0x170e2398031005a)))))) (q (q (q (q (q (w 0xcfc41c8bdf164d 0xbdc16a82d70f86 0x149c1fa8b91018a 0x170c2dc8b6d0a52) (w 0x6dc25e84730cb2 0x1774062885c8cd7 0x6dc62e8231156a 0x3a118c33f0cb6)) (q (w 0xb54198820912ae 0xb542ee483385ee 0xddc00782f30412 0x20cc56787f712ae) (w 0x6dc32d833f0462 0x2b3c427423185de 0xbdc1bb80c50fee 0x177617782d71166))) (q (q (w 0x17743e18b4b0461 0x2d2c5054231836e 0x1fec3fb45dd867e 0x17743e188b306ee) (w 0x9e4118864b08ee 0xbbc0db81eb04fa 0x2b3c27842318fce 0x22cc17b83770fee)) (q (w 0x5da278c2ef05ae 0xdb41bb87f70a1e 0xcb4105861c82ef 0x5dc17982d50c7a) (w 0xcfc70288c701e2 0xb427887c30cb6 0x8c4018802903a2 0x6dc3f3866b0fa2)))) (q (q (q (w 0x4c050814302a2 0x2b543e141778fea 0x5dc0ec81d3132e 0x8c63fa80130142) (w 0x122c278c5291945 0x11cc2dc8b6d117a 0x3ad22eec50f097a 0xbdc57e80c70192)) (q (w 0x1fb407d82d715e2 0x1fdc2ee87d1012e 0x265c3e1823106ee 0x8e40bb81d903a6) (w 0xbbc3fa81b702a2 0x4c0a187930142 0x1fcc45b87e68027 0x37cc45282f88143))) (q (q (w 0x3b43d9414386ee 0xfd41e78b6482a3 0x36428684fb001e 0x13841fa4177890e) (w 0x15bc1d983cf0caa 0x11cc2458ba116ca 0xddc3d942318cc2 0x391466b8aaa8473)) (q (w 0x74c3658707050e 0x252409b87a700c6 0x12ec3ee819f0fb2 0x199400780350462) (w 0x8e43fb82d905b6 0xb441887c302ee 0x1ecc17c82f705aa 0x3643c981b7018a))))) (q (q (q (q (w 0x5de070801301da 0x11cc0bb84bf1785 0x14f4228892c8463 0x1234274814d0332) (w 0x12fc2478031194e 0x8c43ee817708e6 0x10d426e83f48473 0x10f41dd862b0962)) (q (w 0xf941f082a90fe6 0x6dc3d3822d1446 0xea455a8b91091a 0x123c0188ca70aee) (w 0x1f740bb8473097e 0xf3e11c80550462 0xf3c03d80cf0ef9 0x11cc25f848f0752))) (q (q (w 0x15411887dd02ee 0x10d425740cf8472 0x1fca118c65d0b2e 0xc42dc4239912a) (w 0xf3e0bb8473091e 0x12c2257c6bf0c4d 0x12ba270c431086a 0x14da2eec77d08b2)) (q (w 0x30c230ec3df0dd2 0x113c3f984af09c2 0x14b4287861d087a 0x15dc1d48b910cca) (w 0xf3c0098ab509d2 0x5dc239848f091a 0xf3c28187dc879f 0xf3e0bb8473091a)))) (q (q (q (w 0x3382257c06b1565 0x10fc22384d1016e 0xfd4007805b00c6 0xf341e983e107be) (w 0xea432e84b90776 0xb44443461d8062 0x10f422787a70fe6 0xeec1f083df00d6)) (q (w 0x189e3ee8aed0efa 0x20c445981291929 0x1e9c0eb87b305ae 0x1fb40db806b00c6) (w 0x1cb42e884268cd7 0x3241bd86cb0ea2 0x109e41888b3018e 0x1ecc0eb8ab30f4d))) (q (q (w 0x10fc22383c5084e 0x19ac51183e507c2 0x189c25c86610f86 0x157433281b70fee) (w 0x18743f685770752 0xf3c25d87dd0766 0x11cc06787930026 0x75c45987b2884f)) (q (w 0x4d418b82290f4e 0x1f0c1b6819f1cd2 0x12e432086610d62 0xea40db83e10776) (w 0x12ec3ee84850aee 0x11cc0678793079e 0xa9c25c4627884e 0x1904651809d058a))))))) (q (q (q (q (q (q (w 0xe340f684fd1556 0xdb440d831d0ff6 0xb5c41888b30252 0x1344712409d88e6) (w 0x16341fa828703fa 0x18ac2f7843110d6 0x113c22387f305a2 0xeec1ef843d087e)) (q (w 0xea43e186610972 0x1ecc04e87a70fda 0x16c3d381d703a6 0x6dc213862700d6) (w 0x2bb43be84850aee 0x1f741d9861d0752 0x33c3c983cf0976 0xbcc3d9409d88e6))) (q (q (w 0x1a8c32a82d505fe 0x14ec154843d0c62 0xdb40cf83a70472 0x1a1c27841fd836e) (w 0x1e4c23981fd0d62 0x15bc25d87dd019e 0x129428984850aee 0x34c43d341fd879e)) (q (w 0x1772153c2a905a2 0x149c1fa42ff886a 0x8e217fc2ff084f 0x15dc33282ff033e) (w 0x1f7428983a915da 0x33c3c9809d03fa 0xf3c1d984bb0026 0x111c28d8536813b)))) (q (q (q (w 0x99c38688370e9a 0x1ac1148d310512 0x75c6f487b283fb 0xfd420c81fd0f4e) (w 0x1a74341868509f6 0x16fc2eb87f70d2e 0x2a8c2748495036e 0x12ec3ee809d02ee)) (q (w 0x7f60678793079e 0xbfe02d803d0269 0x307c41880c70e89 0x1d7c3ad870105fe) (w 0x162c2c382910bea 0x144c54684b90776 0x75c3d9819f0a72 0x13a423981b70436))) (q (q (w 0x7741a944a58c0a 0x1f0c5fa83311c0a 0x1ac11481ed03ea 0x155c3f684a50f4e) (w 0x15e46e786430ca2 0x2a8c33281b703fa 0x12ec3ee809d02ee 0x4c0678793079e)) (q (w 0x2740bb8aa30a1a 0x7f450d87f283fb 0x5dc04e8aa309d2 0x12ec3ee80cf0f26) (w 0x33c674409d879e 0x7f61e784bb0fba 0x1e9c2d888cd0fe5 0x19843f687c3095e))))) (q (q (q (q (w 0x33c3c981b70cba 0x13a41e784bb0fba 0x5dc04e85751546 0x2e46af44a583fa) (w 0x321c1f081350036 0x1e9c1dd806b1292 0x1fcc28985b10972 0x14f44668539088e)) (q (w 0x1e4c2ae8473036e 0xf3c25d87dd019e 0x2742ba8aa309d2 0x5de25281fd02ee) (w 0x113c289806b0a95 0x169c3f982390f4e 0x5dc3f642398b46 0x2740fe84a50472))) (q (q (w 0x1f74067879308e6 0x1e9a04ec3cf0976 0x7643e187b31a12 0x3c42dc812103c2) (w 0xe042ce4177813a 0x75c2d387130f66 0x27425484ab01e2 0x5dc3f6855b079e)) (q (w 0x136026821683fb 0x11cc026819f0471 0x4842ad87dd0f26 0x12a40bb87ed03fa) (w 0xf3c25d809d0956 0xb4247404d819e 0x29a2067c031013b 0x11442a541778332)))) (q (q (q (w 0x7f60358473033a 0x7f43be81770269 0xf344c1417780d6 0x33c2dc41fd8cba) (w 0x1eca067c4730976 0x1e4a10bc1b71582 0x12544e382398006 0x129c0bb87928703)) (q (w 0x9e443184bf0956 0xe040f2821704e2 0x27dc0128031005a 0x33c3ee87a701e2) (w 0x329c11c81e882ef 0x125406787dd02ee 0x12fc55d40cf8f4e 0xbbc00185810f26))) (q (q (w 0x1e9c239849503d2 0x2b045514177809a 0xc401683810f66 0x1343d381b702ee) (w 0x12ec239809c82ef 0x3c2908ba2813b 0x13fc27980db07ea 0x2740f4848b091e)) (q (w 0x2ac204ec4bb08e6 0x1f9c0db852315b6 0x27401883a90976 0x13406781770fba) (w 0xc42398aba813b 0x93c613834e819f 0x2bc05a859502f2 0x1fcc2d582a70c56)))))) (q (q (q (q (q (w 0xf841ef8055089e 0x1e4c576877d0776 0x2bc0bf80b482ef 0x8ec168829e815f) (w 0x904117859c82f3 0x5dc25c8179015e 0x1fb432e8829001e 0x2bb42ab85590efa)) (q (w 0x19940db83130ad2 0x1e4c01883a908e6 0x2bb458140af8fba 0x2ac470b81eb04f2) (w 0xc41d487e7036e 0x101c2dc80af0f86 0x2bd43ee83ef0822 0x12ec24287930772))) (q (q (w 0xc43f380cf097e 0x33e0708792815f 0x204a0bbcab10fcd 0x5dc32e84b507a6) (w 0xc41d48473036e 0x13404e80af0912 0x2be01885b90026 0x34aa0bcc50f0915)) (q (w 0x123c0db8151018a 0x39aa0bfc0af08e6 0x5e43fb41e589fe 0x5e6057847302fe) (w 0x1fdc0bfc50f0921 0x7a617980c506ee 0x1c0460c41eb85ee 0xf6c29e853b183e)))) (q (q (q (w 0x290a10bcaf907ba 0x85c09b81350172 0x1564544885f075e 0x67c3f387ed02ee) (w 0x1ecc5608490842f 0x4d406280f11c2e 0x8be3ee819f026e 0xb6c1bb86cb153d)) (q (w 0x385c3d981eb05f2 0x85c23980f10252 0x6dc24a821b0626 0x134c02d83af0756) (w 0x67c1ee853b0a7a 0x2bc3f384bf0f26 0x12ec3ee804d013a 0x253c098423982f2))) (q (q (w 0xf7429e84e90472 0x86c1898217045e 0x1f740cf81b7092a 0x5e425f87930976) (w 0x11cc026809d015e 0x7543d58e16845f 0x18ec11785688473 0x85c11c87b303d6)) (q (w 0x11cc24a81b70626 0x1f7425f87930436 0x2bc3f381790976 0x7a20f5c04d013a) (w 0x7a63d9883105ae 0xfd4285841311bd 0x1df415384d10876 0x114422387f305da))))) (q (q (q (q (w 0x286c29c843d087e 0x125433284e90a7a 0x1df210bc7dd033e 0x36c767800f1052) (w 0x85e10b8aa3018a 0x8be1378269074d 0x18fc1ee84d70a79 0xb7c079846f026a)) (q (w 0x225211cc7290da2 0xd6400385d308e2 0x37641d18a471bf6 0x8bc11c87530e16) (w 0x2be442f83ab075e 0x5dc2ac85891512 0x7a40ea82170fda 0x11cc24a81b7033e))) (q (q (w 0x12ec3ee84bf0f26 0x27405787e702f2 0x7ac3e18013009a 0x27602d8926809b) (w 0x3062057c47715b1 0xb7434d86990e1a 0x346418d880d077a 0xe7c159839d1852)) (q (w 0x1ac69881350556 0x4c01087f7036e 0x5e602687d101f6 0x128426983bd1951) (w 0x3b44dd849f03d3 0xeb20f5c4e9033e 0x19c2b082c3071e 0x7ac09a83a70746)))) (q (q (q (w 0x75c3f385c10b9a 0x100c34a88b30f66 0x3ec01087f7036e 0x75c53142178f4e) (w 0x22cc34c87b30c66 0x7ac09a4239836e 0x15ac25083db03d7 0x3b43f389bb152a)) (q (w 0x8e41bb87b303ae 0x1fdc0db84e9042e 0x85e3d380fb0042 0x1f9c11cc1d70f65) (w 0x8ee0db8a211bd2 0x1041ed8a851941 0x3ec68c8a45063e 0x1be46488e1e8483))) (q (q (w 0x3764381809d0da2 0xebc12083910736 0xe446bf8e1c8483 0x18e418d831d1bea) (w 0x5dc2b485830c76 0xef468e41778fce 0x1a6c2508683101a 0x172c0bb82411616)) (q (w 0xbbc0eb87e70b9a 0x8ec52080fb036e 0x1fdc0bc87a7042e 0x4c02687d10042) (w 0x843fb89950f66 0x6dc009804d0fa2 0xcdc06d849682ef 0x19145a588c282f3)))))))) (q (q (q (q (q (w 0x18ec2b483a90922 0xdb434d84e9066e 0x1fdc3d9817909b2 0x7543e880210c6e) (w 0x5e60db87b3039e 0x1c4407c80570585 0xa2c38587030da2 0x204202bc3a70746)) (q (w 0x7a60cf812703d2 0xbe46f980c900ae 0x5e41bb82db05b2 0x843fb81b70f4e) (w 0x34c20bcc63d0fa2 0x1fe210bc37717a2 0x1cf46d884ef09a6 0x1b440038e690dfe))) (q (q (w 0x1ac31e8db31516 0x1c07a81ea800f 0x34c4155806b075e 0x15a431b81770d36) (w 0x1fdc10b87b30c76 0x4c02687d10042 0x1ac5404007836e 0x85c0038d31073e)) (q (w 0x172c0bc85691b66 0x1fdc0db85c10b9a 0x4c02687d10042 0x18f431d81770f86) (w 0x5e604583f4800f 0x2d2c2688ae11dda 0x9842778461072e 0x7740f081990fba)))) (q (q (q (w 0xd6c3d983a31cd2 0xd5416c8a4106e2 0x1d3c3a986cf0e62 0x1f4401087f70ba2) (w 0x5dc3e18013009a 0x7ae3f980070fce 0x7ac20083fd1549 0xaec15e82ab0efa)) (q (w 0xacc69841eb8796 0x7ae0db81eb042f 0x9620f4c63d03d1 0xe9c1d1823b8516) (w 0x37cc20181e9045e 0x1ecc1bb82d905f2 0x1f9c0f587a703ae 0x843fb81b7000e))) (q (q (w 0x5dc009804d0fa2 0xb8407a80ba800f 0xf2c155839f0e0e 0x1ecc07684d90f4e) (w 0x22ac1b6837906e2 0x1fdc31b80070d32 0x4c02687d10042 0x1e9a003c1770f86)) (q (w 0x2d2c62140bb8796 0x7a619b81d515ce 0x2e543d982e30176 0x843fb81b7000e) (w 0x1f0c009804d0fa2 0x2a0424d40bb82ee 0x1ac11482ff0402 0x1e9c15587030df2))))) (q (q (q (w 0xdb41b8839f09b2 0x1ecc07681770f86 0x1fdc0db8007172a 0x4c02687d10042) (w 0x19b20f5c0bb04d2 0x1f9c3f685591102 0x1f0c3d381d7046e 0x1c5ca87b302ee)) (q (w 0x1f4401087f7036e 0x36ba0ebc013009a 0x3c454083350936 0x8a409a81ed05fe) (w 0x1ecc17181d700d6 0x1fdc0db8007172a 0x4c02687d10042 0xe340ebc1770f86))) (q (q (w 0x7a20f5c1eb0746 0x10c48d41e985c6 0x2b9c702897d0656 0x80607682e3123a) (w 0x56c7028eed07e9 0x5bc13d808b1696 0x80418081751d2e 0x1fcc114846103da)) (q (w 0x7a43d382bd00d6 0x66c3ee877d0a06 0x4940f58199033e 0x3b405d81770f86) (w 0x6dc0038b950f66 0x1343e880210fee 0x1eb8026 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(3,11073380377),(5,125358822563987),(9,1351800),(16,16979533911),(38,1761445),(40,74356280566225577106915463),(43,18610956659194675678103867431114129412),(44,391835709247488007),(63,76473081297118850762317849),(64,1071984270166769830),(70,125907303022726),(73,139103523110999),(75,1139537711398584407),(78,30238717452295),(80,1080989263283585060),(82,463923544016216089),(83,53329065615382),(87,118760410620051),(93,11073355801),(96,75264709141079201391853767),(103,1220632),(104,999920074293977235),(111,828761848916770969),(128,3468379712220525805572),(129,68725651120160),(156,9187550532977523703905),(160,252570296601175567708568535080),(161,972892976621985828),(163,990912327162527892),(168,1220660),(175,68916446482411162749247630),(179,1153058409375654104),(185,8302007711855222759577),(187,11073413145),(188,119860593041549),(189,7674638251220450508936),(190,1004423673317326988),(191,139102315380884),(193,55528894136325),(194,563003285842878496),(197,1842001386330562566),(203,136901614051380),(218,118761349914717),(224,8707908163813305254036),(230,279805280176636771670702686233),(235,104464677863449),(242,9445818456959042035872),(244,100617462030501),(245,11073855513),(249,17531453724441157293981700),(254,8523409190731657134287),(255,69520835582720337681768598),(267,24741763383321),(270,279256165937225769),(272,77681785917951779429097605),(273,125358352932996),(274,22542136057878),(279,7315234848),(280,574474002033400409435856822470),(281,125354325606424),(282,609136019573621941037767508105),(284,125905424130100),(285,283758665985826860),(287,136903627669652),(289,1787976884513071108),(290,51683154124822),(297,84122438606985),(300,283758665985802284),(319,626470506108656417142776307872),(331,105015844151468),(332,1108009218291196102),(335,74357793388417197140459718),(336,972878686729871507),(338,136904768167990),(342,1783487578738401321),(351,74962256284679070644772881),(352,9482766001497739919541),(356,27203708975711215841280032),(374,427891448395448396),(381,454892702174330888),(383,21442624430087),(387,7637744768020833730696),(401,436896996302069785),(402,4132570621552836050990),(405,855785096552431766),(409,9076622342514455814294),(433,8818584112558756855958),(435,1108009767241474203),(436,53330340814865),(437,75566386968453724438364310),(457,11732692248458902814752),(484,463918594066161671),(485,90712930852889),(492,126457864577158),(500,192420978090061),(501,1080917241580822553),(502,224306412503116),(516,9445872514448221675726),(518,1153060606586691772),(526,463918595811434566),(531,122609976590540),(534,8892375604550803497156),(546,436900846203306001),(549,508967237811183693),(550,563003284902903825),(553,9187519006130528878756),(555,8302025743848468381841),(575,222852783929026279072388710420),(589,463918594938707993),(598,936832844864536709),(600,999917878962077846),(603,9076838520244908998791),(609,123709488152729),(614,1139547610023387289),(621,33853944789827131569438764),(624,1076479072627450006),(625,2751758353),(634,9445872500154771898583),(638,139104060399804),(642,74357830281905344760897734),(643,1013422626436186257),(648,1153060609606852813),(666,247720521641435143),(672,2213857015963320467462),(673,51682885427219),(676,1139531663681945745),(677,609133602644441458769033109512),(687,37782953708079925550268453),(696,9445872513349582594236),(697,391843406902722585),(704,9999646744),(708,56631627210784),(713,118761685811348),(717,9187564042126802657476),(719,68726255394893),(732,14429642884),(734,391843407506776071),(737,136903627415685),(738,1080917240439971865),(746,563003285104599072),(754,8449626711987856973988),(755,32989308690452),(756,990907379897245849),(763,31133049948863736154619920),(771,97927603583770076916531249),(773,62129655373872),(774,4169450593401734242312),(779,252556392699817353217094893574),(781,31133455808758005400543241),(783,972878684850651272),(786,563012079989465129),(790,1139543212245655721),(819,68725986926624),(840,563009333827764284),(841,1008854148977991700),(848,454896551270432809),(852,8449437547606146326653),(866,213856219611140),(867,499934197147156524),(868,14499379546461262888964),(869,218254266122244),(870,75868175800576053846638739),(871,213858904293420),(872,222652312633348),(873,83015879622681),(874,74355948493304302285168775),(875,7748447747163028619411),(876,68914970333004918436569129),(877,3350793),(879,17531121683038483465256964),(880,3318037),(881,3350805),(882,120960709066933),(883,7674566190327542120583),(885,10268876852),(887,3219749),(888,3252517),(890,3350821),(891,563017030409003053),(893,3252519),(894,1153060609405583580),(897,216057927548972),(898,213861052039244),(899,217707194990636),(900,216060075294796),(901,222105241501740),(902,224854020571180),(903,972878684850651145),(907,55528894382125),(908,8560329682882506645654),(910,30226724586605827746005062),(911,3318085),(913,53331616120840),(914,22542538678277),(915,56631425687559),(916,222657145061452),(917,1751961835148001326),(918,217709342736460),(919,1062975421308903557),(921,3318111),(922,3173110225794890932244),(923,4787215711312213245700122248380584),(924,9335174030110903541857),(927,77380587498685011130130452),(931,9482761497890326970464),(932,69218973049151613246545970),(933,1013430327178821792),(939,454900949786730537),(942,18135842856281024290144260),(944,18135842856281025699545094),(945,75264044932163715499982980),(946,8560320675683117465733),(947,9445818456959310561487),(949,136904298913945),(950,33853723433401847286186060),(956,139103053758670),(960,16980312211),(966,40878649505574645177769134382422311078),(967,982941922646356913473246666773),(970,71335183677961894102368397),(971,609138438938101360918879723692),(975,116005389713495),(977,9076870067984168173734),(980,1130522268155822230),(981,118209782145156),(982,17593863946245),(983,4058747614811174461495),(984,68722496970784),(998,119305065381912),(1004,29140078297108),(1009,1819487238497894444),(1015,9187519006122944765993),(1020,56631157776466),(1021,139105000063164),(1022,1459221260218761286),(1023,779213455983067284),(1024,108313439240333),(1025,463909248217432086),(1026,56631157776406),(1027,1071984270166614182),(1028,8560329705973257527462),(1029,17593863946257),(1031,108099036849946628),(1033,10000318596),(1034,1819516375891632160),(1035,138003475005588),(1036,77380587629365827590619284),(1037,34088551882774),(1038,10268893316),(1039,60480052568134),(1040,990910679371653273),(1041,1135011022027194523),(1042,8302007694811517321352),(1043,127008694263961),(1045,1112492474403037332),(1046,999883789940473998),(1047,67627347927127),(1048,30240126828564),(1050,9445872508951536042172),(1051,3320765255823988736044),(1053,1153058408301519029),(1054,103366442524819),(1055,391858252256043033),(1056,8412471964477199654953),(1057,120960708944025),(1058,1085491219885859022),(1059,30240126902292),(1060,1121527164602982598),(1061,9445872497403912134830),(1062,3689614556259667820550),(1064,1810638),(1065,833250047327371304),(1066,105015844151461),(1067,8781695141206178586793),(1068,562979093835259945),(1069,15053106167432971141196),(1071,3800484196624749502471),(1072,9445854497302006636713),(1073,120960775921797),(1074,135255031472326),(1075,950360688727212182),(1076,77380587521269540660576461),(1078,981903480117117076),(1079,609131789255712106102624796806),(1080,7932928714643804045462),(1081,100615582834820),(1082,84122774044726),(1083,12147925126),(1084,15101255861),(1085,563012082607030332),(1086,32989040254996),(1087,84122639843460),(1089,122060220588185),(1090,4543789646985258791548578461524104),(1092,131406270963909),(1093,62128917020689),(1094,9076816018191502762162),(1095,1108009767845454002),(1096,81917643235364),(1097,4612140932571314167849),(1098,62128917299232),(1099,2089303609785568735818189971275780),(1100,6510329873),(1101,34088551882790),(1102,255033179546521786635035754500),(1103,76171182117838041390874820),(1104,486444288650190853),(1105,139100905971886),(1107,115461875015701),(1108,14027382852),(1109,68727664902197),(1111,76171182117838041390874757),(1112,563012082606932016),(1113,32989040255012),(1114,178676679950412),(1115,563012082606768164),(1116,828762948898160788),(1117,62129655382057),(1118,16980336855),(1119,16980091054),(1120,463926291520200745),(1121,9076626847213997441172),(1122,463918594536169497),(1124,9335160511064878760114),(1125,8855464076159572877366),(1127,508962286787174438),(1128,140754200363223),(1129,68723637919776),(1130,563003283896442905),(1131,4612194984565687418948),(1132,68723033899040),(1133,62125158744072),(1134,62125158744089),(1136,43985163067417),(1137,423386198426705945),(1138,30240126844950),(1139,16980353230),(1140,68727664943149),(1141,11878760480),(1142,423386197420032007),(1143,74355690216362675144196128),(1144,4612194978515151822873),(1145,1121496924677243013),(1146,62128917299225),(1147,8191178622027588354193),(1148,71335183677961894102401192),(1149,38487470710809),(1150,55530035027973),(1151,563017029805252677),(1152,8892402629997260054577),(1153,8560329705973257527465),(1154,32988100501521),(1155,391851654179504150),(1156,1040433780048076967),(1157,1121496924677243028),(1158,596757223680575940098652422277),(1159,62128917102660),(1160,1121528813870391512),(1161,12685058222),(1162,62126433706001),(1163,141303955292272),(1164,1121499673590669445),(1166,828761849185280148),(1167,53332622385169),(1168,1121499673590669476),(1169,1121500773102297238),(1170,9335097462319832473764),(1172,13826097307),(1173,81915763957782),(1175,77380440041898040045920390),(1176,391851654179504153),(1177,7674638263316085088398),(1178,5111761501465225093726588064071848),(1179,238708374114467845),(1180,1044961022799282309),(1181,563000534983155732),(1182,68723033915412),(1183,436896997912920086),(1184,108312969494662),(1185,72845455256526777146785932),(1186,1031445275443626117),(1187,62126433837088),(1188,22542136057876),(1189,1318928),(1190,454892702174330905),(1192,1126035161940942995),(1193,97866602414227),(1194,1499283),(1196,1153058409375260853),(1197,999903581149773966),(1199,136904768413849),(1200,1153058410315186401),(1201,1121531562716111001),(1202,1139543211976687769),(1203,7674638252319760777232),(1204,139104395993241),(1205,8560320698775479451781),(1206,1153058410315186329),(1207,26391030841369),(1208,65289263100601720005361797),(1209,136904768676024),(1210,1153058410315129016),(1211,60480052420678),(1212,495452589698629654),(1213,62127104794641),(1214,8892267488468502978696),(1215,1810556),(1216,1121523316177813670),(1218,9076811514592278274246),(1219,1108004270018969750),(1220,60480052568102),(1221,563005482449936425),(1222,131957435981998),(1223,990887036851585172),(1224,136904298873028),(1225,8781695141208258961583),(1226,68723168157732),(1228,828761849185206425),(1229,9445818456959310561440),(1230,9445746394416664912032),(1231,9445746397715938082976),(1232,563017031214735420),(1233,9076870067985174544455),(1234,4726373431238916359465472586301590),(1235,51133398310982),(1236,1121523316177961144),(1237,68915449876267948992364569),(1238,62126970707985),(1239,6241755206),(1240,1040432681274720431),(1241,56630687752199),(1242,563012083211083817),(1243,1153060608667295932),(1244,1108009218291196054),(1246,9335043388884110278804),(1247,9076843046387410083975),(1248,65287455058441276850929701),(1249,1022420481855627428),(1250,1022418282630906004),(1251,118210654806169),(1252,77380587588826833874542796),(1253,8892371100950437871782),(1255,8523224525002509566087),(1256,60480052453414),(1257,4095636594410358423596),(1258,860256254814494745),(1259,9076874545743393079471),(1260,131951059410985),(1262,5192923325414011229632064122232981),(1263,62129655119889),(1264,72846082459336082153635976),(1265,8117414159882596286597),(1266,56631627399206),(1267,56631627538470),(1268,1080961229026295973),(1269,1121500773102297223),(1270,77380587588826834210054276),(1271,623994324093756107126853312634),(1272,9187451426842921345172),(1273,77380587557302186238763224),(1274,9445872497405791338684),(1275,125355601207437),(1276,8191322743263783551121),(1277,77380587588826834210062484),(1278,8302034716959037333646),(1279,84122639941766),(1280,68727060865041),(1281,1787976885586771972),(1282,1787980734951243780),(1284,828761849185247365),(1286,77380144799411771899838671),(1287,14161068164),(1288,8117540269467785805956),(1289,55616491349509745386070151),(1291,8117540225481078906921),(1292,563012082606710825),(1293,62128917282841),(1294,122602056712224),(1295,7047444454062500708488),(1296,563009333827960868),(1297,62128917086216),(1298,69219342092158518741434516),(1299,140754200223928),(1300,31131979875570177766735876),(1301,136903292125337),(1302,1787959290313760772),(1303,609139043400997661833436709030),(1304,1837530776884428881),(1305,1139540462862303411),(1306,995364244374200356),(1307,563009333156831302),(1308,463926293466570784),(1309,19042611016973841802141704),(1310,120960776175668),(1311,14429888659),(1312,8389361723),(1313,3173083187703512612868),(1314,47832917008403),(1315,34088551653395),(1316,9335137992517187502225),(1317,508960090381574231),(1318,534845713462633788495095996452),(1319,558497487125069900),(1320,558498586838024268),(1321,123708212715668),(1322,463924642386993193),(1323,896272957474005033),(1324,120960776290485),(1325,139102718148789),(1326,508962289739964441),(1327,1139543212379906212),(1330,74357239914028594649227399),(1331,563012082607079492),(1333,74357239927539943622721671),(1334,8412706204990915911840),(1335,8892118861433455870088),(1336,68725651243067),(1337,68916667433457500624855065),(1338,508963389318750249),(1339,67625804152854),(1340,74960337607122626161082516),(1341,8892262985418631422092),(1342,4990044760015396988735327860834459),(1343,13355319304),(1345,222105241526313),(1346,234198726703366148),(1347,41875712476804072290849526162107039877),(1349,19042574141505591390339090),(1350,56631426277455),(1351,8892375605650314944687),(1352,59380540940356),(1353,22542538801177),(1355,9076816000597370257555),(1356,33853944789819433645621292),(1357,819711762869067801),(1358,454917444944371744),(1360,68725651185700),(1361,120960709066900),(1362,43985028849689),(1363,1783460090746355756),(1364,68723436609568),(1365,1139540462862188716),(1366,76473782543651417588236436),(1367,74357830281905344760963279),(1370,1049457474527338644),(1371,1121523315305160857),(1372,1121528813870309560),(1373,1026939476390346884),(1374,1085481319381696648),(1375,792713258540826760),(1377,122603130593312),(1378,53332622827552),(1379,136903963369620),(1380,1153058409979633879),(1381,9445872513350320791700),(1382,1130504673687797908),(1384,72845455265533976401526924),(1385,103366241173668),(1387,1035875746742345753),(1388,972892981387763859),(1389,8523395679932774531204),(1391,8117490733720645304465),(1392,8892267488468502978700),(1394,797205861105442913),(1395,101167217918126),(1396,6493974569610130817159),(1397,8855513617957785837704),(1398,53330877554705),(1399,53331616104480),(1401,68726255534157),(1403,56631359037508),(1404,463924644199129120),(1406,56628540227631),(1407,463901001544548359),(1408,2089231806845254059076751080964100),(1410,1108005919353659542),(1411,32988368994321),(1413,68725651431484),(1414,9335183030162929942732),(1417,9482639882563278348436),(1419,9445872513900143747292),(1421,563012082606833717),(1422,609131788111892360949530787975),(1423,563012082607030325),(1425,7010591510958125006983),(1426,65288783476248604302254213),(1427,74357424381469331744276614),(1428,9187514495383337353363),(1429,972878684850626695),(1430,62129319985231),(1431,65289927187891973176492167),(1432,1049447026616762533),(1433,7969822190145161560199),(1435,68915560935102388437680260),(1436,120960977502356),(1437,8892375604550803300525),(1438,1819487788119498793),(1439,1153058409979633848),(1440,1085497268072390820),(1441,9445854497302611009720),(1442,6789122479188201316485),(1443,1121526065091354820),(1444,100615448576132),(1445,12282159236),(1446,9187519006128649724039),(1447,626472924403049034315885912248),(1449,1153058409308528824),(1450,1842020078028251140),(1451,28413077566733106960080900),(1452,563012082741321796),(1455,1153058405952585881),(1457,1031425481885761669),(1458,972895730301067399),(1459,57128128270896396512624776),(1460,563012082338471968),(1461,9224493560170953719986),(1462,136904097587350),(1463,120960776290437),(1464,7268863942938726662278),(1465,53327991848980),(1466,16980050101),(1467,1153058410314793113),(1468,454896551404675113),(1469,1013430876531761305),(1470,22542404427784),(1471,8301967182757513920662),(1473,9194487876),(1474,8523368657784919343254),(1476,9076770979996205965462),(1478,9445872513349582594196),(1480,118761350340756),(1482,68723033915428),(1483,53330475032593),(1484,1153058409979633880),(1485,1153058409308528856),(1486,1013428677173084308),(1487,1108007568621101254),(1490,999917878962151559),(1491,136904097587335),(1492,349851650406160589487866149735316871102632),(1493,9076838537839242788999),(1494,9335137996365948010660),(1497,391847256133115929),(1501,74357129229057803783684231),(1502,139102718148761),(1503,16980304025),(1504,118757524570247),(1505,123709555359892),(1506,1153045214564843680),(1507,120960775782547),(1508,138554573168781),(1510,120960977666244),(1511,62129789599785),(1513,508962286787174408),(1514,1013431976714764496),(1515,1153045214162190496),(1517,1135039063399170237),(1518,9076798003793396162695),(1519,1121523315305283753),(1520,8892253978219376681096),(1521,1085469776657350801),(1522,81917643251765),(1524,1121523865061089433),(1525,9076798003793396162710),(1527,238713322386694149),(1530,7932955736241568268438),(1531,1648379043718479911),(1532,17181941812),(1533,1121528813870055577),(1535,8523224525002509721750),(1536,8302007711856162185364),(1537,7969880750134456926341),(1539,98967322140813),(1540,32988368936977),(1542,8560320698775277699221),(1543,255032272667680624427061526532),(1544,77380587629369676418220217),(1547,8523251547150365376678),(1552,1040457421293019305),(1553,563017031214538822),(1554,136901480063140),(1555,99516138307731),(1557,123709689569425),(1561,563017029805056045),(1564,563000534513369133),(1568,828762948495523990),(1571,116006664814642),(1572,130298906689572),(1573,950360688592978068),(1575,3320801288470640820242),(1578,1121523862712123545),(1579,75264155684703895750516887),(1581,508963389520404559),(1582,1121523865061089449),(1584,4169428084752130580505),(1586,138003474841748),(1587,56631157809239),(1589,7674633757517434462344),(1591,9445746396616225054880),(1593,616568497025452864129841119367),(1594,53330340872217),(1597,139103322169492),(1598,139103322169365),(1599,59928753053704),(1604,1153058409375260841),(1605,463901001544704022),(1606,454892702778335252),(1607,463926292795285545),(1608,56630687506451),(1612,60480052543575),(1613,60480052568151),(1614,463918594066292761),(1615,8117233976859939176518),(1616,391843405828882440),(1617,125908712800453),(1619,118207768879236),(1620,432397797070323788),(1621,56630687973398),(1623,47832447107091),(1625,88255274414892394825711620),(1626,14315123789751604518916),(1627,6789163015433339699335),(1628,9076838540037728886919),(1629,62127776063527),(1630,139103322169540),(1631,76171514222287810125562009),(1632,124809335308436),(1634,9335174030110970544343),(1635,1121522215793647785),(1636,136903760986136),(1637,30829305680793252013326340),(1639,56631425810439),(1640,71939646596753318401589398),(1642,8412679160296561352741),(1644,247606143699950350403966746630),(1645,17531416839961858464342022),(1646,62129789739056),(1647,16712130662),(1650,53332153065540),(1651,8560118009301034123397),(1652,10201341985),(1653,1067474069577007252),(1655,432396697558696012),(1656,1031427681043259561),(1657,1783478785128718412),(1658,1031424932129742981),(1659,454892702644117512),(1663,9076870068535266394247),(1664,391843406902665236),(1665,7969822190145161552008),(1666,463901001410486280),(1667,37783101318059662709833774),(1668,463901001746030614),(1669,56630687957060),(1670,391843405828792327),(1672,8449347457471455756421),(1674,1085487370991141009),(1675,100617461989529),(1676,391851654649405465),(1677,139103322169477),(1678,3320765255824324354092),(1680,68723637919792),(1681,1121523864993980585),(1682,224854221955118),(1683,31131795439656287464644612),(1684,53330475089945),(1686,463922444504588329),(1688,26391030824985),(1689,238718270792957957),(1692,1955571067137462280200),(1693,140754199961753),(1694,4612194981816908029993),(1699,60480052510807),(1700,56631157776435),(1701,55531914207237),(1702,126457663250575),(1703,17114986961677228093904426061900455940),(1704,2089231806845364757556692634509333),(1706,563003286044237904),(1707,222852783928994738480156295172),(1708,68723436593188),(1710,310776963134562310),(1712,1013430876867526816),(1713,14942326625993236824068),(1714,15101255888),(1716,55528357437448),(1717,53331481591816),(1718,2271751207637107473953484406128649),(1720,15053106176229332729888),(1721,68726724976693),(1722,15101255863),(1724,16980090932),(1728,30829748429675369062522886),(1729,119989097577945141587787799),(1730,65289263105105319632732293),(1732,125908847100037),(1733,972861642084851847),(1737,67627347927078),(1738,240189082819664412155060797484),(1740,108097937136992260),(1741,7932928701997742473364),(1743,508950742452011053),(1744,62128917299292),(1745,945856537129287827),(1746,62128782958640),(1748,123616465476733266517180420),(1749,441403896880578610),(1750,15100813328),(1753,391858250309730311),(1754,68726724984891),(1755,6789226075724599967846),(1758,8389492795),(1759,74357498236005667501957255),(1760,26391030702085),(1761,252556090025577527100190015492),(1762,29140078370836),(1763,7305658333200229924999),(1765,47833319546887),(1767,1085497268072390852),(1769,84122774061188),(1770,97317986574372),(1772,222105577119788),(1775,15032655897),(1776,609138438975003871652071751702),(1777,1085493419445690537),(1779,7231862348606625349765),(1780,68726725247029),(1781,67623992074276),(1782,18112131077400955559801738128393388038),(1783,247606748421128088847904817158),(1784,222105442885678),(1785,563000534983155748),(1786,47834259185671),(1790,6494042131851214160008),(1791,132503634845865),(1793,14315123785353289572356),(1794,12819292332),(1795,118478530806414892184436742),(1799,1040432131183337622),(1800,51132458631176),(1802,1013429776953229457),(1804,62126098341920),(1807,10847144930335655264275),(1808,490925348289396781),(1813,100615448477828),(1815,824251650810216583),(1816,9187518997881305768086),(1820,74357830281905344559308966),(1821,6510313489),(1822,391843406298685460),(1823,123710025187532),(1826,1153060608197492910),(1828,623994323909329235073576566948),(1830,9334881263145949929620),(1833,1677901841),(1834,27204041026120535947534340),(1835,250091091976681944363867111428),(1837,1112516666678870180),(1838,74356280539203979342659716),(1840,76171182140351089174904980),(1841,9187586560124268249257),(1842,70126220793698691430146184),(1844,53330475188249),(1847,990912325283381388),(1852,1139547611097522392),(1856,72846340961463739788607638),(1858,77380439942792452984569952),(1859,53330877685777),(1862,68010194902618802994020497),(1864,29139474219027),(1867,990895282853126277),(1868,626473226597592430477972045996),(1869,1085498917339742412),(1870,1153060609002799278),(1871,1747451636101980164),(1872,44535388880904),(1873,9224371956933029675195),(1874,71335183677961894102442152),(1876,626473529050466816413817823404),(1877,8191178622027588354190),(1880,689131017068421252),(1881,7969822202790015082632),(1883,53329065615380),(1885,77380587633869427754893521),(1888,1819516376025833504),(1889,1153060608197533870),(1891,9076838540038198648975),(1892,139104932864184),(1894,17593863929873),(1895,1677885457),(1896,1130507972356915350),(1899,65287897906426778783719557),(1900,1153045214564942032),(1901,77379554490089513927573649),(1902,224857711657009),(1905,1022421581367271574),(1910,8301967182756507205777),(1911,1139547611433074913),(1912,53327991832584),(1915,727939572700690847966047551493),(1916,62125158727705),(1917,62568921720526574835605640),(1918,1139536614974398628),(1919,62127776047141),(1920,1153058409308151977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d43fc836b0fd9 0xb8c1cf86990d02 0x1f0c47b851303ae 0x1c5ca87b302ee) (w 0x1f4401087f7036e 0x6940f58013009a 0x2ec3d382bb0efa 0x3a5c51a87e683af)) (q (w 0x5d2100c1b703c2 0x77413d87e7146a 0x38140eb4237836e 0x1f0c1008b4b046e) (w 0x2e543d980ed02ee 0x843fb81b7000e 0x7ac009804d0fa2 0x1e9c15d877d034a))) (q (q (w 0xfa43fc41d78176 0x1c541c9819f09de 0x1a0c3f687410e9a 0x26c438687030c6a) (w 0x244c6da86990d3a 0xb8c0eb836d0602 0x6dc0038b950f66 0x1343e880210fee)) (q (w 0x7ac0bb87c30026 0x2ec3d382b30556 0x1c5ca87b303d2 0x1f4401087f7036e) (w 0x5dc3e18013009a 0x1f742648172800f 0x5ce4ca87b28177 0x143427d8a7b07e9)))) (q (q (q (w 0x5dc0ab816c82ef 0x1bc00781af01c2 0xaf43f982a9004a 0x1e9c02a81b7045a) (w 0x584061417780f6 0xb9c0a4813d107a 0x1afc05486308187 0x2b6455a85030aee)) (q (w 0x27dc60380c3091a 0xaa415e87f302ee 0x1e9c0078477045a 0x19940db807b00de) (w 0x15407087d10042 0x2df43d340a9804a 0x50c3d940c380aa 0x3420a1c4770542))) (q (q (w 0x14f429d84e90a26 0x13240a287dd08a2 0x8f4039800f0286 0x94054877d0186) (w 0x1f4401087f7036e 0x3460d180d08153 0x14f429d84e90a26 0x265443a414388a2)) (q (w 0x6c4410814d0f66 0x50c3ee84c90a06 0x3843e880210fee 0x20740a6414388ee) (w 0x2a40db8142828b 0x1f0c1a181728287 0x3c0d18e2f196e 0x843fb81b70286))))) (q (q (q (q (w 0xbe20a1c0e10fa2 0xb6c15b82af0dbe 0xddc5ca83a705b2 0x50c00881d50f66) (w 0x1c3c987f7036e 0x4c02687d10042 0xe8c37b823a8023 0x26541d3863705b2)) (q (w 0x1ecc3f38377172a 0x1fdc0db81d503b2 0x4c02687d10042 0x21d419e814a8287) (w 0x20740a541738f86 0x1fdc4ca87b30686 0x50c0b9c1730042 0x6dc008877d035e))) (q (q (w 0x1e4c05480e10fa2 0x46009804d000e 0x50e07084c90289 0xf4410983630101) (w 0x15bc65186550cc6 0x11644be41458902 0x17641fa809102ef 0x5140e041d79792)) (q (w 0x2440bb85ba828b 0x1df2048c3ef1972 0x256c045838d172e 0x1914048852b07ea) (w 0x5142b685750bd2 0x1a34130809f03ae 0x56c0ac814d001e 0xce417e881d02ae)))) (q (q (q (w 0x301c13d87dd0f4e 0xc040b780e113ee 0x38440e814b180e 0x9e4180838a8123) (w 0x2440b6817506be 0x246070881d0296 0x26c55e81631059 0x1144227877d0fe6)) (q (w 0x14e429e83f50a26 0x244274850d09f6 0x27e0a187dd103a 0x9841548dfd0ef9) (w 0xdb413c83a706d2 0x5160b6817506be 0x20dc056844d0ef9 0x224a051c2870146))) (q (q (w 0x1ecc3f3817786ee 0x1eca0e0c1db03be 0x5ac1b6837d1be6 0x28c0e0826102b2) (w 0xfd428a8517087a 0x14e40818a410a7a 0x514274850d09f6 0xa401087f7036e)) (q (w 0x132428188628147 0x68c04f80a30fba 0x38405480110f4e 0x8400387930cca) (w 0x46009804d0fa2 0x1aa43be8a6f0141 0xe2c1b482610602 0xd7c1b682790fba)))))) (q (q (q (q (q (w 0x218c0b681750992 0x3840cc87f7036e 0x341a04fc029004a 0x14dc45d8cbb0a2a) (w 0x2b415e843d044e 0x1df455e809b0fe6 0x1f741fa81a10832 0x140c28684fb1482)) (q (w 0x94014809f09d2 0x1fdc3d38199036e 0x287c0ca409f8042 0x2b4055842913d2) (w 0x2ca051c09b157a 0x10bc21480531baa 0x58c613882d001e 0xfd404d80a3180e))) (q (q (w 0x207428684fb0efa 0x50c3ee80910342 0x1e9c0cc8665036e 0x14e3e8809f0042) (w 0x3342008405003d 0x106437087290da2 0xfd454186831b66 0x37cc34e869b1616)) (q (w 0x13a428684fb1482 0x1fdc116839f000e 0x4c02687d10042 0x78a00fc011036e) (w 0x4f40ab87ff184e 0x2dc23b801f091a 0x30c3be806f001e 0x38404f805300aa)))) (q (q (q (w 0x1f440038793036e 0x440cc8013009a 0x6dc0b9401f8f4e 0x5d2029c0e10332) (w 0x744037c16d1046 0x84029802903aa 0x282029c0e10332 0x76455e87b306ee)) (q (w 0x5cc3be802903aa 0x13ec3ee83f50342 0x6dc02985030a1a 0x3840cc80210fee) (w 0x1df40d080ba80a7 0x7c029823d00f6 0x1343e880130022 0xec2003c0070f26))) (q (q (w 0x14745f5401187f2 0x7e2ad84528027 0x1232026c5271945 0x2ef43fb405389f6) (w 0x384529409186ee 0xd04265814e813f 0x99c13282f88143 0x337c06088488147)) (q (w 0x151c6c240a98ab6 0x283a056cb6f091e 0x2ccc0aa848d004e 0x2ee0d88503013e) (w 0x2ad44cc40c181c2 0x53c599800f017e 0x2c4a05fc48d0a8e 0x24744cc8b331662))))) (q (q (q (q (w 0x2fc3298477001e 0x88462580ac817f 0xecc5ce40ad817e 0x31bc2048eba817f) (w 0x29ec30140c38aaa 0x1c644c68cd0819b 0x16e456d41438952 0x58e22a8844828b)) (q (w 0x27b20b5c2bb0455 0x153a0b9c6b71a36 0xf4c5b241c18a46 0x76e16e81f283af) (w 0x2aba0efc2b50c21 0x17646e741e98cba 0x143424541eb9946 0x48433084b88403))) (q (q (w 0x18c02d86ca8443 0x13140878bea844f 0x12f45cf42378cb2 0x1c9c57f423b8cb2) (w 0x7a62d181e8847b 0x2e12120c1a513f1 0x384412426987a6 0x2db405e800e84df)) (q (w 0x47c13442a1974e 0x13ec73742a788e6 0xad60ce880a855f 0x2c215bc3b51545) (w 0xedc55142dd812a 0x2dbc1508ac685c3 0x2eea150c473097a 0xa8c30042fd823e)))) (q (q (q (w 0x1e941a4879086ab 0xd6e06486c886b3 0xa5a1afc41b0839 0x216214bc35d04e6) (w 0x20c21aec8e90c6e 0x5649b80c9002a 0x105a1b1ca3719dd 0x5aa043c3b5010e)) (q (w 0x11f4446416b83ea 0xc2c19486d686d7 0xa8c19a432985c6 0x197c10889930703) (w 0xe4e08d83d68717 0x20242cc83350862 0x11dc32a8365001a 0xe7632f855b05c6))) (q (q (w 0xd841ce80db0651 0x197c23b865506ce 0xc3a194c2e30ab6 0x15ec140836781b6) (w 0x156c108826103ba 0xd521cec32905c6 0x984182857b0bb6 0x2f41c583350662)) (q (w 0x2024218832905c6 0x197c2ad839d0b32 0x15ec140830e817b 0xe4c1c5428183ba) (w 0x10c405e828104c2 0xca41ce88090b32 0xb8c2ad865f001a 0x328c21683f4801b))))))) (q (q (q (q (q (q (w 0xcd41b2865508ea 0xb8c2ca83d7009e 0x156c5478b3b04c2 0x3a05ec5f90cbe) (w 0xc1610a828183c2 0xc14194c939001d 0x2f42ce8305842a 0x2f632f855b001a)) (q (w 0xca600781e10651 0x342ad83050b31 0xe2c4c643058cbe 0xca410a8809009e) (w 0xc1400682e30ab6 0x2a4a05ec305017a 0x34194430583da 0xf4c6df400d8ab6))) (q (q (w 0x2f400683298cbe 0x1784346400d8ab6 0x232205ec3f106ca 0x2f6c2bf438b88f2) (w 0x27f21c9c301070e 0x38aa1cec15b0a3e 0x7747028335009e 0xe4a1cfc2e303c2)) (q (w 0xfbc08b800f076e 0xcb419a804f07ae 0x197c171855b072e 0x244c00685a30b22) (w 0xb8c1cf8ad28727 0xe4c32f800d0b22 0xe7e1cf857e8727 0x1cbc26f841307e9)))) (q (q (q (w 0x2f41cf43ad85c2 0x309c5fa8a7d0766 0x19541d6800f0236 0xf4c1e6847310ee) (w 0x156c32f85910726 0x1a3205ec00d05c6 0x11cc1d984910a16 0x14a41fa439389ca)) (q (w 0x2a5c25c84e50726 0x195405e811b184e 0x197c2ad82e308e6 0x1a942098bda8727) (w 0xb840f0872f061e 0x2fd421a8354873f 0x48c10a84b90b42 0x3bc1cf43ad8cbe))) (q (q (w 0x3c06d8392873f 0x11cc32a83ad073e 0x168c171855b0cbe 0xc3a1c9c0bd001a) (w 0xe021c2c1dd070a 0x197c13087970422 0xc3a1c0c0bd05c6 0xe041cfc1dd0706)) (q (w 0x197c06d82e3152e 0x275c3cb43ad8ab6 0xeb21e7c36104c2 0xfcc30043ad822e) (w 0xb8c1cf43d18d1a 0xfc45438b48873f 0x19541d683810d1a 0x169432f855b05c6))))) (q (q (q (q (w 0x7845a443db801a 0xd94187833507bb 0x19541d683db06c2 0xd9632f855b05c6) (w 0x1e5c1b08281061d 0xe7c1b2858f042a 0x19541d680bd001a 0xce432f855b05c6)) (q (w 0xfd428584908503 0x1e5c13085ff1946 0xa043438689070a 0x156c1718655017a) (w 0xf3c18542818cbe 0x197c32a8281123a 0xa0605e82e30ab6 0x133c0be81a71789))) (q (q (w 0x2f24286840b0926 0xfd21b0c6bd17b6 0xc042bf83611dfa 0x1ac2180c4751946) (w 0xf7418743618a16 0x275c2ff83390602 0x197c3cb838104c2 0x168c2d282e30ab6)) (q (w 0xeb41c980bd001a 0xdf418742818502 0xd9632f84b68603 0x28ba0eec1dd0bc9) (w 0x342d1865f042a 0xa0412f83ef017a 0xe7e2ad83b303ba 0xe7c00781e10601)))) (q (q (q (w 0x7741d682e30502 0x1802180c55b0766 0x4741c0425f84be 0x3c10a85a104be) (w 0x168c32f830101de 0xfbc1d680bd001a 0x7762ad83b303ba 0x113c0cc8bc50fb9)) (q (w 0x845e781cd0d7a 0x1fd43e887a70fe6 0x15741aa84350856 0x168c2d382ef0b06) (w 0x197c10a85a10bde 0x16941c980bd0ab6 0x1e4c1718365001a 0xce408889ce817b))) (q (q (w 0xa0205ec2e3017a 0x2a1c18785e306fe 0x3bc67a81e10e5e 0x156c0ee80bd001e) (w 0xeb400685a505c6 0x2f66518578801b 0x2152088c6530401 0xff441b41cd85d2)) (q (w 0xe9c1d1869d0516 0x241a0eec1031482 0x2a201dc03b0072 0x42c50940a98b4a) (w 0x78631e8df48217 0x8064f28bf7103d 0x2a212fc5571345 0x149c11b40a98b06)))))) (q (q (q (q (q (w 0xa060d68eec846f 0x2e32180c5091491 0x1adc2b8437f8d6e 0xe4e07787648703) (w 0x29aa1cfc5a30a09 0x1adc56543ad88f2 0x9be264826e879f 0x34421edc4f913e5)) (q (w 0xf3411843dd81d6 0xfa63208ea88463 0x3042202c1a511ed 0x39c3b144098cd2) (w 0x106e1de893e882f 0x25c220ec0c71d21 0x197c3c6402f805e 0x10ae035861a8853))) (q (q (w 0x5d215fc21b057d 0x9e6603806f04f2 0x10b65e48ceb00dd 0x3782217c80100dd) (w 0x147c76c443181f6 0xde4604443589ee 0x1a0c269869a8877 0x15546378e1488a7)) (q (w 0x14241c3817488ab 0x11be35c89b6870f 0x2f7a238c0d9178d 0x1184568447d868a) (w 0x125e33087ba891f 0x19441748de304c1 0xa3c149858c894b 0xf8c00883e0894f)))) (q (q (q (w 0x12ae1a3867a8023 0xa82257c51f133d 0x131c62e44b58a46 0x13466ba87c0896f) (w 0x273a26bc5030541 0x137e00784d9823a 0x200a272c3d7053d 0x13dc27344f183ea)) (q (w 0x140c5ea44e782b6 0x141615783f489ef 0x225a214c20b0851 0xcec33e450b95fa) (w 0xee01b803a8a37 0x153e23a84f316f5 0x21c2085c1a90215 0x143c372456185c6))) (q (q (w 0xfb451885d48ad3 0x15ae6b885170a2a 0xa0e14184150bd9 0x1c241138ea107c5) (w 0x10562fa87590eb6 0xf922b6c6bb12c1 0x1c8a2b7c3ab0b3e 0xed42494571877a)) (q (w 0x16461678be28b1f 0x164a2cac1a71339 0x18ec52a45a18046 0x195c5fd8cbe8b73) (w 0x174e0d180a08b77 0x2b122eac2270269 0x2244a145dd8a2e 0x37606e8ed68bcb))))) (q (q (q (q (w 0x14f22f4c35f07d9 0xa342c641dd83ba 0xa3625383a50512 0x8b22f6c3910d9d) (w 0x77a301c017003a 0x145c29b41df8b92 0xe4468344438886 0x10ce2198d4c8a6f)) (q (w 0x2c0230dc3ff11fd 0x29941fa461d81e6 0x168c59d43ad875a 0x7842de46278ab6) (w 0x270c606831083c3 0x64c0b08ae08c7f 0x21a20b0c099034a 0xce446146638d72))) (q (q (w 0x1ec1a646698c8a 0x2a9a335c14d029e 0x1b840658a450722 0x640e586f30de2) (w 0x19ee47681008cdb 0x51a213c529084d 0x9a4007414789f6 0x1a0627f858e89f7)) (q (w 0x204a0edc2df03b5 0x185475242df81d6 0x139e28f84e68c2b 0x224a344c37314e1) (w 0xa3c44e469589d2 0x1a8e16b881b063a 0x10de0c884370319 0x1a9602280430655)))) (q (q (q (w 0x1f22136c26d05f1 0x392400f46a98042 0x1232358c5a50ab6 0x1ac2364c4751122) (w 0x1b045cd46b183c6 0x10b413c857a8daf 0xd2c0d8850301c2 0x1b7e0648d5684f3)) (q (w 0x10a2370c0c51d6d 0x1694547833f094a 0xb545ca44298ab6 0xb560db800d0f66) (w 0xcba252c65718e5 0x1294007811713aa 0x15e42bd803105aa 0x4e432b86130ce6))) (q (q (w 0x343d985a50ab6 0x120436689508063 0x101c08b83f50912 0x195c2bd86311282) (w 0x3421486150bf2 0xb562d2855b0272 0x984046836b07e9 0x195c16a85db0bb2)) (q (w 0x156c09c85f9151e 0x13c477408d8b4a 0x195c0468215169a 0x343d9819f06ee) (w 0x223c130408d8062 0x2d1c2cd85db07ea 0x17e45478657011a 0x2362d2855b0272)))))))) (q (q (q (q (q (q (q (w 0x11944df804b157d 0x18c43ca8941080e 0x26042ed85790af6 0xbac174832104c2) (w 0x195c0188b53011a 0x18542fc8a8f0a5a 0x16942ad81390852 0x132c3c94031801a)) (q (w 0xc63fb80310097 0x2a8427486c90179 0x6dc00687b306ee 0x2e6c309855b0af6) (w 0x4e42fc87f70062 0x1e62018c5a50ab6 0x104c5a3408d8fde 0x156c4b588af076e))) (q (q (w 0xb5600780bd8b4a 0xba629680310dad 0x156c32b895105a9 0xdae62b8e3085ab) (w 0x156c32b83d112a1 0x34358825d04b6 0x3c4c68b4c8827 0xdac358825b0826)) (q (w 0x16942ad8139001a 0x104e17484bd0062 0xfbc27284bd05d1 0xc42d2855b0cae) (w 0x156c45784130012 0xc620980310b4a 0x331c610814306d5 0x16942ad833f0416)))) (q (q (q (w 0x3a046c08d0287 0x1a7c353895112d6 0x8c4300825b11f2 0x12f4468832908e6) (w 0x156c2d2800d0286 0x2343e542318cae 0x8c40068031012e 0x16942ad813912be)) (q (w 0xc439c87c30062 0x11ec5b540318f86 0x156c194894105d6 0x10a4663408d8b4a) (w 0x8c62628be88273 0x78c1f7800909c9 0x2d1c00f889f04fa 0xba62d2855b0cae))) (q (q (w 0x7c13e85c303c5 0x1eaa194c00d168e 0x1b02209c329076e 0xc84651838b0026) (w 0x104c1948b9b1352 0x195c2cb83cd0b32 0x1e1a1c5c55b0b4a 0x13043cd87d711ba)) (q (w 0x195c2cc81ed0716 0x8c62d282310ab6 0x23412d898d0f51 0x16942ad857b11f2) (w 0x2c141fa408d801a 0x12f4270808d081e 0x195c19484130462 0xb52046c7c30062))))) (q (q (q (q (w 0x9744c683d1169a 0x1adc49a823184b6 0x2e6c00685a50ab6 0x1f1404b86c08653) (w 0xca620783288717 0x1adc194823111f1 0x2fa45cd855b0716 0x22aa118c00d0b4a)) (q (w 0x2f40f143298c6e 0x7c0068b4704fa 0x25c35b87c4817b 0x97434682d484fb) (w 0xf5c1f783f3126a 0x8542d2800d0ab6 0x2f411885990b2e 0x195c5f48b9b04fa))) (q (q (w 0x2f600685a50ab6 0x24d45b5825d0d19 0xba41f783f30902 0x16942ad8657125e) (w 0x131c3608e850642 0x3405e855d0b06 0x16942cc82150b2e 0xba2118c55b0cae)) (q (w 0x96c47c8935081e 0x9f62d2855b131a 0x9741e884810ca9 0xc841f7889f126a) (w 0x9f42ce829f0422 0x8c426386c11d0a 0x156c2ae86570b06 0x23400680bd0b4a)))) (q (q (q (w 0x1f12108c7c30062 0x8444af8097098e 0x342d2808d017a 0x1f72046c7c30062) (w 0x24443ee40bd898e 0xc6018808d017a 0x1f0c01881390285 0x240c254836a8063)) (q (w 0x195c196832b0ca2 0x16b462e820b067e 0x2f62d68d22811b 0xe2c04b8cdd0f95) (w 0x9c474c41398d82 0x4e47268309090e 0x12da09cc2a90d82 0x131c09c41438b5a))) (q (q (w 0x3174644833f052e 0x19241aa83ef0bde 0xa8c4c689030ca2 0x2f42d68031011a) (w 0x93c0218e2a817b 0x2ffc10580bd19ce 0xa8c4c689030ca2 0x43419f85ad011a)) (q (w 0x2634481865117fe 0x2342d6833f0546 0x25c6948784817b 0x24740a186c10716) (w 0x39947028e5d0046 0xe3464482a9022e 0x317404684a9021a 0x45e32b85ad067e)))))) (q (q (q (q (q (w 0xcfc08b8ce71c55 0x201c02785ad0416 0x82c05e885719a2 0x15aa05ec5ad067e) (w 0x2f43e1411796aa 0x4e650e82a0817b 0x50e239887f1575 0x50c60180e5047d)) (q (w 0x11cc265803104d2 0x39c0564143821e 0x20ec32b867d0f26 0x2b63e180bd0676) (w 0x1ecc073ca190f4d 0x1c32056c0bd015a 0xd04060421186f2 0xc405687890f86))) (q (q (w 0x3060db890a815b 0xbd2056c4c70159 0x19c44df42318652 0xd9419586e70ca2) (w 0xe8448a838d0ee6 0x195c0d38b4b0b2a 0x131c238800f042a 0xee420384110a06)) (q (w 0x131c15e899116de 0x166212ec3770a06 0xe5433889bf15d6 0x4741b288671c1e) (w 0x193c3298657042a 0x3ac3408e8c84d3 0x11c422a8269001e 0x1dcc0d38503098e)))) (q (q (q (w 0xddc12e891508ea 0x2f401880e70f3a 0x2cda056c0ad0f86 0x309428180ed10c6) (w 0x39e171833b098e 0x1f0c01880ad0f66 0xcec26c40ad817a 0x1cfc3e3425d85c6)) (q (w 0x3143d981730f32 0xf3c28080931076 0x2b43fb86b7098e 0x2b605e87c30062) (w 0x133404b81730f95 0x9c634a8a1684d3 0x1fdc1bb84c70f42 0x39c3f087b304d2))) (q (q (w 0x246441e84de81cf 0xb8c19d89b11226 0xc405680e684d3 0x13ea056c7c3017a) (w 0x1e045b780e78f56 0x12f413ec4730a1e 0x39c17589a4853f 0xddc13842a38f56)) (q (w 0x23c452e87e48553 0xb5404b8a7285ab 0xd043f982d58f66 0xba601887c30676) (w 0x1e1450c80970f21 0x1fcc01882e90f12 0x1f0c19d87b30682 0xc862b88e5685d3))))) (q (q (q (q (w 0xc8407a80c7025d 0x1704450844f033e 0x1cb2097cb1f09d6 0x31c09482270836) (w 0x67c08b81308643 0x4bc19085c11142 0x45e58f8b6909d6 0x1e640cf807f0f4a)) (q (w 0xc4174879d0efe 0x1ecc1a087f3017a 0x9f2097c7c30676 0x1e4424a86650f9a) (w 0xc43bf87891432 0x1ecc1a087f3017a 0x9f609787c30676 0x2b1c5b780d901cd))) (q (q (w 0x12f42398a1b09d2 0x1f0c3f9812f04fa 0x9f63608a26825f 0x39c007821510cd) (w 0x39c23d82a281cf 0x2dbc5c4877881cf 0x195c33e80e708e6 0xba600187b281cf)) (q (w 0x195c58280e704f9 0x12f409780ad0f86 0xc862e188f281cf 0x39e3e1812101cd) (w 0x39c3f9812505a9 0x293216ac03105de 0xaf40df810d0346 0xca604987851992)))) (q (q (q (w 0x1a40aa81af0ef5 0xaf4070822d00aa 0x6fc50c87910996 0x2f409780e70652) (w 0x1f0c16a87f30062 0x41c03a800e8653 0x6bc05081551666 0x1dca03ac0e10996)) (q (w 0x1f941bb807506d2 0xca43c487c70126 0x1f0c09780e705aa 0x1e62050c031017a) (w 0x28043b441078126 0x67c08b42d580ea 0x1e643e182d50efe 0x4bc07381070f4a))) (q (q (w 0xc4050879d0fe6 0x97400740a1817a 0x39e1718b3701b6 0x1f0c05082690f65) (w 0x3bc0608ef88143 0x1e1a060c79b01ce 0x30634780c10b76 0x1f1406080930fb5)) (q (w 0x25cc19082a28183 0x30606084bd08e6 0x1e6c0a186d90f89 0x1fcc3e980c10f66) (w 0x2b401880bd0f86 0x28643cd40e78142 0x2f43e180c10f66 0xc405087d30fe6))))))) (q (q (q (q (q (q (w 0xa7c3e24107815a 0x41c08bc7db012e 0x1fcc3e180c101ce 0x2f405680a10062) (w 0x1ecc50c81168183 0x1e6c06083410676 0x2b43f980a10fa6 0x28601880bd0f86)) (q (w 0x181446882a90e8d 0xc43e984bd198a 0x138a056c0a10b52 0x24ca05ec7d3037e) (w 0x1bc1fa82cf0136 0x21e0d28083010e 0x1b9c74082750165 0x2d2c10a8095137e))) (q (q (w 0x16fc0d28087001e 0x1244455847708ea 0xea431b80c51982 0x1d5c35082f909d2) (w 0x6fc17786571be6 0xddc2d480bd0ee2 0x1edc3e980930fee 0xc405687c50142)) (q (w 0x31459c40878436 0xbe427483a907ea 0x37cc3ab845908be 0x24c3fb8377010e) (w 0x2b43e280bd0ee2 0x1f4c0df821b0142 0xcfc55c40878062 0x2344868b4a815b)))) (q (q (q (w 0x2362d480ad1c62 0x21c3cd833f0416 0x1eda043c0a10f6e 0x26c448940ad9696) (w 0xcec17180ad1232 0x2b63db80870f66 0x195c46189cf10ed 0x1ecc05682e30676)) (q (w 0x5d2043c7b7010e 0x15b404340ad9226 0x21e05085a90cae 0x28205ecf010f85) (w 0x312435640c19592 0x96c54783e90aae 0x1f1c66a850f1d3a 0x25643d98031012e))) (q (q (w 0x2cfc1a080bd0b52 0x3043fb87c30142 0xbec17f8dc28183 0x4dc06380c900d6) (w 0x67c083c06b01cf 0x160c3cc87c719aa 0x1ecc05e80870062 0x2842d487c312b2)) (q (w 0x33240508b99097a 0x1c1208bc0a11732 0x32c02e86dd0ae2 0x6fc17c8d4b1b32) (w 0xddc35082db0c76 0x1e240bb84eb09da 0x2f41a0877f0062 0x25643d98b3f022e))))) (q (q (q (q (w 0x30405085a90f86 0x6fc083405d810e 0x160c3d387e70183 0x25643d980bd0062) (w 0x1f0c050819f0b52 0x2dba02ec08700ba 0x6fc07340bd90a2 0x41e035819f01cf)) (q (w 0x230a08bc2690f85 0x24143b7412f81da 0x5de4df800e8287 0x245c62e82a90f4d) (w 0x19f419d87b30c0a 0x1f9c3e185a90cae 0x856050805d0062 0x8543398bfb0141))) (q (q (w 0x39c3d9425d80ba 0x1f9c2c1806b022e 0x9743c9819f0062 0x19cc0464031810e) (w 0xc43d3820b042a 0xc63e180a100ba 0x1b0202ec9150ef9 0xb9c1b340878a06)) (q (w 0x1f7475b80ce811b 0xddc43e40a1818a 0x11f43d9803101cf 0x113c09c87d0822f) (w 0x45c3fb891700fe 0x59c3d98793033e 0x1e9c2d6847d12c6 0x195c06284890142)))) (q (q (q (w 0x26fc125407f8fba 0x3a6c1da800f041a 0x25c21886c10c32 0x11a4327847708ea) (w 0x1c246847d02ce 0x1e4c03f8ac70fa2 0xc432b85ad12c6 0x45e02a81348143)) (q (w 0xddc475813984a2 0x67c17780970fee 0x59e3c980fb0fba 0x24220bbc02702ed) (w 0x5dc126825104e6 0xc3418882e505ce 0x19cc0b387b3138a 0x16b44b180070062))) (q (q (w 0xddc47542158cae 0x45c125425d833e 0x1fdc12e831d03da 0x45e3d9809705ae) (w 0x28410a825d90c2 0x258c3c9819f01f6 0x1c32b87a70b5a 0x1fc56387d10062)) (q (w 0xc8c3c940a18fba 0xfdc74d8de0842b 0xacc3f988370b52 0xe3c1d38657057a) (w 0x106c1d181850722 0x532134c3770062 0x1fcc0d485a902ee 0x3c41b489470efa)))))) (q (q (q (q (q (w 0xddc265865704d2 0x53406e8eb084d3 0x1bc04d8b6681bb 0x3a5c1da802b07ea) (w 0x1df406e881d0276 0x16ec13481990342 0x193c23487b30fee 0x132c246847508ee)) (q (w 0x2b1c3e880a1042a 0x1be03f80310fba 0x10e44d682d312cd 0x328c0bb88890bfe) (w 0x245c2d280a9124a 0x1a3c73c80931032 0x193c23b847500de 0x195c10a84cb091a))) (q (q (w 0x1f441d480070062 0x86c3ee807f158e 0x312c246406f8142 0x912134c4cb068e) (w 0x9a410a42458a2a 0x2b1c3e880a100de 0x1c01887dd00fe 0x15545d4854c80df)) (q (w 0xeec3be81991856 0xdb41f08915074e 0x312c3c9830f00d6 0x9a4329864f08ea) (w 0xc41898657091a 0x11f43d382bd000e 0x1fe26389110fe6 0x2863d38d010061)))) (q (q (q (w 0x160405084b50fa1 0xbbc23e807f018a 0x1fe03784c70752 0x1f9c50c81730fed) (w 0xa840fe851d1946 0x1bc26389110fe6 0x286241807f0f66 0x9e20fec21b1081)) (q (w 0x156c2d289a91dde 0x86c05087d103fa 0x1fcc01883130cae 0x1ecc03784c71222) (w 0x24f43fb40a180fe 0x2843d385ad1dde 0xb5c0378657018a 0x286018807f0f66))) (q (q (w 0x153463585250c01 0x174134cc2b035a 0x5dc3c980fb1bc2 0x1fcc32b85ad12c6) (w 0x11a456387d10062 0x123423a84770c9e 0x1fdc03f87b306ee 0x131c48880a1079e)) (q (w 0x9e44d4417780de 0x5dc3d381fd0b4a 0x12341e787d10c9e 0x1fc3d980a1158e) (w 0x1bc26389110fe6 0x235a037c0310626 0x1bc27483a90b82 0x15ea03fc97f0fe6))))) (q (q (q (q (w 0x1c2ad80a90c26 0x67c4d540a18b52 0x262c3d983470f26 0x1a0c16440a98fce) (w 0x37a434d85cd0b96 0x67c428841906ee 0x258c23e87930f66 0x2843f380a90f4e)) (q (w 0x2e6433e87dd122e 0x195c30285a91222 0x1bc24284e90062 0x25fc34780868143) (w 0x1fa054c0a100de 0x2a45cd87e70142 0x122a037c06f090a 0x1e9a03fc473097a))) (q (q (w 0x3ec0cf800704ba 0x1f74018896d0f26 0x23443e8865712c2 0x67c07d82250b52) (w 0x25b43e887dd0f26 0x195c2d488d112c2 0x140c51e40a18062 0x1e4c52e87dd098e)) (q (w 0x86c0fe87b316be 0x3472054c7f30fce 0x6142768bb30e2e 0x1fdc0cf8b1f0836) (w 0x25c3ee80fb05ae 0x21844b087930f66 0x2a43d385ad12c6 0x7c3f380310cae)))) (q (q (q (w 0x2843f9800700de 0x3c27f83ac8143 0xc05780ef0fba 0x11cc18981250696) (w 0x13ea001c7a70fa2 0x1e4c06a80e5194e 0x289c03f85ad0006 0x11cc25e823f11a2)) (q (w 0xc432b80a10fa2 0xe003806f003e 0x8fc40984bd054d 0x1bc11f80eb00de) (w 0x2444043848a8143 0x21e03780030d6e 0x1662054c06f013d 0x1c410685ad04d2))) (q (q (w 0x245400787a70efa 0x28f407581fd06ee 0x2a43c985030926 0x21c327847708ea) (w 0x244435b87f30fee 0x1c037801f0cae 0x21e05087d10006 0x1c2d6847d022d)) (q (w 0xc407d819f024a 0x2843e880870fba 0x2be10a87a68153 0x21c3ee80310152) (w 0x2a609280a10fa2 0x16ec1a3898b0f65 0x2adc3d380930fee 0xc404380a90f26))))))))) (q (q (q (q (q (q (q (q (w 0x1c037801f0fce 0xc2043c0a10fa2 0x1f7405087d1015e 0x2a604384cb098e) (w 0x2be1728dff0271 0x3c475820d0491 0xc34504836d01b6 0x1b02057c0af0612)) (q (w 0x59c3d980af0582 0x1c037801f033e 0x1f7400186730cde 0x132c3c980fb098e) (w 0xc405087d1010e 0x2f455d40038152 0xfd4428858e803f 0x1be2e7869c8063))) (q (q (w 0x1a72043cdd3029d 0x502050c4ed0b8e 0x6436840a98512 0xbd438b8dd901fe) (w 0x226c18e8caf05e6 0x76c18f40af85ae 0x140406140bd8636 0x36e1bb821c8187)) (q (w 0x14a077c0450f45 0x270445b405388ea 0x21a08bc5c10d22 0x21e0d48b2b164a) (w 0x119a09cca510a75 0x506494816d0106 0x34020b3c9130f65 0xc740f787070f1e)))) (q (q (q (w 0x3a7a0b6c2d701f6 0x388434c41778e0a 0x21640b641db86f6 0x1e3c383416d85ae) (w 0x83616b885910fa 0x2f3210ac3450f65 0x140c238425d89e6 0x11ec08c84b284d3)) (q (w 0x9ce35b86768233 0x1eec3dc88cb1521 0x9e61c785ec84eb 0xa7e23c85271d45) (w 0x2722151cca30915 0x171c3fe42a787e2 0x143403f42c18b82 0xa9e27c82a68593))) (q (q (w 0x366a15bc0eb056d 0x32409942d381c2 0x11c1ec42d580c6 0x10cc04489330156) (w 0x2a8c1da85048157 0xbee0d288510106 0x1eca18ec4530a31 0x116c331431f90f2)) (q (w 0xca60708b908643 0x3b5a1a2c9230f65 0xb9c3d943478352 0xd561a08b1c85cf) (w 0xe9c14587d908fd 0x13ac29c43658746 0x2b607680ac86cf 0xe9c45582651bd5))))) (q (q (q (q (w 0xf92076c375045e 0x1eca117c61b0892 0x73c3d9436b8706 0xc2618487b2839f) (w 0x1eca186c30d0f65 0xcec3d9430b8616 0xc3e18787b28677 0x1eca188c3110f65)) (q (w 0x35c3d940e981d2 0x34e06987b281af 0x1eca071c0e30f65 0xd0c3d943038606) (w 0x7560ea87b28687 0x1eca19bc3370f65 0xb8c3d943398672 0xb9617287b285c7))) (q (q (w 0xd4a1bec37d0f65 0xbbc1a5435385de 0xd3e177834e8697 0x78a1a6c2ef0699) (w 0x20843d941e385de 0xe2e49087b28707 0x1eca1cac8c30f65 0x25643d943ad9216)) (q (w 0xf464e387b2879b 0x1eca1ebc91d0f65 0x27143d943d99146 0xfc652d87b287d3) (w 0x1eca1f9ca3f0f65 0x1b943d943f79422 0x104653c87b2880f 0x1eca209ca6d0f65)))) (q (q (q (w 0x2b9c3d9400b8016 0x10c64f587b28853 0x1eca21ccb710f65 0x2d8c3d9445596f6) (w 0x117e45c87b288b7 0x1eca232c8430f65 0x2c943d9447d98aa 0xcce19987b288ff)) (q (w 0x1eca240c8770f65 0x20ac3d9448399e2 0x37e06f87b2890b 0x1cda243cb750f65) (w 0xe4c3d9448985de 0x25e17780968727 0x1eca20bc4170f65 0xbbc217400d801a))) (q (q (w 0xe161c287b2885f 0x1eca216c2ef0859 0xe1c3d944a58a9e 0x12a62b087b2870f) (w 0x1eca259cacd0f65 0x312c3d944b58ad2 0x130668b87b2896f 0x1eca266c51b0f65)) (q (w 0x19a43d9412f825e 0xbbe177866a89b3 0x1eca26fc63f0f65 0x189c3d9408d811a) (w 0x12ae25587b289c3 0x1eca043c0870f65 0x2b43d944e594b2 0x13ce0dc82f8815b)))))) (q (q (q (q (q (w 0x34ca27cccc10afd 0x102433f44fb8192 0xdf418744098cee 0x11cc15144ff85ca) (w 0xfa42be45058976 0x2ee26480ba8a37 0x2512108c3710421 0x55c00740e581ca)) (q (w 0xc662dc83188a77 0x13463ed84d10f9d 0xc622a7c6470619 0x192c209431983ea) (w 0x35e40a8850f155a 0x158620185d08aaf 0x15a61bb869b1156 0x15b60cb854f0955))) (q (q (w 0x15c62b686451569 0x380a2bcc4771575 0x27fc0aa458184f2 0x1656595858f9a06) (w 0x165e14882931135 0x15822ccc2e712a5 0x9546ac8d73037e 0x18ec53a875c8ac3)) (q (w 0xbe417a81b9037a 0x11d623a83f48b37 0x8c2027c04f00a1 0x16fc27c405186ee) (w 0xf1c4bb849c8b3b 0x2f0a1e3c5170be2 0x115a24ec4730976 0x84458344578366)))) (q (q (q (w 0xf841d485928b4b 0x16a60a683bb00aa 0x198419c8115025d 0x16b62868ade825f) (w 0x16e648f85130a95 0x13922ddc3bb1705 0x196c26645c38a06 0x173e1b785e6899b)) (q (w 0x176604180e902e9 0x198423d811b0971 0x226c01e881a8237 0x17b631b8c3888f7) (w 0x17fe35c8d790d65 0x1222300c5251db5 0x38f43c944899946 0x27ec06180c50332))) (q (q (w 0x131c1a484090b6a 0x1fd428086b71d92 0x2e430b44098fa2 0x32aa002c2d7000a) (w 0x142e285831708da 0x102430ac0210fa1 0x1abc2068b0c8813 0x1f42206c50113ea)) (q (w 0x1242049c4090126 0x3ac17d440988ea 0x11d63618bf885f7 0x1e9a30bc15118f6) (w 0x28a466744838906 0xb6416d81bd0b36 0x6f617a82f90c76 0x3de07980f70d89))))) (q (q (q (q (w 0xd1201fc03f1485 0x1e121a2c4311c56 0xdb44b481ad0286 0x50e35c8501106a) (w 0x1dbc5fc86010911 0x192432586870336 0x18b44b28b170f0a 0x12262eb86b90a02)) (q (w 0x2524062827f18c9 0x2c5c3d387850d0e 0x1ae4280862d12ca 0x50c3d3427f8912) (w 0x175c237827f0c5a 0x94612887a68287 0xc3211cc2390f4d 0x1e9a069c0d305ce))) (q (q (w 0x1cc3d3427f9cc6 0xc0848b2880e7 0x38405d446f898a 0x93612687a68177) (w 0x203a054c0a91135 0x206c23d84898032 0xcb410181668b37 0x300230cc33705c6)) (q (w 0x186e19c86eb0992 0xb8c35283d71c09 0x153c19980de87af 0x664071814b004a) (w 0x3a012c10d0672 0x52c26c83d71b46 0x434012833901c2 0x1c26040258332)))) (q (q (q (w 0x250408e8b2281c7 0x2554248854f072e 0xb8c28181510852 0xc143d343338c8a) (w 0xe5c0db8619065a 0x544214830d0616 0xccc01282e30f26 0x946ef8792860b)) (q (w 0x943c94305860a 0x14242ef85fe8617 0x5441c285568667 0xcce0cc82e30666) (w 0xfd476885e106c1 0x51c4de8b7f041e 0x4742848d7902a2 0x14ea107c5571c0a))) (q (q (w 0xe1c208816f0052 0x83c2848d790902 0xa435c8bf88053 0xcdc01281990666) (w 0xc02012c3050676 0x35c0b740298a46 0x2540c6420f82ae 0xc060a8816e831b)) (q (w 0x3c08e828107e9 0x56c0a881750116 0x47610785d90602 0x3814044815102e9) (w 0x147c0bc411d823a 0x58404c848f0a4a 0x11841b581671c0a 0x64c193818e8133))))))) (q (q (q (q (q (q (w 0x264281811c82c3 0x23c05640998332 0x1df2047c3971c0a 0x266185819b0132) (w 0x1fcc3f38b590fd9 0x12441d48ca30fee 0x2c414a83350c8a 0x2b40be81891c1e)) (q (w 0xfd40458507011e 0x5441718551086a 0x1af40cc85030c02 0x264182833b004a) (w 0x147c04a8160811f 0x5041fa800f02b6 0x2554300808f08ba 0x1af40cc850302a2))) (q (q (w 0x94182833b0132 0x1f74185819b0efa 0x1ed2012c30b033e 0x114c1b3408f8042) (w 0x2b6062817e8133 0xa7a058c4c704b9 0x14a45d2411d8d16 0x5860d78b448283)) (q (w 0x7aa018c0eb0061 0x6b4300417987de 0x1d61a0807482fb 0x3720bfc65b06a9) (w 0x171c3034189835e 0x7ae2ac885e8327 0x1e9a107c68f13dd 0x16d43d3425d8692)))) (q (q (q (w 0xa7e16587a6852b 0x1e9a165c2cd0f4d 0x73c3d341d183a2 0xb362d987a6839f) (w 0x1e9a180c5b10f4d 0x16ac3d343058b4e 0xc9e19f87a68617 0x1e9a168c2d10f4d)) (q (w 0xb143d342c7858e 0x1ee03d87a6858b 0x1e9a03cc0790f4d 0x1c43d3407780ee) (w 0x7560ea87a680e3 0x1e9a199c33d0f4d 0x80c3d34337866e 0x81610287a68407))) (q (q (w 0x1e9a103c2070f4d 0x74c3d3420b8416 0x7660ec87a683a7 0x1e9a104c2090f4d) (w 0x8543d343398686 0x92612487a6842b 0x1e9a123c2470f4d 0x92c3d3424f849e)) (q (w 0x86610d82188497 0x78a0f3c21b03cd 0x86c1a841e38436 0xcfe10d85b6867b) (w 0xd4a03ec21b00f9 0x86c1a543418436 0x86e10d834c8687 0x15f215fc605057d))))) (q (q (q (q (w 0x229c17c43498472 0x36cc6cc434b9be6 0xbe431e82db0036 0x4940df86a10eae) (w 0x37a44538050869b 0xd2c0db857f0b7e 0xd461bb893a8697 0x1d7a037c4ed00dd)) (q (w 0x1db4100846b1b52 0x2782100cc910782 0x20c1a9c2d10366 0x82c185824a86ab) (w 0x2d021b5c2d106c3 0x1dc05a43878bb6 0x370a1cbc085053e 0x82400743d79b66))) (q (q (w 0x196c771832b12a2 0x1c8400843ef864e 0x20fc2c288e48823 0x1f222ec63901f6) (w 0x83c27c40238046 0x34f453b83a90fce 0x1c3f983c10936 0x83e00c81ca80fb)) (q (w 0xdcc16c8d5905ea 0x7fa26cc6ef0e06 0x198423989871712 0x349c01e8dc283ff) (w 0x32340c1813305b6 0x60e4a6806b037e 0x1f8a16dc36d0621 0x124a27cc5c70e52)))) (q (q (q (w 0x7fa28fc50d0766 0x5fc00741ff822a 0x9420bfc65308ee 0x31408b453b85a2) (w 0x76449c455190fa 0x164a2abc3050ab6 0xecc164457f876e 0xedc1e84427884e)) (q (w 0x1bac2b8867e8b0b 0xe0a255c1970956 0x11cc59343838d56 0x164e02389868ae3) (w 0x164a2d0c0270b41 0x8e418640438086 0x164e19c800b05ce 0x93a2d3c07902a9))) (q (q (w 0x7361958331039a 0x117a127c3fb1951 0x2a46f7432b8472 0x11ec1d08a4515fa) (w 0x2a61c882d7043a 0x127a10ec3730bcd 0x18221fdc4a10842 0x32a2210c1df13a6)) (q (w 0xc54285445f9846 0x11ee0388ae8862b 0x9220e6c1cd0499 0x14ea14bc32d052e) (w 0x7142b3432d80ee 0x73c12844a18b9a 0x73e102804504c2 0x142e651850d1545)))))) (q (q (q (q (q (w 0x143618582071c71 0x2832034c06902d5 0xd7c100416b8a42 0x10ac57988fd07c6) (w 0x9222b3c5590782 0x7941fa41cf839e 0x11ac27d8b5683cb 0x38fa2d5c7f90c7a)) (q (w 0x74c1c345b1895e 0xe1e03c800e83a7 0xbae175807380e6 0x12a22d9c6d11d81) (w 0x48e19b82090246 0x367a254cedd07d9 0x291c2d9426784ce 0x72c37887508b67))) (q (q (w 0x16de3ec861c8b6b 0x943c145cd95fa 0x13546d545d9833e 0x94226ac2d7149e) (w 0x13fc16381cf070e 0x34c18080e101be 0x1362128c2390672 0xb0c38887091472)) (q (w 0x236407680990516 0x2660cf837711aa 0x37642c08d630d45 0xddc07683a3071e) (w 0x16d42b44387932a 0x16d604d83f48ad3 0x336a2efc1430125 0xae46a745e78522)))) (q (q (q (w 0x39a463a887d071e 0x67c00a8e1905ae 0x87454c80508573 0x1a142b48d588bff) (w 0x11342ff80c904b2 0xa2c26c87110586 0x67c0768c750746 0x14c461c42c386ee)) (q (w 0x172c6f444d981da 0x19b426c867a8ad3 0x39c4ca801905ae 0xa14205846289b3) (w 0xa1604480b5060e 0x4160aa810500e5 0x2d20aac2e50611 0x2d60d28089053e))) (q (q (w 0x26bc54e85ef04bd 0x9e436e425f8896 0xb9600c80cb0b36 0x356410e85c1041d) (w 0xac437a870d1b7a 0x67c63a856b01da 0x1417242b186ee 0x1b2a205c1c50613)) (q (w 0x2f6a225c6fb1c3e 0x2cf41d145cb881e 0xa7410c43a5874a 0x3a44f1830e8433) (w 0xd1e0878346853b 0x11041f18423179d 0x1bb4659442380d6 0x3de39280f70252))))) (q (q (q (q (w 0x862210c60d0841 0x93c24f40498092 0x1a0c45d860b0d3a 0xde447485c90c6a) (w 0xc5c6c14219857a 0xc766d2831c849f 0x1860308dc11941 0xc741cd806b1475)) (q (w 0xe3c15e81f30a86 0x3ec10c8dd90e66 0x8ac01d86d083e7 0x8646ec81f3195e) (w 0x2f415e806101f6 0x3ec15e821900c2 0x46e087608077 0xde4012894680c3))) (q (q (w 0x9e465a41f386ba 0x9e616b88588433 0xe441c783770419 0x1ca428b8444841b) (w 0x3764383824f048a 0x2e5c22683710722 0x6843d882bb06d2 0xc762cd8994849f)) (q (w 0xb5c57e85b716e5 0x19c6b64445833e 0x2bbc1d484068a87 0x199c27484eb05da) (w 0xc7618e80e6880f 0x16de0388077001d 0x7fa2e4c71f0ff9 0x1d720ffc4bf0666)))) (q (q (q (w 0x22c23d45ef9be2 0xbee17d83f5001e 0x5443e836f0889 0x9946ec4445833e) (w 0x8e4180824a8bff 0x181e0d282fa8c03 0x3b320ecc1d907b9 0x49c40d4609833a)) (q (w 0x364551460b91a6 0xf4c487800f0752 0x11cc3d584b90776 0x4e609c853c81b3) (w 0xc264ca830901cd 0xb821e9ca2d11c9 0x136c6b9453d81d6 0x83406d425584aa))) (q (q (w 0x1ac69c8948841b 0x1b446ec83a48c1b 0x89429a82b301e6 0xb5c27d819f0c1a) (w 0xace055822081e7 0x1c821d2c33d090d 0x19941d245358dc6 0x12fc3758b908c1b)) (q (w 0xe41f0461988e6 0x2f842da80b28073 0x2f8468a80b3834a 0x55c03945b585a2) (w 0x14a412041918322 0x17842f188bd07ea 0x2f3c36386248bc3 0x17942948eaa8bc7)))))))) (q (q (q (q (q (q (q (w 0x69409084590136 0x5660ac84368c4f 0x15421bc1a50b69 0x181a2dac1370efa) (w 0x181e4aa82d10c4e 0x1fd435a829511a1 0x33a456182a08c5b 0x1fd43168bbf0fe6)) (q (w 0x8246e3462d89d2 0xa54662463180e2 0x18fe182857a8c6f 0x289c193887d04e9) (w 0x14a429386c11946 0xea415080030a5a 0xddc56380c500fe 0xd6413e427589d2))) (q (q (w 0x144c13a87f111ea 0x18b429684e90542 0x39c3e142758fea 0x2b1c4b980c5064e) (w 0x1fd413a84e9052a 0x181448b88d08c5b 0x1fd413a862d052a 0x1fd43708ac684eb)) (q (w 0x1e2a316c4e904ea 0x14a4026464b81c2 0x192c4608233009b 0xa8403f8ac70752) (w 0x13a43fa862d0006 0x584007407f84ea 0x257c3dc41618216 0x1f72119c003067e)))) (q (q (q (w 0x148c3ee417382e6 0x1fc27482758542 0x3c016828480ff 0x5c423d81570b6e) (w 0xe2412d81a50a92 0x902016c089053e 0x69423c85270566 0x15140398b2e82e3)) (q (w 0x2dbc5bb80d5001e 0x196423982a1158e 0x1fd2142c25d098a 0x2dbc0a2407f80fe) (w 0x2ac08d85b6828b 0x2ae120829f016a 0xc8427a816b07e9 0xdec27940b58d72))) (q (q (w 0xefc1e286de8237 0xa8600e83b082d7 0xbda159c65d1755 0xa861d882a10192) (w 0xc8628e85210a09 0x19040c784330971 0xe2623c84e702b6 0x212a1d8c07f1435)) (q (w 0xbec1dfc2c5117e 0x22f401682410a52 0x181a016c1a50a1e 0x142c1fa4479917a) (w 0x194c0248bf48973 0x902024c4330442 0xc8405a44338a46 0xa8a05ac4bb0a02))))) (q (q (q (q (w 0x11cc5c48b0511ce 0x12602481948547 0x53c06ac0d500e5 0x484024415382a6) (w 0x65625e87f48093 0x1fca279c2cd0ced 0x2c7c3f343b18762 0xec61d8879289eb)) (q (w 0x3a075c0eb0afd 0x13408c81418282 0xb2616483f48a0b 0x196416682730fb9) (w 0x30ac2a9417382e6 0x6540b987f484e7 0x148c26b41738762 0x13d432c84f30d82))) (q (q (w 0x6540b987f30fee 0x9fa0b9c7f500fe 0xb7c2bf44d7864e 0x109c5d38119001e) (w 0x4663fa81950cb2 0x1ac3eb8bd30fa5 0x109c6ba8342884f 0x196408c833f0cfa)) (q (w 0xc0b983b1032a 0x2ef208cc7930fea 0x1fd408c84c508e6 0x1fd408c825d04fa) (w 0x151c5d3858e82e7 0x19644ba82850a7e 0x11bc039825d098a 0x5ce08c87f502e6)))) (q (q (q (w 0x65600781131711 0x2e4213ec0030fd9 0x8dc5c483f517ca 0x131432c8091021e) (w 0xa8c360428588e6 0x4544af8d3b067e 0x131432c82850f86 0x4640b9876b0006)) (q (w 0x7d446741198fea 0xd443fb41738fce 0x14c2828ca2850b 0xa14062823f0afe) (w 0x12f431b84bd0cb2 0x2e2402682c88547 0xd0c0908b6d160a 0x196423984bd12e6))) (q (q (w 0xb3c20242c98b5e 0xa8a1d8c52702e2 0x394c3be42a38592 0x15c455e80f10593) (w 0xac00485a110a2 0x31411f8ac71576 0x11cc25e8637050a 0x1e4c15186590006)) (q (w 0x7c3698b888013 0x11cc25e8949018a 0x46400482a30cb2 0x260cf807f0fea) (w 0x1f743fa850304e9 0x2e2443640098012 0x260048792803f 0x11cc5c4832907e9)))))) (q (q (q (q (q (w 0x8dc08784c50cb2 0x3842004c7f50012 0x1754679407f87fe 0x62c09841198a62) (w 0x8fe2ad863e846f 0xf8c1f6805b046d 0xf040cf81850836 0x89c0c58ef0846f)) (q (w 0x61428b8cf307da 0xd6c0734275833e 0xddc22985190e86 0x199c13a42858792) (w 0xca61058e808547 0x183c16085f11169 0xea472d42c18c22 0x52e039814a884f))) (q (q (w 0x82c19882eb0399 0x736199865f0616 0x4340d189550295 0x118a175c0e10666) (w 0x7441838033076a 0xce14f8397010a 0x13e2042c2430179 0x145428b88bb03be)) (q (w 0x2f61bb82bd089e 0x1ca0c8c1910299 0x35475941d184d2 0x132419981ab1802) (w 0x21cc134818881ab 0x27c26481b1005e 0x132c2ca402f81c2 0x1df40d4807b04ba)))) (q (q (q (w 0x196c26b407b8f26 0x6a6039861e8313 0xb3472282c50495 0x19d449588188487) (w 0xefc123824b0a1e 0x24ac2a443978a1e 0x3ec0cf850f058a 0x91c338824a876b)) (q (w 0x19c3be8397076a 0xf8c0f6800700aa 0xf040cf80fb1262 0x1fd400487d104fa) (w 0xf8a125c7c3089e 0x156422783c10856 0xe5e00487d10626 0x80c10482df0a91))) (q (q (w 0x154033824d0efa 0x1f9c16683e30a1e 0x92c1938007072e 0x243e8827d0782) (w 0x1fdc3ee844f0fea 0x132c06881a88413 0x143c3c980cf04ba 0x97407081a881a3)) (q (w 0x144c44c807a8353 0x8243ee87f501a2 0x68c082815280f7 0xd6407084cb01a3) (w 0x1fd4104807b0f22 0x1f44630827c80f7 0x1f7403d87f50012 0x8260d189f0820b))))) (q (q (q (q (w 0x5fa125c27d0fe9 0x1f0c2658bbd01ca 0x1fd43c980cf03fa 0x5fe68480e58a1e) (w 0x36643688dc50bdd 0x3f466e80650be6 0xd6615e80ff1a0a 0x1f44125817f01ca)) (q (w 0x2408287dd00f6 0x342410487c081cb 0xc3f584cb01c2 0xd642e987c082ff) (w 0xc3f5817f01e2 0x1f74072879101c2 0x1fd43e8807b020a 0x34203dc7f30012))) (q (q (w 0x59406140e584ba 0x16dc12140c3881a 0x14444c884670aee 0x191437e8c6f0aaa) (w 0x13cc0b282050c82 0x142406183811d86 0xb7c26387810d6e 0xf6c4ee40c3879e)) (q (w 0x131c35b85090702 0xd0c32d8eef067e 0x3b241e780c301c2 0x1fd403d87f70006) (w 0x30e00487d080f7 0x8dc07a80f904e9 0x67c03d844f16d2 0x67c44a80c30496)))) (q (q (q (w 0x2ecc2f887ae820b 0x1f720b2c3c1050a 0x1bc3834105820a 0x32406386cb04ea) (w 0x38f404e8afd1552 0x1be0cf837705ae 0x5fe07a80f90545 0x22ea082c1050fe5)) (q (w 0x5fc05342378b8e 0x13b472a417f833e 0x2fbc29c85dd026a 0x1ac0bf819f06ce) (w 0x192c26580e482ff 0x1c72072c0030f16 0x12c3fa42438782 0x14c46f44275820a))) (q (q (w 0x28412142858b82 0x311a121c44f06ee 0x12a4245868505b2 0x21ec1d383a909d2) (w 0xddc050855914ce 0x145c28a8243050a 0x1e4c06780d08487 0x39413a824281a3)) (q (w 0x243e887dd0fea 0x1b2121c07b020a 0xf8c39080170db6 0x3c01a890f0ffa) (w 0x11c422787891b12 0x1b6238888b0352 0x299c1d4879f0915 0x13a4276806d0ab2))))))) (q (q (q (q (w 0xddc0728da10782 0x1f7403d87d10fea 0x9d41218009020a 0x34612e80d080db) (w 0xf0422782370e39 0x113c16040e59432 0x35546d084ed0782 0x39615e844f01ca)) (q (w 0x1e2c10480bd0f75 0xe3c29b40bd8006 0x1d43dd80db1176 0x2f444c8d550eea) (w 0x113c28f83f50832 0x1e2c32587df00a6 0x1f4203aca190006 0x1d403d800901ca))) (q (q (w 0x1fd403d87d104ea 0x41400487dd00da 0x14b40b2406d8fe6 0x3ec1e084a304fa) (w 0x1fd403680c304fa 0x6243f3407580f6 0x30ac02e40bd8f86 0x1762b283a90162)) (q (w 0x2d2c318897b0ef9 0x14941ea8031001e 0x9a400180090e96 0x196c4ba8545098e) (w 0x13dc3fa87c3064e 0x17042ac83c100ba 0xddc061827d017a 0x1fd403684c700ea)))) (q (q (q (w 0x97405d405d80f6 0x1b43fa805d0f26 0xb7411a86e680bb 0xfd4651808b0222) (w 0x18941ce838d1856 0x115c5a5800f012a 0x69c0fe877d1b12 0x196c2818377122a)) (q (w 0xc26382690f86 0x1b403d80750186 0x78a03ac7f500ba 0x31bc338857b131e) (w 0x193c0298d891946 0x2c62638503091a 0x10b405881730fbd 0x3840d8809f0176))) (q (w 0x2864281868f0f26 0x10b405840bd8006 0x6c404f80bb0466 0x2f43c9850301c2) (w 0x1a3c02e80751432 0x1fcc03687f500f6 0xbb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,30829637780736124196659219),(3,165),(4,14429388853),(5,125358822285364),(6,127008962437172),(8,1459221259547115524),(9,9076811514592278274198),(10,247727118711201797),(15,74356981659611562715037844),(16,16979533911),(17,684629066171596841),(18,12281348129),(20,1139543211977138321),(22,5192923328738520317546902645252136),(23,123707340300433),(24,119861264629893),(25,4868332954305946075159262550597672),(28,38487470694407),(29,37783101259511216742932505),(31,3173159765939943784452),(33,1108004270018470023),(36,69521425950588290358050857),(37,16711884824),(38,125909048418501),(39,9076694405056833142919),(40,68726724927508),(41,14698610836),(43,18610956659194675678103867431114129412),(44,391835709247488007),(46,16107110453),(48,18135842865289324667412485),(52,56628540153873),(55,309516143240296385522730180633),(56,79723788034088),(57,84122438541352),(59,79723788017704),(60,84121834528808),(62,326707629259537014729972502300238807244822),(63,6241755144),(64,1071984270166769830),(66,119989097609474187471429636),(67,7969822186296535294004),(70,103365100068916),(71,1139528365683712054),(72,972892978501099573),(73,1139536065151549495),(75,1139537709519003701),(76,2535578530158677593904696139128848),(78,30238717452295),(79,15101100185),(80,563012082338471996),(81,29140346839060),(82,463923544016216089),(83,53329065615382),(84,391846156621488175),(85,569519521387300339406446141480),(86,139102315380757),(87,3726634149045950914598),(89,8892312542607792283784),(90,1139543212245655767),(93,15101001881),(95,1031448024223162516),(96,30831334885699452972302361),(97,8053768245),(102,596759340739570269703627743372),(103,1220632),(104,1121515064739037208),(105,828752501658509364),(106,123707340300328),(107,10000425012),(108,4990044757899961294356912668549217),(109,562984041973194793),(110,65287897906426778783727761),(111,828757999954894900),(113,12282175540),(115,68723168157716),(116,10000310324),(117,125908578656389),(118,68723033874464),(119,74357719596926305678991495),(121,436879403981807641),(123,247604632505741808273891450901),(128,3468379712220525805572),(129,68725651120160),(131,30831335079354787510427673),(133,828746454008995975),(139,7969660041314437996604),(140,240189083041065873434006962194),(141,562979093499682836),(142,120960977658043),(145,968374534258720808),(151,118209782161460),(156,4575229423429523963936),(160,972895730904744068),(161,9335137994716412035158),(162,8523395682131865428178),(163,120409141018772),(165,55616491349509745386078248),(168,1220660),(169,7969822190145161576488),(170,846779546632224820),(172,932349589020999830),(175,68916446482411162749247630),(176,6789090952341408071825),(177,132506252427473),(179,12685000756),(181,31133160611322576867893269),(182,37782141857665005685907481),(184,8486488680434570231953),(187,3689754181594427990020),(188,1085494519159013581),(189,7674638251220450508936),(190,1153045214430617745),(191,4612122915423555756057),(193,30527369432344319551021076),(194,563003285842878496),(197,1842001386330562566),(198,7010483408622471749767),(200,549710666447451440103361249320),(201,11954053171846933168177),(202,609131789255712106652380577924),(203,136901614051380),(218,118761349914717),(222,34155954703637576006574100),(224,9445746396616225120416),(230,8892371075657509290024),(231,574460400068223070638363279400),(232,1013428673682939944),(233,1085494519158644776),(234,90718635196456),(235,1040450275608289415),(236,1031404038388752424),(237,563017027187785773),(238,37782510945688110338900000),(239,563012081197359145),(240,47832447131655),(242,77380144799409572608065696),(243,1026915284114505769),(244,1085494519158989007),(245,463926289104052231),(249,824227458869207081),(255,8486470652292165214248),(256,277329702366414417221617131524),(257,100617059360808),(258,96218475716648),(259,127005338427432),(261,127005875298344),(262,562980193548181529),(263,10773348923201055662101),(264,224858516987950),(266,136901613223976),(267,24741763383321),(268,30225470027845586531950596),(269,1116994424627699753),(270,68723436593172),(272,999917328870719671),(273,125358352932996),(274,22542136057878),(275,218254735982601),(279,563017031214538760),(280,563009331076177940),(284,125905154768936),(285,136904097587398),(286,463924641380319239),(287,1062976521021718568),(288,999917327058567313),(290,53332421566486),(291,6789194543930004275240),(292,8560118009300832780328),(293,983142),(294,8560118003803140194344),(295,4612122915423689973777),(296,1085493414545752104),(297,84122438606985),(298,309518863434048459936100737077),(300,283758665985802284),(303,4990044740971051703062691240845344),(307,62127776178221),(308,15101264019),(310,490925348289355796),(311,123705327009928),(312,7969556445325311778857),(313,77379554490088415019925649),(316,562980193548214313),(319,9187586560124268249128),(320,1013423728363749521),(321,138554371768461),(326,56629546836000),(330,136905372803112),(331,4990047223805073543605530114949160),(332,1108009218291196102),(334,8117414167029421744180),(335,97318390079528),(336,97926681079911213450018841),(337,2535541389539278354791379316654086),(338,136904768167990),(339,1153060608935755995),(340,972846245767192617),(342,1783487578738401321),(343,120407261872268),(344,37783101264014816236077081),(345,1040453574143393927),(346,53327991848977),(347,120960709140613),(348,34155954870274611248275481),(351,1117018609252900881),(353,309518863434079971937809137689),(354,97318524297256),(355,132503030849576),(356,9663881238),(357,132503030833192),(358,136904835899432),(360,132503030603816),(361,968375085693083798),(362,29138736037893),(365,828752501322260532),(366,7674638256168252833927),(367,1220742),(368,1031445275376517253),(369,12282388532),(370,16624685572751690544881682),(371,12013690932),(372,8412152194057900466201),(373,12282175528),(374,427891448395448396),(375,5030572426814613989120105539313717),(381,539806844492081366047640395816),(382,9076798001593970188423),(383,21442624430087),(384,132506789388328),(385,103916265185332),(386,128108608659496),(387,7637744768020833730696),(388,37782695246475317974728728),(389,132506789404712),(390,828760198978109492),(391,846774597487591476),(392,846777896022474804),(394,31133049872302542757879812),(396,463909248687333417),(398,562984041973194776),(399,15101255732),(400,1031448024693047511),(401,436896996302069785),(402,4132570621552836050990),(403,136901614297128),(404,72846340961463739788476456),(405,8449437548705657290792),(406,72846340749784110129520680),(409,101717107744808),(411,101717106917416),(412,101715093651496),(413,136901614297140),(414,1116994424628510761),(415,1080992019110461481),(416,1116994422614433833),(418,1121500773101895732),(419,7969961797884983779461),(420,8560320698773867495464),(421,69219342047122519245684789),(422,5645158597950269988905),(423,1116994424628510773),(424,68725651185684),(425,8892344033168151609384),(426,8892344033167883149352),(429,1769943792292634630),(430,563012079385419817),(431,56630687965263),(432,72846303851798961427906600),(433,309517654360668408464068411462),(434,27203708975711215706963988),(436,53330340814865),(437,72846303851792363083071528),(446,12685107252),(447,1139547610292166804),(448,1139547610292166844),(449,77682818935634202425761844),(450,9335083923479846879284),(451,309516141690580706306711240708),(452,69521536662593875073040534),(453,1121499673590530100),(457,1044961019980455988),(458,9076626847211917049908),(463,9076883578784258318534),(466,9335169494070380101673),(470,1121496923536261172),(472,72846267120461842346066065),(483,508963389251969103),(484,463918594066161671),(485,90712930852889),(486,1153058409375260724),(488,118210654576692),(489,14646962521644497838084),(491,2069021205924277774537687931355140),(492,139100905914420),(494,1031414484353220741),(500,1022418281489924148),(501,1080917241580822553),(502,224306412503116),(503,75567051060247575357587496),(504,139102718148660),(505,14429610036),(507,8117540254073347932212),(509,47834259382294),(514,999899734134145169),(515,532351999403672718765648674848),(516,990905181410984084),(517,252570295420543406347099766805),(520,1837523628246237188),(521,8412706204990915739700),(522,277332119812184740061650296850),(523,9187505484881386831924),(525,53332153065494),(526,29139474259987),(528,2535581007550097924652413114195976),(529,62127708905497),(531,1112516666678607941),(532,101167016558644),(534,76171182140351087295758389),(535,623988277988702335302102024245),(536,1121500773101920308),(537,1013428125940678801),(538,140752589643984),(539,1085487366695616552),(540,7268863942936511954996),(541,68722496839697),(545,508960090381541455),(546,3800466158588149309460),(549,119989651124386389173518340),(550,563003284902903825),(553,68725852823612),(554,1013430876531531828),(557,1031425481684066356),(558,3800475183379724541977),(559,309521886228239873370038583366),(562,120960708714548),(570,1139547061274542132),(572,9335137987017011503144),(573,6493974569610130808872),(574,1121523861571182644),(575,65288783381669163299807284),(576,10000318516),(577,1031427681042202664),(578,1112492474402766900),(579,16980049972),(580,166646381895917574),(583,72846082454832482526281868),(587,1112515566226948150),(589,463918594938707993),(590,15101255828),(592,563005485335617581),(594,123709756219444),(595,56629546967087),(596,4169369527510876241969),(597,1153058408301273140),(598,936832844864536709),(599,1153045214363582624),(600,999917878962077846),(601,1130504672546816052),(602,139102650925108),(603,950360687451996212),(604,1031444175865364628),(608,100616321048628),(609,123709488152729),(614,1121523865061089332),(616,1134975282261442614),(618,37480316388769602887671861),(620,309515236545895628161509818392),(621,33853944789827131569438764),(623,70126147123818736689381428),(624,1085494519158644788),(625,2751758353),(626,120960776290356),(627,137454054760658),(632,463909248217456662),(637,238718270792998917),(638,139104060399804),(639,102815344263220),(643,1013422626436186257),(646,9076883578784056729640),(653,70126147029240944149037108),(655,125908578574484),(666,2662677),(669,72846340749784110129545256),(670,125908847091845),(672,2213857015963320467462),(673,277313379838514095941587451913),(677,609133602644441458769033109512),(679,1112490274037334068),(680,65286606454170690079088693),(683,127008962027560),(687,37782953708079925550268453),(688,110016861775403971802210345),(691,37783064397555965444407321),(692,563005484933161013),(693,15053106176229332672544),(694,77380439906752664272273460),(695,68726255362056),(696,9076834030941080043654),(697,391843406902722585),(700,1026939472229589124),(704,30225470027841188217004036),(706,1031442522436575284),(708,56631627210784),(712,132503634845841),(713,7969682571959239868456),(715,61026586763311),(716,82473305399348),(717,2287643992259031138325),(718,8449599685440142737517),(719,68726255394893),(722,15089999627539622133777),(723,65288783381669163501133864),(724,65289927255445967587164308),(725,255044061059634071796221026329),(726,923341288442593425),(728,9445746398265492471968),(729,279793189258080525361575149572),(730,72845823592359124099301392),(731,80274080735272),(732,4990005140187388196233125818408968),(733,13355786308),(734,391843407506776071),(737,123709555359796),(738,1080917240439971865),(740,1824012830035771462),(741,1135039063399112893),(742,17114986961677228093841365221622579204),(743,3959857172),(748,684600473298567201),(750,53332153065504),(751,9335137992516649533495),(752,9335119980317231210641),(753,309519164927489472261253333033),(754,8892267487368991350926),(755,33549831559837081724575750),(756,15053007084392475664460),(758,563017579560869933),(763,31133049948863736154619920),(767,1819488887765344293),(768,72846230033291969760231464),(769,37936372719621),(772,53327991832593),(773,4611965271844411613205),(774,9334872240000218857513),(778,16980295801),(779,1139547061274468404),(780,118211258556468),(781,123707340300340),(782,2089231806845254059076751081005060),(786,563012079989465129),(787,1085485721589309585),(792,7305734894393895215144),(819,68725986926624),(829,28412966742138079974432772),(832,1013428677172691077),(836,68725651234869),(840,563009333827764284),(841,1008854148977991700),(848,454896551270432809),(849,255033179546553311831286497284),(852,1139537163924217958),(866,213856219611140),(869,218254266122244),(871,213858904293420),(872,222652312633348),(874,74355948493304302285168775),(885,10268876852),(888,3252517),(893,3252519),(899,217707194990636),(900,216060075294796),(901,222105241501740),(902,224854020571180),(903,972878684850651145),(907,55528894382125),(910,30226724586605827746005062),(911,3318085),(915,56631425687559),(916,222657145061452),(917,1751961835148001326),(918,217709342736460),(922,3173110225794890932244),(932,69218973049151613246545970),(947,9445818456959310561487),(950,33853723433401847286186060),(981,118209782145156),(982,17593863946245),(983,4058747614811174461495),(984,68722496970784),(1020,56631157776466),(1021,139105000063164),(1022,1459221260218761286),(1026,56631157776406),(1034,1819516375891632160),(1035,138003475005588),(1037,34088551882774),(1038,10268893316),(1043,127008694263961),(1047,67627347927127),(1048,30240126828564),(1051,3320765255823988736044),(1055,391858252256043033),(1059,30240126902292),(1062,3689614556259667820550),(1064,1810638),(1065,833250047327371304),(1069,15053106167432971141196),(1074,135255031472326),(1079,609131789255712106102624796806),(1081,100615582834820),(1086,32989040254996),(1089,122060220588185),(1090,4543789646985258791548578461524104),(1098,62128917299232),(1100,6510329873),(1101,34088551882790),(1108,14027382852),(1112,563012082606932016),(1113,32989040255012),(1115,563012082606768164),(1117,62129655382057),(1118,16980336855),(1120,463926291520200745),(1122,463918594536169497),(1130,563003283896442905),(1132,68723033899040),(1133,62125158744072),(1136,43985163067417),(1137,423386198426705945),(1138,30240126844950),(1140,68727664943149),(1149,38487470710809),(1150,55530035027973),(1152,8892402629997260054577),(1154,32988100501521),(1162,62126433706001),(1163,141303955292272),(1176,391851654179504153),(1177,7674638263316085088398),(1179,238708374114467845),(1180,1044961022799282309),(1181,563000534983155732),(1187,62126433837088),(1188,22542136057876),(1189,1318928),(1190,454892702174330905),(1194,1499283),(1200,1153058410315186401),(1207,26391030841369),(1209,136904768676024),(1210,1153058410315129016),(1212,495452589698629654),(1213,62127104794641),(1214,8892267488468502978696),(1218,9076811514592278274246),(1219,1108004270018969750),(1220,60480052568102),(1226,68723168157732),(1229,9445818456959310561440),(1232,563017031214735420),(1235,51133398310982),(1239,6241755206),(1241,56630687752199),(1242,563012083211083817),(1244,1108009218291196054),(1248,65287455058441276850929701),(1253,8892371100950437871782),(1256,60480052453414),(1257,4095636594410358423596),(1260,131951059410985),(1263,62129655119889),(1267,56631627538470),(1281,1787976885586771972),(1282,1787980734951243780),(1293,62128917282841),(1295,7047444454062500708488),(1296,563009333827960868),(1297,62128917086216),(1298,69219342092158518741434516),(1299,140754200223928),(1300,31131979875570177766735876),(1301,136903292125337),(1302,1787959290313760772),(1305,1139540462862303411),(1307,563009333156831302),(1310,120960776175668),(1312,8389361723),(1313,3173083187703512612868),(1314,47832917008403),(1317,508960090381574231),(1323,896272957474005033),(1326,508962289739964441),(1327,1139543212379906212),(1339,67625804152854),(1343,13355319304),(1346,234198726703366148),(1349,19042574141505591390339090),(1350,56631426277455),(1356,33853944789819433645621292),(1357,819711762869067801),(1362,43985028849689),(1364,68723436609568),(1365,1139540462862188716),(1373,1026939476390346884),(1387,1035875746742345753),(1394,797205861105442913),(1398,53330877554705),(1401,68726255534157),(1403,56631359037508),(1404,463924644199129120),(1406,56628540227631),(1408,2089231806845254059076751080964100),(1413,68725651431484),(1419,9445872513900143747292),(1421,563012082606833717),(1430,62129319985231),(1433,7969822190145161560199),(1440,1085497268072390820),(1441,9445854497302611009720),(1444,100615448576132),(1445,12282159236),(1447,626472924403049034315885912248),(1450,1842020078028251140),(1460,563012082338471968),(1465,53327991848980),(1468,454896551404675113),(1476,9076770979996205965462),(1482,68723033915428),(1483,53330475032593),(1494,9335137996365948010660),(1497,391847256133115929),(1503,16980304025),(1504,118757524570247),(1508,138554573168781),(1515,1153045214162190496),(1517,1135039063399170237),(1518,9076798003793396162695),(1520,8892253978219376681096),(1527,238713322386694149),(1537,7969880750134456926341),(1543,255032272667680624427061526532),(1547,8523251547150365376678),(1557,123709689569425),(1561,563017029805056045),(1564,563000534513369133),(1568,828762948495523990),(1575,3320801288470640820242),(1581,508963389520404559),(1587,56631157809239),(1594,53330340872217),(1597,139103322169492),(1598,139103322169365),(1599,59928753053704),(1605,463901001544704022),(1607,463926292795285545),(1608,56630687506451),(1612,60480052543575),(1613,60480052568151),(1614,463918594066292761),(1615,8117233976859939176518),(1617,125908712800453),(1620,432397797070323788),(1621,56630687973398),(1630,139103322169540),(1632,124809335308436),(1637,30829305680793252013326340),(1644,247606143699950350403966746630),(1645,17531416839961858464342022),(1646,62129789739056),(1650,53332153065540),(1655,432396697558696012),(1657,1783478785128718412),(1659,454892702644117512),(1663,9076870068535266394247),(1664,391843406902665236),(1666,463901001410486280),(1669,56630687957060),(1670,391843405828792327),(1676,391851654649405465),(1677,139103322169477),(1678,3320765255824324354092),(1680,68723637919792),(1682,224854221955118),(1683,31131795439656287464644612),(1684,53330475089945),(1686,463922444504588329),(1688,26391030824985),(1693,140754199961753),(1699,60480052510807),(1700,56631157776435),(1704,2089231806845364757556692634509333),(1708,68723436593188),(1710,310776963134562310),(1712,1013430876867526816),(1714,15101255888),(1716,55528357437448),(1717,53331481591816),(1721,68726724976693),(1722,15101255863),(1724,16980090932),(1728,30829748429675369062522886),(1732,125908847100037),(1733,972861642084851847),(1737,67627347927078),(1738,240189082819664412155060797484),(1740,108097937136992260),(1750,15100813328),(1755,6789226075724599967846),(1758,8389492795),(1760,26391030702085),(1762,29140078370836),(1765,47833319546887),(1767,1085497268072390852),(1772,222105577119788),(1779,7231862348606625349765),(1780,68726725247029),(1782,18112131077400955559801738128393388038),(1784,222105442885678),(1785,563000534983155748),(1790,6494042131851214160008),(1794,12819292332),(1795,118478530806414892184436742),(1799,1040432131183337622),(1804,62126098341920),(1821,6510313489),(1833,1677901841),(1840,76171182140351089174904980),(1844,53330475188249),(1859,53330877685777),(1880,689131017068421252),(1891,9076838540038198648975),(1892,139104932864184),(1894,17593863929873),(1895,1677885457),(1905,1022421581367271574),(1912,53327991832584),(1915,727939572700690847966047551493),(1917,62568921720526574835605640),(1919,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739531 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b651082f10d39 0x1dc04182af086d 0x196c193867880eb 0x1d603a800e80f7) (w 0x131c0d385031335 0x1a4c06140b18d76 0x2c5c3248bac817b 0x39438b87e681cb)) (q (w 0x2743688bb31bb2 0x1c3ee819f0a1e 0x1fd402e82950fee 0x31c06480c305ae) (w 0x1bc47140bd817a 0x1be3f687dd0782 0x2f43fa80030186 0x17741f640bd8f86))) (q (q (w 0x1d9c0f240e58316 0x191428181a709ce 0x131c14a89610c82 0x1ec05e805d0fea) (w 0x1ee3fa805d052a 0xc48b806f0f85 0x1fd403d86bb0c0a 0x1df2037c0c300ba)) (q (w 0xfbc05ec32d056a 0x196c14a832f0c9a 0x23541c68007064e 0x1f74302891700de) (w 0x1fd402e807b0d76 0x2f600380bc820b 0x1f7405e8b4b0209 0x1ec35d806f064e)))) (q (q (q (w 0x2f602e87f5052a 0x1df2082c19f0545 0x3bc430480550a76 0x14e427680e5000e) (w 0x2f407a80f9020a 0x245c3ee819f030a 0x1ec35d806f064e 0x17430287f5052a)) (q (w 0x334314406f8186 0x96c16785db0112 0x2f65aa841080f7 0x67c03580a717de) (w 0x30c037824b0782 0x35a469386a0814f 0x7dc06486d11be2 0x279c4a4841d03e2))) (q (q (w 0x67c03580a7037e 0x1be061824b00de 0x1f72053c2910b15 0x1fd402e806f0162) (w 0x190c5a7867e80df 0x132c06840b19686 0x1bc3fa80c38f26 0x3461528792819b)) (q (w 0x175c2bd86430ced 0x1f0c64787e70b5e 0x181448b87f71a76 0x1fb400487d100ba) (w 0x1e4c26580070006 0x1c72072c7f500de 0x3fc2a041058a5e 0x1fb416b8c8b01fa))))) (q (q (q (q (w 0x1bc3e887f50006 0x33407283770012 0x16bc13887e68013 0x3941bb800901a2) (w 0x1fd406687930996 0x3472004c06f00ba 0x3a02ec31b048a 0x145c3b6406f8af2)) (q (w 0x36041e940cd8a2a 0x39604e80d18e0e 0xe8c132828b071e 0x3fe00a83a71166) (w 0x1fcc04e8e1901a1 0x5407f837506de 0x4463c987dd033e 0x1b446f882b90fe5))) (q (q (w 0x67c06480c7013a 0x1f7416b844515fa 0x4e2088c7930222 0xa9c12f83f50832) (w 0x36429e82b70fce 0x113c3fb80970fa2 0x144c274820b0cbe 0xca04bc7f3112a)) (q (w 0x9042db800f05be 0x11cc1598955034a 0xac448a87d10efa 0x2254289809706ee) (w 0x1f0c361819f1436 0x44433287f30fda 0x16c1f140338012 0x25540164097878a)))) (q (q (q (w 0x19842a580670efa 0x2254289844f08e6 0x18543fb87f3033e 0x64a016c0090fee) (w 0x62c0b58dbd0e42 0x28439a828b04b2 0x3b446a82b111b2 0x2254269802d06ee)) (q (w 0x25c361819f1436 0xcc3f987c3089e 0x1f7400481110cca 0xbc41a5402d8f26) (w 0xbfc0078229076e 0x12542398a43006a 0x25240638bef00d6 0x1f742e2802c8067))) (q (q (w 0x1aa43f5402d8f26 0xef422088e0806b 0x2cb4235845e8143 0x117441f880514ee) (w 0x3a06cc3c101f6 0x13ac52541118c62 0x59632e84968273 0x31ec34087ab0f81)) (q (w 0x3c41fa8131018a 0x261414c89870a42 0xd5c06841738976 0x386407f85b304ce) (w 0x1342068c09d002a 0xeec1ef83a9197a 0x14b4068816502e6 0x3fe21e8d6481a3)))))) (q (q (q (q (q (w 0x4ac40d40d181a2 0xea443e83e50736 0x4ae63d8cbd018a 0x35943bd84af1855) (w 0x24332812b0d7a 0x66c0cc802d0976 0xf7c1dd88648257 0x5942688cbd0752)) (q (w 0x3fc016852d0256 0x1f4401680d1005a 0x3c41dd898681a3 0x3141d4813311f6) (w 0x1ac25d8c7b197a 0x1fb407fc7d10cba 0x3463fb802d01a2 0x12ec0d385030381))) (q (q (w 0x1a3c00486650d7a 0x346068802d0fa2 0x1732095c0c50939 0x30ac05587c305ae) (w 0x18c0d6836f117a 0x4dc09887350efa 0x1f4429185831d9a 0x35920b2c7d118fa)) (q (w 0x1df445e81739856 0x1fdc0b287f70336 0x596068802d0fa2 0x5ca0c4ca430269) (w 0x4c43be80f10712 0x69c3e885231d9a 0x5ce2c187d10256 0x3594258843d14fd)))) (q (q (q (w 0x30aa0c9c5230976 0x1f0c05581210712 0x148c0cd80e70efa 0x5cc0cc85830256) (w 0x34401681650fa2 0xf140fb858c8157 0xcc42f08a3282cb 0x1f9c284836d0cc2)) (q (w 0x1df40de87c303da 0x3714682896f19ee 0xd0407882bd0336 0x1fdc63e89490266) (w 0x34401686650fa2 0x5ce055806b0012 0x6a608d83770379 0x6f64dc85030641))) (q (q (w 0x5cc3e8812b0351 0x2ae068802d0156 0x2ac068c0210fed 0x3bdc365412b8012) (w 0x8fc3f341738df6 0x16fc2e081b70fda 0x6a61bb805105f2 0xab44b7828f1a41)) (q (w 0x4cc07a81730e0e 0x1ac08d8d0100b2 0x1fe208dc21d0352 0x18ec31e8b2d1952) (w 0xd4417a85c7134e 0x46c1e0837700a2 0x2ac016852d0256 0x1cb450183e08237))))) (q (q (q (q (w 0x70611781a982ee 0x33bc1de844107c5 0x171c21041e38ade 0x7040d486850892) (w 0x1cea050c0a100d6 0x1a0c27781e3044e 0x17044d083ab1bd2 0x127a0d4c3771636)) (q (w 0x284093846b08a6 0x6a43f3823f128e 0x24543be81b3085a 0x1c3f6850306ee) (w 0x324062802d0a5a 0x46c095868f018e 0x2d2c08840a18156 0x16dc0be81d907aa))) (q (q (w 0x1f9c28189550d7a 0x12542c1868f0cca 0x1df429680d90f86 0x36600483c112f6) (w 0x316c579836300d9 0x1b61e085590b82 0x36403580bd00f9 0x1df428181b300da)) (q (w 0x4ac05083c112f6 0x14b408d80c50192 0x2f2016c0ab005a 0xb43f9406d8252) (w 0x157c23584ee805b 0x35646b986890e82 0x15c2b78b5505b2 0xddc0cd80671ca6)))) (q (q (q (w 0x1a243aa856080fb 0x34040f0816d0316 0x3d40b987508143 0x4cc0c184030ba2) (w 0x1641a88dc500a2 0x51202cc0a100d6 0x148c28184bb08e6 0xb601687928157)) (q (w 0x2f60ce84510b71 0x92206cc5df0f9d 0x3b3c2da40f585a2 0x34a41448df08223) (w 0x1b446ec8e691136 0x1c5c45e8111018e 0x67c3f3809d002a 0x1f7400387f714be))) (q (q (w 0x1f0c3f687d105ae 0xa6014877c8223 0x3643fb8c7d1d9e 0xb408887c301b3) (w 0x4d401f83e08223 0x1df402a836a807f 0x1df208dc609026e 0xea4576812988f2)) (q (w 0x1c0cf811b015a 0x1f4423987f70fba 0x35d43e840ad8fda 0x2b60168111015a) (w 0x474088c17907e9 0x476286885104c2 0x2b600480d10159 0x23ec0f683bb1395))))))) (q (q (q (q (q (q (w 0x373c0db83a90452 0x4ae03585d714be 0x1f743f380f3020d 0x1fdc3f6802d0256) (w 0x1fdc07f87d1015a 0x442056c0ad0fda 0x1184281817d086a 0x3fe31e83d681e7)) (q (w 0x2b600480d10159 0x7a42ad81d30239 0x5407241078cba 0x396627855e802b) (w 0x5205ec0670179 0x99446a838f0722 0x67c1bb899518ea 0xd842db877c802b))) (q (q (w 0xca44aa82cb017a 0xc2c2398121000e 0x543e187d10cbe 0xb22088c7dd0fda) (w 0x26e46b280f108c2 0x4443e8865d0a46 0x3b8c01941118fda 0x3041c689550fce)) (q (w 0x1f740cf8e69044a 0x8343e1812106ee 0x44410687c31aea 0x44433283410fa2) (w 0xce00480ad005a 0x31c5aa81191409 0xfb40ee872d0192 0x177433383650183)))) (q (q (q (w 0xddc3ea819f030a 0x1f0c060811a8223 0x61400385dd0cce 0xddc3ee819f002a) (w 0xcc056802d0222 0x7b407a877c802b 0x23941a780c19ca6 0xb4332831301f6)) (q (w 0xdaa07ac0090066 0x1f442641118b6e 0x24dc06380f900ae 0x3b3c0cd8e530876) (w 0x2554088877d00ce 0x181400380f50f86 0x1fb4185852d06ee 0xb401980ad002a))) (q (q (w 0x184c67f800e802b 0x168c0798b411272 0x3fc35040578ab6 0x197c02b407d837e) (w 0x1df43e187e712aa 0x5fc3ee807d000e 0x16406480c70fda 0x1ac1bb89050142)) (q (w 0x18140568033002a 0xb5c6a84015805a 0x13ac07282548067 0xb646ac8d730d12) (w 0x1744275869680b3 0x2624333875102d6 0x49c5168d930b1a 0x2c0435181f90b2e))))) (q (q (q (q (w 0x1f616b80c70192 0x10fc57b80971bd9 0x35cc344840300b2 0x31c03e83731ab2) (w 0x107c3fe405985ae 0x62c2c3872107da 0x13b40e2823d02d6 0x30e445986330d06)) (q (w 0xb5c02c837b03b6 0x1b441e2801080b3 0x5c421b407d8e3e 0x1f44050c77d05a2) (w 0x11143e1813700aa 0x2b67678583033e 0x39616b8afd0c39 0x2b43ee80290fa1))) (q (q (w 0x5401687f71d9e 0x1f7402a81928053 0x1f44050c0a10242 0x24ec3e184030132) (w 0xa41bb80e700a2 0x3b3c2c1802d0c0a 0x17fc7344029802a 0x1b446f888b318ea)) (q (w 0x2bf43ee819f013a 0x4a204cc2d701b2 0x1f443308473017a 0x32406380990f86) (w 0x31f43e840ad8fee 0x2b63fb80ad0fba 0x16240f585430311 0x1641618c7501da)))) (q (q (q (w 0xddc06380c9033e 0x1d0403f84ee80b3 0x30e40fd86830316 0x4b401988e503b6) (w 0x182c1c3838f024e 0x31c06482d715fa 0x1f7403381928067 0x1f0c3e881210142)) (q (w 0xa405680590066 0x542c1802d0c0a 0xce04787c08053 0x1b1438f805b0021) (w 0x179a02cc6ed0de6 0x32642c58cab007a 0x72c17b863b0c7a 0x9ac351403d8782))) (q (q (w 0x3ec418887d05aa 0x162a033c21d1922 0xdec31d8c990bce 0xf8400e82f905ee) (w 0x8741e0800100c6 0xdec136823080c7 0x159c0318059007a 0x32441e0821d00ce)) (q (w 0xf6004860501a2 0x129c2358a8d0829 0x117441f880512f2 0x32441e080fb1766) (w 0x1094053841480b3 0x32ac4bc863908d6 0x18e64883c1100a 0x3e4036835b1c0d)))))) (q (q (q (q (q (w 0xf4064805900c6 0xb401483c10c0a 0x28c6984029802a 0x13ec072403d8372) (w 0x8c283405985ae 0xfd402482dd030e 0xb3c04489330166 0x10cc31383b10a46)) (q (w 0x1f443be87dd08c2 0x173c0cf80590f86 0x664078803d1d9e 0x160c01689490266) (w 0x8e014806b002a 0x28a4385894d00f9 0xf606380c900d6 0x262024c1b9042d))) (q (q (w 0xaac1154059841a 0x324035803d1452 0x10fc395403d818e 0xa8404b81650e36) (w 0x8946b5803f1486 0x1f7201fc06b033e 0x198409087e7037a 0xb64350803f0fa2)) (q (w 0x1f0c01e825706de 0x31c064860500b2 0x5401680230092 0xd4406840238052) (w 0x25242998ca9134e 0xd7c24d83f90b56 0xf600483c111c2 0xf4064820100d9)))) (q (q (q (w 0x23841af83f900c6 0xa401183c10936 0x1e4c0168605002a 0x3f40e18d98802b) (w 0xdec4d988471166 0xc5452285408047 0x39c4ca8019181e 0xa61bb82d71366)) (q (w 0x32ac58589af0209 0x3522016c3c1100a 0x24ec17a803d820a 0xf46f9403f8782) (w 0x2e41e0848919b2 0x1a72024c02d007e 0x111c27683df0802 0x8c53b81da80b3))) (q (q (w 0x17a2011c3c105ae 0xf0454c87fd146e 0x1722031c70d0e42 0x158426d875306be) (w 0x1a246b989af134e 0x17d441740678782 0xf9c4d7875f0d36 0xf0403380630e1a)) (q (w 0x1a841d78d2680c7 0x18e03188c113ce 0x19e459820f10f9 0xb8402682fd001d) (w 0x1f2a03ec4731946 0x13b442d407f8286 0x25e2f68c32811f 0x35cc27481b70b39))))) (q (q (q (q (w 0x14204cc6891ab2 0xddc2e08117018a 0x5408681cc8143 0x1f4441380148147) (w 0x52053c7dd0fda 0x43c00a40ad81aa 0x1fcc05187c28167 0x332c1e180388147)) (q (w 0x31400280191382 0x39c05480af1166 0x1f9c068871706ee 0x1f7405182d70992) (w 0x28e00480a7002a 0x125401980a10f71 0x15443f340a18012 0x543ee84c906ee))) (q (q (w 0x3260708014818f 0x2b405080c70fed 0x1f7401084c90146 0x28600480a7002a) (w 0x1ca051c1d10299 0x2074246814d08ee 0x1a7406284e90356 0xddc11f85bf00a2)) (q (w 0x13242ab80d1000e 0x2843ee8009002a 0x54c00a4051814e 0x5406a87dc80e7) (w 0x1f7406a87ba8143 0xe2056c051002a 0x27040028ccb0082 0x2bc0548717038e)))) (q (q (q (w 0xb5c06488b310fa 0x1f7426487df015a 0x14401a8377002a 0x1600480a7092a) (w 0xedc0d5881d0145 0xb5c0738749018a 0xddc00280a10f76 0x2402884c9006a)) (q (w 0x5405387dd092a 0x5417587b4800b 0x10617580148073 0x49426c40518f86) (w 0x2654073840b002a 0x2860028015024a 0x242c180210fee 0x41c3e840a380a2))) (q (q (w 0x16041d982630bd6 0x6418e857d047e 0x1a3c4ca80e7036e 0x1440518015024a) (w 0x29e182855b0aba 0x54054cbbf0fa1 0x29e05180a70fee 0x2b600a81250611)) (q (w 0x1c5c05680a90fed 0x5405180a70fce 0x14602882d70b06 0x494179848905e9) (w 0x49433d40a3802a 0xbd41798019002a 0x23c2b4401985ae 0x145c28a870d0e52)))))))) (q (q (q (q (q (q (q (w 0xc7400c838f1bb2 0x2bf426c871706ee 0x28416b8015024a 0xe9c13280668143) (w 0xfb43788d251166 0x14cc22380cd19e6 0x145c16b8afd089e 0x156426a40678a2a)) (q (w 0xf7c71d83ff020a 0x49428b80670bee 0xc92033c3c1002a 0x17dc1af844f088e) (w 0x1fe46a3889908d6 0x28401a8afd00ce 0xb5c0288015024a 0x8c01440358012))) (q (q (w 0x1fdc0028015024a 0x1f4401a80090042 0x5417587ba800b 0x2684066402380a2) (w 0xa61e0880514ee 0x1c9c05182d919b5 0x279c57982910052 0xddc2ac84a11936)) (q (w 0x4429a80ca8053 0x605c8001006e 0x124051803d012d 0xb402c803f0002) (w 0xa400a81250782 0x6002802306ee 0x1f7400a80d50f85 0xca000c0050002)))) (q (q (q (w 0x2400280010082 0x400280388003 0x144c44c877c8003 0x43c0d1819105de) (w 0x494332859b071a 0x24443e80c51166 0x1f0c2398015097e 0x16a2002c0090002)) (q (w 0x1f74261810f0356 0x24443e80c5000a 0x1f0c2398015097e 0x60444140058002) (w 0x14425f807303fe 0x5400281150666 0x68c16940018002 0x2cc332821b002a))) (q (q (w 0x2f02002c0090002 0x198408a85710086 0x75c4374011802a 0x4542398b890022) (w 0x12fc0028661002a 0x18543fb4005802a 0x8e00480050023 0x2dc12983dd001d)) (q (w 0x1f1c0db810b05ca 0xda45bc88b30ede 0x494070837701ce 0x413c8005002a) (w 0x37a41fe8c7e8053 0x2394047805d043e 0x64244870d0a2e 0x39c5ca8391071e))))) (q (q (q (q (w 0x5409280db06ee 0x416b85bd04f2 0x8c000821b0052 0x5200cc0090cca) (w 0x1f0a014c001069a 0x2ec3ee40198032 0x199400a821b0032 0x3a00cc0090002)) (q (w 0x143e8402d9b16 0x38140ac8260806b 0xde04d84590bca 0xe60a385ad07e9) (w 0x20c702818d001d 0x25540ad82af0112 0x10146608a24807b 0x214401e852b1946))) (q (q (w 0xfe0298ca2807b 0x8c1bb83690ef9 0x3ac2020c0010fba 0xdc04d897d095a) (w 0x4344aa803d08b2 0x540d780e1000a 0x1602080190fe6 0xddc00280290fcd)) (q (w 0xd2002c0350046 0x402014c3770052 0x18429883a91b96 0xa4c2e78a410132) (w 0x3842278cdd0bc6 0xaf400c8313024a 0x144a3862506ba 0x401a80150fba)))) (q (q (q (w 0xa43f3802306ee 0xe7c3ba40058046 0xaec15589d900c6 0x98c19a838d0742) (w 0x9bc2178047008a 0x3c01786450ca6 0xedc651848d10e6 0x27c281826900a6)) (q (w 0x400c80e10362 0xddc00480350042 0x5400284c90046 0x5426482a90fce) (w 0x2600280230002 0x191432986d504dd 0x9a42468873001e 0x27c07084c9076e))) (q (q (w 0x643f38503002a 0x5400284c90552 0x8c0048625071a 0x2d043f640018002) (w 0x2efc3fb40058fce 0x164c2a781948013 0x12fc37582390672 0x56000858508e6)) (q (w 0x11d2004c0090021 0x1fea008c0010a5a 0xc4200cc0011af2 0x12ac00384b70706) (w 0x1bac3fa84cb032e 0x263fb80090002 0x3431383b10971 0x1052011c0010242)))))) (q (q (q (q (q (w 0xe443d78c91048a 0x3ec20d83c11a32 0x4d400d806c8053 0x1ac24d89490782) (w 0x2eb432480188037 0x411c85d70602 0xd60048792805f 0xcdc09184810655)) (q (w 0x43328616806f 0xbe3fb802f007b 0xb1c10280710c01 0x401b40418002) (w 0x8401787d0806f 0xc4c306402f8fee 0x191c03e40438002 0x143c0a884b5061e))) (q (q (w 0x116000808d117a 0xbc3fb80090085 0x13c1f9800e8093 0x11cc1db804d0442) (w 0x41718e050cc2 0xb8c026c385096a 0x13c00083a4809f 0x19940cf8949018a)) (q (w 0x243fb802f006a 0x2404698404f8002 0x17f40db8575154a 0x2aac18783a91946) (w 0x143c6bc84b509fa 0x31400083850bae 0x417180251292 0x2405a80430f6e)))) (q (q (q (w 0x1fdc0178035009e 0x10c01e87f68087 0x143c40b8018807b 0xbc0cf8949018a) (w 0x1fdc2eb80210f0a 0x24332803d099e 0x143c51e40198a5a 0x133c0358a230752)) (q (w 0x643e5852d0cca 0x8401e8785005e 0x6600080090fee 0xc3a021c3130749) (w 0x40a88d790796 0xaf4024803305c6 0x1e1400c87c500fe 0x84004802f007a))) (q (q (w 0x9fa00cc0010fee 0x112017c001042a 0x35e43fb80010472 0x10a01ec0010fee) (w 0x401e87f70012 0x1fdc0a8804c8013 0x6400487bf05c6 0x12f41f840098002)) (q (w 0x43fb84730012 0x6600c87f48013 0xf8c0f680550499 0x1ad4058403d9262) (w 0x10e00082cd042a 0xdfc76483030701 0xa6c14b40458002 0xb8c241834507b2))))) (q (q (q (q (w 0xb3410a82390cb6 0x2a6c3f640498002 0x1ad42d78043079a 0xf2021c0010006) (w 0x85416687f3089e 0xf040218c9d0472 0x1243e1403d8002 0x410a82cd0726)) (q (w 0xf04021803d07d6 0x243e887f7006a 0x1fdc02287dd0032 0x6400187ed0032) (w 0x3c26e8bdc8013 0x16142a780d307ea 0xce400a84bf08ca 0x186400082390dd6))) (q (q (w 0x412840158002 0x419c80ba8033 0xf60008598806b 0x33fa021c8a90101) (w 0x362422a83f70c8a 0x42ad84c90a06 0x8fc2e5857c808b 0x8e4004868f060a)) (q (w 0x643f940498002 0xf8c02f8176809b 0xf1c68585f700b2 0x4e43f6844f0782) (w 0xdb43e8855d009a 0x12400a80350fba 0xfa418880090032 0x419c86eb0472)))) (q (q (q (w 0xfcc016877c809b 0x437584bf0b0a 0x180c10c402d8fa2 0x3a1c15d84e306f2) (w 0x15740168b9706d2 0x1f42016c0010012 0x146000804f863e 0xb601680558fba)) (q (w 0x1d7c384821100b1 0xc641c885f50eb2 0xf044e885170a2a 0x10a02ec1f51a5a) (w 0x17ec007862f0426 0x164413083a9007a 0x24e427f857d103a 0x1a3c00386bf0efa))) (q (q (w 0x13842ad86eb0012 0x1fb412780010b46 0x24016852d00ba 0x376404240438c0a) (w 0x288c396872900ca 0x13a464f405d99ca 0x5dc28b8443077a 0x22ec2e3805d0c06)) (q (w 0xaf4227813903be 0x10c375855d0fe6 0x4004804d005a 0x3c4140877c8087) (w 0xf0418c84f1071a 0x17e4022405d80d2 0x2fc1fa87ed0b46 0x425286eb0992))))))) (q (q (q (q (q (q (w 0x132405f83f500ba 0x11600084a50dd6 0x6ac2d882730ef9 0x1a3c3f986bd057e) (w 0x132405f84a50012 0x1f7402280010dd6 0x1e4c026802d0086 0x2f42138aec805b)) (q (w 0xedc03b8de68087 0x1ec1308041001e 0x5441f984ff034a 0x10600083010472) (w 0x11617380d70619 0x2434786bf0081 0x10c3be87f3020e 0xc043ee802d08e6))) (q (q (w 0x10600082390fe6 0x2bb415a8d5d0c11 0x1043e840438002 0x286c20388948083) (w 0xfa026c001033e 0x133c24982ed0832 0x225433384e909d6 0x5440cf8a1b009a)) (q (w 0xb409280410fba 0x1cb2020c0010012 0x4d43d6805b0896 0xa40cf86670bba) (w 0x2402dc0fb048a 0x1763ee802d0082 0x15ac39482111029 0x3434542846d07f6)))) (q (q (q (w 0x38645b481350f5a 0x3ec122819f16e6 0x104004805f8002 0x1063ee805d005a) (w 0x10202ec47b001d 0x16ec040406180a2 0xd24103897d0752 0x176c309855b04c2)) (q (w 0x143f6846101e6 0x54427f81a70efa 0x418082390aba 0x14b405280fb1ca6) (w 0x23413b805c800b 0xd242078bc90bd6 0xc1411f85570092 0x2940d687e90ab6))) (q (q (w 0x8e43478e530eee 0x1400480fb0a5a 0x10401680610002 0x8fc0248e60800b) (w 0x8e4004868f0ab6 0x69c3f6800102a2 0x14430280a50a06 0xb402080050a5a)) (q (w 0x1060008044800b 0xc5c1d1800705b5 0x252409a80c501ee 0x116000855d00d6) (w 0xcf4022819f00a9 0xb409280050626 0x1042a78056808b 0x2b5c3ee877d000e))))) (q (q (q (q (w 0x3142b9819f0336 0xec3f980011a02 0xcf40228573033e 0xb409283130012) (w 0x543c14005800a 0x5c0bb4015806e 0xf041f18d0b00b2 0x1eec22783c70272)) (q (w 0xdb400c80490f7a 0x130418883e90fba 0x15743758853006a 0x1e4c00082390012) (w 0x50200ac0150fa2 0x161425f803f07e6 0x1f443c186eb07a2 0x409740178002))) (q (q (w 0x143e880170f26 0x6600287c2802f 0x1742016c00101c5 0x1d4c1088dbd128e) (w 0x61439483ed106e 0x106433387b1051a 0x147c02983f50bb2 0xf04004855d02a2)) (q (w 0x3400a802d0f16 0x1f7401684cf0002 0x5c0028019092a 0x1e4c000861a800b) (w 0xcaa002c019000a 0x56000833702a2 0x198401180bd0ef9 0x1f44000815108e6)))) (q (q (q (w 0x13c00280190fba 0x2e451440178002 0x4d44b78dc106e2 0xaf40f98949128e) (w 0x5c3f687f3004a 0x54006800900d6 0x5e00080050032 0x4012801b0fd9)) (q (w 0x54006855d002e 0x1600080050032 0x13941f9814110a1 0x12f4075800108e6) (w 0x5442a7400d800a 0x1411c8215005e 0x343e840158002 0xecc5ed857a801b))) (q (q (w 0x24347851b07d2 0x73a004c1510002 0x40b3837d058e 0x104007801509be) (w 0x85416683930472 0x137c0048001000a 0x8e410a82cd002a 0x170a004c001000a)) (q (w 0x1c23e40158002 0x400285af0f26 0x40438776802f 0x6438788da8033) (w 0x403481f5032e 0x2400b81510f26 0xc3f68001000a 0x2b5c002804b000a)))))) (q (q (q (q (q (w 0x14001800d0012 0x23c10883a68013 0x2600487c2801b 0x5444aa8b490729) (w 0x196c19d82e308b6 0x160008009000a 0x6bc599847f001d 0x552004c00101c2)) (q (w 0xc3200bc00106fa 0x418740198002 0x8e00081508037 0x722017c00101d1) (w 0x417140378002 0xfe0008d788077 0x59a022c0010715 0x41d640498002))) (q (q (w 0x13e00083d08097 0xfca02bc00107d1 0x420940598002 0x2e000800a80bb) (w 0x2a12030c0011515 0x417440638002 0x19e000842880cb 0x10e2034c0010861)) (q (w 0x4232406d8002 0x1ee000847c80e7 0x37a03ec0010909 0x418f407f8002) (w 0x21600084168103 0x12da043c0010965 0x4260408d8002 0x25e00084cc8123)))) (q (q (q (w 0x129204cc001090d 0x4375409b8002 0x286000833a813f 0x15b2051c001032d) (w 0x427f40a78002 0x2b6000854e8153 0xce2057c0010429 0x40ea40b18002)) (q (w 0x9600080248167 0xa7205ac001066d 0x38406e40018002 0x2fe0db801a816f) (w 0x1a203bc07706a9 0x56c21b4069871a 0x47c04a8071031e 0x300c55d4071834a))) (q (q (w 0x27c02784bf021e 0x17204ac00508e6 0xfe002803f0a1e 0x164011807100e9) (w 0xbc059801880e3 0x2e240b4807c8033 0x5a42d3402f829e 0x44c084806d001e)) (q (w 0x27c2398851005e 0x2c425f804f00e6 0x2d41018c40801f 0xce01987be805f) (w 0x19c4aa8b49005d 0x25d200cc03b0032 0x62017c65b0142 0x5740b74019816a))))) (q (q (q (q (w 0x17e4024826107ea 0xa0c044862b0bf6 0x1184185835317c2 0x13e00281b305a2) (w 0x2fa017c6bb005d 0x194c02e406d86da 0x6c13d81e680eb 0x1401181750002)) (q (w 0x12403a80668003 0x194c0004067800a 0x1bb401b400180ba 0x143f340378d9e) (w 0x1d6058879280bb 0x26203ec0cf18f5 0x252a044c7f700ea 0x7ac01fc03f0086))) (q (q (w 0x358204fc473033e 0x3141118ecf1b5a 0x140463d8d1b197a 0x1f44002809f0fba) (w 0x18c5b9409f8fee 0xf040528c9111fa 0x125401983c901f6 0x18e044805d013e)) (q (w 0x3e3c9800f0fa1 0x1c4293852905f5 0x1df43f982d1034a 0x1f44026c059009a) (w 0x18c0cf81eb0086 0x3e02a805d001e 0x13ac04785a5106d 0x14e40818d948087)))) (q (q (q (w 0x162457c844d0086 0x10e0d085591552 0x113c3b680cd18cd 0x2bcc02185f7087e) (w 0xd43c940438ab2 0x3c03180430fba 0xa201ac7c300ba 0x167c677402980be)) (q (w 0x23a477f869d0d06 0x17046de803706f2 0x1f0c01480a4806f 0x3e0078063006a) (w 0x68c070803d0295 0xb601687928053 0xfa007c019001d 0x2ac3ee819f013a))) (q (q (w 0x3c3f687d108e6 0x13201fc075006b 0x197405587dd017a 0x1f44239800f0fda) (w 0x1d401f80438fee 0xfc04a87d0807f 0x10a01fc7930f86 0xd63e1803f006a)) (q (w 0x1e43f98ae5048d 0x1fc40e850d040e 0x1fdc05d87dd0052 0x33c01080ad00ae) (w 0x1f9c00787ed000e 0xa600287930162 0xda01fc05f00b5 0xa1c31a801d07f6))))))))) (q (q (q (q (q (q (w 0x1244d088b70d22 0x17040be803906da 0x843fb87f30d7a 0x140c01181ad0fce) (w 0xee200ec0050fba 0x11dc0ab84910a0e 0x140c00e804f0b6e 0x8400787ed0046)) (q (w 0x7403b80050fba 0x394c3be803f0fba 0xa401080fb0fee 0x763fa87c3006a) (w 0x1c062836d0035 0x3c401281310746 0x82c6db8c17071a 0xb43f680b50076))) (q (q (w 0x1ea007c01d001e 0x30c007401d800e 0x3c05780988053 0x30449840358fee) (w 0x25cc3e880fb0782 0xc3f680af052a 0x1c01487c3001e 0xe44254800c806f)) (q (w 0x23140c28aa91436 0x2bcc51387d118b6 0x2bc296819f0d82 0x1a3c2ac80290f86) (w 0x1fcc00780030fda 0x982006c0050fce 0x91c162829f002e 0x24c43be81ed0b6e)))) (q (q (q (w 0x1f4407d83c11ca6 0xdc00687dd0102 0x1fb40038041006a 0x3c05780030f86) (w 0x1df2006c0190052 0x2aec2748e3b068e 0x1423984bf00e6 0x20c1838030801f)) (q (w 0x2405b806f0276 0x1400580531b16 0x3bec02480388013 0x2144204400b910a) (w 0x25f404184590446 0x2f840058399143e 0x2401e81610292 0x37f2005c0050b22))) (q (q (w 0x207409e807f0106 0x1644004800b027e 0x93c0d1877d0152 0x3c3e880210fee) (w 0x343c987c30fba 0x300c0bd877c8013 0x188c71d80270056 0x28ac04281b50c42)) (q (w 0x74265808d014e 0x33c00487f50146 0x143ee80070f26 0x2419180648013) (w 0x1400687c30fba 0x1fb470780488013 0x31407885670036 0x8409b81350fee))))) (q (q (q (q (w 0x1ac01d83130fce 0x2443c98065004a 0xe8a005c005001a 0x12c1b682df00d2) (w 0x9400587f5008a 0x2600387dd0012 0x1bc55d804701dd 0x14000400b800a)) (q (w 0x243f94001801a 0x3c4005826e8013 0x12424f80310bf6 0x191423485130a4a) (w 0x140c00a854d0002 0x6ac04d81630992 0x343f38c8f0fda 0x33c3e18051000a))) (q (q (w 0x2e01680090f26 0x58c0af808b091d 0x24142738ec70efa 0x15c248806706da) (w 0x2b5c056808d010e 0x20428181a70002 0x199419e80510046 0x3400287c3024a)) (q (w 0x148c52b823a8003 0xc3f68ad70fa2 0x1f9c3e180010fea 0x7a000c005001a) (w 0x198423984bb0026 0x158c24c88fa801f 0xcd40f682290abe 0x96432f8dbd1482)))) (q (q (q (w 0x1f4406885670fda 0xe341558061001e 0xe8c1d380f10172 0x6c1b681351ad2) (w 0x1f9c0358137018a 0x34012803b0626 0xbc3fa400f800a 0x240038001001e)) (q (w 0x42000c7f30016 0x1fdc3ee80010c0a 0xcfc00e8792800f 0x181400380098006) (w 0x1e00680050002 0x1f9c3ee8a5d0019 0x1e0028001000e 0x113c15e88b100b9))) (q (q (w 0x4003800d0fba 0x140498032800f 0x2f5a005c7f700fa 0x277c3be81ab1856) (w 0x1af42e0809b0992 0xaf430287e70f26 0x4003800b0d1e 0x1fda005c005001a)) (q (w 0x34092833d0132 0x108c4e989b4801f 0x6ec0fa81ef1b7a 0xaf43e1822d0456) (w 0x17400685c100d6 0x2e000800b001e 0x314036400f805a 0x1ac4a483a7045a)))))) (q (q (w 0x9401d82bd001a 0x34000800b001e 0x14004800c8017 0x2600580010c0a) (w 0x1f0a007c051000d 0xcfc2638ad7012e 0x3c002800d0006 0x1814003800b0012)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h96 h100 h106 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u36 := (R (R (R Z4113 u63 63) u100 100) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739531 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z962 u17 17),(R u37 Z1911 37),(R (R Z2856 u117 117) u127 127)⟩,⟨(R Z193 u100 100),(R u85 Z1111 85),(R u106 Z2145 106),Z3105⟩,⟨(R Z533 u15 15),Z1325,(R u106 Z2367 106),Z3506⟩,⟨(R u79 Z760 79),(R u78 Z1536 78),(R Z2593 u122 122),Z3923⟩⟩,⟨⟨(R u65 Z62 65),Z995,(R u37 Z1969 37),Z2902⟩,⟨(R u79 Z344 79),(R u85 Z1169 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3187⟩,⟨(R u79 Z557 79),Z1369,Z2413,Z3641⟩,⟨(R u32 Z797 32),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2646,Z4030⟩⟩,⟨⟨(R u1 Z104 1),Z1031,(R u36 Z2017 36),(R u121 Z2935 121)⟩,⟨(R u65 Z449 65),(R u32 Z1202 32),Z2255,(R (R Z3314 u96 96) u127 127)⟩,⟨Z603,Z1430,Z2466,Z3749⟩,⟨Z899,(R u36 Z1773 36),Z2764,Z4063⟩⟩,⟨⟨Z155,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2057,(R u121 Z3041 121)⟩,⟨(R u106 (R u78 Z498 78) 106),(R Z1256 u17 17),(R u101 Z2316 101),Z3418⟩,⟨(R u78 Z705 78),(R u85 Z1482 85),Z2551,Z3854⟩,⟨Z929,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2796,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z970,(R u101 Z1933 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R u21 Z1130 21),(R u106 Z2158 106),(R u121 Z3138 121)⟩,⟨Z542,(R Z1336 u122 122),(R u78 Z2371 78),Z3522⟩,⟨(R u79 Z765 79),(R u78 Z1546 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1986 101),Z2907⟩,⟨Z392,Z1182,Z2205,Z3199⟩,⟨Z567,Z1375,(R u79 Z2426 79),Z3661⟩,⟨(R u79 Z808 79),Z1712,Z2678,Z4034⟩⟩,⟨⟨(R u65 Z126 65),Z1037,(R u36 Z2023 36),(R u121 Z2939 121)⟩,⟨Z473,Z1218,(R u106 Z2262 106),Z3319⟩,⟨Z611,Z1440,Z2478,Z3755⟩,⟨(R Z904 u17 17),Z1785,Z2768,Z4126⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1080 21),Z2064,Z3085⟩,⟨(R u78 Z502 78),(R u121 Z1274 121),Z2329,Z3427⟩,⟨(R u78 Z713 78),(R u85 Z1493 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3900⟩,⟨(R Z933 u81 81),(R u37 Z1875 37),(R Z2802 u117 117),Z4150⟩⟩⟩,⟨⟨⟨Z35,Z980,(R u101 Z1938 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z296 u69 69),(R u21 Z1142 21),(R (R u106 Z2168 106) u122 122),Z3166⟩,⟨Z546,(R Z1340 u122 122),(R u78 Z2375 78),Z3546⟩,⟨(R u79 Z773 79),(R u32 Z1558 32),Z2630,Z3938⟩⟩,⟨⟨(R u65 Z71 65),Z1019,(R u101 Z1996 101),Z2911⟩,⟨Z403,(R u32 Z1191 32),Z2218,(R Z3209 u122 122)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1391,Z2439,Z3668⟩,⟨(R u78 Z816 78),(R (R Z1737 u33 33) u42 42),Z2686,Z4047⟩⟩,⟨⟨(R u65 Z130 65),Z1041,(R u36 Z2029 36),(R u121 Z2943 121)⟩,⟨(R u78 Z486 78),Z1227,Z2276,Z3325⟩,⟨Z615,(R Z1445 u96 96),Z2485,Z3813⟩,⟨Z921,Z1810,(R Z2776 u53 53),(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨Z173,(R u85 Z1103 85),(R (R Z2086 u33 33) u42 42),Z3096⟩,⟨Z512,Z1305,(R (R Z2354 u14 14) u42 42),Z3491⟩,⟨(R u78 Z721 78),(R u32 Z1504 32),Z2579,Z3909⟩,⟨Z943,(R u101 Z1891 101),Z2812,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z985 u81 81),Z1958,Z2894⟩,⟨(R u79 Z334 79),(R u85 Z1159 85),Z2185,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2406 u15 15) u63 63),Z3613⟩,⟨Z777,(R (R Z1601 u96 96) u127 127),Z2642,Z4024⟩⟩,⟨⟨(R u1 Z91 1),Z1026,(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨(R u1 Z408 1),(R u32 Z1197 32),Z2222,Z3304⟩,⟨Z594,Z1423,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3743⟩,⟨Z894,(R (R Z1761 u97 97) u100 100),(R Z2697 u100 100),Z4057⟩⟩,⟨⟨Z149,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2047,(R u121 Z3028 121)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u57 Z1242 57),(R u37 Z2287 37),Z3352⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1456 21),(R u57 Z2490 57),Z3820⟩,⟨Z925,(R (R Z1814 u97 97) u100 100),Z2791,Z4138⟩⟩,⟨⟨Z181,(R u85 Z1107 85),(R u121 Z2102 121),(R Z3100 u122 122)⟩,⟨Z521,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2361 106),Z3500⟩,⟨(R u79 Z752 79),(R u32 Z1515 32),(R Z2588 u122 122),Z3915⟩,⟨Z954,(R u37 Z1906 37),Z2838,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z967,(R u37 Z1913 37),(R (R Z2858 u117 117) u127 127)⟩,⟨(R u78 Z284 78),(R u85 Z1112 85),(R u106 Z2152 106),(R u57 Z3111 57)⟩,⟨(R Z538 u15 15),Z1326,(R u106 (R u78 Z2368 78) 106),Z3517⟩,⟨(R u79 Z761 79),(R u78 Z1543 78),Z2594,Z3924⟩⟩,⟨⟨(R u65 Z63 65),Z1001,(R u37 Z1970 37),Z2903⟩,⟨(R u79 Z346 79),(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3188⟩,⟨Z558,Z1370,(R u79 Z2415 79),Z3642⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2674,Z4031⟩⟩,⟨⟨(R u65 Z116 65),Z1033,Z2019,(R u121 Z2936 121)⟩,⟨Z455,Z1205,Z2256,(R (R Z3315 u96 96) u127 127)⟩,⟨Z608,Z1434,Z2467,Z3752⟩,⟨Z900,(R u36 Z1774 36),Z2765,(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨(R u36 Z156 36),Z1076,(R Z2058 u100 100),(R Z3050 u127 127)⟩,⟨Z499,(R u121 Z1265 121),(R u101 Z2317 101),Z3420⟩,⟨(R u78 Z706 78),(R u85 Z1487 85),Z2560,Z3866⟩,⟨(R Z930 u81 81),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2797,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z971,(R u101 Z1934 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z288 78),(R u21 Z1131 21),(R (R u106 Z2164 106) u122 122),(R u121 Z3150 121)⟩,⟨(R u79 Z543 79),(R Z1337 u122 122),(R u106 Z2372 106),Z3524⟩,⟨(R u79 Z766 79),(R Z1548 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3933⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1987 101),Z2908⟩,⟨Z400,(R u32 Z1187 32),Z2206,Z3200⟩,⟨Z570,Z1388,(R Z2429 u127 127),Z3663⟩,⟨(R u79 Z810 79),(R u36 Z1724 36),Z2680,Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1038,Z2025,(R u121 Z2940 121)⟩,⟨(R (R Z481 u14 14) u42 42),Z1220,(R u106 Z2265 106),Z3321⟩,⟨Z612,(R Z1441 u96 96),Z2482,Z3756⟩,⟨(R Z906 u17 17),(R Z1791 u33 33),Z2770,Z4129⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1081 21),(R u57 Z2076 57),Z3086⟩,⟨(R u106 (R u78 Z503 78) 106),(R u121 Z1277 121),Z2332,Z3428⟩,⟨(R u78 Z718 78),Z1496,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R Z934 u81 81),(R u37 Z1879 37),(R Z2803 u117 117),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z981,(R u101 Z1939 101),Z2887⟩,⟨Z300,(R u21 Z1144 21),(R (R u106 Z2169 106) u122 122),Z3168⟩,⟨Z547,Z1341,Z2382,Z3557⟩,⟨(R u79 Z774 79),(R (R Z1579 u15 15) u63 63),Z2636,(R (R Z3939 u63 63) u127 127)⟩⟩,⟨⟨Z87,Z1020,(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨Z404,(R u32 Z1193 32),Z2219,(R Z3210 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1392,Z2444,Z3670⟩,⟨(R u78 Z818 78),(R u106 Z1755 106),Z2688,(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨Z139,(R u21 Z1044 21),(R u36 Z2030 36),(R u121 Z2944 121)⟩,⟨Z488,(R Z1230 u96 96),(R u37 Z2278 37),Z3326⟩,⟨Z616,(R Z1446 u96 96),Z2486,Z3816⟩,⟨Z922,Z1811,(R Z2777 u53 53),Z4133⟩⟩,⟨⟨Z175,(R u85 Z1104 85),(R u121 (R u106 Z2093 106) 121),Z3097⟩,⟨Z515,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2356 106),Z3495⟩,⟨(R u78 Z722 78),Z1507,Z2580,Z3910⟩,⟨Z944,(R u101 Z1895 101),Z2813,(R (R Z4164 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z989,(R u37 Z1959 37),Z2895⟩,⟨(R u79 Z335 79),(R u85 Z1166 85),Z2188,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z554,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u63 63),Z3632⟩,⟨(R u32 Z794 32),(R u32 Z1609 32),Z2643,Z4025⟩⟩,⟨⟨(R u1 Z92 1),Z1028,Z2009,(R u57 Z2927 57)⟩,⟨(R u1 Z414 1),(R u32 Z1199 32),(R u106 Z2250 106),Z3307⟩,⟨Z599,Z1424,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3745⟩,⟨Z896,Z1765,(R Z2698 u100 100),Z4058⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1060 85),Z2051,(R u121 Z3029 121)⟩,⟨(R u106 Z495 106),(R u57 Z1245 57),(R u37 Z2290 37),Z3359⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1458 21),(R u121 Z2516 121),Z3821⟩,⟨Z926,(R u36 Z1822 36),Z2792,Z4139⟩⟩,⟨⟨Z184,(R u85 Z1108 85),(R u121 Z2106 121),(R Z3101 u122 122)⟩,⟨Z522,Z1315,(R u106 (R u78 Z2362 78) 106),Z3501⟩,⟨(R u79 Z755 79),Z1518,(R Z2589 u122 122),Z3916⟩,⟨Z956,(R u37 Z1907 37),Z2839,Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z968,(R u37 Z1915 37),Z2859⟩,⟨Z285,Z1128,(R u106 Z2154 106),(R u57 Z3112 57)⟩,⟨(R u79 Z539 79),Z1328,Z2369,Z3519⟩,⟨(R u79 Z763 79),Z1544,Z2610,Z3930⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1010 u28 28) u148 148),(R u37 Z1972 37),Z2905⟩,⟨(R Z378 u136 136),(R u85 Z1171 85),Z2202,Z3192⟩,⟨Z565,Z1372,(R u79 Z2417 79),Z3645⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2675,Z4032⟩⟩,⟨⟨(R u65 Z117 65),Z1035,Z2020,(R u121 Z2937 121)⟩,⟨Z459,Z1214,Z2259,Z3317⟩,⟨Z609,Z1435,Z2471,Z3753⟩,⟨Z901,(R u36 Z1775 36),Z2766,Z4124⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1077 21),(R Z2059 u100 100),Z3052⟩,⟨(R u106 Z500 106),(R u121 Z1268 121),(R u101 Z2322 101),Z3422⟩,⟨(R u78 Z709 78),(R u85 Z1488 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R Z931 u81 81),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2798,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z972,(R u101 Z1936 101),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u78 Z290 78),(R u21 Z1133 21),(R (R u106 Z2166 106) u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z544 79),(R Z1338 u122 122),(R u106 (R u78 Z2373 78) 106),Z3525⟩,⟨(R u79 Z771 79),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1988 101),Z2909⟩,⟨Z401,Z1189,Z2207,(R Z3205 u122 122)⟩,⟨Z576,Z1389,Z2435,Z3665⟩,⟨(R u79 Z812 79),(R u36 Z1725 36),Z2682,Z4043⟩⟩,⟨⟨(R u65 Z128 65),Z1039,Z2026,(R u121 Z2941 121)⟩,⟨(R (R Z482 u14 14) u42 42),Z1221,Z2268,Z3322⟩,⟨Z613,(R Z1442 u96 96),Z2483,Z3757⟩,⟨(R Z908 u17 17),Z1808,Z2771,Z4130⟩⟩,⟨⟨Z162,(R u21 Z1083 21),(R u57 Z2080 57),Z3088⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1282 u81 81),Z2343,Z3488⟩,⟨(R u78 Z719 78),Z1500,Z2571,Z3902⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117),(R (R Z4153 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z982,(R u101 Z1941 101),Z2889⟩,⟨(R u79 Z331 79),(R u85 Z1156 85),Z2170,Z3178⟩,⟨Z548,Z1352,Z2383,Z3608⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2639,Z4017⟩⟩,⟨⟨Z88,Z1021,(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨Z405,Z1195,Z2220,Z3301⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1393,Z2450,Z3703⟩,⟨Z821,(R u106 Z1756 106),Z2691,Z4055⟩⟩,⟨⟨Z141,(R u21 Z1046 21),Z2045,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u106 Z489 106),Z1235,(R u37 Z2281 37),Z3327⟩,⟨Z617,Z1447,Z2487,Z3817⟩,⟨Z923,(R (R Z1812 u97 97) u100 100),(R Z2778 u53 53),Z4134⟩⟩,⟨⟨Z178,(R u85 Z1105 85),(R u121 (R u106 Z2096 106) 121),Z3098⟩,⟨Z516,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2358,Z3496⟩,⟨(R u78 Z723 78),(R u32 Z1511 32),Z2583,Z3911⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2830 u53 53) u63 63),(R (R Z4166 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z990,(R u37 Z1960 37),Z2897⟩,⟨Z336,(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z555 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2409,Z3635⟩,⟨Z795,(R u32 Z1614 32),Z2644,Z4026⟩⟩,⟨⟨(R u1 Z102 1),Z1029,Z2011,(R u57 Z2928 57)⟩,⟨(R u65 Z434 65),(R u32 Z1200 32),(R u106 Z2252 106),(R (R Z3312 u96 96) u127 127)⟩,⟨Z600,Z1428,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨Z897,(R u36 Z1770 36),(R Z2699 u100 100),Z4061⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1062 85),Z2052,(R u121 Z3039 121)⟩,⟨(R u78 Z496 78),(R u57 Z1248 57),(R u101 Z2304 101),Z3412⟩,⟨(R u78 Z654 78),(R u85 Z1475 85),Z2541,Z3823⟩,⟨Z927,(R u36 Z1831 36),Z2793,(R (R Z4140 u63 63) u127 127)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1109 85),(R u121 Z2109 121),(R Z3102 u122 122)⟩,⟨Z528,Z1316,(R u78 Z2365 78),Z3503⟩,⟨(R u79 Z757 79),(R u78 Z1532 78),(R Z2591 u122 122),(R (R Z3917 u63 63) u127 127)⟩,⟨(R Z957 u17 17),(R u37 Z1908 37),Z2842,(R Z957 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z969,(R u101 Z1932 101),Z2875⟩,⟨Z286,Z1129,(R u106 Z2156 106),(R u121 Z3137 121)⟩,⟨Z541,Z1331,(R u78 Z2370 78),Z3521⟩,⟨(R u79 Z764 79),(R u78 Z1545 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2906⟩,⟨Z389,Z1180,Z2203,Z3198⟩,⟨Z566,Z1373,(R u79 Z2421 79),Z3649⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2677,(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z118 65),Z1036,(R u36 Z2022 36),(R u121 Z2938 121)⟩,⟨Z462,Z1215,(R u106 Z2261 106),Z3318⟩,⟨Z610,Z1436,Z2477,Z3754⟩,⟨Z903,Z1782,Z2767,Z4125⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1078 21),(R Z2060 u100 100),Z3084⟩,⟨(R u106 Z501 106),(R u121 Z1271 121),Z2325,Z3424⟩,⟨(R u78 Z712 78),(R u85 Z1490 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3895⟩,⟨(R Z932 u81 81),(R u37 Z1873 37),Z2799,(R (R Z4147 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z979,(R u101 Z1937 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z293 78),(R u21 Z1140 21),(R (R u106 Z2167 106) u122 122),Z3158⟩,⟨(R u79 Z545 79),(R Z1339 u122 122),(R u106 (R u78 Z2374 78) 106),Z3545⟩,⟨(R u79 Z772 79),(R u32 Z1554 32),Z2627,Z3937⟩⟩,⟨⟨(R u65 Z70 65),Z1018,(R u101 Z1995 101),Z2910⟩,⟨Z402,(R u32 Z1190 32),Z2217,(R Z3207 u122 122)⟩,⟨(R (R Z586 u28 28) u140 140),Z1390,Z2437,Z3666⟩,⟨(R u78 Z814 78),(R u36 Z1728 36),Z2684,Z4046⟩⟩,⟨⟨(R u65 Z129 65),Z1040,(R u36 Z2028 36),(R u121 Z2942 121)⟩,⟨(R (R Z484 u14 14) u42 42),Z1224,(R Z2274 u100 100),Z3323⟩,⟨Z614,(R Z1443 u96 96),Z2484,Z3810⟩,⟨Z920,Z1809,Z2773,Z4131⟩⟩,⟨⟨Z172,(R u21 Z1085 21),(R u57 Z2083 57),Z3095⟩,⟨(R u106 Z505 106),Z1288,(R (R Z2351 u14 14) u42 42),Z3489⟩,⟨(R u78 Z720 78),(R u32 Z1501 32),Z2577,Z3908⟩,⟨Z941,(R u101 Z1889 101),Z2806,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z983 u81 81),Z1957,Z2893⟩,⟨Z332,(R u85 Z1157 85),Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z550 79),Z1358,Z2387,Z3610⟩,⟨(R u79 Z776 79),(R u79 Z1596 79),Z2641,Z4018⟩⟩,⟨⟨(R u1 Z90 1),Z1024,(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨Z406,(R u32 Z1196 32),Z2221,Z3302⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1422,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z883,(R u106 Z1758 106),(R Z2696 u100 100),Z4056⟩⟩,⟨⟨Z146,(R u21 Z1050 21),Z2046,(R u121 Z3027 121)⟩,⟨(R u78 Z491 78),(R u57 Z1239 57),(R u37 Z2284 37),Z3328⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1449 21),Z2488,Z3818⟩,⟨Z924,(R (R Z1813 u97 97) u100 100),Z2790,Z4137⟩⟩,⟨⟨Z179,(R u85 Z1106 85),(R u121 (R u106 Z2100 106) 121),(R Z3099 u122 122)⟩,⟨Z520,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3498⟩,⟨(R u79 Z751 79),(R u32 Z1513 32),Z2586,Z3914⟩,⟨Z946,Z1905,(R (R Z2832 u53 53) u63 63),(R (R Z4167 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z992,(R u37 Z1961 37),Z2899⟩,⟨(R u79 Z343 79),(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3186⟩,⟨(R u79 Z556 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3639⟩,⟨(R u32 Z796 32),(R u32 Z1620 32),Z2645,Z4027⟩⟩,⟨⟨(R u1 Z103 1),Z1030,(R u36 Z2016 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z446 65),Z1201,(R u106 Z2253 106),(R (R Z3313 u96 96) u127 127)⟩,⟨Z601,Z1429,Z2464,Z3747⟩,⟨Z898,(R u36 Z1771 36),Z2753,Z4062⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1066 85),Z2053,(R u121 Z3040 121)⟩,⟨(R u78 Z497 78),(R u57 Z1251 57),(R u101 Z2310 101),Z3415⟩,⟨(R u78 Z703 78),(R u85 Z1481 85),Z2548,Z3825⟩,⟨Z928,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2794,Z4141⟩⟩,⟨⟨(R Z192 u100 100),(R u85 Z1110 85),(R u106 Z2144 106),(R Z3104 u122 122)⟩,⟨Z532,Z1319,(R u106 Z2366 106),Z3505⟩,⟨(R u79 Z759 79),Z1533,(R Z2592 u122 122),Z3922⟩,⟨(R Z959 u17 17),(R u37 Z1910 37),Z2851,(R Z959 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
