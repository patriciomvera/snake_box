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
private def s2739157 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118005452542083208) (lf 51682885648454) (lf 3244397)) (node (lf 92919001391241) (lf 132503030833321) (lf 59380406698020) (lf 1335398)) (node (lf 10256777044238822162438) (lf 1564859) (lf 62129789829168) (lf 15301640264)) (node (lf 123705863905425) (lf 7315497029) (lf 3293461) (lf 123705863905425))) (node (node (lf 1089541) (lf 1417261) (lf 68725987057741) (lf 9663963152)) (node (lf 927837190414786694) (lf 32988905898004) (lf 495452590436827174) (lf 11275124776)) (node (lf 119307817394313) (lf 1613893) (lf 67076786634802) (lf 15772418144)) (node (lf 55528894275589) (lf 6375989319) (lf 3326247) (lf 55528894275589))) (node (node (lf 1543577607) (lf 15906218125) (lf 53332690034775) (lf 10939990040)) (node (lf 1220629) (lf 12416614552) (lf 68727060930637) (lf 138550545711156)) (node (lf 12684894357) (lf 47833655336967) (lf 139104127525053) (lf 138554572243056)) (node (lf 56628003282983) (lf 62127843418185) (lf 3195205) (lf 56628003282983))) (node (node (lf 22541666164741) (lf 62125695688745) (lf 53332622934096) (lf 11275624488)) (node (lf 10268876933) (lf 8389107765) (lf 1957999) (lf 15033172035)) (node (lf 999903581216882830) (lf 647235) (lf 3227907) (lf 999903581216882830)) (node (lf 26391030841380) (lf 1080987069898670284) (lf 3277139) (lf 26391030841380)))) (node (node (node (lf 286727) (lf 483373) (lf 15101272217) (lf 3211631)) (node (lf 112709673787525) (lf 1080961229026328720) (lf 129757943210180) (lf 16107044899)) (node (lf 1253401) (lf 4228259873) (lf 141303419314353) (lf 16107044936)) (node (lf 417827) (lf 14832771277) (lf 3277079) (lf 417827))) (node (node (lf 2483200005) (lf 4094009381) (lf 139103322218715) (lf 9664118800)) (node (lf 114909770817673) (lf 101167217803412) (lf 16108036264) (lf 138549740404776)) (node (lf 7969714099905612644488) (lf 55530505150469) (lf 2072701) (lf 15301697636)) (node (lf 99517413531813) (lf 14966989007) (lf 3260715) (lf 99517413531813))) (node (node (lf 4764917767) (lf 7449485359) (lf 15101321435) (lf 10201096216)) (node (lf 1243022086067363858) (lf 8254890043) (lf 110016382146554406048989228) (lf 704566)) (node (lf 990879889287708812) (lf 98530627489893313900199942) (lf 139104060407996) (lf 990879889287708812)) (node (lf 56628540203047) (lf 53331750363153) (lf 3162439) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 62125695672361) (lf 9445746397716005191888) (lf 1335350)) (node (lf 1482901) (lf 12685107381) (lf 13503516619794991923246) (lf 835651)) (node (lf 6509830169) (lf 1679555) (lf 3318163) (lf 6509830169)) (node (lf 97318121824421) (lf 12470404365078690807826) (lf 3277149) (lf 97318121824421)))) (node (node (node (lf 1204357) (lf 1433773) (lf 6241869907) (lf 3342703)) (node (lf 13758472325) (lf 3959873587) (lf 1062977070777794724) (lf 98967321215016)) (node (lf 18143619751945) (lf 4161142816) (lf 9445818464107209818288) (lf 835670)) (node (lf 1351717) (lf 13758931085) (lf 3178789) (lf 1351717))) (node (node (lf 9463472261) (lf 11879686309) (lf 16980386013) (lf 9664380944)) (node (lf 7674638256168252850312) (lf 34638307680279) (lf 876643) (lf 12080185396)) (node (lf 1532059) (lf 15369609413) (lf 68726792364093) (lf 876646)) (node (lf 125906229469349) (lf 16040714383) (lf 3178813) (lf 125906229469349))) (node (node (lf 11208302727) (lf 11879702695) (lf 1843423) (lf 123155503644696)) (node (lf 99516071190675) (lf 12685107355) (lf 132507057823949) (lf 876598)) (node (lf 10403111055) (lf 44535120453641) (lf 17249050865) (lf 10403111055)) (node (lf 88859811120685952352403462) (lf 101553901350691461298487312) (lf 3162443) (lf 88859811120685952352403462))) (node (node (lf 79791760533807327459983364) (lf 7583703081) (lf 9445746397715736690848) (lf 1597603)) (node (lf 47830433718291) (lf 139100905971885) (lf 16040714415) (lf 1597547)) (node (lf 1319057) (lf 1925327) (lf 3211529) (lf 1319057)) (node (lf 97318121808009) (lf 14765719748) (lf 3244383) (lf 97318121808009)))) (node (node (node (lf 1597575) (lf 1532079) (lf 14967087323) (lf 3277179)) (node (lf 13892722831) (lf 33538661720085) (lf 60480052543558) (lf 11274879016)) (node (lf 17593863929864) (lf 581699) (lf 1007667) (lf 16912449622)) (node (lf 55528894308389) (lf 1695823) (lf 3326245) (lf 55528894308389))) (node (node (lf 13221601413) (lf 11611185293) (lf 16980353229) (lf 15771762704)) (node (lf 3422724115) (lf 30239925518358) (lf 1941613) (lf 12080431156)) (node (lf 10403094669) (lf 1630279) (lf 68726725247036) (lf 16107044971)) (node (lf 6641602578041397330052) (lf 62127843434569) (lf 3277119) (lf 6641602578041397330052))) (node (node (lf 13745036271623) (lf 16040452239) (lf 53332690051153) (lf 15771828248)) (node (lf 10268876933) (lf 4094124085) (lf 139104127590605) (lf 589891)) (node (lf 999887088542466190) (lf 43985364615176) (lf 141304157569248) (lf 999887088542466190)) (node (lf 26940786663461) (lf 132506252353741) (lf 3293515) (lf 26940786663461))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 1876069) (lf 15033172003)) (node (lf 47832446984211) (lf 1564735) (lf 62129856946225) (lf 16912449603)) (node (lf 15100813457) (lf 5436448837) (lf 3326217) (lf 15100813457)) (node (lf 128104984289417) (lf 120960776175764) (lf 3309923) (lf 128104984289417))))) (node (node (node (node (lf 286725) (lf 8560118009301034123400) (lf 51682885648406) (lf 3260781)) (node (lf 1155085) (lf 132503030833297) (lf 55531914428452) (lf 1925155)) (node (lf 10268893331) (lf 1564847) (lf 508967238280806448) (lf 835656)) (node (lf 1335331) (lf 7315628109) (lf 3326229) (lf 1335331))) (node (node (lf 1409359877) (lf 3288703013) (lf 1567305453124927564) (lf 10939924496)) (node (lf 26940249612297) (lf 103916265447589) (lf 132506789388457) (lf 11275165736)) (node (lf 119309428072601) (lf 55530505183301) (lf 8389615707) (lf 131956428636256)) (node (lf 88253503491431971867082756) (lf 7449731143) (lf 3162411) (lf 88253503491431971867082756))) (node (node (lf 2617319431) (lf 1433647) (lf 53332690001999) (lf 92369177608216)) (node (lf 29138736029715) (lf 12416516248) (lf 68727060930605) (lf 548918)) (node (lf 14832607381) (lf 56629748359175) (lf 140754468831452) (lf 14832607381)) (node (lf 30239321546759) (lf 62128917192781) (lf 3227973) (lf 30239321546759))) (node (node (lf 40133852209157) (lf 3288719377) (lf 53332622934048) (lf 12080021539)) (node (lf 12147957909) (lf 8389107757) (lf 62129856897103) (lf 15033983072)) (node (lf 1318945) (lf 745551) (lf 3252619) (lf 1318945)) (node (lf 22542538801160) (lf 1008921229322190992) (lf 3178845) (lf 22542538801160)))) (node (node (node (lf 548883) (lf 385059) (lf 15034163352) (lf 3244399)) (node (lf 11611021453) (lf 3691421747) (lf 129757943210148) (lf 16107462768)) (node (lf 18143619768341) (lf 4094042145) (lf 132506789224625) (lf 16912449608)) (node (lf 811043) (lf 15906513101) (lf 3293463) (lf 811043))) (node (node (lf 4630683653) (lf 7315234853) (lf 16980353243) (lf 9664225296)) (node (lf 6493974569610265067656) (lf 103366241058964) (lf 1925227) (lf 12080037940)) (node (lf 7969822190145161576596) (lf 11953940561512800755778) (lf 68727732019293) (lf 15772450916)) (node (lf 95119098552453) (lf 16040730831) (lf 3309867) (lf 95119098552453))) (node (node (lf 4765048839) (lf 4228243495) (lf 15101321435) (lf 13087473688)) (node (lf 10182836929063844724740) (lf 4228341811) (lf 110016824881924623630434348) (lf 15033172022)) (node (lf 990895282853200020) (lf 98531217785703672605851654) (lf 1153060608667254972) (lf 990895282853200020)) (node (lf 56628540137479) (lf 62127843385361) (lf 3227975) (lf 56628540137479))) (node (node (lf 40134926016521) (lf 3288702993) (lf 8302034753247350751392) (lf 548899)) (node (lf 12147925125) (lf 139100906021045) (lf 16175194319) (lf 1597542)) (node (lf 6509830161) (lf 1794253) (lf 3326211) (lf 6509830161)) (node (lf 92919941079177) (lf 14832836805) (lf 3293533) (lf 92919941079177)))) (node (node (node (lf 1335429) (lf 1417379) (lf 8255152219) (lf 3252619)) (node (lf 918828891648401540) (lf 3691405331) (lf 61029808365639) (lf 11274731560)) (node (lf 17593863946260) (lf 4026925088) (lf 9445818463007429755056) (lf 876630)) (node (lf 29140078370853) (lf 14832738445) (lf 3195173) (lf 29140078370853))) (node (node (lf 11074084997) (lf 12685025453) (lf 1843421) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 1007723) (lf 12080300084)) (node (lf 1794203) (lf 13758931077) (lf 68727664902236) (lf 1925222)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 3277117) (lf 99517413499013))) (node (node (lf 11208351879) (lf 12819243183) (lf 1827035) (lf 125354526933016)) (node (lf 12147925139) (lf 12819325083) (lf 132507057823917) (lf 1925174)) (node (lf 12819062927) (lf 43985364631620) (lf 17249050849) (lf 12819062927)) (node (lf 96218610196615) (lf 132506252353743) (lf 3195211) (lf 96218610196615))) (node (node (lf 79791760605864921497911300) (lf 62125695639569) (lf 9445746396616225063072) (lf 1335368)) (node (lf 30238247673863) (lf 16980091061) (lf 1080995317913600174) (lf 1925315)) (node (lf 1843361) (lf 1794243) (lf 3227913) (lf 1843361)) (node (lf 128104984289445) (lf 14765719700) (lf 3277151) (lf 128104984289445)))) (node (node (node (lf 1335443) (lf 1925295) (lf 122060556427418) (lf 3309947)) (node (lf 11745222791) (lf 32988906012708) (lf 60480052543526) (lf 11274993704)) (node (lf 101715094462601) (lf 680003) (lf 811091) (lf 125359358771296)) (node (lf 55528088969221) (lf 5436465223) (lf 3211559) (lf 55528088969221))) (node (node (lf 13221666949) (lf 15906218149) (lf 1810637) (lf 131951059927056)) (node (lf 5570207763) (lf 34088551759894) (lf 68727060930661) (lf 12080472116)) (node (lf 12684845197) (lf 47834058006599) (lf 141304224653533) (lf 16108052592)) (node (lf 8412490009117514285188) (lf 62128917192783) (lf 3326271) (lf 8412490009117514285188))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 53332690051105) (lf 131951596797976)) (node (lf 12147957909) (lf 8389107771) (lf 139104127590573) (lf 1597512)) (node (lf 999903581619568790) (lf 647245) (lf 3162371) (lf 999903581619568790)) (node (lf 22542605918217) (lf 123709085556881) (lf 3342667) (lf 22542605918217))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 59930162520101) (lf 15033720928)) (node (lf 47832446984199) (lf 4228341815) (lf 62129856716849) (lf 16913031292)) (node (lf 10805780625) (lf 6241787981) (lf 3178773) (lf 10805780625)) (node (lf 6789194545579406164104) (lf 52232641470535) (lf 3342691) (lf 6789194545579406164104))))) (node (node (node (node (lf 548869) (lf 8560118009301034107016) (lf 47834259308566) (lf 3309933)) (node (lf 9731940485) (lf 132503030800529) (lf 59380406452260) (lf 1335403)) (node (lf 10268893319) (lf 4228358193) (lf 62129789599792) (lf 876616)) (node (lf 303139) (lf 7315496973) (lf 3211543) (lf 303139))) (node (node (lf 2483101701) (lf 4094042157) (lf 1567320846287716428) (lf 92368640737296)) (node (lf 2951695242168969035784) (lf 103366442524836) (lf 16108036324) (lf 15771959336)) (node (lf 119309428007049) (lf 42336097181701) (lf 8389615675) (lf 138553498501216)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3195179) (lf 88255274378863047984037892))) (node (node (lf 4764803079) (lf 3288719399) (lf 1576312652513886286) (lf 98966247473176)) (node (lf 29138736029701) (lf 4228358203) (lf 68726792429645) (lf 1597494)) (node (lf 14832607373) (lf 56630687948871) (lf 140754468831420) (lf 14832607373)) (node (lf 56628540153895) (lf 53331750395921) (lf 3293509) (lf 56628540153895))) (node (node (lf 40134925950981) (lf 7583703087) (lf 53332622835744) (lf 12080930868)) (node (lf 12147925125) (lf 68723570810925) (lf 62129856897071) (lf 15301640259)) (node (lf 2214797329) (lf 876635) (lf 3260675) (lf 2214797329)) (node (lf 26391030841352) (lf 6107619411) (lf 3195229) (lf 26391030841352)))) (node (node (node (lf 9518817198302440767492) (lf 876603) (lf 1794139) (lf 3285391)) (node (lf 13758505101) (lf 3959857203) (lf 127558718357668) (lf 16912449571)) (node (lf 13745439023113) (lf 4161241136) (lf 9445818464107210014896) (lf 15033172054)) (node (lf 1351843) (lf 14832738501) (lf 3178785) (lf 1351843))) (node (node (lf 4630814725) (lf 4094009357) (lf 1810651) (lf 13087408144)) (node (lf 7674566190327676371080) (lf 846777897163456660) (lf 893035) (lf 12080144436)) (node (lf 7969822190145161560200) (lf 11953832472922519257092) (lf 68727732019261) (lf 131956697071716)) (node (lf 125905692598437) (lf 14027448463) (lf 3326251) (lf 125905692598437))) (node (node (lf 9597689991) (lf 7449468967) (lf 15101321423) (lf 10201137176)) (node (lf 1243022085866012676) (lf 8254906427) (lf 110016824868412175078228012) (lf 15301640246)) (node (lf 990895282853200012) (lf 98531217821735768159698950) (lf 17248805055) (lf 990895282853200012)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 3293511) (lf 88858040197222780681601030))) (node (node (lf 40134926082057) (lf 7583703085) (lf 9445746397716005191840) (lf 1597475)) (node (lf 1237015) (lf 16980091067) (lf 16175194287) (lf 876611)) (node (lf 1297089471455625232) (lf 1925325) (lf 3350935) (lf 1297089471455625232)) (node (lf 101716705222823) (lf 14564237461) (lf 3342685) (lf 101716705222823)))) (node (node (node (lf 1597573) (lf 1925293) (lf 6376087635) (lf 3187075)) (node (lf 9731956871) (lf 1482805) (lf 56631493189671) (lf 11274838056)) (node (lf 13745371906056) (lf 1597507) (lf 1007715) (lf 1925206)) (node (lf 55528357437477) (lf 15906480269) (lf 3227941) (lf 55528357437477))) (node (node (lf 13221568645) (lf 11879686285) (lf 15101305037) (lf 125353990062096)) (node (lf 1204243) (lf 34088551858214) (lf 1941739) (lf 123157382692916)) (node (lf 14698373275) (lf 15369543813) (lf 68727664902204) (lf 16107044966)) (node (lf 125906229502117) (lf 1712209) (lf 3162431) (lf 125906229502117))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 1827023) (lf 10201382936)) (node (lf 1220755) (lf 104466222637210) (lf 139104396091597) (lf 16107044918)) (node (lf 14966546575) (lf 40136872591368) (lf 17248952545) (lf 14966546575)) (node (lf 95668720124038) (lf 123709085573265) (lf 3244363) (lf 95668720124038))) (node (node (lf 84122371432583) (lf 7583703057) (lf 6913040483) (lf 704547)) (node (lf 47830433718279) (lf 16980091053) (lf 1974385) (lf 16107044931)) (node (lf 10805780625) (lf 1053962173398220994) (lf 3260681) (lf 10805780625)) (node (lf 128104447385737) (lf 14497120404) (lf 3293535) (lf 128104447385737)))) (node (node (node (lf 1597587) (lf 1925307) (lf 1810525) (lf 3342715)) (node (lf 13892706439) (lf 32988906012692) (lf 56631426072614) (lf 123156577386536)) (node (lf 119307280507017) (lf 811075) (lf 811059) (lf 15033221216)) (node (lf 29140078338053) (lf 6376005711) (lf 3227943) (lf 29140078338053))) (node (node (lf 13221798021) (lf 12684992653) (lf 2072797) (lf 138548129792016)) (node (lf 10403094675) (lf 101716973658265) (lf 62129722662989) (lf 15772057652)) (node (lf 14832328845) (lf 56630151028807) (lf 141304224653501) (lf 16912449643)) (node (lf 1368103) (lf 53331750412305) (lf 3350935) (lf 1368103))) (node (node (lf 40133852209159) (lf 1450033) (lf 53332689952801) (lf 138548666662936)) (node (lf 1253525) (lf 68723570860085) (lf 8855504637150434525356) (lf 704579)) (node (lf 999903581619568782) (lf 745549) (lf 3187075) (lf 999903581619568782)) (node (lf 26940786663433) (lf 132505178579089) (lf 3178833) (lf 26940786663433))) (node (node (lf 92918464454789) (lf 132503030849681) (lf 59930162274341) (lf 15302156388)) (node (lf 10256632912558071889926) (lf 4228309039) (lf 62129722499121) (lf 704584)) (node (lf 15100813465) (lf 7315529805) (lf 3227925) (lf 15100813465)) (node (lf 8560118009301034123428) (lf 47834326425623) (lf 3178861) (lf 8560118009301034123428))))) (node (node (node (node (lf 155655) (lf 385069) (lf 51682885550102) (lf 3342701)) (node (lf 95117487743109) (lf 1080961229026328744) (lf 130307766132933) (lf 1925283)) (node (lf 83573018345606) (lf 4228358177) (lf 62129655382064) (lf 1925192)) (node (lf 319523) (lf 14027432133) (lf 3227927) (lf 319523))) (node (node (lf 4630585349) (lf 7315267629) (lf 15101305051) (lf 98965710602256)) (node (lf 114908697059465) (lf 103366442524820) (lf 15638233256) (lf 131952670539816)) (node (lf 6789122479188201341064) (lf 55530236715013) (lf 13946297033705294348346) (lf 15301656676)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 3244331) (lf 88255274414894044026257412))) (node (node (lf 2617434119) (lf 4228259887) (lf 1576312102422495310) (lf 10200989720)) (node (lf 1243006692703223812) (lf 4094124083) (lf 68726792429613) (lf 589878)) (node (lf 846764701211852940) (lf 56630687883271) (lf 140754468700348) (lf 846764701211852940)) (node (lf 56627600613383) (lf 62128917192777) (lf 3342661) (lf 56627600613383))) (node (node (lf 22541666230281) (lf 3288703017) (lf 53332488618016) (lf 442403)) (node (lf 1220741) (lf 11658900734477227950124) (lf 13503521126143666798638) (lf 15302418532)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 3293443) (lf 53328528744465)) (node (lf 26391030824968) (lf 5839151123) (lf 3244381) (lf 26391030824968)))) (node (node (node (lf 1106053) (lf 10994736881380318609442) (lf 6376104027) (lf 3309935)) (node (lf 11610988677) (lf 3557187603) (lf 129757741613220) (lf 16912769148)) (node (lf 18143619768329) (lf 4161241120) (lf 8892402629997261095088) (lf 15301640278)) (node (lf 1368227) (lf 15906480325) (lf 3211553) (lf 1368227))) (node (node (lf 2508919334607006007301) (lf 7315365933) (lf 15101305037) (lf 9664266256)) (node (lf 7674638256168252850316) (lf 34638307680295) (lf 909419) (lf 13087703092)) (node (lf 1269907) (lf 11953940561512599404548) (lf 68727731888189) (lf 138553766936676)) (node (lf 99517145063557) (lf 14966972559) (lf 3211569) (lf 99517145063557))) (node (node (lf 10134560903) (lf 7449600047) (lf 15101321423) (lf 10201251864)) (node (lf 10268876947) (lf 12819341499) (lf 139104396091621) (lf 835638)) (node (lf 990895282853150860) (lf 40136939708425) (lf 140753462083774) (lf 990895282853150860)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 3342663) (lf 88859811084653856798556166))) (node (node (lf 79790579942186610048679940) (lf 3288670225) (lf 9445746397716005126304) (lf 1335363)) (node (lf 30238247673875) (lf 12685058221) (lf 132507191861423) (lf 1925187)) (node (lf 1319065) (lf 1695939) (lf 3178761) (lf 1319065)) (node (lf 101716705222821) (lf 14832672917) (lf 3211615) (lf 101716705222821)))) (node (node (node (lf 1335431) (lf 1433763) (lf 8255168603) (lf 3219847)) (node (lf 11745239183) (lf 29140480991253) (lf 61029808136231) (lf 13087604776)) (node (lf 17593863946248) (lf 565315) (lf 1007699) (lf 16107044950)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 3309861) (lf 29139809902597))) (node (node (lf 11074117765) (lf 12684992677) (lf 16980386013) (lf 9664512016)) (node (lf 1543675923) (lf 34088551858198) (lf 1958123) (lf 125356405981236)) (node (lf 12684894363) (lf 1026932878448541828) (lf 68727664771132) (lf 16912449638)) (node (lf 125906229436549) (lf 53331750412361) (lf 3211583) (lf 125906229436549))) (node (node (lf 1122313) (lf 12819226767) (lf 1843297) (lf 10201423896)) (node (lf 12147925139) (lf 1548349) (lf 139104396091565) (lf 16912449590)) (node (lf 855771900466610318) (lf 43985364631560) (lf 141304224686305) (lf 855771900466610318)) (node (lf 1384489) (lf 132505178595473) (lf 3260747) (lf 1384489))) (node (node (lf 92918464454791) (lf 91882494582086001678942224) (lf 106993846205060452603936802) (lf 1335382)) (node (lf 47832447000599) (lf 1135011022429913260) (lf 62129856946257) (lf 16107724912)) (node (lf 15100813465) (lf 1679437) (lf 3293449) (lf 15100813465)) (node (lf 128105521225897) (lf 14765555860) (lf 3318163) (lf 128105521225897)))) (node (node (node (lf 873787397950718084) (lf 1053944579064430754) (lf 68725987057755) (lf 83572547584016)) (node (lf 13892968591) (lf 29140413874196) (lf 60480052314150) (lf 125355600674856)) (node (lf 119309428007063) (lf 1614019) (lf 679987) (lf 15033262176)) (node (lf 55528894341157) (lf 7449747535) (lf 3309863) (lf 55528894341157))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 1826911) (lf 10200834072)) (node (lf 84672462880915) (lf 12416614568) (lf 62129722662957) (lf 131953475846196)) (node (lf 14832607387) (lf 56630687899719) (lf 141304224522429) (lf 16913358972)) (node (lf 30239724216359) (lf 53331750395977) (lf 3178821) (lf 30239724216359))) (node (node (lf 40134925950983) (lf 3288719401) (lf 53332555735073) (lf 11274616867)) (node (lf 99516071190661) (lf 4094074925) (lf 9298240007368015970476) (lf 1597526)) (node (lf 999903581619536014) (lf 876621) (lf 3195139) (lf 999903581619536014)) (node (lf 26940786647049) (lf 132506252353681) (lf 3293521) (lf 26940786647049))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 59380406698052) (lf 835619)) (node (lf 10256777027746147745798) (lf 1432179320012849198) (lf 62129789829200) (lf 15033172040)) (node (lf 15100813457) (lf 6241755205) (lf 3277077) (lf 15100813457)) (node (lf 8560081976655523119240) (lf 52232641372183) (lf 3195245) (lf 8560081976655523119240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1002293c4b30a4d 0x10f42a44743867e 0xab23a3c2d70e8b 0x1d2607281b305de) (w 0x1d2e07281af0559 0xae23a6c3910125 0x101a3a7c49d0a3a 0x9640504751867e)) (q (w 0x133c01d83368ea7 0x1d562a183f107e6 0xada3abc069022d 0x147c20147598a32) (w 0x1d7614582b68eb7 0x1d7e09780d3028d 0x1d860818105003d 0xfca3b1c4750931))) (q (q (w 0x185c2e9476581c6 0x180e30686028ecf 0x87a3b4c1770251 0x102437f476b8606) (w 0x6c4395821e8edb 0x151a3b7c18d0352 0x161407e47718aa6 0x1dce0b7815681fb)) (q (w 0x49a07fc58501fd 0x5bc0ac458582de 0x1dde145829e8eeb 0x1de620e84b90a91) (w 0x1afa2b4c5690b15 0x17dc2ec458b81c6 0x1dee10783670b56 0x16b23bec0d7054d)))) (q (q (q (w 0x4a22d6c20f0ada 0x1474241477f81ba 0x1e0e17985468f03 0x161a3c2c16f0251) (w 0x10f41f945878c26 0x1aac15e86928f0f 0x1e2e118821e8f13 0x152a3c6c43d0f05)) (q (w 0x16ac107454b8972 0x1e3e21887708b57 0x1e460bb845108e1 0x1d823c1c4370f05) (w 0xa723b0c6770dbe 0x58c18947938516 0x1e5e0cc829a8f2b 0x83c2bd86150b45))) (q (q (w 0x5ac1894799818e 0x1e7628c85368f37 0x18223cfc3c708c9 0xd4a3d0c3670ece) (w 0x5ac23247a38642 0x1e9e14582b48f4b 0x342d386130ac1 0x123411d84de8f53)) (q (w 0xbc410f423b8912 0x1eb60cc81e08f57 0xfda3d7c4b90a0d 0xbac3d547b1883a) (w 0x1eae01681e285d7 0xae23d9c2e10a69 0x12ec28347b5837a 0x1ee6145829a8f6f))))) (q (q (q (q (w 0xad23ddc6130ba9 0x145424047bd860a 0x1f0613885068f7f 0x1f0e17682f5043d) (w 0x66424147c5829e 0x15ae2b6856a8f8f 0xc3a2b6c3c708cd 0x1f2e0b487c985c2)) (q (w 0x5a43e6c2e10625 0x1f4613881e48f9f 0x1f4e03683c706ad 0xae23eac06d06ad) (w 0x130c29a47d78516 0x1f6e0b8862a8fb3 0x15862b185610019 0x1c222b1c13102b5))) (q (q (w 0x45a3eec7010976 0x1b41aa47df80ce 0x1f8e1c085328fc3 0x119a3d4c7a9041d) (w 0xf1c1a947e58792 0x169e2d3820e8fcf 0xd9a3f4c51508fd 0xba410f45d58baa)) (q (w 0x4cc20d47eb85de 0x1eb23f7c4530fdb 0x8dc15347ad84e2 0x15742ad800c8fe3) (w 0x157607b84048ab7 0x4623f9c0f3022d 0x1e7c34c47f5818a 0x1fe60b4879e8fef)))) (q (q (q (w 0xae23fdc0f70571 0x3dc3fec4050a3e 0x200628f84048fff 0x52a401c7d30e81) (w 0x9d41894805825e 0x202604580ae900f 0xae23cec79d0539 0xf243d2480b81da)) (q (w 0x203613883128f4b 0x2fa407c06d0231 0x146414e4811825e 0x2c404683e09027) (w 0x2b240ac17b0156 0x12ec299481780f6 0x206e0b7815e9033 0x207626182e50a69))) (q (q (w 0x101240fc26f0625 0x1d9c2f7482181da 0x205a3b3c44706ce 0xb4417b4817810a) (w 0x95612a80a09047 0x1202412c06d03c9 0x20a614f88278a3a 0x1014415c51b0931)) (q (w 0x20be1e58356905b 0x2c2418c09f02b9 0x22c0a74833812e 0x20de23a849a906b) (w 0x12722e0c6170b81 0x71424f48398a36 0x4b401982a89077 0x38c154403381be)))))) (q (q (q (q (q (w 0x20fe25c8544907b 0x14d2238c3d308e1 0x10741fc48418976 0x211601a83f89087) (w 0xd62423c0e3054d 0x20e420248498796 0xb5609882d49097 0x1512426c1310295)) (q (w 0xcfc384484f899e 0x94c3c548518e2e 0x26e04d815e8f17 0x32429c0e307e9) (w 0x1ac1ac456b8ad6 0x215e19f849e90ab 0xaa242cc09702bd 0xf2c28347f18fe2))) (q (q (w 0x217623a849c90b7 0x2641d9485f867e 0x21861e5861e8767 0x1eee1b387bb0b85) (w 0xde01b82390375 0x1d3211cc3b10ea5 0x14c12a474d8072 0xde0c6803680a7)) (q (w 0xcda12ac4b709e5 0x63c0ea4337863e 0x137625a84dc83ab 0x6ea26fc4b509bd) (w 0x6340dc41bb831a 0x13ce0c6878a8373 0x132a266c4ad0999 0x12b426444cb895a)))) (q (q (q (w 0x7360c381cc8993 0x73a0e8c18703a1 0xc6c1f441cf830e 0xcae18b832a87d3) (w 0xd22197c317065d 0xc641a643498632 0xd2e18c834a869b 0x139a0d1c1850345)) (q (w 0xc5c19644e7895e 0x13a625784e8865b 0x69223bc4b108ed 0x6140d341a5830a) (w 0x1d4e0bd8816834f 0x323aac3730ea9 0x157c00645678ace 0x362b2800c8abf))) (q (q (w 0x83a2b2c5a3041d 0x16a410745a38b4a 0x16962e88366841f 0xd9a2d4c5d306cd) (w 0x17641b345d18bae 0xd9e2ed83668ba7 0x11da1f4c5e107d1 0x17e423b45d78bf6)) (q (w 0x176630c852688ef 0x149a2edc61d0a4d 0x18542da45278c36 0x172630a85c88b6b) (w 0x16922b2c6150ac9 0x185c2c945a58c2a 0x178630b85e48b27 0x157a2f2c6170bfd))))) (q (q (q (q (w 0x185c2d1455f8c2e 0x16a630b85a88b47 0x15f22b9c6130ae5 0x184c2ca457d8c26) (w 0x1676309859c8b2b 0x172a2e1c6130b85 0x18342ba45cb8c26 0x36306800c8aeb)) (q (w 0x1742107c60d041d 0x17dc2bb45d18c1a 0x16062fb85808aef 0x17322e2c5f70b89) (w 0x17dc2ef45cd8bee 0x17ae2fb85ea8bbf 0x159a2fac5f70be9 0x17dc2e945678bee))) (q (q (w 0x16ee2de85ba8ba7 0x16822ccc5bd0b31 0x16f42bc45a18b7a 0x160e2de85828af3) (w 0x7a2dec6f3003d 0xc7c00f436f86de 0x17de336801e863f 0x7a2fcc6f1003d)) (q (w 0xda400f4315862a 0xdce1b9801e86d3 0x7a2fdc697003d 0x1b6c00f45ff8dce) (w 0x184e37d801e8c1b 0x7a30ac6f7003d 0x1b1400f46178dbe 0x186e375801e8c33)))) (q (q (q (w 0x7a30ec64b003d 0x1abc00f464b8dc6 0x7e316801e8cdb 0xdd200ec01d06e9) (w 0x541ba462d8ce2 0x6600c8374802b 0x16f21bac6870c59 0x60c2fb45bd8d0e)) (q (w 0x17e634285f88bef 0x175a18ac66f0629 0x62c23b45d78316 0x17ee33085fa88ef) (w 0x18322ffc67d0bfd 0x1a3c309462d8ce6 0x185634586148c27 0x186230bc6770c2d))) (q (q (w 0x1a0430d46198cd2 0x1876320861c8c37 0x19b2325c67b0c95 0x188c00f466d8cca) (w 0xdae1b58754803f 0x20a2311c51d053d 0x12e424746718332 0x1a5e0cc84848d0f)) (q (w 0x1abe0cc87810535 0x1b16147828d0f51 0x1b6e150829d032e 0x1b7e224844d0031) (w 0x1374371c23f0a8d 0x1bae0d882a88dcf 0x1bc6358833f0d71 0x101c1f383410ac1))))))) (q (q (q (q (q (q (w 0x9d418846f38806 0x1bee0d782a88def 0x11a2373c6e70a85 0x11fa3aac44d07a6) (w 0x10f42a3478b8642 0x20a619083f6902f 0x218e42085190f2d 0x2aa432c1690ad9)) (q (w 0xcb2433c25304ae 0x11fc2d2819b0b7e 0x145429948698902 0xd62436c48110d7) (w 0xf0c233486f878e 0x7040e387a890e3 0x12e4270850090e7 0x21de077856090eb))) (q (q (w 0x21e61dd83c306cd 0xde0a780370555 0x141a43dc1c5106d 0x7923bcc4670ef2) (w 0x140243ec1170566 0x78243fc4ad095e 0x1622440c187030a 0x13a22c4c101001a)) (q (w 0x181426648838c1e 0xa4c15b48858ba6 0x1412444c0ef110f 0x147c15b488b89c2) (w 0xb9c10785b2911b 0x10f407480368b67 0x22460eb8163111f 0x11fc240819b0659)))) (q (q (q (w 0x16942f184249127 0x127244bc40f112b 0x5c43184899838a 0x22443bc83cd111e) (w 0x3a41f9488f83ae 0x11f42834891887a 0x1b41e3835903ce 0x223e179888e9137)) (q (w 0x13fa44ec1c30571 0x22c055489f8972 0x12bc27f48a1812a 0xe9427f48a3895a) (w 0x21de0798876914b 0x223a453c0c10f61 0x12ec23f488f84e2 0xc5c18e86e50df2))) (q (q (w 0x145429188689153 0x22ae06083f290d3 0xfdc1c88039066d 0x14ca456c0e9029e) (w 0x93c18848af8966 0x224c23a84e91163 0x16942d485bf0c12 0x21a4299841f08be)) (q (w 0x141c28083bb0786 0x21a643f84bb1136 0x14da449c2910a41 0x9c4434489b8a4a) (w 0x223c454870f0e32 0x13940e0849a90d3 0x16942fe84ca911f 0x1212454c227095a))))) (q (q (q (q (w 0x16942ee48b38056 0x171a45bc3cf116b 0xc5c015832d0ad6 0x156c2bd80cc9173) (w 0x22f625884809177 0x22fe12382450575 0x22ba460c2470569 0x11d429048af895a)) (q (w 0x231611285389187 0xd32463c2db1135 0xc9c08087e110f6 0x45c05b80cd0002) (w 0x14ca1a6c06d0232 0x232626283790fd2 0x18441e784e70699 0x16042b485cd0bbe))) (q (q (w 0xe7445785ab0b5a 0xd3646384671192 0x12722b4c47b0a41 0x91441b45df8092) (w 0x11d424048cb8492 0x233e1d28498919b 0x11c2ef48d18742 0xcb61bc832c8bbf)) (q (w 0x22ca469c47508fd 0xe0c24248b38336 0x103c3b348d586fe 0x23661c1847e91af) (w 0x22f246dc4750bbd 0x89429a48bd895a 0x11f41ac48dd898e 0x15a6295856891bf)))) (q (q (q (w 0xd5a470c7e90a69 0x2dc45d48e3876e 0x239e01e831e91cb 0x2372474c3c906b1) (w 0x1fca46ec4c70f7e 0xa40f148eb80b6 0x7400c85fe91db 0x89c46248ef802a)) (q (w 0x23c607482aa918b 0x23ce12581e10322 0x23d60cd806103cd 0x239a47bc0e907ed) (w 0x161c08048e7831a 0x231c43e824b0b4e 0x11c45788810622 0x45c08c80b703ca))) (q (q (w 0x11fa080c1e7032a 0x15122c3c4ad0962 0xbc617888f989ae 0x2ba47dc38d007d) (w 0x151a47ec09907ae 0x181426448ff8aa2 0x22ac08c49018ba6 0x42437e840b00da)) (q (w 0x1e2c1fb490388ae 0x139c12f88b08f17 0xe8c1a485cb0c16 0x23ac0e2887b10ba) (w 0xd321a4c7110d92 0x118c137825f04ce 0x19c479834c9163 0xc4408082d705c6)))))) (q (q (q (q (q (w 0x16aa033c8b10626 0xaaa080c25f04ce 0x19a1a6c0e905e6 0x19e2318675052a) (w 0x5419c84eb0765 0xfd4190833706aa 0x102c03681190182 0x1c5422b81090dfa)) (q (w 0xf2431883b5087e 0x1c6421c842b0692 0x119c434871700ce 0x1c3c481841d08c6) (w 0xbc62a882f080cf 0x185a1a4c43d0e31 0x1c5400e80150032 0x19e0b480668767))) (q (q (w 0xd622dcc5b905fd 0xbf4188486980da 0xb6c17d830e9163 0x240e193835491e7) (w 0xfcc1fa838d066d 0x23e2008c01101ae 0xd521c6c21f05d6 0x65424249058642)) (q (w 0x242600a8336920f 0x111a485c3b708c9 0xe9c1f04447881e 0xf161e28466921b) (w 0x1cec00e80190c29 0x24462918532921f 0x782489c2e30625 0x245e0c88915838a)))) (q (q (q (w 0x1d9a41fc2d7107d 0x10e42a14919883e 0x25c05744d589aa 0x254055491b84fa) (w 0x247e0e284e8923b 0x45a474c06911d1 0x232c188492180ba 0x233e19e88ce9247)) (q (w 0x249619184c508fd 0xd4a493c38f066d 0xcf41a949298742 0x1192496c3b71257) (w 0x171430248d191a2 0xbf40e482b4925f 0x24ce0e582b89263 0x16ac2d3856710ee))) (q (q (w 0xe7c1cd8498926b 0x139a468c8d1126f 0xd4c36c49398c12 0x2ba49dc319062e) (w 0xc4a018c0b10062 0x145c29b493d84d6 0x250625d8500927f 0x250e08181050bf5)) (q (w 0x150a4a2c43f0801 0x12ec4704947899e 0x12624a5c2e11293 0x4b24a6c4e3067a) (w 0x2ca4a7c12b009e 0x20e43a149518116 0x3c407a856a92a7 0x25562ea83670de6))))) (q (q (q (q (w 0x20ba424c0691091 0x1104231482f80d2 0x23141894957883e 0x62415a495985c6) (w 0xc642ae495b830e 0xb84431495d8636 0xfc401d83f290c7 0x257e0b481128077)) (q (w 0xc524b0c95d0db9 0x13b42a74963817a 0x153c12c815e92cb 0x258e070896292cf) (w 0x1f9a3b2c4090ec9 0x1b643f3c3170632 0x25ae2a8854292d3 0x12e4267847f0dc9))) (q (q (w 0x25b64b5831d062e 0x11ba4b7c17908d5 0x1284374497187be 0xc741b0831909ce) (w 0xd862d6861112d2 0xbf4376866b12b2 0xf741cb44a185f6 0x25a421d83330dea)) (q (w 0x21404c84b9002a 0x5ac183862b0a72 0x5bc0af86ef0942 0x25c31544a185f2) (w 0x19bc110826b043e 0x14bc18983610dde 0x57c18a84a108b6 0x1484098816f025e)))) (q (q (q (w 0x3b415882b3087e 0xc6c18c84050802 0xbe418e86ed0cd6 0x1f12158c2fb05fa) (w 0x1bbc3378085012e 0x15444b486f486c3 0xd8411c44a18a9e 0x8e4410815e8473)) (q (w 0x4bc21e83150942 0xbe418d831902de 0x25b437a423992c6 0x8e437c436192d2) (w 0xc6c18c89450562 0xac621e83608473 0xd8615e81b10559 0x116c46282450f31))) (q (q (w 0xc3c186829d0a4a 0xa2c17087a70a42 0x14376866b0636 0x24ea005c31d0016) (w 0xf7400a44a188ba 0x21405580b30132 0x9bc37a862b00f6 0x5bc12e86ef04e2)) (q (w 0x1a5415e874a8f33 0xb5c09783150f32 0x1ab42508311061e 0xac437c84010016) (w 0x4cc18d83190472 0x1b8436e86c30212 0xac61da846a8473 0x128618d83190809)))))))) (q (q (q (q (q (q (q (w 0x258c1fc80350251 0xc6402b8354806b 0x102401a4799862e 0x1b740bb84a101da) (w 0xd5436c40358472 0x2f4204812900ae 0x12840768035062a 0x5dc36e83170632)) (q (w 0x15543c840358472 0x8e42198034817b 0xc5c18c8354806b 0xc7418b87c68473) (w 0x208603582388f8b 0x251618e83191131 0x153a4b1c33507ed 0x11542a7496988a2))) (q (q (w 0x258432444eb89d6 0x49a01ac6c3006a 0x18aa4b6c1750102 0x25ce03d86d90fca) (w 0x1ec4b9816b0c55 0x25d6170829a92e7 0x251637489450d29 0xfe24bbc26f0621)) (q (w 0x133c2454979885e 0x25f60b9846c92f7 0x25fe18d83190801 0x11cc4c0c3b506a5) (w 0x261607b82b69307 0x261e14e80c107e9 0x1daa4c4c0c10539 0x57c058823505a6)))) (q (q (q (w 0x18ac0ba8095015a 0xd541da83c900ae 0x1bbc33783191276 0x3b421f86d9062e) (w 0x257432484a10802 0x1b0c01a831b0632 0x8d606e8786806b 0x1b7201ac0350db9)) (q (w 0x1dfa169c0ed0942 0xfca169c2d30f32 0x5dc169476b8866 0x1b6420489610c92) (w 0xb4e36189610c92 0x11ba01ac0350dc2 0x1144237477f8866 0x25764b086c28f33))) (q (q (w 0x4a24b0c24109bd 0x112420d498b80ae 0xea41d5854e931b 0x26461c383f0931f) (w 0x11aa3ecc2e30fb1 0xf2c282499382e6 0xe244c8499584ea 0x265e13885049323)) (q (w 0x2ca4ccc2f902b5 0x26761ee899b811a 0x2a277c4ef0a19 0x100436e400b85f2) (w 0x1b82286c31b0632 0x257436182d30016 0x2c0b7815a8017 0x10fc36e84a101da))))) (q (q (q (q (w 0x257432480350a1a 0x19224cfc43d0df2 0x19224d0c95d02ea 0xc524d1c95d02de) (w 0x4a40268973017e 0x128407689a302b2 0xb4c37080350dba 0x10fc4ae864901c6)) (q (w 0x208434a49a58a1a 0x254093862b057a 0x269e4ae8649009a 0x21c34a88210c55) (w 0x6cc093803f057a 0x2fc4d3831512e6 0x5641818301043e 0x12844d180ed02b6))) (q (q (w 0x26941f586d90dba 0x1ab4071850d087e 0xd4377866f133e 0x257432482d30dc2) (w 0xaf43754087883a 0xfac4a286c287d7 0x20864ae864901c6 0x24ec17e845d061d)) (q (w 0xb5c29b85250aca 0xaf40d182ad0b22 0x14376866b03ae 0x257432480e3052a) (w 0x11fc26384830322 0x20843728317063a 0xb4c37086c30a1a 0x3b44cc8310800b)))) (q (q (q (w 0x11744d184a103be 0x1b6449d86dd0472 0x143421f80050d2a 0xb4c3708483006a) (w 0x20843728317063a 0x117c0ef8312800b 0x1b8436c893b0472 0xaa415e869505a6)) (q (w 0x11fc0c880050a62 0x38c18e83170906 0x2084372895d0c92 0x2c0ad40058df2) (w 0x18ac076843f1342 0x1b741e484a10802 0xc6c18c893b0db2 0x1be400286ad006a))) (q (q (w 0x52a002c2d30dc2 0x56c18187c301ba 0xd4377866f02de 0x14043895d0c92) (w 0x100421f84a101da 0x1636e831b0632 0x25aa005c7af0a91 0x9342734035899e)) (q (w 0x68e21883f0810f 0x10c4169c5530a85 0x120e12e830c862f 0x14360d880d10551) (w 0xb52315c75b0571 0x87c3f582d58602 0x1ea2324c28304fa 0x24c415c82fb016e)))))) (q (q (q (q (q (w 0x103c1b3466b856a 0xf40dc46c38706 0x127412681cc8373 0xdfc1a946ed8932) (w 0x1ebe26083c10a66 0x20861ab810f08c9 0x187249dc0e90551 0x196400a8019003a)) (q (w 0x3dc3ad82b6928b 0x25ae167821e92bb 0x25ce2a38543047e 0x243e39d8015121d) (w 0x14d4014856b0d85 0x1b0e14d8537053a 0x1e12362c6c50539 0xb9429b4785820a))) (q (q (w 0x3ec44e81a49333 0x16ac2d385670b2a 0x268620b85da933f 0x9524d1c22b0a71) (w 0xa6a12cc2590762 0xbda1d8c2e51346 0x10124d1c2110432 0x269607d82b90096)) (q (w 0x22024d3c39b0695 0xcfc24e49a984e2 0x6140c489749357 0x61c4d549ad8cc6) (w 0x3ac37d49ab8316 0x1bee218854281d7 0x1fee0c481870ff5 0x9bc308857900e1)))) (q (q (q (w 0xd140f1888109ce 0x61c4d5849b093a 0x62c0c280090006 0xb5c2a440038416) (w 0x141c189841d0972 0x9d41e6816b08ce 0x62e2e883e88013 0x82e270843f0a9d)) (q (w 0x1fc03c88110bed 0xae407682bd0b0a 0x61e0c481870cce 0xa1f4c2bd12d9) (w 0x199c33f87fb1352 0xc0c3865e8007 0x38c33387fb0c7e 0x19d433387fb0c7e))) (q (q (w 0x61e3d084e68007 0x152a2fbc0031359 0x62414f454b85ae 0x19fe0018663030a) (w 0xa6c3d0c2d7102d 0x198c2fb868d030a 0x20ca440c1890006 0x26b604089ab84f2)) (q (w 0x243bc8621076a 0x52c1208131043e 0x10f40b78745029e 0x197c16b8305060e) (w 0x19fc06089a90536 0x154c2a886790d12 0x60c0c4895b1102 0x17dc34681850d06))))) (q (q (q (q (w 0xe31f80030cc6 0x199a0c1c3a908e5 0xdec21240038006 0x6261bd8506830b) (w 0xe00187fb0ccd 0xd622fbc1690625 0xc33a46218702 0x11de18e84768007)) (q (w 0x25822ebc31d0bad 0x15543aa463f872a 0x143615e850c8cbf 0x22121b5c42b06d5) (w 0x88c46e4663895a 0x19d61bd88c88ccf 0x1ea233cc4750f8d 0x91c16280b70bbe))) (q (q (w 0xae40f0829f0536 0xc0e2828b0f4e 0x784112829a8cff 0x19fe0e2828b0cfe) (w 0xa2c33f8023053d 0x11d40e281e3000a 0x21ec257867f8332 0x1a260d0829e8d07)) (q (w 0xae2346c55512e1 0x71442f4755838a 0xf9c07884048f53 0xad23fdc33f0f8f) (w 0x1262163c2c5058e 0x221623a8881867e 0x452464c82906a5 0x1cac47748dd81ee)))) (q (q (q (w 0x256e02181cc91df 0x100a423c2bd108d 0x17bc222496181e2 0xcfc20249718b52) (w 0x26be3d183f89353 0x146c19184bd08fd 0x3e414982b89363 0x26d612684e89367)) (q (w 0x69a4dbc223034d 0x1efc42049b98b22 0x40c32547bf8976 0x7400f49bb820a) (w 0x26f631c8019002a 0x15220c1c18308d9 0x10d423749bf886e 0x934282443587b2))) (q (q (w 0x89c33149c1848a 0x14da4e1c4ff0a0a 0x59449e49c585c6 0x20c61818830938f) (w 0x52c12b823d12d5 0x8f60ad87750292 0x35e06b86eb0021 0x118a12bc5cf0695)) (q (w 0x1b6a2e7c46506f6 0xc43946db8006 0x156e001855a8dd7 0x157a006c0030019) (w 0xc2b5455f8006 0x158600185608ad7 0x16aa2b3c0030acd 0xc2d645ab8006))))))) (q (q (q (q (q (q (w 0x169e00185a68b5b 0x168a2b2c0030ac9 0xc10745a38006 0x1bce00186f2841f) (w 0x1dea2c4c0030b11 0xc080477b8006 0x16ce00185b28203 0x22ea439c0031171)) (q (w 0xc47248b98006 0x21de00188769177 0x2552472c0031269 0xc33549358006) (w 0x1b1600186c48cd7 0x267a361c0030d85 0xed428940038006 0x20431b495584ba))) (q (q (w 0x167c0e7496b8caa 0x17442f4499f8ace 0x159c2d545d1830a 0x159c2cf81cc9393) (w 0x12724e5c0b70bbe 0xf2431e49cd8686 0x156c2b749cf8e16 0x165a4e9c07313a3)) (q (w 0x7324eac1a50ace 0x14124ebc5a70b3a 0x6432549d9878e 0x276e390801d002a) (w 0x4024eec56b06cd 0x277e187831305f6 0x27861db833b06a5 0x149429184c50ef5)))) (q (q (q (w 0x19324f1c5370a72 0x53a430c65b10c2 0x108a120c241047e 0x27524f2c5a50bc6) (w 0x275614d829d0052 0x1b1207ec55f01f9 0xa8407a80250446 0x16e24f3c1130232)) (q (w 0x67c14d45b9841e 0x110c22085d493d3 0x2616145898493d7 0x15124f6c19903cd) (w 0x15942df49ef896a 0x27ce03688dc93e3 0x1c1a4fac0db0cb1 0x71415a49f780da))) (q (q (w 0x4142de49f98516 0x27f60e281e493f7 0x27fe25a84a90915 0x1f5a500c4c30ef5) (w 0x281607b8a03838a 0x1af2503c4b50df5 0x6440cc82a5854a 0x282636981c503c2)) (q (w 0x1c1a4fbc9f703cd 0xcfc1a94a0b8ea2 0x95e2b58256941b 0x1cea507c7450e7d) (w 0x1572508c73f1282 0x150a509c2b90a3e 0x6e42444a15896a 0x12d410a81b98916))))) (q (q (q (q (w 0x286606c8126942f 0x286e0428335007d 0x122a50ec0f90805 0x87410d872b0ede) (w 0x22342ae4a1f896a 0xb845074a2181ee 0x27a2507c2d7096a 0xb5c42349e985be)) (q (w 0xa9c0f782aa908f 0x196407b81130182 0x288e16b8307108e 0x145c15c84970ab9) (w 0x12ec42085010a32 0x153c39d85530e7e 0x1c8431c8451050a 0x12dc07b816902ca))) (q (q (w 0x16f2512c73304ba 0x7c409381050206 0xaf441e80e301d6 0xc4c0b18a250cb2) (w 0x1c5412e82f91446 0x28420f8ca1f0da6 0x18e424b89bf050a 0x5a40b282bb0e42)) (q (w 0x211c32c8a2101ee 0x7c4188830d05ae 0x1ccc12e84b5143e 0x278a0f8c6d30e2a) (w 0x105c2ec844508b6 0x10142018521068a 0xae40e5856107ce 0x83c2d384750dde)))) (q (q (q (w 0x105e25585a30bde 0x105c07d82b30cd5 0xa7417d819f0342 0x12ac18683130536) (w 0xa2c498825d0dde 0xa6a20bca0f0e66 0x1cac2458191141e 0x7c435e828b082e)) (q (w 0x7c625a87150da6 0x16f220bc2fd0ef5 0xb841864847835e 0xb6416f85ac937f) (w 0xa3414786ea9423 0x288e0b48310943f 0x289616d82e30ef5 0x122c38a885f0e55))) (q (q (w 0xcfc07f4a27896a 0x1474149849d0abe 0x1bbc17c82bb056a 0x254a07fc6d30e66) (w 0x6445134953867e 0x97436981c503c2 0x7c60f887330d4a 0x212a4e8c9d100e1)) (q (w 0x1c1a425c34701f6 0x19407f41f183e2 0x1b4c0e289fd00be 0x254a07fc73304ba) (w 0x1c543698a27838a 0x28a625b854f087e 0x28a417c8a2301fd 0x3fe383873304ba)))))) (q (q (q (q (q (w 0xc34507883d0d79 0x101c07b82b30cb2 0x1c54369833f12a6 0x97425b854f087e) (w 0x110438a4a298e66 0x14c416d877b08c2 0x139439f822f0982 0x276427189ef0a0e)) (q (w 0x18e4142873b078e 0xc3418882d702d6 0x12ac3838a2905f2 0x7cc399825d0dde) (w 0x7c407f86a503ee 0x33c081896c81ff 0x55c2a687749453 0x41405681270272))) (q (q (w 0x14fc2ac4139812a 0x25b40a88149028e 0x16f43a9808501b2 0x19641f08a290272) (w 0xdc41b6816302d2 0x1d1c189413988ae 0x115c12e84b50ab2 0xa1c0fc81f70272)) (q (w 0x142410a821b0512 0x169a07fc1f101fe 0x10244a741398b2a 0xd5229fc5bd01c6) (w 0xc8419f87930222 0x12d424787150da6 0x1024096454d8e66 0x253e3c986d28e8f)))) (q (q (q (w 0x153432c87470182 0x1af4170831302c6 0x7dc38384a51276 0xa1c39f81f903e6) (w 0x86c10a85090aa6 0x3fc39081f104ba 0x24ee170894e8a13 0x37e28680df0a7d)) (q (w 0x1cfc4f781430a85 0x30406f86bd1276 0x37e0c084b50e8e 0xc841f783ed1305) (w 0x1ccc19f84b5091e 0xc4a0a1c7150e0e 0xaa435e82e10a9a 0x5fc383825d0286))) (q (q (w 0x37c32c8a070e7e 0x7cc0fb84a30512 0x7c410d821503f2 0x37e07f87210a12) (w 0x97403689fd0da5 0xbe44b441438e66 0x10243c841f9896e 0xa240a186588513)) (q (w 0x1a94143850b0e0e 0x7c410d821501be 0x37e07f87210a12 0xc3416b8a0f0549) (w 0x7cc0fb81f904ba 0x1c8428481f1094e 0x79a06fc0df01fe 0x6444fb40ff80da))))) (q (q (q (q (w 0x7c637581e08287 0xa6a0f9c5ad0c21 0x13943bd41f98322 0xa960b489f4850f) (w 0x101a1f6c1991199 0xfbe1e3833f1042 0x167a284c2711229 0x215a285c6ed0ace)) (q (w 0x146c440453f838a 0x1fe4383454d8e86 0x1c1c07489ae8e8f 0x1fe606e83f88f23) (w 0x1dea410c51f0e85 0xc3248ac4bf097a 0xcfc38a493b84e2 0xed431c806906ae))) (q (q (w 0xbe44c2494f8e0e 0x260e06188e492db 0xb5c14e49af818a 0x27d620f846093df) (w 0xa6a4fbc0c313b9 0xa4415a4a07851a 0x102c45589e69457 0xc4c18782470e2a)) (q (w 0x196437784ab05c2 0xcfc20587909157 0x22ac3c8c6bd0e2a 0x5a42338457083a) (w 0xac45d49e78cb2 0x143c1da89e69177 0x1cec06f84b5096e 0x119c20e88aa93cf)))) (q (q (q (w 0x22ae32c816908ae 0x28b62b585c7065d 0x139c30489570b51 0x1c5442f8885049a) (w 0x1cac23a892511a2 0x1cec37784ab0946 0x3dc3694a2f82d2 0x1a9403681170e2a)) (q (w 0x19640b489e7145e 0x236c2b349e78e66 0x28c62b285fc945f 0x79a519c28f0b11) (w 0xf4251ac19504ce 0x155439043d1916a 0x217245ac73b13ce 0x1c1a4f3c1c7068e))) (q (q (w 0xf7c31c48b5916a 0x28de0b481650e42 0x144439983df129d 0x1cec25a84b701be) (w 0x10744558790929f 0x1ccc4a7872108ce 0x14441da8a370e0e 0x37c25a84b7116a)) (q (w 0x119a3c8c6590e76 0x22ae1df835906fe 0x1e4439f85510e75 0x1e4437d873e916b) (w 0x285237dc4b5116a 0x1bec3908467083a 0x22d428883b5146e 0x1cec06f84b5096e))))))))) (q (q (q (q (q (q (q (q (w 0x1bee3c8873f0cb2 0x119a3c8c2f30e89 0x22d61df832311b2 0x17446cc55f0b5d) (w 0x23324a7c27700c6 0x279250ac83703b2 0x70c2b04a3786f6 0x12d418b4a398b4e)) (q (w 0x3a40a182aa9477 0x1ccc48b89fe8287 0x13d44ffc6a50da6 0x28ec39f84bb0e56) (w 0x1bec35282710df6 0x19640a186a4947b 0xc3416b82e10d7a 0x14643ec85a68287))) (q (q (w 0x16c4d982b90ac2 0x27f407b81c500c2 0x1c54369873305f6 0x140437784ab049e) (w 0x1cfc51e86a50cb2 0x28f637d87211476 0x28fe291840f0a65 0x1c8451d81430e7d)) (q (w 0x1a9437d8271147a 0xb0c504872a8287 0xc4c16b873313fe 0x1a9432c84f502d2) (w 0x21e20a1c6fb0286 0x27fe2318465083e 0x282607880f50ad5 0x14d251ec40b07e5)))) (q (q (q (w 0x50a520c52505ba 0x50e37d86a504e2 0x290e39f8a3b0e41 0xd1428084c10ef5) (w 0xf943ec8733092e 0xbf420384030a2e 0x1b4c07b82fb0c56 0x196437d86ef0956)) (q (w 0x8c2b04a459486 0x44c2d3804b07ce 0x18ac2038403022e 0xc2436980f705f6) (w 0x12ac522826d04ca 0x291632c86fb0dde 0x1964522895d0da5 0x282e505873292bb))) (q (q (w 0xc324aec95d0e29 0x1962522c2e304da 0x1d1e37d895d0e8e 0x2576282822709fd) (w 0xd4a523c3410ac1 0x10c5094a498646 0x1e1a509c0f7008a 0x3dc08980c10816)) (q (w 0x5a422b87150da6 0x1e1e39f8a430cb2 0x290e37784ab12e1 0x1412525c5a30b35) (w 0xe841d28a210612 0x62429c4a4d873a 0x293e26083070612 0x12ec16b876f0555))))) (q (q (q (q (w 0x148c2078a3f0a6e 0x1d1c0a1821d0436 0x6223b7c6fb0f0e 0x1d6429a85330616) (w 0x1dbc52184c1149e 0x3dc3a38a4d01d2 0x196437d87870da6 0x1c1c4d487328313)) (q (w 0x20b220ac747082a 0x290c39983a1074a 0x290e44488b88edf 0x1fec17189c700e5) (w 0x17cc2af85a30aea 0x1ccc1ad84450bde 0x290c17d82fd0ede 0x45c0118a13082a))) (q (q (w 0x12ac36980f70226 0x1d1c0a181d70dde 0x1af40c487870cb2 0x148c36141898e2a) (w 0x30c399876f0396 0x29343c982b9149e 0x1b4c14580f7130a 0x1d1c37784ab05c2)) (q (w 0x1bec3c386590e2a 0xdec27f44158312 0x7ea2bac4c10a66 0x15c16082e103f2) (w 0x3dc15c8117037a 0xa5420a86d30516 0x196406f87150312 0x24a20a1c7870286)))) (q (q (q (w 0x292c0e74189873a 0x10562ba877a8583 0x12dc17c85590a9d 0x115c294843f09ea) (w 0x1d1c0a186fb0f0e 0x7243ec84148aeb 0xaec1488733092e 0x15d45108759056e)) (q (w 0x110c22086d301ee 0x50c3a386ef0956 0x1c5437d87870cb2 0x3ec01285608287) (w 0x10564d981e103ca 0x50a2bac0e30285 0x5dc0a145f38812 0x1bee2f987208cb3))) (q (q (w 0x1d342de80750f09 0x52c0a7812f0072 0x85421980dd07f2 0x15d43b547478286) (w 0x1d1a2f9c7210be6 0x85451d82f70cb2 0x1bec2f98721043a 0x8761e48706842b)) (q (w 0x26ca2f9c5150935 0x19663998003038a 0x286237dc06b06ad 0x245c399472180fe) (w 0x12d43c847478556 0x5ac4ef474d8d7a 0xaac2b389d105ae 0x26cc0f08191004a)))))) (q (q (q (q (q (w 0x714425895313fa 0x12dc2a78733087e 0x50c08486ef0956 0x1b4a3b5c2150da6) (w 0xc3416b87478e8e 0x1564138876b05f2 0x8542ba84570e76 0x78401289d08ed7)) (q (w 0x212c4a989fd1366 0x5ac1848733038a 0x1b4c0a181090dde 0xedc383476f842a) (w 0x11942e7841f0ba6 0x12ac3b789df08c6 0x1dbe10a86d30dde 0x14e4012822b1391))) (q (q (w 0xc2422d89fd03c2 0xbec10a86ef0956 0x1e1e39981c505fa 0x1084233837d0a71) (w 0x26cc3c389df0ba6 0x110439981c51096 0x1bbc255876f0886 0x1c1a3b7c2150da6)) (q (w 0x1b4c39981c512a6 0xbc2b347878d4a 0x3e406481d903ba 0xe142c082b5134a) (w 0x1dec28c87590702 0x24fc29b85390202 0x110c220845b118e 0x50c08486ef0956)))) (q (q (q (w 0x97c133874d0e7e 0x854369830f061a 0x1d3439f876f0f0e 0xc143a340c98d4a) (w 0x1d1a1c2c2d70aea 0x1a9416b85750616 0x1ccc28d88d08e8f 0x107c3bd839b0802)) (q (w 0x119423185cf04be 0x1bbc25587470622 0xe1417182db042a 0xefc38347598d4a) (w 0x97c3bd842108ce 0x110c22087470622 0xb6c17183850eb2 0x1af437784ab0192))) (q (q (w 0x1a943a6873f042a 0x28a43a589fa8193 0x85415283e905e6 0x1dea152c143057a) (w 0xf8405943858882 0xfa408285bd010a 0x5ac31c8a290102 0x37c1b8836d02c6)) (q (w 0x50c15e821508ae 0x414423883c87c3 0x18e4383c3e90206 0xaf42ba831304ea) (w 0x107445647478286 0x6440b784bb10da 0xb5c1b082ad0e56 0x1a9415e83e10e8e))))) (q (q (q (q (w 0x1d3439f876b0aea 0xd8635e81430e76 0x10741f182a508cd 0x15442888543076a) (w 0x12d41b8836d096e 0xa9610a845701be 0x16f40d781d503f5 0x2041f48a29020a)) (q (w 0x37c10d816b0c72 0x37e0a182bd042a 0x7560a182bd0e0d 0x86e10a821d08c9) (w 0x1dea10ec4210789 0x91c135836d85f6 0x1bbc2558313061e 0x98c458426b8da6))) (q (q (w 0xb6c17185ad06e3 0x110410e836704d6 0x75431c821b0886 0xa9439f857501be) (w 0x1bbc25583610192 0x32635e86d3042a 0x285a06fc24f0a09 0xa6c0cc872b0952)) (q (w 0x1b4c14a828b141e 0x15820eac0c90d4a 0xbec2d3421b81f6 0xbec17e865884d7) (w 0x1e9a152c6ef0956 0xa941b0c30d03b2 0xa6c0cb81990326 0x15442a242a58516)))) (q (q (q (w 0xa9416b82e10e7e 0x1b4c25a86a503aa 0xacc50541d58192 0x15ec06342a58da6) (w 0x18ac07d83c58ab6 0x42437782a51366 0xa7414d80290286 0xa9606486d30516)) (q (w 0xadc07d80f90789 0x42437782a507c3 0xa7414d80290286 0x283c06486d30516) (w 0x230c0d242a58192 0x159c2ca85d907ce 0x12ac2d585a7041e 0x117428343e38dde))) (q (q (w 0xfa6136822b0626 0xf8c25ac1cb1095 0x153c39985590a52 0x12dc17c82fb05fa) (w 0x10fc0ea81d708ae 0xfa414e80290882 0xa94145829b0e76 0xf8410a86d30192)) (q (w 0xa40a181090dde 0x1b4c145829d0536 0x278c0d241438192 0x1dec2d384210b2a) (w 0xf8610a86ef0956 0x88c1d8845b0625 0x153c2a8873f07c2 0x12dc17c82fb05fa))))))) (q (q (q (q (q (q (w 0xf8610a843f0516 0x3ec07c88d904ed 0xadc122822302d6 0xf84186830f0f4e) (w 0xa6c014814309ea 0x1b4c14586ef053a 0x110c0ea81d70192 0x283c10a82a50882)) (q (w 0x93c24d40c98192 0x32438a41438496 0x1e9c0ec829a8193 0x24120eac28b061a) (w 0xf1c230421580ae 0xf860b58976854b 0xf8e2e981950b55 0xfa602d80f50229))) (q (q (w 0xd2c022804b03c9 0xe941ce85048957 0x144607d856a896f 0x28242b583470809) (w 0x16f620985208aeb 0x74231cc4510d19 0x19660f181e7048a 0x14d2352c04b03c5)) (q (w 0x13fc39c46bd8a4a 0x1bbe24a85208da7 0x792383c2f30ee1 0x141a38ac1e3136e) (w 0x67c150472b84ea 0x69c0f0473385be 0x1cfe16d86bc8e77 0x23b23a3c27110fd)))) (q (q (q (w 0xa40f3474b8046 0x154c3c1474d8046 0x12c429047598d96 0xc0c42c476b8966) (w 0x64c16f82a08edf 0xa8411784ca8f07 0x152265c1990ce2 0x9342814055812a)) (q (w 0x11da281c26103ca 0x11de19d833f0ba6 0x1e1e13482610b4d 0x7c23c8c3830999) (w 0x281a0f8c2df05b2 0xb242ed484785ba 0xd3c0f342c98826 0x154c2a88722869f))) (q (q (w 0x1a9602286a49097 0x1014023804103c5 0x3e420246a58d4a 0x221e07c888690b3) (w 0x87a458c1c50695 0x3243e1421f8192 0x1fae06487ea8f87 0x13ca11dc0c90475)) (q (w 0x32417544f38192 0x56064801485d7 0x7200cc0c90031 0x32436f401d8192) (w 0xe36064838c8dbf 0x25ca461c0c91211 0x32432448d98192 0x326064823c8c93))))) (q (q (q (q (w 0x3f211ec22b034d 0x141a07ec005016e 0x23b627f84e904c2 0x224a484c1030c25) (w 0x3b44d448938a4a 0x24a600a866c922f 0x16aa4b9c2b303c1 0x90426e497785fa)) (q (w 0x23fc120c549072a 0x7430c4395829e 0x7430949b7802a 0x906120814e93bf) (w 0x186a1cac2f30729 0x278e00a801d0032 0x27ee06d816f0729 0x24a2503c28b1349))) (q (q (w 0x1112494c01d0032 0x17ea1aec35b06ba 0x2592505c015003a 0x285e1758a0f8606) (w 0x1bb250cc303043d 0x21401f4a298bbe 0x290e17085389477 0x277a525c5190535)) (q (w 0x27524efc0150032 0x88c1864a4d88fa 0x16aa527c29b13aa 0x14da528c2d905be) (w 0xd042024a539496 0x153c12c815e94ab 0x259a12cc21f0602 0x23426e49678606)))) (q (q (q (w 0x295e0a785490116 0x96252cc4e10a9d 0x3ec52a425992ce 0x154450b88fe94ab) (w 0x296e16d830e942f 0x2aa52ec4bb0909 0x53c0a887c304f2 0x2aa0a8c0850292)) (q (w 0x1f0c2a34a5f812e 0x45a531c55314c3 0x364325405980b2 0xa0410f4a65819e) (w 0x4c410f4a6784f6 0x53c0a5808b14d3 0x16440d24a6b8f86 0x1bb623a86ec94db))) (q (q (w 0x4bc0644a6f8b36 0x18d4286801e94e3 0x143603c808100fe 0x276a539c12f0cd9) (w 0x1d0253ac45308aa 0x251a53bc5530aaa 0x1e9a425c7231096 0x29e627489b505fa)) (q (w 0x26da505c0191415 0x139428249b78032 0xbf4132831094f7 0x1f0c426821e94fb) (w 0x29fe12581ce909b 0x29c2540c9b3110e 0xd52538c01b0206 0x2a0e1a084050082)))))) (q (q (q (q (q (w 0xa6a542c37b06b1 0xf4c2374a878456 0x692545c5571513 0x2a3614f829d0452) (w 0x1daa547c37b06a5 0x18fc01f4a918516 0xac437463f8922 0xb5410f4a938046)) (q (w 0x1f960b587e485ab 0x11ba54ac0f70225 0x114437385430716 0x1dc4504a978aa6) (w 0x2a6608186189143 0x184a3f4c7e91031 0xab254dc07f00f2 0x27aa54ec0db0fd6))) (q (q (w 0x90c10f4a9f8ac2 0x228613f88a09543 0x25c055813b02b9 0x72424d4aa384f2) (w 0x13045004aa589ca 0x2a9e081866c9403 0x1402554c9c1133d 0x1d5a555c507073e)) (q (w 0x1a41ab4aad82ca 0x11bc34683b50c4e 0x242608289088d1b 0x2abe22285610be1) (w 0x105a54cc1051531 0x10c24e441785f6 0x1c860b787209563 0x1852518ca310991)))) (q (q (q (w 0xc042b14ab3820a 0x201e0b288068ac7 0x25f255ac3d908e5 0x4cc0a4497d88a2) (w 0x2ae62ce89ea956f 0x2aee1a3834513b9 0x1bda55ec1cb1391 0x9e410f46f782d6)) (q (w 0x4e40d2427f84fe 0x2b062c98570957f 0x298a4bbc2fb12ed 0x299c2774437886e) (w 0x133c42782ed0f86 0x3640a842ed8946 0x54604086691532 0x20b2277c30b0a0d))) (q (q (w 0x26da531c0f5068e 0x2152533c45308aa 0x59c3ef4a998792 0xa842a586708fbf) (w 0x5400c862c8a97 0xc0410f4ac3803a 0x2b1e13e8832958b 0x1c209ac1350835)) (q (w 0xc0450c441b82d6 0x2b261de84649433 0x2b2e22984551585 0x45a566c4531415) (w 0x114c4f1405b80b6 0x2b46146877a959f 0xe2e2a1838b0dcd 0xa1a569c26514a1))))) (q (q (q (q (w 0x2341cb428789c6 0x2b5e0c9829a95ab 0x7920f8c29903e1 0x14bc1644ad980be) (w 0x2b6e1bf88728593 0x18e2418c4551061 0x144e8463982f2 0x95e18c825693a3)) (q (w 0x11da16ac7eb05a9 0x12b45004477863a 0x245625689149403 0xa1a18cc3191575) (w 0x5bc0644287895e 0x2aee17982a68193 0x542540c0071501 0x1d340f8415182e2))) (q (q (w 0xbcc07482a683e3 0x22860b888a095bb 0x29c223bc4b108ed 0xc041c640cf819e) (w 0x2b7e33e830314e3 0x27761e0806513b9 0x594570c0690231 0x87c3e188f895c7)) (q (w 0x1f0e2a8856312ce 0xd5247cca0f14c1 0x13a24eec35313ba 0x4cc0ad41f383e6) (w 0x2b9e0cb829e95cb 0x11ba01bc2f3006d 0x11544944ae987aa 0x9b413285ac95d7)))) (q (q (q (w 0x2bbe17582a695db 0x10a6214844b08d9 0x2a9a225c2eb0a8d 0x17144bb4aa7820a) (w 0x152e0cc854a95e3 0x1ccc15081a10d89 0x269c20884008e67 0x243a4d3c5cd0ba6)) (q (w 0x10a423981831322 0x26461ea846a8853 0x2bce21584391415 0x150a445c3c71115) (w 0x2b4c18846e38dc6 0x65c32c4ad3861e 0x214073814e8cb3 0x2bde0cb856695eb))) (q (q (w 0x2c257cc09902bd 0x2bee04c815f0752 0x2bf611582230a0d 0x2a82129c253043d) (w 0x53c5288131011e 0x8407385670296 0x2a8652887328297 0x1e0257fc13b0155)) (q (w 0x1a260d08689064e 0x1bcc1f289b10ba9 0xe1c19b47818806 0x2c0603b8054866f) (w 0x2e16b830b0015 0x1e4a185c28d0539 0xa2c15b8113060e 0x1dac2d14b0381ee)))))))) (q (q (q (q (q (q (q (w 0x73c4cf859b07ce 0x945098229058a 0xae446e87930496 0x141458777130a) (w 0x3544024b0581ee 0xa841118312900b 0x29a40ae4b0785be 0x29a61d583a904b6)) (q (w 0x101a584c2df0f25 0x2c2e07d82b90096 0x79a530c43d14c1 0x7418f4b0d84de) (w 0xcd419883750032 0x2c4646183f6961f 0x1282589c169061d 0x2a2a11cc239021a))) (q (q (w 0x16fc19744a182e6 0x2c561bc83549517 0x248202dc0f500b5 0x10f43f6492181ea) (w 0x6640c980028fdb 0x295e21e8a568007 0xe002828b0005 0xf1258bc3e50805)) (q (w 0xa414d43c5800a 0xf9c50e4b19878a 0x2c6e0b88a6a943b 0x17c20380470fa1) (w 0xf9c20147d18682 0xf1207ec3c501fa 0x110c1a54b1d816e 0x2dc2e48403080a)))) (q (q (q (w 0x1c44e8856f07ce 0x1d340f081e70086 0x1f02038c00904e2 0x150c23984b9076a) (w 0x172620483f28adf 0x227258fc0950159 0xc7c0d1489d81f6 0x6400a801d06ea)) (q (w 0x11cc0c1836b07b2 0x5dc2ab84090862 0x68e41387968307 0x152c35780c11051) (w 0xdd658c879286d7 0xa2c3cb48278516 0xa8414788729643 0x2c9628d84009647))) (q (q (w 0x13aa37dc3c90df5 0xc0c46c43018602 0xfb441f879691b3 0x147c4d4483f8516) (w 0xdaa593c1c50572 0xb5c2a34b298862 0x1fb2594c4311652 0x10c401a4b2b8892)) (q (w 0x2cbe22a8a0e965b 0x1e2a598c3e50e85 0x12e406e871d08ea 0x2cce21e871b0a86) (w 0xb5c14e80c11479 0x1b2c35a828b0a8e 0x10e44ed4a3d8f1a 0x19324a3c9470856))))) (q (q (q (q (w 0x87a59ac655110a 0x11244c682d1141e 0x13b44b6854e966f 0x11244c682d1043e) (w 0x25b44c48b1092db 0x1a3259cc2d70516 0x11244c686f1026e 0x1b8c59c86b11252)) (q (w 0x4de21884d50ee2 0x30c0628a130acd 0x1b8c59b87708d1b 0x263626a89b70862) (w 0x16aa59bc8d90a9d 0x45c17e82fb0d1a 0x3dc4c289e90226 0x113c250468d8516))) (q (q (w 0x20a44ee44a18862 0x20ec4d980c109c6 0xa2c0e2889d0f26 0xfb43294829867e) (w 0x102411a43ed8c86 0x71419f87fe846b 0x10c41c582889673 0x1e4c06083f69677)) (q (w 0x20b417c8a58967b 0x251a59fc0f71442 0x1dc2176c67b05da 0x1a220a0c4310282) (w 0x10fc2034689818a 0x1e2a4a3c0f7167e 0x150a2a0c4b90a82 0x1e4c0608541087a)))) (q (q (q (w 0x2cbc562454185ae 0x135c579878b89d6 0x19842a085450a8e 0x82a26bc475107e) (w 0x27e441d895305f2 0x1c0434f833f038a 0x233c273420b89ae 0x22143a186090382)) (q (w 0xac439855f10be 0x1e5c150851f0172 0xe0425c854505ae 0x279c33c87c5119a) (w 0x13d434984750332 0x70622988ee8173 0x2e610580b90d99 0x1c9c35087a10f2d))) (q (q (w 0x1a942b3420b8516 0xa34147802b0202 0x1e5c35782a10a3e 0x1b3a26bc199117a) (w 0x1a4205cc0b90416 0x283c538420b8f1a 0x2b2c27085418a9e 0x1ea443d86730d62)) (q (w 0x2b3a105c4d50416 0xc044f1454588aa 0x285c507842b071a 0x135434086b90a8a) (w 0x285a105c20b0603 0x13ac477842b08a6 0x82c33e86b715be 0x299c2a0420b89aa)))))) (q (q (q (q (q (w 0x138444286c6871b 0x1aac334838d871a 0xc0405c820b09aa 0x2e410586cd0172) (w 0x82e0358b0c8173 0x68a2a0c78d0d6d 0x151c2a182d70972 0x2cbc53841a38332)) (q (w 0x70450b454589d6 0x26020e0c67d0a8a 0x10f401a4545867e 0x87a05cc0b90f43) (w 0x1fdc353427d84fa 0x1cb426b86be907f 0x1a4a26bc2710dea 0x1b9c1bb85d312ee))) (q (q (w 0x20fc13684430882 0x135c34a86a30d4e 0xb5c3c6830f0626 0xcfc46446e78172) (w 0x1a8434c83c710e7 0x1a9c321887b81ba 0x1cb40d186be917b 0x279e06e83f69303)) (q (w 0x29c611f84dd071e 0x29c432283ed0ca9 0x5a43c685430972 0x1a4a1f6c0b90dce) (w 0x9b41e1877b05f6 0x91c34a86a30d4e 0xfb621e83ec8dcf 0x198c3bd824f0a01)))) (q (q (q (w 0xfb61f688168cc7 0x28140e289b30789 0x1e4c3a5828b113a 0x28741e24a71838a) (w 0x2c2c57b829a958b 0x2b3e4bb8a1d0516 0x1afc39a8a710da9 0x2e416b86a70f1a)) (q (w 0x107444f854295bf 0x153c37384e108ce 0x1fdc21f84430882 0x2e4189830f05f2) (w 0xb5c4068adf05ae 0x10f445e46e795be 0x2b3c1458ad68fef 0x1384533854e913f))) (q (q (w 0x150c25c84d90a02 0x227c21e82710a87 0xc3417c887f000a 0x289c358487f84e2) (w 0x21fc21e85430d72 0x150e138830d05f2 0x10fc22e8a59132d 0x9c418682f90a86)) (q (w 0x5a43fb878d05ae 0xfb405c8adf0dce 0x93c2dc40b9902e 0x150e07183f687db) (w 0x1ad438e8a710d95 0x2e434e82d70f1a 0x165401281a68173 0x7144fe85a703c2))))) (q (q (q (q (w 0x2e440b46e789ca 0xc3c13689768173 0x154405c47f78626 0x1a8243fc457102f) (w 0x10f443d48bd867e 0x20fa43dc87f0d4e 0x1a34349483f82d2 0x190c0b486a30d2a)) (q (w 0x10f40748394959f 0x2b7c567869095bf 0x24312887b02e2 0x2b3e34f887f0d4e) (w 0x1aba579c8d51129 0x2bde0cc87971646 0x49a586c28d0f2d 0xc9c4374b2380ea))) (q (q (w 0x10f41204b3f80ca 0x2d060308a088483 0x14464bf8a1d0a21 0x15ac288875b1615) (w 0x1fd25a1ca1d12fe 0xd143b14b4580c2 0x3a401b4b4789c6 0x23d44548484806f)) (q (w 0x22dc49a83270336 0x2254231846102ce 0x10f401b419b92fe 0x22de06e88c8806f) (w 0x1c240cc834f0d5d 0x2b7c16b86bf09ae 0x7821a7c0dd0482 0xb2c0e8852108f6)))) (q (q (q (w 0x18442d185a11686 0x2cfc19f84e90c12 0x93c20084030092 0xe5435841d1897e) (w 0x74457b82cb81ba 0x2c4cb87c1061a 0x100c024834f04e2 0x22541f284130802)) (q (w 0x11940b180050a52 0x1ce20e8c461083a 0x2b7c35f43958e8e 0xdfc3e084138d2e) (w 0x11840e881630706 0xd3a0e8c39508ca 0x17441f2840102de 0x7441ca80050a52))) (q (q (w 0x100428f879688f7 0x9041a786bf05ae 0x11ec231816313f6 0x1c223dc43d01ba) (w 0x1eb40cc8671092e 0x220a038c2710a02 0x16cc0ca88cd134e 0x12e4280824f00e2)) (q (w 0x100420185490092 0xc441f282d7058a 0x107422f85d1101a 0xf1c13880050a52) (w 0x12e4060867080e3 0x2bdc16b85490482 0x1eb40cc81e70086 0x10f4165c2cb04e2))))))) (q (q (q (q (q (q (w 0x74423d83c702de 0x104a23dcacf10fe 0x173c1be837902c6 0x2b3c0e8847b0786) (w 0x232438441d190fe 0x15aa1a7c34f01ba 0x1f4459f840107ce 0xd3c4cb82cb0746)) (q (w 0x58c20e84250bda 0x14294846508c2 0x1c22165c36306b6 0x74416583b70776) (w 0x31a0e8cacf10fe 0x132c3cb8327051e 0xb5c35f87090d5e 0x14a406e824115be))) (q (q (w 0x294458642cb8212 0x1f043d689c1122a 0x93c43984e8869f 0x2b7c358800b061a) (w 0x265c1a780dd087a 0x18240b182cb04e2 0x174c2be84670bfa 0x27ac44a85a50b52)) (q (w 0x110422180050a52 0x2e40e88551072a 0x1aba1d1cacf08ae 0x90438482d70646) (w 0x3744fd816f0d7e 0x12f43e04413887a 0x15441d1841308f7 0xe8e22b80b9159e)))) (q (q (q (w 0x2942165c16f0595 0x90224bc7ad0496 0x20340b782d701ba 0x16942be85fd0596) (w 0x1104221800513d6 0x2e45678551072a 0x7441d1845d08ae 0x7441e1841283a3)) (q (w 0x115c05c85510746 0x1b41e741d1959e 0x282423387df022e 0x16941b388950bba) (w 0xe8e1f384048597 0x23d408c88a91165 0x1212165c2cb00c2 0xf3e233837d06f2))) (q (q (w 0xf9420180f70da9 0x14a432d819b0827 0x21fc567839503a2 0x95c19688d28337) (w 0x12e402480f10b8e 0x152420084031412 0x1c416b83e511ea 0x1e7c406841d112a)) (q (w 0x25fc294846308ca 0x1a0c323407184e2 0x5a456f86450caa 0x7440cd807102c6) (w 0x1c643f8acf072a 0xe6c1cf87630e69 0x66e32d816908ca 0x2d1c23281690ca9))))) (q (q (q (q (w 0x11ea0cdc19b0776 0x5a432d82578786 0x2b3c0cd80710b9e 0xb2a038c87f03a2) (w 0xe5437a865b02d2 0xdc24b86448337 0x1430f85d302e2 0xb9c25f8906806f)) (q (w 0x170c2d88497065a 0x110c4f585a50ba6 0xb2e1e382c50882 0x1f1435687db15bd) (w 0xdc47a82ca85cf 0x9c4406831108ce 0x66c00482e7112a 0x21fc1ca844303a2))) (q (q (w 0x14a40388441159e 0xd3c56f8644806f 0xdc0b1816908ba 0x66c00482e70ba6) (w 0x2b3c1ca81d10a52 0x1c4220844310fe 0x6641a686be806f 0x23541e740718322)) (q (w 0x95c32d816900e2 0x2b3c0e8887f006e 0x3740bd8240806f 0x1adc16f85a280e3) (w 0x5c417f8adf0b6e 0x22541f2840301ee 0x1b94394852908c6 0x2b7c35b419b858a)))) (q (q (q (w 0x11042e98a5102e2 0x93c03886530336 0x1d141dd84b90a02 0x203418882d70ef2) (w 0x18d413886e50e52 0x1b320cdc72d0012 0x7463728729113e 0x110436688290e4d)) (q (w 0x1c416b830d03a2 0x2b7c32987010d6e 0x10f40cd816302d2 0x2b3c13886e50e52) (w 0x21fc39680090c6a 0xcfc3934071806e 0xe04380819b86a6 0x1cb403883c30f82))) (q (q (w 0xde567803710fe 0x1c625c8191091d 0x215428381e70642 0x16fa0e8c27300d6) (w 0x28a420342578ab6 0x9ce3a1833f0a36 0x17441f287430e69 0x118c23285cf076e)) (q (w 0x1ce438480050a52 0x2acc0af42cb8aa2 0x2c6c18180970ea6 0x1a2c1da83c90c76) (w 0x1cd2173c16f019e 0xdfc1a9834d867e 0xb9c233834f912a 0xb2c21f84430882)))))) (q (q (q (q (q (w 0x1c2439c843d01ba 0x115c05c85290aa2 0x26440d42cb800a 0x13640768ac31596) (w 0xf9417c87450806 0x174418882d7081a 0x1c143178271101a 0x173c3cf83bb0d32)) (q (w 0xdc294846308ca 0xf3e1658009000a 0x1f0423dc8bd06a5 0x270a24bc38306fe) (w 0x119c24b8895095e 0x125e0028529078e 0x12fe0af81050c59 0xb5c181809715ea))) (q (q (w 0x10f406e80cf1636 0x1a64339862f101a 0x110c220816f092e 0xb2c00483cf087e) (w 0x1c22165c03708f2 0x104c2e843cf876e 0x154439c865b079e 0xb2c22b80b90a52)) (q (w 0x1194231897f0b9e 0xb2c41f8642879f 0xba209c3cf09ea 0x8b411480610e9a) (w 0x17042d1855f0656 0x3c407b82ff0b6e 0x124280824f0c9a 0x152420184010972)))) (q (q (q (w 0x174416b82c507ca 0x9c43a3880d0622 0xf3c3cf83bb0826 0x11942e7897f083a) (w 0xdc23c852908c6 0xdfc23d402f8596 0x1a6443283c7112a 0x1a8c32185510d4e)) (q (w 0x115c05c85290d2a 0xbc22084430596 0xffc48283f88093 0x1b440781170182) (w 0x196c22b840b0e12 0x26d2116c551087a 0xbfc0f08501038a 0x8a411785bb0c1e))) (q (q (w 0x198c43c85d3040e 0x1de400283c3058a 0x1d1c406831105ae 0x1104024822d04e2) (w 0x14a4165802f0886 0xdc23c84570172 0xf9c02f855a805f 0x178c2008357004e)) (q (w 0x2254212833b13c2 0x232442887348093 0x2b5202fc0dd0e12 0x114c587890f09b2) (w 0x10f41da82e708aa 0x10f402f822d81ba 0xdc43f863b0e12 0xbfa02fc02f02d6))))) (q (q (q (q (w 0x1e44104822b12e6 0x182430885e50b76 0x93c201874309d2 0x124186836307ca) (w 0x1f0420e83830016 0x14a41e389d908c2 0xbfa024c271000a 0x180c44f87910412)) (q (w 0x178c2f486b10b6a 0xc342a4842505e6 0x1f0400584b90706 0x9c4002852908c2) (w 0x12fa162c7470092 0x14f426c88051596 0x1ac444f86c68597 0x152416b82f3061a))) (q (q (w 0xb141da87530596 0x2c6c12180970606 0x5ac0b186730c5e 0x1d1c0248271000a) (w 0x1222162c0dd08f2 0x2b2c58784d90952 0x100c076815f08aa 0x10341f280970606)) (q (w 0x19cc31782c51636 0x1240b5816301ba 0x1d1c22b80b909ea 0x11e4017887b00be) (w 0x193202fc43d006e 0x195c2a8865b0092 0x115c05c805f0c86 0xbc0b4803708f2)))) (q (q (q (w 0x4144b185fa8093 0x2c6c04b830302be 0x10f43308625019e 0x71441c405f81ba) (w 0x3b419f86d51352 0x25c181815f0e6a 0xb16345863b1636 0x6e617984a90371)) (q (w 0x1f0425c874505ea 0x10f406e805f058a 0x12422e8551087e 0xdc017816302d6) (w 0x1d1202fc4570172 0x2c6c25c82110372 0x1c24339862f0f82 0x17c21e80dd0d32))) (q (q (w 0xdc22b80b90aa2 0xbc024845d02d6 0x19145388654806f 0x12e43a2864705e6) (w 0x154432d87c10016 0x117401b8643087a 0x2e401781690092 0x12bc0c3402f88ae)) (q (w 0x72428d83e51102 0xdd201bc9530e86 0x26aa024c54705ae 0x161c2d5405f82ea) (w 0x88c17d856713aa 0xc3c56d8029048e 0xa2c3c9829b0626 0x373))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,67),(4,139095805009937),(5,9335043355342830805025),(6,1805979735667294212),(8,125358822563987),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,139099495997527),(24,7674638256168252850309),(25,7969822201690503454853),(26,139104396026076),(27,2271884919670046721553889707442231),(29,14765719685),(36,5192923322687655490320577597685766),(41,113260906021007),(42,7305658333200229924999),(44,144128933447737351),(45,391835709717291015),(47,7674633757516964700296),(51,8412530502476195242009),(56,125907235610661),(67,1648379043718479911),(77,8191210148874247389319),(92,1153060607861522519),(94,1085491219751633049),(100,67103500285672163697148052),(103,999920074293977235),(107,972878686729871507),(111,508950742586228783),(117,101167217844357),(126,28412966737620186494451716),(127,328789163828871193),(128,1819512527466668073),(154,122060556427451),(155,348491185451032967698621109103312194953241),(156,1319612968828518444),(160,139103321727125),(161,56631426015279),(165,299479723034473330175619333574455594205190),(168,76472675419210187302641718),(193,139104395993241),(194,1567320846287716433),(195,277332120402534598015944507438),(196,52232104517700),(197,262470492332655769768214151186),(205,8412165705408417701956),(209,9445872497398072647721),(210,10773348923201055662084),(211,10773348927599370608644),(220,15453735947917331045122257882838089734),(221,1026915284316102788),(224,633901773564562911246666866788),(230,10846928735012546469894),(231,10847144907794660253702),(232,8449117736502231900177),(234,279256165937225769),(248,2150190453584696618410583085195282),(249,33551602663459632861003820),(252,90713736257586),(261,40134926172177),(263,1806001728584532012),(266,108311089848390),(269,119989097627488584571437060),(270,563003284902903825),(271,102266259734690),(278,5132043910159378129498206659813449),(282,16980385945),(284,391853304252145685),(285,9298240004618901356740),(286,10773389486384832880644),(288,9335133490564545380500),(297,860289795288826018),(298,131957436039342),(299,1463706163987136516),(300,77380107892385333915156630),(309,14610298722576773791788),(313,88859848194340627136561192),(318,8892168410377017901201),(319,837766848812695697),(323,279808000370424893023302664236),(324,140752589553817),(338,508960090515800137),(344,8302034753247350358097),(352,262474118076930293647676858374),(355,33539064520742),(356,224308627218493),(361,139104060448988),(362,99517480665250),(371,42041703694714714889642573160629542985),(373,1139514621721690274),(374,77380587593330983525752928),(376,139104395632813),(384,1153060609001832500),(389,32989308690452),(394,80273342496835),(395,16980476129),(396,262474421489161483201370275844),(399,887298196832829572),(406,1459210814321369092),(407,1459221259950268420),(411,125358352932996),(420,14832074838),(421,12027736546106405347334),(422,1080925489059143751),(423,326691677549927938129031332074851899351106),(430,192420978090061),(432,2287666511357753499685),(435,15053020595190753755202),(436,923326993851793540),(437,77380587498685011599990825),(438,2150158270771006118244576951386156),(439,932334193106534532),(440,30239724142609),(441,986377388634980484),(450,17614238573116594006839822205619388460),(453,9445872508401713119441),(454,42540427911495792636343717626953523254),(458,16107003945),(465,47833453608979),(472,563000534513369133),(473,119860593524822),(482,108097937136992260),(488,2271892347914856037619194541916176),(496,53330475032593),(497,17614319690372888063741565640026431525),(500,391835709247488007),(501,1031423831812808852),(502,4095654600562530762796),(503,34155954870293305093595161),(522,982950687764386498554651525143),(523,262470492037476332793527459884),(525,653661659850286218500846436356),(532,633901773527655912301170786416),(538,9445818456959444689056),(539,139103321833634),(547,1576312102623821902),(549,9445872497403442348194),(568,77380144799411771631329440),(571,30226798351064124178899015),(573,6198497865919355191336),(577,11878776892),(592,139104395993295),(597,98531217785703672605704233),(602,56630687752199),(603,62128782958640),(612,13429734148748914294828),(614,13429788191944442740780),(618,140754468872397),(622,1080994217999302828),(623,1135039063399170220),(627,1648379043718479918),(628,1648378493358686254),(629,140753663287486),(631,508966136889974817),(633,105015844151461),(641,4169450593401734242312),(644,508963386433019940),(645,2089330846582459044890558647549956),(646,6678482547141717557264),(648,15089860038491833032708),(659,1819522427433730106),(671,4058747614811375722537),(672,1153060608129400884),(673,120959433875609),(674,941308952808333380),(677,77380587498685011130130452),(678,495452590168531017),(685,1751936540138848260),(686,391858252256043033),(687,1769950938648330244),(688,1787965337157812228),(689,122058341351574),(690,1751958533056086060),(691,1823994134176776196),(692,37782953708079925550268453),(693,1842008532686258180),(694,508960090381426720),(695,633901772974231069888965648425),(697,3252489),(698,1012666085185398941849200246788),(699,3318025),(700,3350793),(704,3318037),(705,3350805),(706,828746454143238280),(708,25994340335139282386731012),(709,1080948033208582196),(713,3219749),(714,3252517),(716,3350821),(718,3252519),(720,3350823),(721,1769972931565568044),(722,14352044320389790793794),(723,1783483730447679532),(724,14499618272979467206722),(725,1819512527466643500),(726,1842030525603495980),(732,3910993502292410744876),(734,441403896880578610),(737,3252549),(738,3318085),(740,123709823328404),(741,3252551),(742,3318087),(743,53332622811168),(745,14942340130748496445506),(746,14610298737421724516418),(747,224307217989731),(748,1801508028924248122),(749,1837536825943212090),(751,56631425687559),(752,3219805),(757,3318109),(761,67627347927078),(762,3318111),(763,53330340872217),(764,80273342496875),(765,756685010740740136),(767,1026900988382969956),(774,729663412976517192),(777,1134987379439861884),(778,1080944183911415920),(779,80273342496854),(780,80273342496822),(781,80273342496870),(782,684627416702812184),(784,490936345016475656),(785,54429382639636),(789,423386197419933718),(790,80273342496840),(796,132506252443793),(799,5111761501465224958596606862622853),(804,1085467027878199441),(805,1008886589873487968),(812,727939572700690847966047551493),(815,1085491220020134095),(819,68726255132717),(821,17614360195764021198591594200123359236),(822,810728206269186100),(826,68726255394893),(828,463926291520200745),(831,3911173669917072728105),(835,125907236061293),(836,454903698095808517),(838,262473816915476624306270896153),(850,391858250309730311),(855,454900949786730537),(862,68726724984891),(865,170161456337575601869779096912309474443270),(866,2150098844208105591415719610859524),(873,1080924390957080656),(877,2150098844208105591415721020260358),(879,123710025072775),(881,140754468700333),(883,153826075036896165053637276562008182194217),(885,2150190453584585897409895756611588),(886,88859848225856477404135430),(887,4501469469831491633191),(888,98961885552692),(889,119989355976491107170304004),(891,62128917037073),(893,436889300727308305),(899,139103322210485),(906,88255274414892394825711620),(912,828755250437603461),(917,62129655382033),(921,262473816140686350512724017158),(925,722987208006830026910370938884),(927,8389492795),(929,463922444504809545),(930,16980476092),(931,7584178217),(932,101167217877125),(933,22542538678277),(934,26391030702085),(935,463909248217432086),(936,463922444504735766),(937,936832844864536709),(938,463901001544704022),(939,328780366661992465),(940,139100368404534),(941,51682885394454),(942,34088551882774),(943,846776246486589580),(944,84122774044758),(945,60480052568134),(946,123709823557785),(947,32040039506532928642973762),(948,8302007694811517321352),(949,7181320242),(950,119307280056392),(951,999895335282327697),(952,139103322210492),(953,855768601864618126),(954,999883789940473998),(955,30240126828564),(956,76471494575357099667488800),(957,262470492037476332793191841836),(958,103366442524819),(959,1153045214564843680),(960,18777495625972224684323762183325532164),(961,29140078370836),(962,972861642084778119),(963,14610330271413866733609),(964,833250047327371304),(965,1153054009650938018),(966,17181941941),(967,16980385980),(969,32989040254996),(970,10805018672),(971,454896551270432809),(972,1153045214430625952),(973,53330340872209),(974,563000534983155732),(975,508960090515644448),(976,16980517093),(977,108307264643142),(978,53332622778385),(979,34088551882790),(980,3800484190580187258921),(981,310770916827136005),(983,4612235519709502054470),(984,13154549853),(985,68727664902197),(986,91812912316438),(987,563012082606932016),(988,32989040255012),(989,11990861078954968186946),(990,274749817195208742),(991,563012082606768164),(992,62129655382057),(993,9335137990863893037206),(995,47833453633555),(996,68723637919776),(997,563003283896442905),(998,68723033899040),(999,563003283292422169),(1001,4169401049959085973529),(1002,360328107062009881),(1003,30240126844950),(1004,68727664943149),(1006,1080989263283986504),(1008,328801260268757017),(1009,563017029805252677),(1010,53332488560657),(1011,62128917127235),(1012,4612194984565687418948),(1013,103915996954786),(1014,16980361435),(1015,1802459),(1016,101167217877140),(1017,247715573369208839),(1018,238708374114467845),(1019,14905478176593353826336),(1020,120960776175769),(1021,463918595274121235),(1022,391851654179504150),(1023,391851654179504153),(1024,47833453846550),(1025,623994319924237955880337088537),(1026,120958896832659),(1027,62126433706001),(1028,7674638263316085088398),(1029,83016819294246),(1030,62126433837088),(1031,328785314934104084),(1032,10067542163),(1033,67623992074260),(1034,594278926303732227210487120008),(1035,1139543211909644375),(1036,563017031214735452),(1038,563017031214342189),(1039,32988100558865),(1040,463922444504735795),(1041,1135011022027194523),(1042,328789163828887577),(1043,2213857015963320467462),(1045,60480052420678),(1046,495452589698629654),(1047,508946894765105169),(1048,113811198836890),(1049,7674638264415596716168),(1050,8117414164280642797713),(1051,60480052568102),(1053,495452588557656105),(1054,101167217803417),(1056,563017031214735420),(1057,118760410349661),(1058,990910675210543237),(1059,68723436593188),(1060,508946894630887441),(1061,9335083948771768139872),(1062,76472675441738631538278548),(1063,1153060609002873020),(1065,118760410620057),(1067,495452589698654246),(1068,391858252256043027),(1069,508966136420106257),(1070,56631627399206),(1071,463926292795432998),(1072,1080947483116970008),(1073,563012082606710825),(1074,508960090381426713),(1075,7047444454062500708488),(1076,360328106927792153),(1077,68726725304412),(1078,563009333827960868),(1079,508960089106317320),(1080,508960090381459488),(1082,131407545245744),(1083,14647012062339038109700),(1084,123314603042287727034376258),(1086,19042611016973841802141704),(1088,495452590436966473),(1090,495452590638293065),(1091,47832917008403),(1092,34088551653395),(1093,1076422439858675760),(1094,45633893752854),(1095,508963389318750249),(1096,16980312245),(1097,563003834994483255),(1098,37480611536681379444654146),(1099,37480611545690227966836802),(1100,463924642386993193),(1101,68725651243067),(1102,391843407506776071),(1104,95119098388615),(1105,7584178256),(1106,508966137896763471),(1107,13154099221),(1109,436891499951816712),(1110,1026941673937477792),(1111,8389484636),(1112,807160482324201356930176049158),(1114,3726683708984293662752),(1115,990876036030341190),(1116,2435204416456364179460),(1117,2545947948336170573830),(1119,30239858483222),(1120,247725470584791078),(1121,1026940575633998021),(1122,68725651152941),(1123,8389361723),(1124,990873287251271750),(1125,56631627227183),(1126,59380540940324),(1127,463924644064911433),(1128,463924644199129120),(1129,59380540940356),(1130,55531578957860),(1131,32040039520043727525085250),(1132,1153060607593275554),(1133,56631627014151),(1134,391843405828882440),(1135,4021845115616411033608),(1136,563009333827764284),(1137,436892599463755784),(1138,144296838723706290810476723457673614475268),(1139,108312969494662),(1140,436889300592959505),(1141,247720521641435143),(1142,110620881945344068062658601),(1143,1026940575633997924),(1144,12617949348),(1145,68723436609568),(1146,454889953395154949),(1147,14765555893),(1148,9445872508951066280098),(1149,66800715437450194964250757),(1150,8892262985418631422092),(1151,139104395952316),(1152,2271899778577775274351287710793772),(1153,454903699236519941),(1156,1134991228871409788),(1157,436900846203641888),(1158,1080987069898653895),(1160,68726725247067),(1161,68722698330144),(1163,680100174420918345),(1164,2535563673064743729522496907083842),(1165,8892267488468502978700),(1166,6493974569610130817159),(1167,110620808023233943598080039),(1168,391853301903335431),(1169,463926291117498400),(1170,563005485335814217),(1171,130307430326404),(1172,981897982156111924),(1173,463914747386470468),(1174,463924093235306564),(1175,2990405),(1176,56628540227631),(1177,463901001544548359),(1178,17614177713508382658974751463701684228),(1179,56631426162767),(1180,1765472634030112814),(1181,62126568210473),(1182,32988368994321),(1183,68725651431484),(1184,563012083211083824),(1185,756688860172288040),(1186,981897982155882520),(1187,9445196884334363467801),(1188,563012082606833724),(1189,563012082606833717),(1190,508963389319012425),(1191,152458630924802334858062705820768063848457),(1192,7674638263316085088392),(1193,463922444504735782),(1194,9445818463007428714545),(1195,563003285842878496),(1196,68725651120160),(1197,10846928735012546469897),(1198,62129789599789),(1199,53327991848980),(1200,423386199231766547),(1202,1153054010657718447),(1203,1153043562142892182),(1204,140753462108350),(1205,761183660417417232),(1206,2854823455002631600633778223316340425477234713),(1207,8302034753247350751377),(1208,32040076422541273222185026),(1210,68723033915428),(1211,1819512527802261548),(1212,1013428677173084308),(1213,1139543212447015076),(1214,140752589652184),(1215,6308945987),(1216,633901773527669423097636585513),(1217,1182079702824601934320332160512943456423944196),(1218,391847256133115929),(1219,972885275678515250),(1220,81917643235378),(1221,7969714099905612644361),(1222,77380587593328783294480438),(1223,140751515803838),(1224,68010268698602297288294545),(1225,1013431976714764496),(1226,62129789542417),(1227,62129789599785),(1228,563017029805056045),(1229,7674768869354546274440),(1230,8892253978219376681096),(1231,252559716987521837668862312452),(1232,1837536825943253050),(1233,138551150149807),(1234,391858251249369095),(1236,463918595878494230),(1237,7674633757517434462344),(1238,7674633757517434527889),(1239,144296838723706290810587421937615168020501),(1240,508962288800735305),(1241,47832447107091),(1242,1648378493358686247),(1243,119860593524790),(1244,14315123789751604518916),(1245,1008890439305035872),(1246,981897982155816976),(1247,68723637919792),(1249,2515298598550835422096582739853378),(1250,68727664771117),(1251,32988368936977),(1252,262463237744553761983627837444),(1253,17115798285296357108853676720672382980),(1254,463924642588180487),(1255,1134986279256858705),(1256,21761550277852453192908804),(1257,178283314408939000453610389508),(1258,2028404386586195586886435954900998),(1259,262460819745340580137078677510),(1260,508967237542551600),(1261,1008926177124515936),(1262,153825243944818340661019213899207897399302),(1263,1135026966690889852),(1264,436896997912944708),(1265,119860593524838),(1266,32040076413534073967444034),(1267,14765555865),(1268,55528894382125),(1269,119687567288493311217205314),(1270,454892702644117512),(1271,103907406004244),(1272,1463728156904374316),(1273,3210062261837581459476),(1274,563003286044237904),(1275,17614096554156082120614521895129235460),(1276,463904850171043881),(1278,463901001410486280),(1279,1010196855158174857030877593632),(1280,309519165997544756919495245870),(1281,463901001746030614),(1282,3800421122591875735577),(1283,391858251249393671),(1284,15089828501747556081668),(1285,981897982156013608),(1286,463918595744276548),(1287,140753663410351),(1288,1842030525804879918),(1289,391843405828792327),(1290,4058770141607484596265),(1291,9335137990867785523362),(1292,12819202210),(1293,8449347457471455756421),(1294,51682885427219),(1295,2150190453584401461496005454520324),(1296,391851654649405465),(1297,53330475089945),(1298,309517049676330112222436499502),(1299,3800452665382795665449),(1300,88859848212345678522023959),(1301,34088820334630),(1302,30225949706249592599789572),(1303,122407539720160235898421252),(1304,277331515939669825596911108140),(1305,212945636025596127444004290564),(1306,55528357437448),(1307,32040076413534074168787010),(1308,17613609726801645310645872814238875652),(1309,7231862348606625349765),(1310,9445872499605082669152),(1311,68726725271643),(1312,68726724976693),(1313,68726725247029),(1314,68727060545581),(1315,119989097659022580941733892),(1316,454907547997511750),(1317,67623992074276),(1318,148374577907780417635271600271236178001926),(1319,2028404387190916764624879892971526),(1320,1819512527668027438),(1321,563000534983155748),(1322,391858252457369607),(1323,76473413554704755757056145),(1324,140752388079727),(1325,68723637968928),(1326,563012082606833700),(1327,6494042131851214160008),(1328,140754468323490),(1329,495452589698260999),(1330,1008890439170834528),(1331,14966947894),(1332,4239536171769933726358021562695822),(1333,76472675441733133845823633),(1334,14315123785353289572356),(1335,118478530806414892184436742),(1337,810733154071511092),(1338,123160269258848),(1339,141302344679536),(1340,13503516617594357866549),(1341,508963388110798895),(1342,62126098341920),(1343,10847144917140509089798),(1344,10847144930335655264275),(1345,391858252457476103),(1346,418877101442629640),(1347,490925348289396781),(1348,77380144799411771899764896),(1349,1747451636101980164),(1350,88255274419400942389723140),(1351,418877101442646084),(1352,58829375463477),(1353,508960089105932293),(1354,391843406298685460),(1355,9335133490567028900000),(1356,436889300593090577),(1357,9297920205609078169724),(1358,6789217066326187851929),(1359,2150175607069896720337864199553028),(1360,1000287592003346619396503273478),(1361,549702808392798019657481199752),(1362,508963389318815791),(1363,810732055700734004),(1364,2292164849161604518157858751168516),(1365,62129655373872),(1366,40133852315665),(1367,237713202851774110547277037572),(1368,463924642386616327),(1370,77380144799410672119685280),(1371,990912325283381388),(1372,89162190343223924555874370),(1373,139100570427540),(1374,17614360195764928077432756408097587204),(1375,262473513614020486333089488900),(1376,2400521),(1377,119860593524808),(1378,28412966742123786121822212),(1379,8892267488468502978696),(1380,436900846203306001),(1381,14966947912),(1382,1004415980292866088),(1384,2150158270771006118239079124811820),(1385,14905478176593488027680),(1387,270245118056177705),(1388,328789163828887559),(1390,16980050101),(1392,328780366661976081),(1393,40133852299281),(1394,999919526551486614),(1395,238718270792957957),(1396,77379554490089513927573649),(1397,1004422577362731060),(1398,1842034377115516977),(1399,9334881263145949872276),(1400,1463728157239992364),(1401,307041170003655282986045685796),(1404,8191286718314249896081),(1405,62568921720526574835605640),(1406,62127776047141),(1407,57128238951366336529416328),(1408,7305671852795540676743),(1409,391843407707971604),(1410,30830818381368988665061396),(1411,29140078297108),(1412,30240126902292),(1413,423386197420032007),(1415,125908712800453),(1416,8412706209390170570900),(1417,53330475188249),(1418,364833905914200072),(1419,51683154124822),(1420,18135842874284427750555654),(1421,9335043388883439091857),(1422,108099036849946628),(1423,7674566190327542120583),(1424,454896551404675113),(1425,55616491349509745386070151),(1426,54432134520902),(1427,3800421132487614603286),(1428,9445872500146851717161),(1429,16980386011),(1430,139104396026081),(1431,140753663287471),(1432,463922444773285961),(1433,9445872501804374368352),(1434,684607623278551064),(1435,9445872507301798838434),(1436,3800421132487614603289),(1437,9445872508401713160345),(1438,990899674188013621),(1440,123615875086324775648419849),(1442,238713322386694149),(1443,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739157,get4 s2739157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac43398acb142d 0xb2e15e8aee858b 0x42421e828b0091 0xa2c5858a1d0093) (w 0xda195c55105eb 0x23241df8037876e 0x10f406e8301067e 0x154419584f5000a)) (q (w 0x135421e82c48657 0xb16195855105ea 0xbd606e89ad14d5 0xf942cd85e10309) (w 0x1b3c139c74304e6 0xb1401781d70a52 0x1f0a195c46308ca 0x19a43148a6702a2))) (q (q (w 0x5ac2a884d5087a 0xb14017832b02c6 0xb2a162c2c50d8e 0xcae34586bf0b16) (w 0x26ac1b1c0dd1635 0x1a2c31d808102ea 0xb14017879f0792 0x118c20e8465076a)) (q (w 0x19cc17a862e86eb 0x1c241e6816f05eb 0xed4162802f079f 0xdd4231841d08ca) (w 0x125e19d87808827 0x33c1b781050191 0x2ac1d480850276 0x26ac04b8279102a)))) (q (q (q (w 0x18ec0408b1b14ae 0x1a2c0b5843d01ba 0xf12064c16308ae 0x2c3c944bf9526) (w 0x2aea265c461083a 0x14f637884d7857a 0x23241a084bf0996 0x118420e8a1d0212)) (q (w 0xbc16280c9078e 0x1b3a2a3c0dd0826 0x1074464857d867e 0x161e06e83c708c2) (w 0xb1401785470192 0x2c2c58c45478826 0xbcc358828b0f26 0x28743178a5705ae))) (q (q (w 0xb140b580dd0212 0x1b1c2a3841302c6 0xd3446444138a8e 0x18ec21e80dd045a) (w 0xf1c25f84ca869b 0x4241458b0b069a 0x5ac20982c5143a 0x135c35f434d86ea)) (q (w 0x107429e88c886eb 0x3741ba83c708c2 0xd3601782c5069a 0xd3416285870da9) (w 0x107401a83ce869b 0xbc2328463076a 0x4140e98b0086eb 0xe9c04280cf06de))))) (q (q (q (q (w 0x9e440a80ab0752 0x18bc0408b1b012e 0x5ac06e867305ea 0xdd40b182c5087a) (w 0xd34209802f08ae 0x86e07c821a858b 0x30427587ed1621 0xb5c187879305f2)) (q (w 0xd362a884d511fe 0x1cc21bac2c5087e 0xdd21d3c4af110a 0xbec1604375887a) (w 0xf3e3ae82b905fa 0x11d41a98a8307fe 0x225445a83230a36 0xa2c220844313d2))) (q (q (w 0xdfc0cd441388ce 0x75c2948413112a 0x11042218005005e 0x1b4a0cdc467058a) (w 0x66c209c4ad095e 0x10f4173419b86ea 0x10fc0cd83c701ba 0xb2a0cdc375058a)) (q (w 0x70435b42cb81c6 0x153c2708301110a 0x23fc16b830f05f2 0x24e20e0c55109aa) (w 0x217c173c5a9049a 0x1ada1bac3a7110a 0xc041ba867d0596 0x107423383bf141e)))) (q (q (q (w 0x13d400285510382 0xb2e15e8adc8383 0x110c21f81c1005d 0x7060cd82c50882) (w 0x25da180c2cb0d7d 0x9b403782b70aee 0xd4c2838a5507fe 0xe0c4d880250a3a)) (q (w 0x225445588b50646 0x110c002852915e6 0x228c1e384670882 0x75c18083c70012) (w 0xb140cd81c10212 0xb2c35b41c1805e 0x66c01781c10603 0x119c4aa83128337))) (q (q (w 0x1544427841d05ae 0x70625184cf006a 0xcba25fc19b005e 0x132e1ab8353004e) (w 0xffc19f89b50571 0x170c30489c30996 0x110422189eb0b52 0x1ce41a744cf878e)) (q (w 0xd3e23384410886 0x1d7430482fb0b45 0x9b41ff833f09d2 0x13fc283835304ca) (w 0x110c267838306fe 0x119c1a788a30516 0x8b431d434f88f2 0x14a41a783c70792)))))) (q (q (q (q (q (w 0xb140cd84bf000a 0xd3e15e82a8845b 0xfae35f858b07d5 0x22541bf853d06a5) (w 0x119c002852901ba 0x8b40e083eb1146 0xb1422184410336 0x143402f43eb805e)) (q (w 0xf2435f832b0c76 0x7041f583b5078e 0xbc0cd8479045a 0x283c3348a6080bf) (w 0x2ae44ad419b8aa2 0x11d42728357116a 0xf1c19f888510be 0x141d386cf045b))) (q (q (w 0x19a41b186288657 0xbc0eb832a86c7 0x1b54366805f058a 0x17c162843f0336) (w 0x132c2e189ea8657 0x12fe1a9837f07d7 0x1423388a30afa 0x70436a83c708f2)) (q (w 0xbc02f832b058a 0xcae25f846680bf 0x13ae19f8a4906e9 0x2982286c68114c1) (w 0x283c28684eb0cfa 0x10fc00284f50aa2 0x17c22e84410886 0x86c1d144eb858a)))) (q (q (q (w 0xc9c19189eb0ac2 0xe8e19f84b506a6 0x90458d83031545 0x25ac31b843d01ba) (w 0x228c1d181090d02 0x14017816b0192 0x17c22e8163087e 0x20c2064c4eb058a)) (q (w 0x23bc04b827915fe 0x1fb412080811636 0x5ac31a843d01ba 0x19f439684cf06ee) (w 0xa2c27580c90e52 0x10fc002802f0a52 0x13ae02f8163058a 0xbc27580c90601))) (q (q (w 0xc061f388588193 0x13ae19f84b5078a 0x157a041c083029d 0xc0603785710602) (w 0x13ac0378ac11519 0x12d41a98357004e 0x143229ec28b067e 0x1ed2286c551141e)) (q (w 0x15c612d854781da 0x25c13c84f115f6 0xddc53589e30606 0x133c21e80dd0fda) (w 0x1a0431b873112d6 0x42400285290e6a 0x5ac29e850d087e 0x42401781d70516))))) (q (q (q (q (w 0x17c22e8163087e 0x3260648479058a 0xd4c1ab80270601 0xc06002833f096a) (w 0x37418084d70d71 0xbc0eb80c902d6 0xb1402f845d0212 0xd8c0a8876e8193)) (q (w 0xbc0b5843d0c52 0x17c0b182c5087e 0x1684540405f8192 0x29e430486110abe) (w 0x68428d8475140e 0xdfc1c18af308fe 0xe0c27f8701112a 0xd342098709112a))) (q (q (w 0x1401781d70a52 0xb142208443087e 0x326233841d00be 0x264181857102bd) (w 0x19cc3178ac314d6 0x3743f684e104ba 0xe0c0b784ff0a0e 0x1c2444a800906ee)) (q (w 0x107406481c10826 0x14017852908ce 0xb142208443087e 0xd32064c28b00be) (w 0x10fc01781c1087a 0x29443fb4151858a 0xf0c53e87050ba6 0x3240a880050e12)))) (q (q (q (w 0x17c16284410886 0x83c4f487008193 0xbec24a85210bb2 0x26cc4438a91080a) (w 0x14a402483e701f2 0x143449884b50882 0xb1421f805f0aa2 0x29a2024c7a10516)) (q (w 0x9e440a815f0a8e 0x2041088303012e 0x19cc31782f514d6 0x5ac024843d01ba) (w 0x115c14580c902c6 0x17c162843f005e 0xbc16586b08093 0x17c363804900be))) (q (q (w 0x17e19f89468093 0x32606280c30ad5 0xda0a8c40b1121 0x173c23280050f3e) (w 0x12543de8500841f 0xf9420085210926 0x12e432d82c9084a 0x1d1447f85ad0bd6)) (q (w 0xb5c16c82df14a2 0x118c2e7820f0372 0xbc0eb8529143a 0x24c425a8657000a) (w 0x12421e828b0caa 0x141d1832a8373 0x7041a6420f867e 0xbc10783c70cb6))))))) (q (q (q (q (q (q (w 0x12421e86550cae 0x23e20dcc1b9087e 0x6e432642c58aa2 0xf940c241b98092) (w 0x61623284630806 0x12bc27383c7041d 0x83e221833f105a 0x139c41683fb0ddd)) (q (w 0x149c10789d30012 0x178c0c284430882 0x157c2ad85670c12 0xbf417d8a13133e) (w 0x45c15c80c50186 0x6e407b895f130a 0x1401781d70a52 0xf1c01b41858516))) (q (q (w 0x19340028301077e 0x19540b5802f03ae 0xde024818502d2 0xdc22e83010c99) (w 0x6140b4816b0caa 0xde024802f03ae 0x115c0c2c1510c89 0x10120dcc0370092)) (q (w 0x22e41f381510de2 0x257c08b8a130046 0x1422b81b901ee 0x6120a8c0370092) (w 0x115c01b815102d2 0x8b419540378092 0x12620a8c3c7067e 0x191a0c2c51b07f6)))) (q (q (q (w 0x274a024c0370092 0xdc36341b9818a 0xbc0eb852904e6 0x83e2318465006e) (w 0x83c116c0370d9d 0x11042218894841f 0x10fc01b819a84e7 0x66e01b86d5041e)) (q (w 0x83c0cd81510d8d 0xb2601781d7006e 0xa3c08b81b90225 0x22043b583ff068e) (w 0x12bc25881850932 0xbc0eb80090592 0x1aac0cd8049041e 0xa72004c037000a))) (q (q (w 0x24367418595a2 0xe343664009806e 0x242a884d50382 0x66e01b8669005e) (w 0xaaa0dcc2f30011 0x152425c88cd0322 0x44c060843d0383 0x2600480490372)) (q (w 0x16a419484bd11a5 0x3c4514859b0abe 0x11d400483ff01ea 0x83c220844303ae) (w 0xdc3688049005e 0xcfc25f88648013 0x1b5400486c7078e 0xdc10786d10336))))) (q (q (q (q (w 0x1212004c0050092 0x8b2017c025004e 0x2602481690012 0x1b2c38d867f0d69) (w 0xde38f871d0d3a 0x1ae435b87a90d61 0x194a024c6910d56 0x66e2ab86431652)) (q (w 0x155c34c8b290e01 0x83e02f86928373 0x2814366422d8d42 0x66c1168b290e4e) (w 0x155c02481b90306 0x1e3201bc009006e 0xdc40b80498aae 0x1f8201bc817165a))) (q (q (w 0x194001419b867e 0x26cc0f082fd05f6 0x6e60e289f913fa 0x1bfc38f86b50d96) (w 0x1c74391869d04e2 0x1b2a164c0370012 0xbd638e871b0f52 0x57c2068099161d)) (q (w 0x111407682f9087e 0xad43a1848d02ea 0x64431985f10572 0x1942b0851d0a36) (w 0x12740f084e300d6 0x20ec4fe84b51366 0x9c419f86e1038a 0xca600486510d96)))) (q (q (q (w 0x6441fc853b0921 0x66c20581e70642 0xca4084806d01d2 0x1bfc13882c905ea) (w 0x1c7405c869d0e46 0x2e601b84a90012 0x190a164c17908dd 0x1a641c5822d0512)) (q (w 0x8b605c80370862 0x2cec32981a30c89 0x66435541a38862 0xb42b585c7065e) (w 0x9c40f281e7038e 0x66c3ea83791302 0xcfc59c806d0ff6 0x30c0f84289800a))) (q (q (w 0x1c04138854b06d6 0xa2436c87090d62 0xdc11683950346 0x68e3c680b90862) (w 0x10a20f8c2350c85 0x8b6204843102ee 0x1dc42b782d70f29 0x1024116828984e2)) (q (w 0x6e4323422d8862 0x8b432d864504e2 0xa220dcc1f1072a 0x1a64384864d0812) (w 0x28b20dcc4310372 0x79c35581c7032e 0xde436a8271104a 0x2ce4036819b0faa)))))) (q (q (q (q (q (w 0xcfc3fd820f000a 0x2e40d181b908f2 0x281436341a3806e 0x6e40d186990d62) (w 0x68e3c680b9006e 0x68a0dcc16d0625 0x1e620d1c0b90aa6 0x1f0418983b502c6)) (q (w 0x154c3b884b905ae 0x1cd41388431062e 0xdc05c81a30d42 0xe2c0a08472806f) (w 0x2e6218855307e6 0x251a0a0c51d0285 0x22344d441a38de2 0x15440048b32838f))) (q (q (w 0x9d427d830083e3 0xf944d88366841f 0xacc17d89a90b5a 0xb5c0b18240845b) (w 0x83c116830d0622 0x1c7c002888510be 0x11d43918aa5168e 0xa2c4f4865101ba)) (q (w 0x75c37f80090e36 0x7c6004865103e2 0x19440f882cb0d69 0xdc00486cb0012) (w 0x159c10d893283e3 0x83e17d89770b4e 0x7c420481830171 0x10c40b98a968173)))) (q (q (q (w 0x2cdc2708b34845b 0x194c218855308a2 0x2e60f880b90c82 0x4242a8843d1479) (w 0x19cc09b41f18012 0x1a2447241378aae 0x27a409b83a70ff6 0x1425082950516)) (q (w 0x68a09bc0b903e2 0xbec09b81a38092 0x11d40a181f10aae 0x12844c641378172) (w 0xa2633482418aae 0x4de05c81f1026e 0x7c42ab89850345 0x7c414481370172))) (q (q (w 0x25b412041378172 0x1dc437186b711de 0x4dc33e804909aa 0x7c42ab84310942) (w 0x18c48140498172 0x30c0628566826f 0xc1c4f4829d12ee 0x68e25a868d0516)) (q (w 0x1b2a0f8c3e712c1 0x68e38f86e10346 0x10f417980e90381 0x240d181c18d6a) (w 0x244c281c08347 0xcfc3fd850a8383 0x68c0e086ca8483 0x2e4024822d0012))))) (q (q (q (q (w 0x68e25c83168173 0x1dc416b8b3d0d99 0x1504004871b0862 0x1dc411f84dd071e) (w 0x1c6c21883170aa6 0x12602480090172 0x2e62a88b2d05d9 0x1e4c14d802909d5)) (q (w 0x26b431941c18516 0x141c42d884d076a 0xc143a284b909b6 0x10f437f81c105ae) (w 0x194406e867b02de 0xa2600486cb0012 0x204580890d1355 0x136c049864b109a))) (q (q (w 0x52c402814f09b2 0xb5c0b7843d0e8a 0x71c0de8a4f01da 0x1e9c06e8887096a) (w 0x1c7c23c81d70516 0x1b2c00486ff0cf6 0x1432887230512 0xdc02480090172)) (q (w 0x8d40e0864c8127 0x2e6218877105ae 0x24c05c82350c8d 0x20b4159849e8127) (w 0x52e28a88808173 0x6c40e0c0e3069d 0x12404986510d6a 0x8d401bc009006e)))) (q (q (q (w 0xed41648860846b 0x11442a784e109fe 0x12e4225865b0606 0x190421883170aa6) (w 0xdc59682350c8a 0x1e8a01bc0490126 0xe944b883f10782 0x1d44205882d07ca)) (q (w 0x1c7c370833f1352 0x42407b884b0dfe 0x243658009087a 0xf941d28aae8127) (w 0x15743a8882d018a 0x3dc58184b5000a 0x26da11ac7fb067e 0x114459b87ef09e2))) (q (q (w 0x13642a98669086e 0x2411a8431062e 0x9b443a42358126 0xc5c2a98451166e) (w 0x1c2438286730b4e 0xbec06180c50ac2 0x2c0c25a80051262 0x1b1c218828b130a)) (q (w 0xdc0498b2d046a 0x18c1aa42358092 0x25c42f7855f064a 0xf9425783a5088a) (w 0x1574002882d080e 0x1fec19f80f7096a 0xa243ac86aa8513 0x1c1c35842c98012)))))))) (q (q (q (q (q (q (q (w 0x8d404984310592 0xb1201bc0370092 0x10c4340822d08a2 0x12600480370e3a) (w 0x153c23783ab13c5 0x114446c81730fde 0xc5c26c85530d02 0xdc38e84310092)) (q (w 0x125c20340098012 0x12603a891c806f 0x6842d182d90535 0x27a40e7899f0b36) (w 0x1e9c44382b701f6 0xf1c38240938516 0x12620e7c7390826 0x1cf2116c4b1095e))) (q (q (w 0x8d625984ad0f66 0xb2625684b30f65 0xb2e25884af0935 0x2642176c1bf1471) (w 0xe0426442f5889e 0x24dc1ce8b24864b 0xbb443b82b88653 0xcae14580c3018a)) (q (w 0x1dcc1d7804d0141 0x28ca026c11d02b6 0xa7402080630516 0x19da050c1130232) (w 0x10b43f7434d8012 0x45c0118112869f 0x72c1a387fe86c7 0xdae1338912868f)))) (q (q (q (w 0xe2e4ac88c70b4d 0x3f21c6c2e515ad 0x107c1b340fd958a 0x10c022849c871f) (w 0xc421cec8db022e 0x10c4e443a7917e 0xaec1b181170522 0xeae44483a7056e)) (q (w 0x13320e8c3cb03a1 0x2802206c5ad0c0e 0x207a209c5250a46 0x24359442582ca) (w 0x10de21085328853 0xaaa225c43307e1 0xb5c170866501ba 0x103c2004473831a))) (q (q (w 0xdfc547447f87ca 0x12ec27e84ca890b 0x6c17d86188927 0x250224bc0170026) (w 0x107429c44a184e2 0x63424544b187f2 0x7740ff8660897b 0x143c1da835700ae)) (q (w 0x12fe0c7818d04ba 0xbfc46782b30ea1 0x168c30885b709ce 0x12fc18684970b5a) (w 0x12e425d84c70c2a 0x11d4239833f0d0a 0x221442f824d09c2 0x6c00b80090d1e))))) (q (q (q (q (w 0x86c51442ff8026 0x1dec2ea859f032a 0x26a420083a50ba6 0x120419385170a46) (w 0xbfc46985350d7a 0x221442f8925049a 0xcfc342866f08ea 0x656004868f08e6)) (q (w 0x13d444082e70939 0x14542918485126e 0x14d429c835309be 0x123425c83210662) (w 0x84c0ca867d097a 0xcfc342866f031a 0x656004868f08e6 0x139c26583c712e1))) (q (q (w 0x174c2d2860f0b7e 0x1274200824d074a 0x145c29184851102 0x19bc29a85390a2a) (w 0x24347833f0d0a 0x17ec0e286188427 0x65427b86150946 0x12e4247832106a6)) (q (w 0x19f40c684730426 0x243478681067e 0x5c00986410c5a 0x5dc23542e78036) (w 0x116421f867b0812 0x146c29b8401083a 0xd4c1da84990a2a 0x84c25c848f0642)))) (q (q (q (w 0x1a3c33e818d08e6 0xf4217fc33f0012 0x1004035847f08b2 0x145428d85fb0a6e) (w 0xb9c30a849d0946 0xdf419482ff09ee 0x123c190835306aa 0x63433e82130972)) (q (w 0x11cc19f86850cde 0x18b40ca80090d1e 0x5c009801b0d02 0x11fc1ba42138c82) (w 0x148c1ba42e78a6e 0xcfc337832905ce 0x1a3c23a892508e6 0x6340e042e78012))) (q (q (w 0xd4c01384ea8383 0x129c0e0866d0e66 0x13d417383570086 0xcfc0ca8479094a) (w 0x93433784730d0a 0x18b4109888510be 0x2434786410d02 0xbfe00b80130036)) (q (w 0x166c20283e70abd 0x1ccc17f895b1396 0x9c02181c10cda 0x13d4173835706a6) (w 0x129c252824d03ae 0x11e423a888510be 0xcfc23981950426 0x19bc004868f0c5a)))))) (q (q (q (q (q (w 0x5c009801b0d0a 0x12c20cac6410d02 0x24aa0e0c32108fa 0x6c30b4213926e) (w 0x213a173c0170026 0x65417342ff8aa2 0xb9e4788664832b 0x16a42f78151088d)) (q (w 0xe0c30d82550732 0x1e7c207899709fe 0x5c009801b10ca 0x1384342866f042e) (w 0x1a2c1e3819502d2 0x85e004861682a3 0x4c270854f0ab2 0xbe421f80170036))) (q (q (w 0xc840c4877a84ab 0x19f40a8848f05f6 0x1a3c2ac84bb0a9e 0x99425c8383069a) (w 0x9544ec84ff04da 0x19bc0c684f505f2 0x10fc1e384570d0a 0x21940b4879f081e)) (q (w 0x22943bd4151832a 0x19bc52d84210a62 0x103c0b4830f0d0a 0x654511826504da) (w 0x62410b868e8313 0x4c00d879f10ca 0x6540b483c7002e 0x107c488415182a2)))) (q (q (q (w 0xb5c17082e68313 0x5460a8867284ab 0x952173c45108d1 0x10cc4be4255831a) (w 0x1864144868087a3 0x5440ca86770c5a 0x54600b801b0026 0x1a1c47744698c1a)) (q (w 0x125e045814688e7 0x1dea252c0c11085 0x129e210841f0886 0x2074172819f1495) (w 0x12fe20e88f68963 0x102c1f8841d10c9 0xda41b7831f13b6 0x1874234815106e6))) (q (q (w 0x210423987b2899b 0xa7415085190322 0x304074866d05c2 0x184c18f843307ee) (w 0xda41b783b30012 0x11ce266815106e6 0x13361f28a3f0801 0x133e4ed84090ff1)) (q (w 0x1182225c4090895 0x186a26bc3c70882 0x27ac2e184cb067e 0x206429984610982) (w 0x2430983150bf2 0xdcc1b4836f0766 0x136e23483c702a2 0xc7c26d841d13cd))))) (q (q (q (q (w 0x133c26dc47302a2 0xdcc1b4836f08e6 0x276c2198151063e 0xdcc1b4836f09b6) (w 0x7e424744cf82a2 0x14e425c84bb11de 0x184c2678519063e 0xda41b783b30012)) (q (w 0x184c170815106e6 0xda41b783b30012 0x13ba0fcc15106e6 0x6d416a44db8a5a) (w 0x104c4778243091e 0x136c29c84b90976 0xf1c23384610886 0x19b4429840913b6))) (q (q (w 0x11a418f831503f2 0x2430984cf08e6 0xdcc1b4836f0766 0xc7c3d881f982a2) (w 0x150c336898902a2 0x14640fc841d0a5e 0x243098473099e 0xc7c1b783690766)) (q (w 0x10120fcc15106e6 0x1d430b44138a2e 0x30c2af446980f6 0x155420483d088e7) (w 0x221c4c288b887a3 0x50c49144cf800a 0x5ac40f44dd88ea 0x91c17d84a689bf)))) (q (q (q (w 0xc4c187846708ca 0x2a0455c8a1c894f 0x18c02e824089d7 0x13be19d85d28483) (w 0xefc278c42108cd 0x13ee17087b889ef 0x26fa27ec1910f71 0x110c203450b84e2)) (q (w 0x149e20e8a528a1b 0x14be02e8047022d 0x14ee21d842d0029 0xc4a29ec42f1569) (w 0x1fca117c22f044e 0xb74176454180ba 0x237454080cc8a8f 0x166c53f80011426))) (q (q (w 0xae44bb85a30b02 0x3dc15b82fd05f6 0x3d402c8276819b 0x16ac2d185670b5e) (w 0x166189830f048e 0x5222a5c24b0b71 0x5bc0674557825e 0x524411814e819f)) (q (w 0x76c40581288adf 0xde4197457180ae 0x15f621683f2865f 0x89611282230541) (w 0x10641d483891251 0x161e19889788833 0x162e1ed83d51251 0x5b22d0c4e112d1))))))) (q (q (q (q (q (q (w 0x246a2d8c5a30b1e 0x24a22d9c08d07ba 0xbb22dac3d307b2 0x9a428345b78522) (w 0x16ee1ee892884d3 0x1706031805d0ac1 0x19b4553812f02b1 0x29c03d80a900ea)) (q (w 0x5ac23340a78832 0xadc2cd8a7e8153 0x2a9c0ac459b8572 0x4f60bd8085027a) (w 0x119a0acc4270b69 0x5ac31345b582d2 0x119c216892907ae 0x17461c4841d076a))) (q (q (w 0xe8c12e86e7132d 0x1ac40558a450602 0xeb44c7813d05f2 0x19141a780a71252) (w 0x16d42ac81630c4e 0x115c23384610152 0x10641da86bb0d5a 0x231c27a86b30712)) (q (w 0x10f4360841d0d72 0x10cc35a40a78d56 0x174435f40a7814e 0x1afc0ac86b5014e) (w 0x177c49940a7814e 0x4f604c89288153 0x1dd40af813109e5 0x154426a415982de)))) (q (q (q (w 0x3860708844875b 0xfc220cc0dd0ed1 0x6ac01f44d58f46 0x17462168ab689e7) (w 0x87a2ecc1670ead 0x25404b866d09e6 0x9fc05980ab070e 0x19940b881490262)) (q (w 0x17042ea427f811a 0x11ce062847289e7 0x94a194c39b0651 0xe32129c2cf0466) (w 0x1dda167c7d90a32 0xe6e3fa80c5004a 0x11f4192892f065d 0xe5a23ec02d0456))) (q (q (w 0x1852044c3330112 0x544345439783f2 0x1776587848882a3 0x1786213842f1415) (w 0x14e4123837d0ef5 0x25644638313061e 0x11402187fc8bc7 0x17a61a885b48bcb)) (q (w 0x29522f5c1051645 0x95458945ef8a3e 0x217404387628be3 0xd8c02584ce810f) (w 0x3dc5108a950576 0x17f6085830e899f 0x180e15b8a7f0571 0x29d2306c32706a5))))) (q (q (q (q (w 0x102420c461588a2 0x1036256840c8833 0x96231dc0e71435 0xcec286415182a2) (w 0x14364bf86f284b3 0x9021d3c2fd074d 0x22bc1c5424180da 0xde4bf80368717)) (q (w 0x271a2f1c8af0bc5 0x541cb464185c6 0x148c20785368cc7 0x53c11b803e881f) (w 0x8de1c483870ade 0x2b0a332c8c103c1 0xfca336c3d507b6 0x24354466f81aa))) (q (q (w 0x106e0b4841a8ce3 0x19ce125824f093d 0x19de1ab832f06a9 0x119a33ec16f15c9) (w 0x273c0b5846504e6 0xddc38c84190e4a 0x25404e80190c7a 0x19f40af86f90e7a)) (q (w 0x11941d18736813b 0x26431e89cf02d6 0xcd4199872f1186 0x1be404781ab007e) (w 0x23e38587250e7a 0x277c048843b0add 0x1064047821f013e 0x19f4098815f0d1e)))) (q (q (q (w 0x27430986d7057a 0x1c640ad812f024e 0x3740ad812f1536 0x2460e2874e811f) (w 0xeaa04ec2cd1341 0x6ae106820905f6 0x1cda06bc0d71535 0x1ea439b420d838a)) (q (w 0x1cbc38c870b06ef 0x20f435486c1036e 0x40c05f43a3852a 0x25410f86130262) (w 0x22c06d868f012e 0x4ec18187728757 0x2324385413b812e 0x4fc30980550672))) (q (q (w 0x9440ab83b5025e 0x4ec0558867015a 0x242434787eb012e 0xfa02ac17501b6) (w 0xe1c0a780550546 0xaaa02ac1750712 0xea40af815904a6 0x36e0ba868f13be)) (q (w 0x4cc0a382530ee5 0x49c15f805501b6 0x5d405680ab0d1e 0x6cc47d405581ba) (w 0x4c4099821f13be 0x1d7c0a3814f0c26 0x23a06dc68f0fd6 0x522047c15302aa)))))) (q (q (q (q (q (w 0x277a099c1750876 0xafc04781330ba2 0x25c0ba812701b6 0x1c62047c0950132) (w 0xd8417e82fb0006 0x1b043c987b90052 0x4bc0a382d70fd6 0x20430986a9016a)) (q (w 0x1a3c39e808f00f6 0x23e04a809702ea 0x242206dc931041d 0x9ca019c12b0066) (w 0x5ac23284671156 0x1be439e863d139e 0x204430941338e16 0x4ee02b813300ea))) (q (q (w 0x184a0a3c0410bc9 0x17220a9c07b00ea 0x56607181558866 0x1c92107c4270ec9) (w 0x35c096415982b2 0xca06bc0e3057a 0xf4155403381c6 0x38c1fa890901c6)) (q (w 0xfe40a2803e807b 0xcd41bb872e807f 0x1c6401e82a3007e 0x1b5c071811b1212) (w 0x1c2c01980d70d52 0x22ac1d088968067 0x11941ab8467007b 0x54c31e89cf02d6)))) (q (q (q (w 0xcc09480571022 0x38c37c873d0e16 0x152019c16f02b2 0x28640af403f811e) (w 0xfc042808b0756 0x38c34783e10c7a 0x1b5c0918125023e 0xcc15e86a902b2)) (q (w 0x19413389fc80ab 0x139c304855f0b46 0xe942a7855909ea 0x2e44a989b309c2) (w 0x1cdc19f81c5096a 0x15417c82fd05f6 0x1c6422b86f90e7a 0x1aa438581590dae))) (q (q (w 0x23401f4055857a 0x18f40358132807f 0x115422989df007e 0x47c09286a900aa) (w 0x56407186d7057a 0xce01987190e16 0x242401fc13b024d 0x1c6407183a302de)) (q (w 0xfa02ac1590066 0x1c640ac80e30e42 0x3ac484816f0066 0xce36b803300aa) (w 0x46201fc1750bd5 0x13c202ac1131682 0x110c220836710f2 0x21c480408f93fe))))) (q (q (q (q (w 0x61a06bc5d30c1e 0x3ae19483c7077e 0xd4c013821b0d55 0x182c2d483bf06ae) (w 0x110c35686bb0c12 0xc9421b411b8882 0x1aac10d860113d6 0x1aec1ab8353004e)) (q (w 0x47e35c833f0d5a 0xefc22c80d70a65 0x93424e8515023e 0x46c04384e7040e) (w 0x110c19f86ad0d76 0xd5a06bc6b90882 0x182c2d485c1162a 0x1b0208dc4e70c12))) (q (q (w 0xf8c240411f8852 0xc3428a8523049e 0x25041cf86bd1082 0x12ec3e0867504e2) (w 0x12ec50a89408247 0x62422586b48267 0x1f040998675050e 0x48c19082db05c6)) (q (w 0x12ec35686bb11a6 0xcb2099c11f0d72 0x21e209dc5ab0b8a 0x1f020a2c4bb0312) (w 0x48c16d82e30276 0x1aec27284bb11a6 0x191413888f50d5a 0x250408f86b90266)))) (q (q (q (w 0x1d4209dc271023e 0x1bac51f86b301e2 0x1ab414386bb104a 0x11d447a813b124a) (w 0x1ae4099864504e2 0x48a0a9c11f0976 0x48e08f86ad0d76 0x48c16d81531281)) (q (w 0x9c409d806d146a 0x47e08f81330c8a 0x48e191867506b1 0x23a099c33b11c5) (w 0x200415b413b8b5a 0x56619983f882a7 0x22620c3c28304f9 0x170408b42078a3a))) (q (q (w 0x9ce490856a84a3 0xd9a13ec4431215 0x178c23342838652 0x914124849e850f) (w 0x112a151c6730622 0xbf42b243258642 0x9c01681e6865b 0x9a626182688673)) (q (w 0x183c265833f09d1 0x11044f585d30b86 0x247c16343618886 0x1dec2e986bd0c1e) (w 0x1f4c45b8644858f 0x107420f82c70676 0x13fc124836108c2 0x9a435686bb0a0e))))))))) (q (q (q (q (q (q (q (q (w 0x95a124c6ab078e 0x132c0a38065143a 0x95e19d81330886 0x17542e186f10995) (w 0x95c35d8461083e 0x1ab43558691078e 0x276412782ba858f 0x224c5008261037e)) (q (w 0x132c1fd847707fe 0xb1c22089eb0b86 0x1ab435d824904ae 0x9261e386910d56) (w 0x119c29984db0a71 0xf1c12484210982 0x146c44c86b88493 0x1bc435586910802))) (q (q (w 0x35c41d42578d66 0x13d435886ab0d72 0x35e35986f10d22 0x95c06b80910d71) (w 0x1aac35a86b30de2 0x92435940d78d22 0x1ac406b86bf023e 0x10a436086910d6a)) (q (w 0x47e1eb85ba81af 0x9261dd844308c1 0x9fa12bc6b50d7e 0x24a4040808d0aae) (w 0x3740b5834f0c4e 0x95c1dd841d08ca 0x5bc1cc80d70d7e 0x266a12bc6b50886)))) (q (q (q (w 0x189c1428081023e 0xedc494846502d6 0x35c35a86b1069e 0x110c12b816f0732) (w 0xcec35842578d6a 0x95c32280f7080e 0x95e35a86ab0886 0x15ac03985e90f8d)) (q (w 0x45c0a383630af2 0xefc358427f81ee 0x1ab435d827f06ce 0x255c12b80d703ae) (w 0x1b0435586b50c8a 0xf24358427f8852 0x19140b486b504fe 0x1ad432285b50d6a))) (q (q (w 0x19140b486b484ff 0x1f1c19f86b0858f 0xd8c0a388b909d6 0x108416381170226) (w 0x1aec32280f704fe 0x35c0eb86ab0d5a 0x9fe35a84290d82 0x15ac1f389a909d5)) (q (w 0x2e40e342c78436 0x1ae435581c7867e 0x183c12b83a709ce 0x132a1b0c6ab09ea) (w 0xb1c1b083ff0c1a 0x16fc2ea83670ba6 0x1aec35684210b4a 0x1ac422c8257083e))))) (q (q (q (q (w 0x10a436080d703ae 0xd5a1b0c6b50d56 0x1ac41b08341028e 0xd8635a86ab08b2) (w 0x2cc058808d0279 0x2ce0b782850102 0x1ad41da83c90c4e 0xd84358846501ae)) (q (w 0x4f635a827f069e 0x174c53e8a250fed 0x4f435f841f0842 0x1ad435d86ad0d56) (w 0x4f612b84290d82 0x35c0eb875b0c05 0x116c35585d30b3e 0x1ad420f8421027a))) (q (q (w 0x95c35d84290d82 0x23457543618d5a 0x5221bbc56f02a2 0xddc04588a114e6) (w 0xd3c0b585590c4e 0x37420e80d701da 0x58c13f84290d6a 0x15ac0108361027a)) (q (w 0x10841b38341067e 0x1aec12b86ad083e 0x1aac21486c1143a 0x8635a813d08b6) (w 0xd4c1ab80270a21 0xd9c3558021080e 0x10a4360841f0842 0x116c12b86ad0d76)))) (q (q (q (w 0x8635a813d08be 0x2ce1a7811f0165 0x1ac4010816b0c4e 0x9fc06b86b5027a) (w 0x189c05980d68043 0x8413f86b50fca 0xc0435c40b38d62 0x1aac35883c70fca)) (q (w 0x42435a80d703ae 0x2cc35f802104fe 0xa2435840218d66 0x1aac35c802108ae) (w 0xfca059c6450d66 0x1ac2053c0dd014e 0x191435980f7155a 0x162a053c6ab014e))) (q (q (w 0x840538627069e 0x35e219896e814f 0x8421984511325 0x102405940a7814e) (w 0x1992010c0a70042 0x113423840a7837e 0x47e2268a888167 0xeca09ec37f0fc5)) (q (w 0x239212bc449089a 0x17bc44e427f81de 0xb342d6809c8683 0x221c17e826a813b) (w 0x165c2ca8581018e 0x3f2135c029034a 0xb5c04140fd9616 0x4640608807014a)))))) (q (q (q (q (q (w 0x20e13a816500d2 0x2963bd82651201 0x16da166c0090df9 0xb7444d43618526) (w 0xae41258abc86ef 0x1d021c3c28b0eba 0x27ac56443a38012 0xebc0ab43a986ce)) (q (w 0x8ac15043ab82b6 0xeee019865c875f 0x1c321e4c0090e21 0x2438743e38012) (w 0xffe06289f687f7 0x10a614e80c313a9 0x1eca21bc2e10f35 0x30c13944618a32))) (q (q (w 0xb8c2d64273818a 0x1186230829c88e3 0x15223bc8d513c9 0x107c1db836704e6) (w 0x9ce23184650b9e 0x8226dc055011d 0xb843c9406780ce 0x13c62208b1689d7)) (q (w 0x562288c4bb0fd1 0x9aa0acc0150a76 0x914049453b8126 0x3ec01485668127) (w 0xa6c14e89e912ee 0x143d382b91366 0x2143b042458516 0x3a607480208aaf)))) (q (q (q (w 0xaea2afc2fd03e5 0xaee00282b706c2 0x151a1b0c2e103a9 0x1efa2a3c00505ca) (w 0x159625d88e10382 0x1192071c0e30041 0xc0c0ae458b912e 0x1fac24b415d812e)) (q (w 0x34c097815d05aa 0x7400c866281a7 0xa4c52a88b882bb 0x8224bc0050a3e) (w 0x11044fa45b58fd6 0x166e239859a8b6f 0x22ba2d2c5a51515 0x2a1c29a45bb8846))) (q (q (w 0xcac2d345c985ca 0xa2c002838d0f26 0x1746219866e8657 0x132a196c2fb0659) (w 0x822f1c4bb0982 0x22fc06f44bf897e 0x45c0a382c681bf 0x2b32163c0f706c6)) (q (w 0x115457c45e588aa 0x18c06281148bd3 0x111620784448bdf 0x1eca288c5110d3d) (w 0x3a2301c2e11496 0x23f4505460b85c2 0x13ce3fd84f28c1b 0xc4c1238b070309))))) (q (q (q (q (w 0x107c2314185861e 0x19163fd85c08c4f 0x202404480950bf5 0x4c417b8233047e) (w 0x5240a78b1b025e 0x55a044c08d0cc2 0x61c098814d04a6 0x25458f80af009e)) (q (w 0x22407380d50bf6 0x13e04686611236 0x292a04ac0090e79 0x8bc18987b30446) (w 0xf041ac40af85be 0xbbc01040d5827a 0x55e0d98020829b 0x820d4c1a90041))) (q (q (w 0x1d2401041b38552 0x8fe1538020845f 0x82129c2ab0041 0x39401042a7855a) (w 0x346068802081cb 0x82154c2bd0041 0xba401041af835e 0x6c60d880208557)) (q (w 0x820dac1b50041 0xa5415f41b7836e 0xaf61798020855b 0x8215fc8530041) (w 0xbac01042e98fe2 0xbbe448802085d7 0x82178c2f10041 0x4401042f3915a)))) (q (q (q (w 0xbde3b280208023 0x82331c2951345 0x1e3401046498c92 0xb5616a80208ccb) (w 0x82337c77d0041 0x2b740104675953a 0x15be14a856e8cfb 0x8da2a1c5430041)) (q (w 0x83c0104237852a 0xce0198020841f 0x821ddc3bb0041 0xa54044402181a6) (w 0x13e14a804e8113 0xa82069c0d91475 0x10ec0ae40d98326 0x3145734295885a))) (q (q (w 0x16d441a82d4885b 0xaae15582528cff 0x159a238c2db08e1 0x8f2340c2ed15b2) (w 0x4e625d84c30272 0xad211ec1730869 0x20ea103c1c5040e 0xad610382f914b2)) (q (w 0x13221a4c2e10691 0x14dc3d984358706 0xcb4536468385c2 0x93412787a68d0b) (w 0x149425d8abe8d0f 0x1a2629b83b10a72 0x1a2e13086870a09 0x38c30b87611021))))))) (q (q (q (q (q (q (w 0x6dc03d863a8d1b 0x1bf410586308d23 0x6440db8617007e 0x1a5e07182a70cde) (w 0x5d438684df0c61 0xb5c071812b02ee 0x17ac34646a98d2e 0x1c3426f863102ea)) (q (w 0x6dc3b086a90812 0x6cc34b82d701c6 0x6c40d941b781c6 0x6de07181b70d36) (w 0x211c52081990869 0x10cc39244358412 0x223c36245eb85c2 0xa740c981970a3a))) (q (q (w 0x98453d468d8542 0x10c621883e284c3 0x1584232821d13d5 0x1aa617084608d2f) (w 0x15602a805b0191 0x138c1a2882b0801 0x9f434c43458886 0x10cc0bf82f48803)) (q (w 0xc84424869885eb 0x190c403860b07f2 0x11ec34c460b8ce2 0x5f4190846b076a) (w 0x197c353860b0896 0xbd43128433089a 0xcfc26a42f58d36 0xbd42f083b50d42)))) (q (q (q (w 0x1a64173847b8d36 0xb9e2aa82f50bc2 0x35a23dc47b0d31 0x2b8c26ac62508a2) (w 0x182e23d86990182 0xfe4190884909a9 0x1a9c17a85e10c16 0x135623d869905ce)) (q (w 0x1a7c0a782d70ac9 0x11240ae8b0f0722 0x374225817d08d6 0xbd42f084d50c86) (w 0x1a6c33882e70d4e 0x3dc34942e788f6 0x1a84144869285eb 0x1024321869908ae))) (q (q (w 0x1002173c69b05ce 0xe46173869d02d2 0x45c022c0450ad5 0xd9c17a840706c6) (w 0x7c423185cf083e 0x5a433886950d46 0x7c61c882e70d3a 0x94a200c05d0d31)) (q (w 0x2394160447b836a 0xa2c3eb80af0186 0x1ca26ac3a70356 0x1dec2bb833f043a) (w 0x3360b48977019a 0xd9c2b982c700e5 0x19044ac842113d6 0x22e414987c7019a))))) (q (q (q (q (w 0x6ac1d384cf09aa 0xd8c08b84010d26 0x19c434a86a30226 0x7c4220839102d2) (w 0x33617a82e70d3a 0x19fc045843b0c19 0x198416a834f0c92 0x1a743d286988357)) (q (w 0x16cc50541f185ce 0x6f431580ed0bd2 0xc0c276809704b6 0xd3c33086490356) (w 0xf1c18086a084b7 0x189412d86a70d32 0x190c071816f03e2 0xb9c34e8693019a))) (q (q (w 0x2ac118825283e3 0x2ae04c85fb00ea 0x34c31d83210a21 0x1074055807b02ae) (w 0x38c010867f0116 0x10fc066864302de 0x19c416a86a703e2 0x4ea045c6610b6a)) (q (w 0x1bdc0b582fd05f6 0x19fc04582948157 0xb5411080ab0c4a 0x38c34a86610d46) (w 0x334321816f0ce2 0x1a9c173869d0d26 0x1a840e386988117 0x259c2a780ed09c2)))) (q (q (q (w 0x5bc2ac808b0606 0x1a4c06686430012 0x22e0f8843f05ce 0x26a055c3330a85) (w 0x33c05585fb1286 0x23f204dc43f0876 0x24f2055c649010a 0xd9c2d680d388e2)) (q (w 0x18940b5821d11e6 0x27c0af89430156 0x90c181809b1416 0xd3c34a86610d46) (w 0x26e2208443087e 0xc3c188826308e1 0x8742e9836712ee 0x6ac110862502d6))) (q (q (w 0x1104045809b05aa 0x1a4c0b781f10886 0x1a5433086a301c6 0x190c173869d0ce2) (w 0x86c278408b819a 0xa41de85a70ba6 0x1e4c25382fb12ee 0x1f34123821d09f6)) (q (w 0x1a4c170816b061e 0x1a54351816b015e 0x19c404582e70d3a 0x10ec1ee804e8137) (w 0x28640c38808809f 0x1d4c4a185e90ac6 0x282c2f2809907ae 0x198404d8625009e)))))) (q (q (q (q (q (w 0x334321816f0116 0x120c404404f869e 0x250c2f4815105f2 0x26e04c816f0ea6) (w 0x1e4c132853b09f5 0x291418686930602 0xed44c782f90d32 0x1a8c0ae85e50136)) (q (w 0x19c417086430d2a 0x8da04dc6250d4e 0x17ea09dc08d00f6 0x4bc044813b0092) (w 0x5242b786630466 0x26c21d808d029e 0x5bc06e808b0c4a 0x15641a780cd0c86))) (q (q (w 0x12600482e7009e 0x1a9c0248275086d 0xb9c34e8671009e 0x293a024c69b0116) (w 0x8ac280404f910e 0x22616f826d0536 0xc2a045c04b13ad 0xf2c041409b85b2)) (q (w 0x3361dc84fe8107 0x4ee3d380470eb9 0x1ba0a4c5190761 0x113c574406f8f4a) (w 0x1434085aa82af 0x57e2a9866482bb 0x17f20c3c1a311a5 0x22242b38aa114a2)))) (q (q (q (w 0x68e38980050eba 0x23943c780c313dd 0x61c19381a305f6 0x24c438989e9000a) (w 0x68e14584750152 0x68c3278325030d 0xf3a0afc3fb02be 0x61e1458007016e)) (q (w 0x26a20afc15f0791 0x1406d82b307ce 0x68c44383c48347 0x240af41ab896a) (w 0xbf417d815c82bf 0x1c8c3e78740838f 0x1bac4e641f18cb6 0xa3414781970d1a))) (q (q (w 0x8c614e82a10a3a 0xd641a980230089 0x3bc079855a808b 0x3ce52085aa81df) (w 0x5bc1d580530ee5 0x8ce1e5872a80a7 0x12211bc15f0df9 0x6c40244205840a)) (q (w 0x34606881b28363 0x2b1c324895105a9 0x1e603c804884b7 0x1220aac0dd02a9) (w 0xff44ee42018402 0x16fc3eb83b9065e 0xc2ad85470d16 0xa2c44e81970332))))) (q (q (q (q (w 0x98e16e83e507ce 0xac06a84ef06a9 0x29c1e285ab00ca 0x209c16e82630eee) (w 0x1428b83e707ca 0x98e145838d113a 0xf0429085230ba5 0xd6452e85d70676)) (q (w 0x1d2c01581c506aa 0xf04476429580ca 0xb1e291852d0ba6 0x12ec40c8a3f08ed) (w 0xe8416385210bae 0x86c50e84051352 0x16b430882950ac2 0x1ee442385a70b56))) (q (q (w 0xe3444e8777014e 0xd440f240a78516 0xb1e19f871c852b 0x76c0ef81c70f4d) (w 0x156c0e3c5bf0cee 0x664163840501f2 0x227438f8005032e 0x71a0efc28b071a)) (q (w 0x77c1f3855b058e 0xe3427d81970332 0xa2c38f8005113a 0x24e04987a6838f) (w 0x4ec0efc0291639 0x5a431942e78eba 0x5ac32842f58c3e 0x24364430382ca)))) (q (q (q (w 0xd4631c801e8667 0x65430c805f0c35 0xc7c2aa86170c5a 0x103c3134391872e) (w 0xef60ca831e8757 0xdd21e7c0f70cd1 0x186c31684750426 0x238426283cf09e2)) (q (w 0x7e4004861304aa 0x17fc18f8321062a 0x185c1c8864b077a 0xf3e12a831e877b) (w 0x170422f85df022d 0xd9c2ea80450ad6 0x14e41098421083e 0x3141e785350a2a))) (q (q (w 0x65430d84b90186 0xc841c8864b0c5a 0x11618f85f9062a 0x186402b82b3022d) (w 0x139c024849b03fe 0x17dc0a1825d0202 0x174c30781690be2 0x108420f85150426)) (q (w 0xb5c29c86bd0a6a 0x12e4243804504a6 0x65430d80c1031e 0xe4432583bd0c5a) (w 0xc5419088e7063e 0x185a022c1f90bf2 0x128c0a1c0490336 0x65430d8045097a)))))))) (q (q (q (q (q (q (w 0xef43168321072e 0x117c4074045863e 0x117c1ac421390d2 0xa140ff80570232) (w 0x63c10980490946 0x12e412a8538831f 0x63c0a184a30916 0xe5c474801f0c36)) (q (w 0xc7c31688e70642 0x6541c8864b077a 0x1a3a022c31f008a 0x11618f8045069a) (w 0xbd20a1c2170c25 0x155408f418f8606 0x276259809c823f 0x55a073c0e702b1))) (q (q (w 0x12bc0f9415782f2 0x7ce2568a3082b3 0x157a109c4ad1201 0x6c0104217895e) (w 0x4e625681388043 0x2aa026c1210099 0x5c433f40ab8026 0xe0cb80028243)) (q (w 0x29212ac4c10925 0x11d41ce40a5844e 0xa061408048844f 0x1220d4c1a90091) (w 0xa1402442f58946 0x7a60f48048850b 0x12213dc27b0091 0x7dc024427984f2)))) (q (q (q (w 0x7b60f6804883ef 0x122040c0810091 0x1f4024407f80fe 0x1de03b804880fb) (w 0x1220d7c1af0091 0x6b402441d383a6 0x7be0f78048835b 0x1220fac1f50091)) (q (w 0xaa402441eb83d6 0x7f60fe80488553 0x1220fdc1fb0091 0x7fc02442038406) (w 0x6ee0eb81ba8093 0x12a20ffc1d70585 0x75c15642c383ae 0x46e257811a83af))) (q (q (w 0x180a156c1b10919 0x123218fc4b90322 0x4240ca434d85ea 0xc041da825a86b3) (w 0x36a1c8c16f0102 0x3e40f189c500ca 0x2440e2851d0a2a 0x18641c88899040e)) (q (w 0xc5419f87e5137a 0xda40c883970bf2 0x50c0c6836f06e6 0x149c1f840db8c3a) (w 0xb840c880450816 0xb840a1418d8286 0x1ee40ef879283c7 0xef64d48616873b))))) (q (q (q (q (w 0xef21e7c0bb0789 0x1ee40d083cf073a 0x11d414580a90f26 0x18b430c81e30212) (w 0x18643d48390873b 0x12fc30b87e5137a 0x4240228397073a 0x18b41b7837306d2)) (q (w 0x12e443543698c96 0x36c1a6848f1132 0x4240228397097e 0x17fc30b833f0286) (w 0x36e325862d06d2 0x26cc22182e10d85 0x22640e28a270a2a 0xdbe14584b5067e))) (q (q (w 0xdbc1a681e309f9 0xe5c2fc831501b6 0x192c0a1862d008a 0x36e1b485ff0c2e) (w 0x78e52988a70541 0xbd41a6831f0911 0xc7e0a18045072e 0x17fc22b83690c35)) (q (w 0x112c325431f863e 0xc7e0228359063e 0xac1acc6a50789 0x1abc150851f051e) (w 0xda608481990f2e 0x12e452188a70d51 0x78e0f18191091e 0x11417083690bfe)))) (q (q (q (w 0xc7e30b831f0286 0x102430c80db0c35 0x38c084819507ea 0xab206dc31f008a) (w 0xb843ce419585ea 0xe5c5718350855b 0xc7e31680db0c3a 0x16452088df108d)) (q (w 0x59432084250bfe 0xf7c00f81e300d2 0x7e42fc8315076a 0x3143168045072e) (w 0x50c170831f0186 0x7e30b80db0c3a 0x5cc00f85550f31 0xe2a00fc433072e))) (q (q (w 0x159c2b08101086a 0x2d1430386db0186 0x156170805500b6 0xe2c13b84210751) (w 0x11cc2b0856b0b5e 0xeac39980c50186 0x1f2c123816905c2 0x164113861a80b3)) (q (w 0x91c02a834d0bfe 0x1f340c687cb015e 0x7e42fc831502d2 0x192c02283970286) (w 0x185c06d861d003e 0xf944678374803f 0xcfc07b855d080e 0x15d4308405588ea)))))) (q (q (q (q (q (w 0xcfc1ba808707ca 0xd5c49b80878ff6 0x249409b80550482 0x11d40fc8315067e) (w 0x50c06d861d0c36 0x1562ff862d0c2e 0x18b430c8b390c35 0x7c30b8055032a)) (q (w 0xe5c02280db0c3a 0xcfc2f7899e808b 0x9414f40558096 0x87a06dc0c5022a) (w 0x12420a1c28104f6 0x19da0b2c4d10662 0x138c066418d8b8e 0x157424a87d6819b))) (q (q (w 0x19720cac51b01ee 0x1e402241e38012 0xc5601481a483f3 0xb741468847053a) (w 0x251218fc5930b46 0x1c8a1a6c427085e 0x1121a8c71b1292 0xfe2081c1050206)) (q (w 0xfd2082c43b0662 0x204c0714369866a 0xdbe2b288410182 0xdce3c980c10ac9) (w 0xaa400881b10365 0xdee1bd89708723 0x6a412f81bf03c1 0x19ec12982d50322)))) (q (q (q (w 0x38c2da86cb0486 0x293a121c2430cf6 0xc3444389310126 0xbf414581d50276) (w 0x90c17086cb0127 0xf8c392871f0dc2 0xb401587768487 0x29e13180a6873b)) (q (w 0x1ddc3c982dd0005 0xc2e16e830a84c7 0xea620283a10805 0xeae134815909fd) (w 0xcba1dec7af12e1 0xd5c1aa85c70382 0x1c7425a833f0ad6 0x49437f8045016a))) (q (q (w 0x12402b807900fe 0x64406e82e10dc2 0xaa427d84eb0052 0xcbe1f187250d96) (w 0x1c7412289e90355 0xcbc17a86ff0e36 0xa2c27d84eb0052 0x42438f82a905c2)) (q (w 0xcbe1f187250d96 0xca423e84cd06e9 0x7ec02b835706aa 0x1121eec33f0322) (w 0x1fc0fa83df81a2 0xabc0d141f580f2 0x6bc4dd85848347 0x38c0fa81fb055f))))) (q (q (w 0x11d449283dd09f6 0xbd437f871b0e3a 0x1c9436584f50dc2 0x143a0fac32f07c6) (w 0x87c493833709da 0x2fc09f82d10a86 0x19bc0d881a9023a 0x299402284fb0722)) (w 0x7f403c807f0322 0x19ec19781f50406 0x2fe36583e30e4a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,67),(4,2072663),(5,9335043355342830805025),(6,1805979735667294212),(8,125358822285364),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496821),(16,999887088072663092),(23,59380405968901),(24,7674638256168252850309),(25,138548733771828),(26,139104396026076),(27,279806489139381418888288976900),(29,14765719685),(30,20605184110273266148076768136177909768),(31,828746454008995975),(34,9798992004),(36,8560081975006121230376),(38,65591236260552650184065161),(39,16617114680373791856355710668324012038),(41,7010514933820064710800),(42,118430394334162628607013271436267014504466),(44,11419230527675303808896059897464760018996167909382),(45,391835709717291015),(47,9445196884334564794393),(51,8412152194057900466201),(55,5354796324144112521431131808120836),(56,125907235610661),(59,79723788034088),(60,84121834545192),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,8117288030499888111633),(67,18611281279268183292964788331954249732),(68,508967234589573165),(69,262464748901864310168371920935),(71,1010196855158174857030407831584),(72,463909248217456662),(73,32039744250527063038402607),(74,8322375767),(77,3959857172),(78,4575346525265165926444),(80,212947752088533837111596621844),(82,2211045120312826832450082897870897),(83,1393950400152230481427185880781303902055464984),(84,463924641380319239),(85,8892262976621531668532),(87,68723033874464),(89,9445818456959042052256),(92,4058747614811174461495),(94,1085491219751633049),(95,596754805275453307338149781544),(100,15089733919008555704326),(102,508966138433626185),(103,122060555886739),(104,828752501658509364),(105,123617277219021112790482961),(106,4612235519709502054408),(107,1013431976446263441),(108,270245117720600596),(109,238718269719232517),(111,4169324483266855952406),(112,990910675546087557),(113,10268876852),(114,10000310324),(115,119861264629893),(116,1220660),(117,18445188631978662678325043727153250350),(119,14351864157159685283844),(121,122106119953543011462660140),(126,28412966742138079974432772),(127,328789163828871193),(128,1819512527466668073),(129,10268893316),(130,125908578574484),(141,18611443511307611374461214762048102418),(143,1085491220020060320),(144,8117351107837740326964),(145,563005483926495240),(153,436896997912944648),(154,122060556427451),(155,454903699236659205),(156,309519165997400627436425879556),(157,34088551882759),(158,68727664648261),(160,56629077106735),(161,1085469776657268776),(162,1010196855158174859230102298690),(163,47832446869511),(164,563017579560869933),(165,554003234219024457),(166,12684992564),(168,9445813951707194065046),(169,391851654649405462),(170,1843353),(171,1153045214430617745),(172,4095636594410358423596),(174,17613751703668870946134825588492484612),(175,1139536065150394423),(178,1085495068914720932),(193,139104395993241),(194,2150158270771006118242927549612052),(195,262474117966281354402810994707),(196,68726725288027),(197,262470492332655769768214151186),(198,15052993564246603268100),(199,123155504037921),(202,3800475183379724541977),(205,3800421132488487018521),(209,2150190459931999938285000047517700),(210,10773348923201055662084),(211,10773348927599370608644),(212,95118829191208),(213,144296839149674030688340354758864764313604),(214,125905692565544),(215,90718635196456),(216,125905154768936),(217,101166076821556),(218,125905692565556),(219,1031425480005959732),(220,10625756965009499553808),(221,1026915284114505769),(224,65287455058441276850929701),(227,554634920073880035772198199337),(230,10846928735012546469894),(231,16107004001),(232,1031386441974095889),(233,96218475716648),(234,279256165937225769),(235,12415574057),(239,166646381895917574),(241,83571205922840),(244,97317987590184),(245,91820295004200),(246,101716705206312),(247,101716705189928),(248,76171182081766905522593840),(249,33853944789819433645621292),(251,128105521225768),(252,689131016531509288),(254,8560118009300832780328),(255,12416385065),(256,8560118003803140194344),(258,8560118009300698333224),(259,463909248687333417),(261,40134926172177),(262,1134975279509610535),(263,123709756219444),(265,277331515718263861816842534956),(266,108311089848390),(267,33551454981412405790564396),(269,14647106643980540108804),(270,563003284902903825),(271,102266259734690),(274,29140346839060),(275,463926289104052231),(278,7181492294),(279,101166680678452),(280,18777495630917637206067979594068467732),(281,62129655324689),(282,16912310325),(283,1139536065150500919),(284,391853304252145685),(285,9298240004618901356740),(286,1153054010859307213),(287,103366442254388),(288,255045269985431162929767718921),(289,1008890435613679663),(290,32040260853936719080628262),(292,508960090381541455),(296,119988581118641876454522898),(297,103365100077108),(298,97927603583770076715204657),(299,123710025072726),(300,436896997912944662),(301,72845455206987181245661236),(304,508963388110790697),(305,2535563670040953260794049395326994),(308,563012081197359145),(309,2150183032291100057640057381781525),(313,170158797699039872445431060293658591100953),(316,97318524297256),(317,132503030849576),(318,436896997912944672),(319,144296838723706290810476723457673614516228),(320,132503030833192),(321,1010191112391524742975638306882),(322,132503030603816),(323,309514329667076999896671682592),(324,3800461672582050406425),(330,2988701341749629755430),(337,56629546836000),(338,508960090515800137),(339,846777896022474804),(340,101715093651496),(341,102815344263220),(342,68725651185684),(343,4543715363026266624302873829605416),(344,8302034753247350358097),(346,9445732821486113579049),(349,32038821863774984626946052),(350,16980090932),(351,118760410390580),(352,262474118076930293647676858374),(353,16108036137),(354,1139543211775852706),(355,1008859098928193607),(356,8389484597),(357,7181492262),(358,2072648),(359,563012079385419817),(361,139104060448988),(362,95669055668276),(371,2287643992259031138325),(372,101166680801332),(373,1139514621251829812),(374,2150098843603716459575852614696964),(375,16980312116),(376,139104395567156),(377,1026941673937305652),(378,132506789388328),(379,123709823328308),(383,139104396026044),(384,255041945181172799619350069264),(385,123155503128593),(389,68723436593172),(394,10773348923201055662101),(395,16980476129),(396,262474421489161483201370275844),(399,973058653721331985961728704552),(402,15100747845),(404,56630687965263),(405,2535563661880814667870792604524569),(406,1751958533391704108),(409,2072630),(412,37936372719621),(416,391853303446970375),(418,508963389251969103),(419,463918594066161671),(420,121501806731317),(421,12027736546106405347334),(422,1013431426018902040),(423,219),(424,72543961901050404488642620),(428,215426351327753424556846628868),(430,192420978090061),(432,562984041973194793),(433,17593863946245),(435,15053020595190753755202),(436,125908578107525),(437,68722496970784),(438,2150158270771006118244576951386156),(439,7969682559312574849084),(440,30239724142609),(441,65286606454170690079088693),(442,2271884921785777626877429379833922),(443,68725651234869),(445,262472306053471627632427253826),(450,17614238573116594006839822205619388460),(451,17614360195764928077464281604348329988),(453,1783494178089844768),(454,562979093835259945),(455,1010196854899879905402200621122),(458,16107003945),(459,131951194325124),(461,247727118711201797),(462,37936842579973),(465,131949717749847),(467,30239724142614),(468,47834259382294),(469,2535581007550097924652413114236969),(470,16980517069),(471,490925348289355796),(472,563000534513369133),(473,119860593524822),(477,138546787024920),(478,170161456479579709217441302789828714741826),(482,108097937136992260),(484,2072678),(487,373811964620619780),(488,16175079577),(495,6789140493585636950068),(496,53330475032593),(497,16980377696),(500,391835709247488007),(501,17614299425299583302691257629165535298),(502,4095654600562530762796),(503,34155954870293305093595161),(509,16980410468),(511,2150158270771006118239077379776518),(518,37480722248663321169739820),(519,68725852823612),(521,67625804152854),(522,982950687764386498554651525143),(523,262470492037476332793527459884),(524,123705327009928),(525,79792683087193140900184068),(532,2028404386586195586886435954958342),(534,238718270792998917),(536,16980353120),(538,110016861775403971802210345),(546,12913283854333041557564),(547,1576312102623821902),(549,15101100185),(560,563009331076177940),(564,689131017068421206),(568,1842040974185308206),(569,14499438108649850052614),(573,1031427680371900468),(575,51133398310982),(578,51132458672198),(587,26296830048979516374818820),(592,563012083211083817),(594,118760409899029),(597,98531217785703672605704233),(600,563012082606710829),(602,56630687752199),(603,62128782958640),(612,13429734148748914294828),(613,11953940563712092479558),(614,563009333156831302),(619,4169401060405856100425),(621,20771479608897131142536893335381155860),(622,56631627210784),(623,53330340814865),(627,1648379043718479918),(628,1648378493358686254),(629,68723168157716),(632,53332421566486),(633,17614360255194815524008566988963258377),(635,563003284903239712),(637,68723168157732),(641,4169450593401734242312),(644,508963386433019940),(645,563012079989465129),(646,14647138180724011745284),(663,328784215422476295),(670,9445818456959042035872),(671,4058747614811375722537),(672,328793011515498503),(674,941308952808333380),(677,3910993502292410728487),(678,495452590168531017),(683,689133765847523414),(685,1751936540138848260),(686,391858252256043033),(688,1787965337157812228),(690,7969660041314437996604),(691,1823994134176776196),(692,37782953708079925550268453),(694,508960090381426720),(695,76170443977821176980406325),(696,4381396661448205217491428005158921),(697,3252489),(698,1012666085185398941849200246788),(699,3318025),(700,3350793),(702,14698610836),(704,3318037),(705,3350805),(707,1031448024223162516),(708,25994340335139282386731012),(709,2515281263461018213571061480964128),(714,3252517),(716,3350821),(717,16948995721480942823127809714049687558),(718,3252519),(720,140752589406319),(721,1769972931565568044),(722,262473514794756239832709087236),(723,1783483730447679532),(724,14499618272979467206722),(725,1819512527466643500),(726,1842030525603495980),(728,262472304688200871703444914192),(730,103915527094324),(731,563003285842878544),(732,3910993502292410744876),(733,12839496884085584511052),(734,441403896880578610),(736,14647043593583743614985),(737,3252549),(738,3318085),(740,563017027187785773),(741,3252551),(742,3318087),(744,15101264019),(745,14942340130748496445506),(746,14610298737421724516418),(747,224307217989731),(748,436889297707253777),(749,1837536825943212090),(750,1062977070777974990),(751,56631425687559),(753,97927603583770077184991302),(756,932349587208978577),(757,1135028608575184949),(759,328791911534084101),(761,67627347927078),(762,3318111),(763,53330340872217),(769,68726724927524),(778,14966947936),(779,80273342496854),(780,80273342496822),(784,490936345016475656),(785,54429382639636),(797,1031414484353220741),(799,5111761501465224958596606862622853),(800,68722496839697),(802,119989688017884433942257673),(804,1085464827848171572),(812,727939572700690847966047551493),(819,68726255132717),(821,17614360195764021198591594200123359236),(822,1013429776952729672),(825,56629546967087),(826,6789185535631103828020),(827,11953940559863398596612),(828,463926291520200745),(830,16980049972),(833,110016861820450416187842604),(834,262473513798528459466831339524),(835,61026586763311),(836,170159960956072910758540519196124294455300),(837,4169324478868675223593),(840,1031408437039243316),(843,170158797699022539169002473085546618994692),(850,391858250309730311),(852,68726724927508),(855,454900949786730537),(865,170161456337575601869779096912309474443270),(866,2150098844208105591415719610859524),(879,123710025072775),(886,88859848225856477404135430),(893,436889300727308305),(906,88255274414892394825711620),(921,262473816140686350512724017158),(925,722987208006830026910370938884),(927,8389492795),(929,463922444504809545),(930,16980476092),(931,7584178217),(933,22542538678277),(934,26391030702085),(936,463922444504735766),(938,463901001544704022),(942,34088551882774),(944,84122774044758),(945,60480052568134),(947,32040039506532928642973762),(949,7181320242),(950,119307280056392),(955,30240126828564),(956,76471494575357099667488800),(957,262470492037476332793191841836),(959,1153045214564843680),(961,29140078370836),(962,972861642084778119),(963,14610330271413866733609),(964,833250047327371304),(965,1153054009650938018),(967,16980385980),(969,32989040254996),(971,454896551270432809),(974,563000534983155732),(975,508960090515644448),(977,108307264643142),(978,53332622778385),(979,34088551882790),(980,3800484190580187258921),(981,310770916827136005),(983,4612235519709502054470),(984,13154549853),(987,563012082606932016),(988,32989040255012),(989,11990861078954968186946),(991,563012082606768164),(992,62129655382057),(995,47833453633555),(996,68723637919776),(997,563003283896442905),(998,68723033899040),(1001,4169401049959085973529),(1002,360328107062009881),(1003,30240126844950),(1004,68727664943149),(1006,1080989263283986504),(1010,53332488560657),(1011,62128917127235),(1014,16980361435),(1018,238708374114467845),(1019,14905478176593353826336),(1021,463918595274121235),(1025,623994319924237955880337088537),(1026,120958896832659),(1027,62126433706001),(1030,62126433837088),(1031,328785314934104084),(1032,10067542163),(1038,563017031214342189),(1040,463922444504735795),(1042,328789163828887577),(1043,2213857015963320467462),(1046,495452589698629654),(1047,508946894765105169),(1049,7674638264415596716168),(1051,60480052568102),(1056,563017031214735420),(1059,68723436593188),(1067,495452589698654246),(1069,508966136420106257),(1071,463926292795432998),(1073,563012082606710825),(1074,508960090381426713),(1078,563009333827960868),(1079,508960089106317320),(1080,508960090381459488),(1083,14647012062339038109700),(1086,19042611016973841802141704),(1088,495452590436966473),(1090,495452590638293065),(1091,47832917008403),(1092,34088551653395),(1093,1076422439858675760),(1095,508963389318750249),(1098,37480611536681379444654146),(1100,463924642386993193),(1102,391843407506776071),(1112,807160482324201356930176049158),(1114,3726683708984293662752),(1116,2435204416456364179460),(1117,2545947948336170573830),(1122,68725651152941),(1125,56631627227183),(1126,59380540940324),(1127,463924644064911433),(1128,463924644199129120),(1129,59380540940356),(1131,32040039520043727525085250),(1134,391843405828882440),(1138,144296838723706290810476723457673614475268),(1140,436889300592959505),(1141,247720521641435143),(1145,68723436609568),(1151,139104395952316),(1163,680100174420918345),(1164,2535563673064743729522496907083842),(1168,391853301903335431),(1170,563005485335814217),(1174,463924093235306564),(1176,56628540227631),(1178,17614177713508382658974751463701684228),(1181,62126568210473),(1183,68725651431484),(1186,981897982155882520),(1189,563012082606833717),(1190,508963389319012425),(1191,152458630924802334858062705820768063848457),(1195,563003285842878496),(1196,68725651120160),(1198,62129789599789),(1199,53327991848980),(1202,1153054010657718447),(1208,32040076422541273222185026),(1210,68723033915428),(1211,1819512527802261548),(1213,1139543212447015076),(1217,1182079702824601934320332160512943456423944196),(1218,391847256133115929),(1219,972885275678515250),(1221,7969714099905612644361),(1226,62129789542417),(1227,62129789599785),(1228,563017029805056045),(1230,8892253978219376681096),(1231,252559716987521837668862312452),(1234,391858251249369095),(1236,463918595878494230),(1239,144296838723706290810587421937615168020501),(1241,47832447107091),(1242,1648378493358686247),(1244,14315123789751604518916),(1245,1008890439305035872),(1247,68723637919792),(1256,21761550277852453192908804),(1258,2028404386586195586886435954900998),(1259,262460819745340580137078677510),(1260,508967237542551600),(1264,436896997912944708),(1266,32040076413534073967444034),(1268,55528894382125),(1269,119687567288493311217205314),(1270,454892702644117512),(1272,1463728156904374316),(1273,3210062261837581459476),(1276,463904850171043881),(1278,463901001410486280),(1281,463901001746030614),(1283,391858251249393671),(1284,15089828501747556081668),(1286,463918595744276548),(1288,1842030525804879918),(1289,391843405828792327),(1292,12819202210),(1294,51682885427219),(1295,2150190453584401461496005454520324),(1296,391851654649405465),(1297,53330475089945),(1299,3800452665382795665449),(1301,34088820334630),(1303,122407539720160235898421252),(1306,55528357437448),(1307,32040076413534074168787010),(1311,68726725271643),(1312,68726724976693),(1313,68726725247029),(1314,68727060545581),(1315,119989097659022580941733892),(1318,148374577907780417635271600271236178001926),(1320,1819512527668027438),(1321,563000534983155748),(1326,563012082606833700),(1327,6494042131851214160008),(1328,140754468323490),(1329,495452589698260999),(1331,14966947894),(1335,118478530806414892184436742),(1339,141302344679536),(1340,13503516617594357866549),(1342,62126098341920),(1344,10847144930335655264275),(1346,418877101442629640),(1350,88255274419400942389723140),(1354,391843406298685460),(1356,436889300593090577),(1359,2150175607069896720337864199553028),(1364,2292164849161604518157858751168516),(1365,62129655373872),(1366,40133852315665),(1368,463924642386616327),(1378,28412966742123786121822212),(1380,436900846203306001),(1385,14905478176593488027680),(1392,328780366661976081),(1398,1842034377115516977),(1400,1463728157239992364),(1406,62127776047141),(1410,30830818381368988665061396),(1411,29140078297108),(1412,30240126902292),(1415,125908712800453),(1417,53330475188249),(1424,454896551404675113),(1427,3800421132487614603286),(1429,16980386011),(1430,139104396026081),(1431,140753663287471),(1432,463922444773285961),(1436,3800421132487614603289),(1442,238713322386694149),(1443,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739157 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e403f81eb07bd 0x1c6c42f871c823b 0xaba0f5c2f50dfe 0x8140c884fb01c6) (w 0x14a0fac3e30e4a 0x26ec3d382f9025e 0x1fc040811d008a 0x4760de81f500f2)) (q (w 0x13ac3eb80fb03bd 0x7ac08e82a909f6 0x42436580bf037a 0x14a05fc3e30e4a) (w 0x4c450c87d701da 0x1b2c0de867b0cea 0x4aa029c1ed03d2 0x5bc03f804d1376))) (q (q (w 0x1c740cf81aa809b 0xbd40f586ff0e36 0xa414581090e3e 0x19ec16a84fb09d6) (w 0x1c9405f827b0502 0x134100411d87c6 0x644060811d1432 0xb5409884fb09d6)) (q (w 0x14c1f187250d96 0x19ec0a1828504f6 0x25c2026c0bf0502 0xf9c207835d0752) (w 0xf8c39286e1143a 0x31c38f89770bea 0x9144bb82b30b02 0xb84084871f033e)))) (q (q (q (w 0xf8c39284fb0052 0x145c48b815a80a7 0x5942e486150dfe 0x14c38d871d04d6) (w 0x286414e830d0262 0x1b2c0b1828b09f6 0x7bc0fb82e10f9a 0xa040a1804d0552)) (q (w 0x1c7c33d80bf04ba 0x1361f187250212 0x13437f81c70d95 0x15fa029c3e30e4a) (w 0x1d2c1a080cb001a 0x1c7436581c51366 0x13408486e10dfe 0x262c0f2400d80a6))) (q (q (w 0x4044bb8a2a80a7 0x1ea437f40bf84ce 0x32e365804d0e3a 0x1ac0d382e30371) (w 0x164405f871503c2 0x1b842ad85670b1a 0x1bfc1a081090e3e 0x2fe1f187251366)) (q (w 0xd5438e81c50f56 0x1bfc16386cb009a 0x71438e41018196 0x1bfc0808065017e) (w 0x2fe02686cb0196 0xc2c0cc838303e5 0xa843c186a90f3a 0x13400680bf05c2))))) (q (q (q (q (w 0xf8c392824309ea 0x42438f85b0801b 0xb8440682cf0486 0x1c8c38d86ff03a2) (w 0x1361f18725001a 0x142c02682fb0d95 0x3439183e30e4a 0x1c9427d86ca809b)) (q (w 0x4ec02740bf87c6 0xa40d28591065a 0x88c365828b09d6 0x1c94170871f0dc2) (w 0x13e02680bf07c6 0x542065c85b0dfd 0x21404689bb0c2a 0x130c2b780cb0c66))) (q (q (w 0x1a2420e86850442 0xa2c27580c10052 0xb842ac82430e3e 0x1c8c4df804d017e) (w 0x13c3e68163001a 0x13636583e30e4a 0x38c0d882a90365 0x23638d804d009f)) (q (w 0x2aac05fc3c113c9 0x130c13485230a72 0x5b42c785a30fb2 0xb5c189830d05f6) (w 0x42438f86e1047e 0x90c37f872504e2 0x13437f81d101c6 0x234006872307c6)))) (q (q (q (w 0x86416a40cb8e36 0x2b2080c67b009a 0xafc1c48393024a 0x18542298b0f07ee) (w 0x38c2ac81510bd2 0x25c33d8a1902ea 0x13437f81d10c66 0x234006872307c6)) (q (w 0x1a444dd40978e36 0x19ec080821f012e 0x13437f81d10c66 0x1c6c046800d0e46) (w 0xb6c2d8408d8196 0x6d42da8252812f 0x38c365808d0422 0x13633d871b009a))) (q (q (w 0xd4429c83210f61 0x38c39184bb08f2 0xf8c392800d009a 0x12c40d582c0811b) (w 0x2344318733048a 0x145c016876d134a 0x1efc1a8836f0a32 0x42438f86e11082)) (q (w 0x12ec39f84790486 0x1c940068723009a 0x86c01b408d87c6 0x108c37f8a3f064e) (w 0x64452e886d06fe 0x38c2d385ed04a6 0xb5c17082e308e2 0x90c38f86e1011a)))))) (q (q (q (q (q (w 0x1c8c02684bb0e7e 0x1b2c1f18725001a 0x1c06186c4801b 0x131c0cf8480806f) (w 0x2361f18724809b 0x14410f81a90409 0x10fc513405183a6 0x144a056c33f056a)) (q (w 0x32e17a84d30502 0x4dc1ab8329010d 0x11d419f8241124a 0x7400c801e8203) (w 0x1440fe411d802a 0x195429f864c80a3 0x109c224846e824b 0x6400a8044825f))) (q (q (w 0x661e98015803a 0x147c1f2842d1269 0x1fc00f401d8e86 0x159c569401f80f2) (w 0x4c6006870c80f3 0x19d20a8caed06cd 0x222403c415b8352 0x16543004079800a)) (q (w 0x267400a416d834a 0x69e583827e82eb 0x16f20d4c1690c8d 0xa2c44a81ab8822) (w 0x81403f8044836b 0x19d4155827b00a2 0xaa406882f501ba 0x28bc1c340518362)))) (q (q (q (w 0xc3c17d89770d0a 0x34627d82e1015e 0xdb20dbc2a9036d 0xc34261824f09c6) (w 0x6e613a8233132a 0xc0419489711589 0x1a2423f84850372 0x130c57841b98052)) (q (w 0x71e1e582330bc6 0x520b6c16d0d05 0x2cb40af41d38132 0x7a612689d683c3) (w 0x56e154815b05a9 0x7ae17c85a10171 0x21bc01280230eed 0x4f42794023873a))) (q (q (w 0xf1c1a28a0d06ae 0x9b44c141ed867e 0x2c4c2fb879305f6 0x5a41cd8a7d0516) (w 0xc2c0f986a883df 0x14940b6884683eb 0x8740fa80c50b72 0x91c18f85af04ee)) (q (w 0x5a405785f7061e 0x116c1d8416d85c2 0x131452141f5815e 0xa740a085b883ef) (w 0x7d407e41418616 0x13ec014828b04d6 0x4c432841f589d6 0x8c1e38aa883f7))))) (q (q (q (q (w 0xcb42bd41fd800a 0x80601480c705ce 0x80e2a085670fed 0x211c18584bb0629) (w 0x9942cc85ad0e7e 0x5a42fb808f015e 0x61c100420585c2 0x2a042b04211833e)) (q (w 0x27ac3cf42198b3a 0x281c160422189ee 0x21041228a410a2e 0x1a1417084bb0962) (w 0xb4a121c28b12ea 0x53423d425d89b2 0x99e2108870829b 0x3bc08685910e29))) (q (q (w 0x140c1d540ef8e96 0x1f041c089ea84db 0x15841e38a27141a 0x27f44d9802513a2) (w 0x9c40e284b50a12 0x5ac1e6869684ef 0x27f413b89b3004a 0x9c40e284b50a12)) (q (w 0x92c250873a84ef 0x1664238874d049e 0x17dc04784db05c6 0x93e1388a2302d2) (w 0x2aac29c837b0805 0x130c28b85230f82 0x9ee13882e30fb2 0x1112140c2b30829)))) (q (q (q (w 0x1d3446e42af896e 0x1b443e406180c2 0x12dc157834b060e 0x70c1768a1d0f8e) (w 0x173417d8271038a 0x3dc13d89770bea 0x7940a385668387 0x9ec4bb81c31366)) (q (w 0xaec138806101ee 0x3dc138827b00c2 0x70e19689b880c3 0x9ee14980b70571) (w 0xcaa157c28b0719 0xace17e82fb05c2 0x1ee055807b02e9 0x13c42e984431591))) (q (q (w 0xbf44bb85a70502 0x137c1f0821d05b6 0x5d60b5836b04de 0x4ce03681330039) (w 0x257a15ac2e709f5 0x5a41458931034e 0x1a6034894e834f 0xbe4184888b0a9d)) (q (w 0xad615a84ea857f 0xb0603b807d072d 0xc144bb80370acd 0x153c27089d90112) (w 0xa2c03c8a7d05f2 0xde0b4879f087e 0x1d72163c5c50995 0x210408580c50d0a))))))) (q (q (q (q (q (q (w 0x1f6417084eb09f6 0xb4e52886c485a3 0x69a176c42b0029 0x5a41cd879305b2) (w 0xbe61118976834f 0x1260d882f50091 0x6c00980170089 0x5e0b38ae08027)) (q (w 0x8c0b48541006d 0x1e9c09d81fc8037 0x156400d40379112 0x42c3ae401b846a) (w 0x162c233413b8f92 0x8241098a4082cf 0xace15983608413 0x171a183c1ff0cf9))) (q (q (w 0x5ec4ce431f8b06 0x10e021835482f7 0x5c44ce81d30161 0x74e1eb80148163) (w 0x2c6142899d0162 0xa164cb83ed0a15 0x52058c1710161 0x112195c3d507b6)) (q (w 0x8f400a407780ee 0x47e0b9811f0aaa 0x36211ec27914bd 0xd0c1ff40d985ca) (w 0x4c10f432d867a 0xbae00982ea843f 0xb52197c0130c91 0x4c53042d58026)))) (q (q (q (w 0xd2e0098a18866f 0xb12090c0130241 0x4c12d42c58026 0xd46009878a84b7) (w 0x56a028c01300a1 0x4c0a1415b8026 0x50e1bf8a848027 0x94622d825113d5)) (q (w 0x47e219834f023d 0x14142f184e30f75 0x86c15d435d8a0e 0xd3c04080b08437) (w 0xdb62e8801e8577 0xf142b3878305a5 0x3e44ec806509ca 0x1413880fb13fa))) (q (q (w 0xd7207dc28b0eaa 0x1da169c33f078e 0x28240c6407d80fa 0xdee126849c831b) (w 0x12421c4c45907d5 0x6b426983b50f46 0x105a065c33f0196 0xdd20d6c2b709e2)) (q (w 0xd5a1c6c4410886 0xd0e1a1839180ba 0x143cf803d0ad9 0xf60b487d300da) (w 0x37c0fe80550721 0x2c1407b80c30572 0x1b5c38c828b006e 0xde1e387e70792))))) (q (q (q (q (w 0x14a43f3801b0d91 0xdc0e787e7040a 0x267c0b4852e8037 0xae406280c30496) (w 0xa2c58280f7130a 0x5b44908058806f 0x1ce437a81f1015e 0xdc0b487410e2e)) (q (w 0x6c37a87170012 0xde1e487368037 0x5a440784a50ad9 0x102c02cc86f0642) (w 0x2a7a06fc01b00da 0x13dc02d82730186 0x7c60028b45101e 0x1c5c004874102d2))) (q (q (w 0x6e00d81cf01be 0x1e416b83050ef1 0x1b2438c802303de 0x8e1e383430fce) (w 0xcfc1a2848502cd 0x8c2b683c70fce 0x8e0b4801b039e 0x8e01183a30e2d)) (q (w 0x1d8c28e85310851 0x138c4a680cd12ba 0x15b420f8767067a 0xd0c0e784f70f3e) (w 0x1c5c36e8169078e 0x884087841280f3 0xd5c220864503da 0xcfc3f383c707de)))) (q (q (q (w 0x19143fa867681bf 0x255c2ea83750b86 0x37c19f84f704fa 0x1e406f86f502d2) (w 0x8e00d81cf0046 0x200a01ec03d0e2d 0x73c01e8009067e 0x1b402c8716807b)) (q (w 0xefc22e813280b3 0x16419f81f10faa 0x73c0118005007a 0x166a00dc40b0036) (w 0xa2c58280f70a82 0xf041f289708047 0xd5c2ae84070772 0x4443eb824b00aa))) (q (q (w 0x2c1407b89850186 0x15600d871c807b 0x16619d83b90fa9 0x104c4a683e50779) (w 0x3dc0ca855d0ea2 0x1c9402a86cb067e 0x1c7c370870d07c6 0x195400dc01b0e46)) (q (w 0x1e620f84d680ab 0x3ca06fc33b0995 0x170c46582550cce 0x17542e9835d0b4a) (w 0x275a079c357004e 0x127402381dd0602 0x104c27288c50146 0xddc27f85070a2a)))))) (q (q (q (q (q (w 0x108426082670f5e 0xcfc506835701e6 0x78c03c8055068a 0x195c328864f078e) (w 0x6e00d80050cb6 0x15624c808b0935 0x8c2045c589022d 0xaca051c0d905c2)) (q (w 0x31410140f38e26 0x2fc283410f8186 0xc24291852b1556 0xbf4344810f05a2) (w 0x314145813b09f6 0x1c4c22b86c905c2 0x1e4c36440bf8dba 0x43e38c878f05ae))) (q (q (w 0x26fc13284f900a9 0xa74261851d0282 0x1c4c17084eb0d52 0x43c051810f0616) (w 0x1c4436e87130036 0x1fb4195877e80ab 0x18c40bf855308a2 0x1c6418b84b90466)) (q (w 0x1b2205fc0bf0147 0x15405180bf01e6 0x19642b040558036 0xd942dd40a38b3a) (w 0x92c4df40bf86be 0x2fc2d38787104a 0x45407880a30bce 0x28e06c89f307d2)))) (q (q (q (w 0x16942ea8a4706a9 0x8a06ac0d5017f 0xee41ab4023807a 0xf609189e50676) (w 0x14941e084c104d9 0x16403680d5017e 0xf42e085e680b3 0xc8c52185230846)) (q (w 0xb844a584bb1082 0x115c14486d6807b 0x15400d80370012 0x15458286ce817f) (w 0xb2401186ce81ab 0x6c06a823908ae 0x28a011c0bf00aa 0x28e03680050616))) (q (q (w 0x100c2908a090bad 0x16429183e5081e 0x3fc4f68299052e 0x30c062806d000a) (w 0x8c16480a304e2 0x2fc02a801b08ae 0x14744a689e48047 0xab414e84c108fe)) (q (w 0xb8419f822d0d52 0x138c3d789e480b3 0x20b4209840f127e 0xcfc11687511352) (w 0x356086818c8147 0xf402c80c50146 0x8b43fd800505c2 0x15400d8457067e))))) (q (q (q (q (w 0x1cd4011c023017e 0x1560118716807b 0x115c02a82890da9 0x8e01e80230036) (w 0x8c32a403d8c9e 0x24c40dc84fa80ab 0xa2c25a82e109d6 0x195c002801b08ae)) (q (w 0x15432d81e3067e 0x8c3238023007a 0x1414c80a680b3 0x8c0f1803c8147) (w 0x1d0c05186c2814f 0x138c28a851b04c6 0x49444c86731366 0xa2c4fc8341038a))) (q (q (w 0x195c002801b08ae 0x8c32d80a700b2 0x191c02a803d067e 0x78438c401b8046) (w 0xf60c585688047 0x30c50482510a19 0xd9c14385d5018a 0x255c13e84f7030a)) (q (w 0xb84374871d02d2 0x15638880370592 0x15402cc451023d 0xa2c4d740558036) (w 0x107c01e82088147 0xa344238a4106ee 0x661ec8018807b 0xcb4264841f0a65)))) (q (q (q (w 0x127c41b84f70c02 0x1a1c08588770be6 0x31447283870392 0x2932053c28b0186) (w 0xf41db892d0686 0x211c52083770706 0xa2c06180a705ba 0xd9c1cf84ca807b)) (q (w 0xcb406484990b8e 0x148c210819f0152 0x17241d887b90a2a 0xf6145803d05ca) (w 0x23fa053c59d0dd9 0x5a405082d70692 0xa2c498827e8143 0x23401186c88153))) (q (q (w 0x28600d87190142 0x28605084eb0d91 0x1ee42fb82f91625 0x5a42a0856714a2) (w 0xa2c0118931011a 0x1b24011c6dd0e26 0x22a05fc0c50186 0x2bc26e822700d2)) (q (w 0x5a401e816d0bee 0x1c4c17080c3018a 0x50c211403d8dba 0x72c29180c90bda) (w 0x28c3eb85c90762 0x34417d810b0222 0x31414589310276 0x2fc01e86c90186)))))))) (q (q (q (q (q (q (q (w 0x13d438986dd0142 0x1c9201ec0550036 0xccc36b40698012 0x11d42cb8a8c8117) (w 0x18c12085670a3a 0x2a54089811901ea 0x17433b40a18ff6 0x16442cb855b0b8a)) (q (w 0x26a402381e8817f 0x147428f8881093a 0xcfc11681a5053e 0x17bc1148386808f) (w 0x1fec07b87770f26 0x346185833f045a 0x147444081e90939 0xb4150829f05ca))) (q (q (w 0x8b4000806306aa 0x1182016c30b067e 0x2fc02382e5075e 0xc2c0688101005a) (w 0x282016c7fb067e 0xa24045404782d2 0xb627a802d008e 0x19cc1f288cf0235)) (q (w 0x6542ae8751105a 0x1fec19f80f7130a 0xe941bd811a808f 0x26a4416851b07ca) (w 0x18e3fd833f0ea2 0x3d406a847314dd 0xb4062804700c6 0xf4002833f09ea)))) (q (q (q (w 0x3fa016c0550036 0x2a201ec193044a 0x26c364828b085a 0x15408a803d0e26) (w 0xf6016806d000a 0x1b2438982b30045 0x6c01e80c3018a 0x1dfa011c02d00aa)) (q (w 0x11fc156808d14ee 0x203c0b1845d12e2 0xde400e843f076a 0x8b43ea83290336) (w 0x7627a8005067e 0x74062808701a9 0x1f54194837900c6 0x14011833f0336))) (q (q (w 0x6c27a8055005a 0x195200ec64f0037 0x6741e240238036 0x12d458487b901f2) (w 0x221c413402d85ca 0x13ec014866b0346 0x1414584b509d6 0x12141c4403d85c2)) (q (w 0xcfc3a889a9127e 0x1561c48820808f 0x18e19f879d053a 0x77c4ea805514a5) (w 0x11c03180b7067e 0xe0429c4087800a 0x2361df842106a6 0x78c32b803d0c8d))))) (q (q (q (q (w 0x26e011801d0036 0xa2c01684130b91 0x26c323802d867e 0x6c011801d03c6) (w 0x7621c82ec8037 0x7cc26584cd0505 0x8e2d685c7067e 0x84c3028329058d)) (q (w 0x2904242847f086a 0xc3204dc33f06ee 0x52a050c25f0ce6 0x1214308853709ce) (w 0x26c01185ad06b6 0xc9c50f4023867e 0x8c33c885f0f2e 0x1ee418a87928047))) (q (q (w 0xb7c16c80a28137 0x2a61458931000a 0x1ee411182fb0145 0x69c0548313061e) (w 0xa2c498800502d2 0x25604a87128153 0xb3205fc2791065 0x34600d870b0036)) (q (w 0x1c0a06cc01b0df9 0x10841c740f18036 0x110c194846481e7 0x146c558811681eb) (w 0xc6406485751412 0x314210841f01e6 0x2662062c0f50186 0x5a406240c98292)))) (q (q (q (w 0xc7429040c58592 0xddc29280c50636 0x91c2dc828d0616 0xb242fb80af0152) (w 0x36417081690f96 0x2692054c0d101e2 0x90c4cf881d0a2e 0xbf4002828b0592)) (q (w 0x6ac2718a36818b 0x654051808915fa 0x36c34480c3018a 0x13ac17d82fd0fae) (w 0x13ec002898501ee 0xb2417086c70516 0x28e02c87088113 0x2a400d80890dfe))) (q (q (w 0x22600d86fd01a2 0x1c642380711481 0x22438282b30d8d 0x1932044c01b01a2) (w 0x1aa200dc0890036 0xb8425d85650182 0x4c40c187188113 0x6c20480888153)) (q (w 0x30e06e801a8113 0x10a062c36d0251 0x7040c3899f0096 0x91404989e90342) (w 0xa2c06187b90f26 0x1439387030d9e 0x6c00684090e62 0x10e388803705c2)))))) (q (q (q (q (q (w 0xcd40bb81030189 0xa2c27589870182 0xdc17080430d9e 0x6c388800d0812) (w 0x6c08481f48087 0x24e57e826a8097 0x13ec27582110095 0x12e021801b0212)) (q (w 0x42414d81df0539 0x42407e40c58036 0xa7414d80290036 0x3cc0fb40d18516) (w 0x110c22085ad0ba6 0xad406882fb12ee 0x24c40fa89e905c2 0xa2c00d8109000a))) (q (q (w 0x12e00482350096 0x1ee418982230135 0x27ac1b385951422 0xf1c22e83bf071a) (w 0x110c1458931000a 0x11d40da409b8882 0xd4c3f2837f0712 0x14221809b0602)) (q (w 0x26e19f801b0212 0x1e941f280eb0601 0x24c404d87430a9a 0x8d402580370e16) (w 0xa2c00d8109000a 0xb401e404b8012 0x24a016c01b0212 0xed42aa870906e6)))) (q (q (q (w 0x1024084846b08da 0x6c0bb84eb05c2 0xb427d843308a2 0xb600482350086) (w 0xe400f8785072d 0x53c40283f907a2 0x5dc20482d70bd6 0x77c15b40398036)) (q (w 0xa2c14e801b0212 0x68c335403d8f72 0xed406b863c8127 0x24c1158afd0466) (w 0xa401e81eb14ee 0x114401c829d0f72 0x1c2c06184b5067e 0xa2c0028235005a))) (q (q (w 0x6c20480430012 0xb600d804b0262 0xedc467806f06ad 0x1484291877b067a) (w 0x1c05d8475124a 0x16ac10086850aee 0x13ec014828b1262 0x1415a82fb09d6)) (q (w 0x1c5a003c01b0212 0x18c457e80398576 0xec4057816b08be 0xa2c00d84fb000e) (w 0xb438886fd0e26 0x1e7c2238466800f 0x12e41e380cd0016 0x23fc2a485f50e2e))))) (q (q (q (q (w 0x1c4c16b834914a2 0x18c2005c28b1262 0x6ac3d282a50072 0x11d429085db013a) (w 0xbec34280bb0b5a 0x6c08482e70402 0x1ee401489310e26 0x1c64005828b053a)) (q (w 0xb437e8711000e 0x1c5c1e38afc800f 0xc4c0b586310576 0x1c16f87b90446) (w 0x1e01686fd0036 0x106438783690205 0x33c38b801f0112 0x6c204843307a2))) (q (q (w 0x604318400b88a2 0x12e412b823308da 0x57c2a9831704ba 0x2a438c87170862) (w 0x7e00d870d0812 0x1c3400f80dd0015 0xb437e801b000e 0x104c420838c800f)) (q (w 0x2e19f80050ea2 0x177c062828d13ad 0x217c492824d0016 0x1b1c23a804d110a) (w 0xc7c063400b85c2 0x2dc00080410cee 0x31402a80c88003 0x2340318001010e)))) (q (q (q (w 0x424002833f008e 0xb8400586c70036 0x1c3678009046a 0x6c1e886d48003) (w 0x6c20482e106de 0x186436f82b08017 0xc8419a833106a6 0x112c0be84330ba2)) (q (w 0xcfc00d86cd0812 0x409886c70016 0x22c003801b0d9e 0x1c3644001800e) (w 0x1d2c1e240018002 0xbec44c80030c46 0x27e4498833f1366 0x6c0848037041a))) (q (q (w 0xa2c38c889d012a 0xe045870b0002 0xd3c19b8b2f0239 0x2438b8551075a) (w 0x3ec01b40038006 0x25408487190e16 0x29e2003c01b0002 0x103430481c506b6)) (q (w 0x80417d85a304f6 0x2c843dc81d50326 0x12e42a482d70f26 0xf1c4ec87c10d16) (w 0x9c400382cd087a 0x25400d81090006 0x382001c0010116 0x4ac09681030866))))))) (q (q (q (q (q (q (w 0x4c40bb84090186 0x40eb80030036 0x11a431d86168007 0x64401f8201016a) (w 0x2c843dc86310e1e 0x37417084eb09be 0xabc164801b0212 0x188425540078002)) (q (w 0x76c2028a4306fa 0xf3c07981ad03b2 0x17342218a030fae 0x3440ef81970b5a) (w 0x25d417e82fb12ee 0x141b082e109d6 0x2274157801b0212 0x75c00380010516))) (q (q (w 0x1e00180010592 0x1b3c19f80a10045 0x1b2400080050326 0x292005c00305c2) (w 0xf14015874d13c2 0xa3c210841f0d4a 0xa6c52982a10a3e 0x1b1c0058603108e)) (q (w 0x424002800305c2 0x2e00086c90036 0x147c147832706b1 0x6643cb86af0542) (w 0x7e000801b0212 0xafc038833114cd 0x20341e38559050a 0x2c27a850b059e)))) (q (q (q (w 0xb84363801f0d9a 0x14a422b80070d92 0x600180010592 0x6c00081550261) (w 0xe2be8b0e8003 0x2cc29e812f0029 0x2cbc00e40078aaa 0x154417f803505d6)) (q (w 0x1d12005c0010066 0x1f0425c8001057a 0x2438b82cd078e 0x4c421882f68037) (w 0x240db800b0036 0x13a005c0010066 0x13c408d401f8002 0x288417e80b90ff6))) (q (q (w 0x8e07b8259067e 0x2c32e86f9006e 0x22c38584f50e32 0x156402f870a8053) (w 0x197438c84570052 0xa604580370016 0x197401b82890e15 0xa638c80290016)) (q (w 0xcfc08b802b01a9 0xae036819b101e 0x193a014c0290115 0xb600580290012) (w 0xa40d882f512f5 0x417740338002 0x18c201ac4570816 0x2cac403801502ae))))) (q (q (q (q (w 0x1e3c2a9825d05ae 0x1c5c01a870d0862 0xa400580330012 0x4183402d805a) (w 0x2e01680290016 0xa600081b70c9d 0x74a016c00100a1 0x11a4019c25b02f6)) (q (w 0xcbc03d87611022 0x5bc0718631069e 0xce40e140358002 0x2a64137820b05c6) (w 0x11e401a83e109be 0x400586fd0e26 0xf4c20480bc806b 0x161c000820f002a))) (q (q (w 0x38c01a870d0812 0x70c51540358002 0x9844fe80250272 0x413881c50a12) (w 0xf1c13487c10e22 0x2c37e871308f2 0x57201cc0350e2e 0xa4414987d9111e)) (q (w 0x5dc2b885190a3a 0x1c4c28489fd004a 0x35a012c71704e2 0x94388403d8656) (w 0xd401c870d0812 0x400580e30dfa 0x11403a8032804b 0xcbc03d81031022)))) (q (q (q (w 0x41a7816f01c6 0xcc0ba862e8067 0xd600580050e0a 0xd438482770e05) (w 0x7c01280050e0a 0x11c404640358016 0x139c30486110b52 0x110c220820705fa)) (q (w 0x289c19f82cb10ae 0x18da01cc005038a 0x1439881750066 0x2c0128039007f) (w 0x9dc01c404189ea 0x5341a54043800a 0x12e42ee84550a9e 0xd3c4ec87c109c2))) (q (q (w 0xb0c39a8271078e 0x25dc10d40458002 0x21bc2ea85d300ca 0x112023c00513c2) (w 0x14a42ac80e30086 0xd402081cf08ae 0x4005801f004a 0x40c19a863e806b)) (q (w 0x64402b81770252 0x14a428489fd0586 0x1c24138840901c6 0xf4438180010016) (w 0x8ec10a81288083 0xb0c0bb809101da 0xf431b4043867e 0xf639a844d03a2)))))) (q (q (q (q (q (w 0x25c07681bf00a5 0x291449d831102a6 0x116006817704e2 0x5429480430079) (w 0x83c07184090b0e 0x3402083d10016 0x400f8025006a 0x1e9427b8388801b)) (q (w 0x96181801f8fca 0x841eb803100ed 0x187c05881710132 0x4c32a833f004a) (w 0x194432b800b08f2 0x3a4155834f0c9e 0xc600084550362 0x1419f80250601))) (q (q (w 0xf1c32a86510cae 0x4144a280310cb6 0x1423c80e9069e 0x1944326840b0016) (w 0x96000800d0c9e 0xd344a28135043d 0xd2c1a8845112ca 0x15540b286550196)) (q (w 0x193c32681b105ea 0xb6c4f840318002 0xc3427284c30bc6 0x9d44ca8233038e) (w 0xb0405f40358796 0x3a421980210242 0xf6000817908a2 0xd430f8301076a)))) (q (q (q (w 0x196c3278657067e 0x193401886550083 0x9600680250016 0x1952018c00d0c99) (w 0x10e32784f50072 0x22641f585150279 0x1419f8a27141a 0x196c32a804b878e)) (q (w 0x9432880310086 0x11e400586570c9e 0x2b432a4031801a 0x169a021c64f0aaa) (w 0x9c417d87d90502 0x226410384e50a2a 0x1419f8b27024a 0x37a026c64f0cae))) (q (q (w 0x25dc10b84c10b8a 0xbec13489970f82 0x196c0268654809f 0x94018864d0086) (w 0x5a006c00b001a 0x447485d91176 0x2ac0108076802f 0x5c31881710162)) (q (w 0x15041a783b308aa 0x3437e800502d2 0x1c5c17a81650e1a 0xa010c0010362) (w 0x102c1fc87670732 0x1e7c27b841d083e 0x1c34074816910ca 0x1437e80210e26))))) (q (q (q (q (w 0x4005800d0212 0x12415580128007 0x6f438480010362 0x15c50988b91366) (w 0x257c08b83630182 0xc07b800502d2 0x1752009c001001a 0x22e410c83e70ed6)) (q (w 0x45c1b1805d092e 0x5a44af84f704fa 0x3dc27880050046 0x4c00580218002) (w 0x1c72009c00d0006 0x4c012c6ff0512 0x1fda009c003001a 0xea404785d308e2))) (q (q (w 0x22e414983e70ed6 0x99c08b83631426 0x140b4895f14fa 0xc600080f709e2) (w 0x4c00680030016 0x3401280028027 0x16438b40038026 0x1cd2012c0030027)) (q (w 0x16405184570512 0x96001800d004a 0x18c4021c32b0079 0x10cc0b98083069e) (w 0x13637e804989ea 0xf61a7866d0079 0x18bc40382d704a5 0x427a80e9007a)))) (q (q (q (w 0x1461a78042807b 0xa2407b8aad0c6e 0x13427a81b1007a 0xc012800108ae) (w 0x7143884003801a 0x1b4407811701de 0x11e400080050dfa 0x5a402c870c804b)) (q (w 0x1c42012c0250e2e 0x3437e806d13fa 0x34001802504e2 0x1f1c1d488b0804b) (w 0x172c2b083e71366 0x169a026c0f7000a 0xdac036804d0e0a 0xe9c479836300b6))) (q (q (w 0x14e00580f7022e 0x14c0b480590dfd 0x1c241ca806080ab 0x5a4005800500aa) (w 0x16438e405580a6 0x15402981691672 0x15602a8b390e6a 0x5a402a874700c1)) (q (w 0x14005802500a6 0x1692001c003001a 0xd5c506808d004e 0xf1c1a28079067e) (w 0xb436886d50d9e 0x554153813105ae 0x2c23c80e30f12 0x1432380010362))))))))) (q (q (q (q (q (q (w 0x1b22006c0290d8e 0xb4c36740258006 0x1e413887c10982 0x1b4400586d5078e) (w 0xcfc37d40278006 0x9c01986cf0c52 0x94363800d03f6 0x5540018647000a)) (q (w 0x732006c0030c8e 0x46c2cf849f14c6 0x1fec15189570ba6 0x13dc36886cf067e) (w 0x1b2c36381090352 0xfca005c00b000a 0xe640058865083a 0x3a4082857d002a))) (q (q (w 0x102c00086cb0d8e 0xc0068109004a 0x6a401586ce8017 0x1b1c002810908f2) (w 0x3436580250016 0x16436a400b8006 0x20bc0288628804f 0x1b3c014c4f5067e)) (q (w 0xc01286c7004e 0x6ca012c00b001a 0x9c40ff80ff0322 0x3a400680250212) (w 0x1b5400080030d8e 0xe005800300b2 0x6ca005c6410ef5 0x4117400d8002)))) (q (q (q (w 0x9e000823e804b 0x392015c00101d1 0x4174402d8002 0x14e00082f080a3) (w 0x4202ac00105e5 0x445c40118002 0x176000806680b7 0xeea02fc00105a9)) (q (w 0x433e40638002 0x19e000820e80cb 0xaa2037c00101c5 0x40d740718002) (w 0x1de000815a80eb 0x32000c001049d 0x7e2016c02d00ea 0x6ea03ac12700fe))) (q (q (w 0x1e94314405180a2 0xc1fd872e80f7 0x23ac1b1804c8107 0x1fc081404d81ee) (w 0x1024037812b025a 0x144006407f82ee 0xc11b40518006 0x18d40b5801e810f)) (q (w 0x1c0438d833f0576 0x1c3c041872907a2 0xd4180401f8006 0x1c6c38083c7067e) (w 0x194c00f872d02aa 0xc38780830e52 0xea410e800a803f 0xd3c05883e70c6a))))) (q (q (q (q (w 0xd8c02b8a1300b6 0x257c1d3811711e6 0x1ca407b816912ae 0x1c02005c0030e1e) (w 0x1c3c00580358512 0xc401a400b8006 0x20c00f800b0e5a 0xc00286cd0e1e)) (q (w 0x7e038864e8017 0x1c4032403580ca 0xd6031803503c6 0x7400a84530589) (w 0xeb42a8805306a2 0x1e7c46b8864802b 0x5a446886fd116a 0x1c5c389847507c6))) (q (q (w 0x1b240438005002a 0x16c4af401d8e32 0xcfc14487fb026e 0x22c1a380f70e16) (w 0x2c002801d0012 0x234448c401d806a 0xd60b587e50f4a 0x20409385570479)) (q (w 0x5bc03b80350c62 0x1437e892500de 0x193c00f801d08ea 0x1c3201ac00b0e26) (w 0x7c327803500fe 0x219448c879e803f 0x4403e80b10e2e 0x5c2058631069e)))) (q (q (q (w 0x89c46886fd124a 0x11d4002845702d2 0x7c3898109003a 0x4a00bc0030016) (w 0x5c38686fd0092 0x34c3bd4013803e 0xe1200bc41f01e6 0x87400b846312b2)) (q (w 0x11d447984dd11a2 0x214081401f82d6 0x18bc040823d024e 0x7ec0b78077003e) (w 0x1934382807102aa 0x2c015801d000a 0xe3459840358026 0xc041db83c706ea))) (q (q (w 0x8b423a8925003e 0x1640204049867e 0xd402481fb02aa 0x2c009801d000a) (w 0xe3415d807a806b 0x542020c0050daa 0x2d1c03c87b70e7e 0x249402083c70976)) (q (w 0x140aa81fb0d8e 0x2c009801d08ea 0xd601a86470da2 0x15e42b980f30715) (w 0xf9c3b5801f00e6 0xd8c011805b0526 0x23444af84dd022e 0x3dc23a81690062)))))) (q (q (q (q (q (w 0x64401e401f868e 0x16438487dd119a 0x1400f82890dfe 0x29c110401f8006) (w 0x89c3638101067e 0x7c368800502d2 0x1408086c68047 0xf401486c6807b)) (q (w 0xd400f80230d96 0x2e009800b003a 0x5bc06e881100e9 0x7602c80428027) (w 0x1c4200fc0310041 0xb408140218016 0x5a009c0710026 0x9f400bc8f306e2))) (q (q (w 0x187c0c787e5043a 0x1952011c4570cae 0x18da009c00b0026 0x7c556871d003a) (w 0x3dc01b8703069e 0x4e00980210016 0x2e009800b0d9d 0xe8a009c0150e2d)) (q (w 0x4e0318013002a 0x76005870502e9 0x1bf400e80330c5d 0x4c384864d000a) (w 0x1a009c6c703f6 0x19c0be87090032 0x193400984570eda 0x1341b585a6800f)))) (q (q (q (w 0x3dc0b488f3074e 0x1c14001800b00ba 0x1c166870b0d8e 0x5a003c0a30dfe) (w 0x1e940b5821d0742 0xcc31886fb0fca 0x193c389801500c6 0x4e00580050d92)) (q (w 0x7ec031803f0045 0x5600580050012 0xe400a80330ca9 0x7ec009800900c6) (w 0x152a00ac00b000e 0xf8451a81e505b6 0x18a4035826f09be 0x1b4436686470066))) (q (q (w 0x4c0048063002a 0xc005800703f6 0x5600180548027 0x58200bc0510015) (w 0x17c013809f027e 0x9408384550696 0x5c007803b01ce 0xc008802b0afa)) (q (w 0x2c084840b03fe 0x1cd2008c013001f 0x1c38b83a30072 0x1b5400580110e46) (w 0x1cd2008c0590022 0x2c39687170f52 0x1c00886d50006 0x51c017841a800f))))) (q (q (q (q (w 0x13a44da8a7d03ca 0x5142e985790c1e 0x12840c48aab0786 0x9dc38087dd0f6e) (w 0x18c002827109ea 0x7ec37e87470012 0x1c36380030016 0xb5c06080268013)) (q (w 0x5a42fb80f70226 0x4240ff827100ba 0x1a2008c00b0006 0x14008870d00c2) (w 0x1b22008c00b0e8e 0x44365808b0002 0x600580050e8e 0x18c3ee832511a5))) (q (q (w 0x13d4380864d059a 0x1c0c0018009000e 0x1c2a008c00f0013 0x1843634013859a) (w 0x4c38286d90dfa 0x24003801108ae 0xc38740098016 0x18c00d800a8023)) (q (w 0x400381fb09ea 0x1edc0084001800e 0x2c0fd83c704e2 0x14c412485a48027) (w 0x13c023893b0672 0x141c366804b0982 0x16dc3a382690f6e 0x2400383c704e2)))) (q (q (q (w 0x1400980030016 0x2400381fb0002 0x57c0454001801e 0x52002c0630006) (w 0x5dc007c2d70866 0x193c03784090aca 0x2400080050022 0x15143934011800e)) (q (w 0x10cc225846b0642 0xc22881770812 0x4400480010ca6 0x6fc14a40038006) (w 0xb8c10b8159008a 0x115c03784090aca 0x12843a3873f10b6 0x9c425d8aab0a0e))) (q (q (w 0x1ea432a800b0f52 0xdba009c00b000a 0x18a42048181001e 0x9c442d80130c8e) (w 0xc00580050976 0x400480070022 0x644015800c8003 0x2c036827103ce)) (w 0x1c000810903fe 0xb0012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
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
  have good : Claims4 f s2739157 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1039,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3813⟩,⟨Z184,Z1221,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4004 u115 115)⟩,⟨(R Z538 u15 15),(R u127 (R u79 Z1595 79) 127),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4106 u100 100)⟩,⟨Z821,(R u37 Z1911 37),Z3418,Z821⟩⟩,⟨⟨Z35,Z1076,Z2343,Z3898⟩,⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2620 u59 59) u179 179),(R Z4027 u115 115)⟩,⟨Z609,Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4136⟩,⟨Z903,(R u37 Z1969 37),Z3506,Z903⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),Z2383,Z3921⟩,⟨Z459,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2767,Z4048⟩,⟨(R u78 Z709 78),Z1774,Z3204,Z4163⟩,⟨Z943,Z2023,Z3633,Z943⟩⟩,⟨⟨Z155,Z1189,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3982⟩,⟨(R u106 Z500 106),(R u32 Z1513 32),Z2806,Z4085⟩,⟨(R u79 Z776 79),(R u37 Z1878 37),Z3321,(R u79 Z776 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2058 u100 100),Z3703,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1046 21),(R u106 Z2262 106),Z3820⟩,⟨Z286,(R Z1232 u96 96),(R (R Z2588 u113 113) u122 122),Z4009⟩,⟨Z565,(R u32 Z1614 32),Z2903,(R Z4110 u100 100)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z3427,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1081 21),Z2358,(R Z3902 u91 91)⟩,⟨Z397,(R (R Z1338 u89 89) u122 122),(R (R (R Z2698 u100 100) u115 115) u124 124),Z4032⟩,⟨Z613,Z1731,Z3158,Z4142⟩,⟨Z920,(R u101 Z1986 101),Z3522,Z920⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1133 21),(R u127 Z2411 127),Z3926⟩,⟨(R (R Z482 u14 14) u42 42),(R u21 Z1456 21),Z2776,(R (R Z4055 u91 91) u107 107)⟩,⟨(R u78 Z719 78),Z1787,(R (R Z3209 u122 122) u125 125),(R u78 Z719 78)⟩,⟨Z954,Z2029,Z3642,Z954⟩⟩,⟨⟨Z159,Z1195,Z2482,(R Z3986 u91 91)⟩,⟨(R u106 (R u78 Z504 78) 106),(R u78 Z1532 78),(R Z2832 u63 63),(R Z4089 u115 115)⟩,⟨(R u32 Z796 32),(R u101 Z1890 101),Z3326,(R u32 Z796 32)⟩,⟨Z1016,(R Z2086 u42 42),Z3746,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),(R u37 Z2281 37),Z3825⟩,⟨(R u78 Z291 78),(R u57 Z1248 57),(R Z2593 u122 122),Z4017⟩,⟨Z576,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2909,(R (R Z4126 u107 107) u115 115)⟩,⟨Z883,(R u101 Z1938 101),Z3488,Z883⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1103 85),(R u106 Z2367 106),(R Z3908 u107 107)⟩,⟨Z404,Z1353,(R u37 (R u21 Z2719 21) 37),(R Z4038 u100 100)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u106 Z1755 106),Z3178,(R Z4148 u115 115)⟩,⟨Z924,(R u101 Z2000 101),Z3598,Z924⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),(R u127 (R u79 Z2418 79) 127),Z3931⟩,⟨Z488,(R u85 Z1481 85),Z2791,(R Z4059 u91 91)⟩,⟨(R u79 Z761 79),Z1825,(R u127 Z3292 127),(R u79 Z761 79)⟩,⟨Z962,Z2035,Z3661,Z962⟩⟩,⟨⟨Z163,(R u32 Z1200 32),Z2486,Z3992⟩,⟨Z516,Z1544,(R u127 Z2852 127),Z4093⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1896 101),Z3352,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1027,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3753,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),(R u101 Z2304 101),Z3870⟩,⟨(R u79 Z335 79),Z1305,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4022 u100 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R Z4131 u107 107)⟩,⟨Z898,Z1958,Z3496,Z898⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),(R u106 Z2372 106),Z3913⟩,⟨(R u1 Z414 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2753,(R Z4043 u115 115)⟩,⟨(R u78 Z702 78),Z1765,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4154⟩,⟨Z930,Z2017,Z3610,Z930⟩⟩,⟨⟨Z146,(R u85 Z1171 85),Z2437,Z3935⟩,⟨(R u78 Z496 78),(R u32 Z1501 32),Z2796,(R Z4079 u100 100)⟩,⟨(R u79 Z772 79),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z3316 u96 96) u124 124),(R u79 Z772 79)⟩,⟨Z990,Z2051,Z3668,Z990⟩⟩,⟨⟨Z175,Z1214,Z2541,Z3999⟩,⟨Z528,Z1553,Z2863,Z4099⟩,⟨(R u79 Z812 79),(R u37 Z1906 37),Z3359,(R u79 Z812 79)⟩,⟨Z1034,(R (R u106 Z2169 106) u122 122),Z3773,Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1040,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3814⟩,⟨Z247,Z1224,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4006⟩,⟨(R u79 Z539 79),(R u127 (R u79 Z1599 79) 127),(R (R Z2882 u52 52) u184 184),(R (R Z4107 u100 100) u115 115)⟩,⟨Z830,(R u37 Z1913 37),Z3420,Z830⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1077 21),(R (R Z2351 u14 14) u42 42),Z3899⟩,⟨Z370,Z1325,Z2686,Z4028⟩,⟨Z610,Z1724,(R u57 Z3111 57),Z4137⟩,⟨Z904,(R u37 Z1970 37),Z3517,Z904⟩⟩,⟨⟨(R u1 Z91 1),Z1129,Z2387,Z3922⟩,⟨Z462,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2768,(R Z4051 u91 91)⟩,⟨(R u78 Z716 78),Z1775,(R (R Z3205 u122 122) u125 125),(R u78 Z716 78)⟩,⟨Z944,Z2025,Z3635,Z944⟩⟩,⟨⟨Z156,(R u32 Z1190 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3983⟩,⟨(R u106 Z501 106),(R u32 Z1515 32),Z2812,Z4086⟩,⟨Z777,(R u37 Z1879 37),Z3322,Z777⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2059 u100 100),Z3742,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1049 21),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3821⟩,⟨(R u78 Z287 78),(R u57 Z1239 57),(R (R Z2589 u113 113) u122 122),Z4010⟩,⟨Z566,(R u32 Z1620 32),Z2904,(R Z4112 u100 100)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z3428,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1083 21),(R u106 Z2361 106),Z3904⟩,⟨Z400,(R (R Z1339 u89 89) u122 122),Z2700,(R Z4034 u91 91)⟩,⟨Z614,(R Z1733 u42 42),Z3166,Z4143⟩,⟨Z921,(R u101 Z1987 101),Z3524,Z921⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1140 21),(R u79 Z2412 79),Z3927⟩,⟨(R Z483 u42 42),(R u21 Z1458 21),Z2777,(R Z4056 u91 91)⟩,⟨(R u78 Z720 78),Z1788,(R Z3210 u122 122),(R u78 Z720 78)⟩,⟨Z956,Z2030,Z3645,Z956⟩⟩,⟨⟨Z160,(R u32 Z1196 32),Z2483,Z3989⟩,⟨(R u106 Z505 106),Z1533,(R u127 Z2840 127),(R Z4090 u115 115)⟩,⟨(R u32 Z797 32),(R u101 Z1891 101),Z3327,(R u32 Z797 32)⟩,⟨Z1018,(R u106 Z2154 106),Z3747,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1061 85),(R u37 Z2284 37),Z3854⟩,⟨(R Z296 u69 69),(R u57 Z1251 57),Z2606,(R Z4018 u91 91)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2911,(R Z4127 u107 107)⟩,⟨Z894,(R u101 Z1940 101),Z3489,Z894⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1104 85),(R u106 (R u78 Z2368 78) 106),Z3909⟩,⟨Z405,Z1358,(R u37 (R u21 Z2720 21) 37),(R Z4040 u107 107)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u106 Z1756 106),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4149 u115 115)⟩,⟨Z926,Z2009,Z3602,Z926⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),(R u127 (R u79 Z2424 79) 127),Z3932⟩,⟨(R u78 Z491 78),(R u85 Z1487 85),Z2792,(R Z4060 u91 91)⟩,⟨(R u79 Z764 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u127 Z3293 127),(R u79 Z764 79)⟩,⟨Z968,Z2045,Z3663,Z968⟩⟩,⟨⟨Z164,Z1201,Z2487,(R Z3994 u100 100)⟩,⟨Z520,(R u78 Z1545 78),(R Z2855 u115 115),Z4094⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1898 101),Z3353,(R u79 (R u78 Z807 78) 79)⟩,⟨Z1028,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3754,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1068 85),(R (R Z2325 u105 105) u125 125),Z3871⟩,⟨(R u79 Z343 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4024 u107 107)⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z4133⟩,⟨Z899,(R u37 Z1959 37),Z3500,Z899⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),(R u106 (R u78 Z2373 78) 106),Z3914⟩,⟨(R u1 Z415 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2764,Z4044⟩,⟨(R u78 Z705 78),Z1770,Z3198,Z4155⟩,⟨Z932,Z2019,Z3612,Z932⟩⟩,⟨⟨Z149,Z1180,Z2439,Z3936⟩,⟨(R u78 Z497 78),(R u32 Z1504 32),Z2797,(R Z4080 u100 100)⟩,⟨(R u79 Z773 79),(R u37 Z1873 37),Z3317,(R u79 Z773 79)⟩,⟨Z992,Z2052,Z3670,Z992⟩⟩,⟨⟨Z178,Z1215,Z2548,Z4000⟩,⟨Z532,(R u32 Z1554 32),Z2869,Z4100⟩,⟨(R u78 Z814 78),(R u37 Z1907 37),Z3412,(R u78 Z814 78)⟩,⟨Z1036,Z2181,Z3774,Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1041,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3816⟩,⟨(R u78 Z284 78),Z1227,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4007⟩,⟨(R u79 Z543 79),(R u32 Z1608 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4108 u100 100)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),Z3424,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1078 21),(R (R Z2354 u14 14) u42 42),Z3900⟩,⟨(R Z379 u136 136),(R (R Z1336 u89 89) u122 122),(R (R (R Z2694 u100 100) u115 115) u124 124),Z4029⟩,⟨Z611,Z1725,(R u57 Z3112 57),Z4139⟩,⟨Z906,(R u37 Z1972 37),Z3519,Z906⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R (R Z2406 u15 15) u63 63),Z3923⟩,⟨Z473,(R u21 Z1449 21),Z2770,(R Z4052 u91 91)⟩,⟨(R u78 Z717 78),Z1782,(R (R Z3206 u122 122) u125 125),(R u78 Z717 78)⟩,⟨Z945,Z2026,Z3639,Z945⟩⟩,⟨⟨Z157,(R u32 Z1191 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3984⟩,⟨(R u78 Z502 78),Z1518,Z2813,Z4087⟩,⟨(R u32 Z794 32),(R u37 Z1885 37),Z3323,(R u32 Z794 32)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3743,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1057 21),Z2276,Z3823⟩,⟨(R u78 Z288 78),(R u57 Z1242 57),(R (R Z2591 u113 113) u122 122),Z4013⟩,⟨Z567,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2907,(R Z4124 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z3469,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1084 21),(R u106 (R u78 Z2362 78) 106),Z3905⟩,⟨Z401,(R Z1340 u122 122),(R u37 (R u21 Z2710 21) 37),Z4036⟩,⟨Z617,(R Z1734 u42 42),Z3167,Z4144⟩,⟨Z922,(R u101 Z1988 101),Z3525,Z922⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1142 21),(R u127 Z2416 127),(R Z3928 u100 100)⟩,⟨(R (R Z484 u14 14) u42 42),(R u21 Z1462 21),Z2778,(R Z4057 u91 91)⟩,⟨(R u78 Z721 78),Z1791,(R u127 Z3247 127),(R u78 Z721 78)⟩,⟨Z957,Z2031,Z3649,Z957⟩⟩,⟨⟨Z161,(R u32 Z1197 32),Z2484,Z3990⟩,⟨Z512,(R u78 Z1536 78),(R u127 Z2841 127),Z4091⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1892 101),Z3328,(R (R Z799 u14 14) u15 15)⟩,⟨Z1020,(R u106 Z2158 106),Z3749,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1064 85),(R u37 Z2287 37),Z3866⟩,⟨(R u79 Z331 79),Z1288,Z2610,Z4020⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1659,(R u57 Z2923 57),(R Z4128 u107 107)⟩,⟨Z896,(R u101 Z1941 101),Z3491,Z896⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1105 85),(R u78 Z2370 78),Z3910⟩,⟨Z406,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨(R u78 Z654 78),(R u106 Z1758 106),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4150 u115 115)⟩,⟨Z927,Z2011,Z3606,Z927⟩⟩,⟨⟨Z139,(R u85 Z1167 85),(R u127 (R u79 Z2428 79) 127),(R Z3933 u115 115)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1496 u89 89) u125 125),Z2793,(R Z4061 u91 91)⟩,⟨(R u79 Z765 79),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u127 Z3298 127),(R u79 Z765 79)⟩,⟨(R (R Z988 u91 91) u115 115),Z2046,Z3665,(R (R Z988 u91 91) u115 115)⟩⟩,⟨⟨Z172,(R u32 Z1202 32),(R u57 Z2490 57),(R Z3997 u107 107)⟩,⟨Z521,(R u78 Z1546 78),Z2859,Z4095⟩,⟨(R u79 Z808 79),(R u101 (R Z1904 u69 69) 101),Z3355,(R u79 Z808 79)⟩,⟨Z1031,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3755,Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1073 85),Z2329,Z3872⟩,⟨(R u79 Z344 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4025⟩,⟨Z600,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),(R Z4134 u115 115)⟩,⟨Z900,(R u37 Z1960 37),Z3501,Z900⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1110 85),(R u106 (R u78 Z2374 78) 106),Z3916⟩,⟨(R u65 Z437 65),Z1434,Z2765,Z4045⟩,⟨(R u78 Z706 78),Z1771,Z3199,Z4158⟩,⟨Z936,Z2020,Z3613,Z936⟩⟩,⟨⟨Z150,Z1182,Z2444,Z3938⟩,⟨(R u106 (R u78 Z498 78) 106),Z1507,Z2802,(R Z4083 u107 107)⟩,⟨(R u79 Z774 79),(R u37 Z1875 37),Z3318,(R u79 Z774 79)⟩,⟨Z995,Z2053,Z3689,Z995⟩⟩,⟨⟨Z179,Z1218,Z2560,Z4002⟩,⟨(R Z533 u15 15),(R u32 Z1558 32),Z2875,(R (R Z4104 u100 100) u107 107)⟩,⟨(R u78 Z816 78),(R u37 Z1908 37),Z3415,(R u78 Z816 78)⟩,⟨Z1037,Z2185,Z3810,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1044 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3817⟩,⟨Z285,(R Z1230 u96 96),Z2579,Z4008⟩,⟨(R (R Z562 u91 91) u107 107),(R u32 Z1609 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4109 u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z3425,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1080 21),(R u106 Z2356 106),Z3901⟩,⟨Z386,(R (R Z1337 u89 89) u122 122),(R (R (R Z2697 u100 100) u115 115) u124 124),Z4030⟩,⟨Z612,Z1728,(R Z3129 u63 63),(R Z4141 u115 115)⟩,⟨Z908,(R u101 Z1985 101),Z3521,Z908⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),(R (R Z2408 u15 15) u63 63),(R Z3924 u91 91)⟩,⟨(R (R Z481 u14 14) u42 42),(R u21 Z1452 21),Z2771,(R (R Z4053 u91 91) u100 100)⟩,⟨(R u78 Z718 78),Z1785,(R (R Z3207 u122 122) u125 125),(R u78 Z718 78)⟩,⟨Z946,Z2028,Z3641,Z946⟩⟩,⟨⟨Z158,(R u32 Z1193 32),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3985 u91 91)⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1525 u14 14),(R Z2830 u63 63),Z4088⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z3325,Z795⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3745,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 (R Z1059 u5 5) 21),(R u37 Z2278 37),Z3824⟩,⟨(R u78 Z290 78),(R u57 Z1245 57),(R (R Z2592 u113 113) u122 122),Z4014⟩,⟨Z570,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2908,(R Z4125 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),Z3470,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1085 21),(R u106 Z2366 106),(R Z3906 u100 100)⟩,⟨Z403,Z1352,(R u37 (R u21 Z2716 21) 37),Z4037⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1737 u42 42),Z3168,Z4146⟩,⟨Z923,(R u101 Z1999 101),Z3546,Z923⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1144 21),(R u79 Z2417 79),(R Z3930 u107 107)⟩,⟨(R u78 Z486 78),(R u85 Z1475 85),Z2790,(R (R Z4058 u91 91) u115 115)⟩,⟨(R u78 Z723 78),Z1822,(R u127 (R Z3261 u125 125) 127),(R u78 Z723 78)⟩,⟨Z959,Z2034,Z3651,Z959⟩⟩,⟨⟨Z162,(R u32 Z1199 32),Z2485,Z3991⟩,⟨Z515,(R u78 Z1543 78),Z2842,Z4092⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1894 101),Z3351,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1026,(R u106 Z2161 106),Z3752,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1065 85),(R u37 Z2290 37),Z3868⟩,⟨(R u79 Z334 79),Z1296,Z2613,Z4021⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),(R Z4129 u107 107)⟩,⟨Z897,Z1957,Z3495,Z897⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),(R u78 Z2371 78),(R Z3911 u115 115)⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 (R u85 Z2742 85) 101),Z4042⟩,⟨(R u78 Z700 78),(R Z1761 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4152 u115 115)⟩,⟨Z929,Z2016,Z3608,Z929⟩⟩,⟨⟨Z141,(R u85 Z1169 85),Z2435,Z3934⟩,⟨(R u106 Z495 106),Z1500,Z2794,(R Z4063 u91 91)⟩,⟨(R u79 Z771 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3304,(R u79 Z771 79)⟩,⟨Z989,Z2047,Z3666,Z989⟩⟩,⟨⟨Z173,Z1205,Z2511,(R Z3998 u107 107)⟩,⟨Z522,(R Z1548 u96 96),Z2862,Z4096⟩,⟨(R u79 Z810 79),Z1905,Z3357,(R u79 Z810 79)⟩,⟨Z1033,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3756,Z1033⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R Z1075 u69 69) 85),Z2332,Z3895⟩,⟨(R u79 Z346 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4026⟩,⟨Z601,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4135⟩,⟨Z901,(R u37 Z1961 37),Z3505,Z901⟩⟩,⟨⟨Z87,(R u85 Z1111 85),Z2382,Z3920⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1442 u91 91) u96 96) u124 124),Z2766,Z4046⟩,⟨(R u78 Z707 78),Z1773,Z3200,Z4159⟩,⟨Z941,Z2022,Z3632,Z941⟩⟩,⟨⟨Z151,(R u32 Z1187 32),Z2450,Z3981⟩,⟨Z499,(R u32 Z1511 32),Z2803,(R Z4084 u107 107)⟩,⟨(R u79 Z775 79),(R u37 Z1876 37),Z3319,(R u79 Z775 79)⟩,⟨Z1001,Z2057,Z3694,Z1001⟩⟩,⟨⟨Z181,Z1220,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4003 u115 115)⟩,⟨(R Z534 u15 15),(R (R Z1579 u15 15) u63 63),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4105 u100 100)⟩,⟨(R u78 Z818 78),(R u37 Z1910 37),Z3417,(R u78 Z818 78)⟩,⟨Z1038,Z2188,Z3811,Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
