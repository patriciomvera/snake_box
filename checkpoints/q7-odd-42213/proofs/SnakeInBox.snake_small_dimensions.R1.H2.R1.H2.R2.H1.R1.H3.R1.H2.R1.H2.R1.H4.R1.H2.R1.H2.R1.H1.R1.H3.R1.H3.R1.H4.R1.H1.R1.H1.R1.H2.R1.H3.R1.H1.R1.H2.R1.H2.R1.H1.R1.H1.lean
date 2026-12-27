import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 3557187603) (lf 1008928926708908190) (lf 3457381)) (node (lf 1812111379) (lf 35738221977645) (lf 8389501005) (lf 100066161770526)) (node (lf 87421577519247) (lf 14430101703) (lf 140754200363192) (lf 87421577519247)) (node (lf 101716168319113) (lf 15101206733) (lf 3227943) (lf 101716168319113))) (node (node (lf 11074183301) (lf 101716973625493) (lf 1859683) (lf 3482023)) (node (lf 10537312389) (lf 106115557138589) (lf 13503521126143398363182) (lf 131954281152576)) (node (lf 123708011454621) (lf 127556637982856) (lf 14020088513050675216444) (lf 123708011454621)) (node (lf 11879686309) (lf 1720468) (lf 3391797) (lf 11879686309))) (node (node (lf 11208417415) (lf 855785096552530086) (lf 1071984270166999238) (lf 3416479)) (node (lf 100615985488007) (lf 106115691307167) (lf 9445818464107210014928) (lf 100615985488007)) (node (lf 98967590576260) (lf 7315628109) (lf 141304224555201) (lf 98967590576260)) (node (lf 11879702695) (lf 23086432342) (lf 3473729) (lf 11879702695))) (node (node (lf 95118293049477) (lf 1116998273120780468) (lf 13282196226605860044840) (lf 1474612)) (node (lf 51129237069845) (lf 141300197728433) (lf 2056371) (lf 51129237069845)) (node (lf 127004935774343) (lf 16040714439) (lf 3416479) (lf 127004935774343)) (node (lf 62126769446929) (lf 6510338139) (lf 3211601) (lf 62126769446929)))) (node (node (node (lf 9798992004) (lf 12550840499) (lf 53332690051153) (lf 3457383)) (node (lf 12013707411) (lf 68723839311901) (lf 139104396091565) (lf 126455112319016)) (node (lf 53328528793629) (lf 15503777927) (lf 8389615675) (lf 53328528793629)) (node (lf 8560118005452542083208) (lf 15101206673) (lf 3424553) (lf 8560118005452542083208))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 13134604257418583752772) (lf 3252619)) (node (lf 1237015) (lf 139101174472861) (lf 131407143362735) (lf 138552827412566)) (node (lf 1351717) (lf 745551) (lf 140754468946108) (lf 1351717)) (node (lf 12684992677) (lf 1761367) (lf 3359031) (lf 12684992677))) (node (node (lf 1122313) (lf 855784546461073558) (lf 1071983720075411622) (lf 3539325)) (node (lf 819742003734659206) (lf 864796144299262110) (lf 9445818463007429755056) (lf 819742003734659206)) (node (lf 56628540153895) (lf 13758931085) (lf 141303419248833) (lf 56628540153895)) (node (lf 16040452263) (lf 16846151899) (lf 3178821) (lf 16040452263))) (node (node (lf 87420906365063) (lf 11585104750433446281242) (lf 16712016103) (lf 1835104)) (node (lf 51131384569877) (lf 9445602264933595480224) (lf 137454121795762) (lf 51131384569877)) (node (lf 819750800968704134) (lf 62128917192783) (lf 3383707) (lf 819750800968704134)) (node (lf 132503030849705) (lf 6376087639) (lf 3227993) (lf 132503030849705)))) (node (node (node (lf 2483200005) (lf 837769598330101906) (lf 6510321697) (lf 3342701)) (node (lf 1220629) (lf 68723570745373) (lf 1957999) (lf 117659958689846)) (node (lf 53330676293661) (lf 127008023044231) (lf 16980599003) (lf 53330676293661)) (node (lf 1532077) (lf 5839151123) (lf 3195179) (lf 1532077))) (node (node (lf 2617434119) (lf 170427993702422) (lf 13134604257418583506980) (lf 3449251)) (node (lf 30238650327047) (lf 139100905906333) (lf 62129856946225) (lf 131956831289446)) (node (lf 3557105701) (lf 1794255) (lf 25636585582) (lf 3557105701)) (node (lf 15906218125) (lf 52232641470535) (lf 3506487) (lf 15906218125))) (node (node (lf 9731907717) (lf 106115288719529) (lf 7047274537) (lf 3441023)) (node (lf 1269787) (lf 1441187618913386528) (lf 1007699) (lf 1269787)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 3187075) (lf 10846928735012546469894)) (node (lf 35737416622121) (lf 53332555816989) (lf 3211591) (lf 35737416622121))) (node (node (lf 82209907429036952849072140) (lf 9224227824150620029082) (lf 136905372803241) (lf 2064508)) (node (lf 846764701413228684) (lf 178125984538628) (lf 1024117) (lf 846764701413228684)) (node (lf 26940786663461) (lf 12396716473473078771788) (lf 3178773) (lf 26940786663461)) (node (lf 132504104607917) (lf 105784551419033653416149022) (lf 3211615) (lf 132504104607917)))) (node (node (node (lf 11074084997) (lf 11363716799950764785684) (lf 140752589668512) (lf 3375473)) (node (lf 99516339626131) (lf 103916399665309) (lf 7584210991) (lf 136351656640566)) (node (lf 123705863954589) (lf 14027366537) (lf 2072701) (lf 123705863954589)) (node (lf 4094042157) (lf 1728659) (lf 3457327) (lf 4094042157))) (node (node (lf 11208302727) (lf 105015777091751) (lf 13208337187768711561254) (lf 3187075)) (node (lf 10256777031044682629126) (lf 106115691405495) (lf 13577312605488242360368) (lf 10256777031044682629126)) (node (lf 99517413531813) (lf 6241787981) (lf 141304224751841) (lf 99517413531813)) (node (lf 3154436111) (lf 122060220809366) (lf 3350935) (lf 3154436111))) (node (node (lf 9887797121270329483268) (lf 136902151184565) (lf 8121098345) (lf 100065222246416)) (node (lf 120407194837147) (lf 106115691389105) (lf 679987) (lf 120407194837147)) (node (lf 96218610196615) (lf 14966989007) (lf 3260675) (lf 96218610196615)) (node (lf 62126769446957) (lf 68725987057693) (lf 3195211) (lf 62126769446957))) (node (node (lf 7674638256168252850312) (lf 68723839311931) (lf 8389533805) (lf 126454307012636)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 206716307144808) (lf 10551960966121102983190)) (node (lf 10920940892388331929608) (lf 14027448465) (lf 3490077) (lf 10920940892388331929608)) (node (lf 8855301943827363070096) (lf 123710025162911) (lf 3514795) (lf 8855301943827363070096))))) (node (node (node (node (lf 1106053) (lf 3959873587) (lf 1004422578034032798) (lf 3539301)) (node (lf 5570207763) (lf 35738221977629) (lf 8389500973) (lf 105563719991326)) (node (lf 105014032031895) (lf 15503843527) (lf 2056315) (lf 105014032031895)) (node (lf 6789194545579406164104) (lf 16174948557) (lf 3309863) (lf 6789194545579406164104))) (node (node (lf 13221666949) (lf 846777897163571364) (lf 843875) (lf 3359091)) (node (lf 12147990677) (lf 139101174472885) (lf 132507192058063) (lf 136352327729216)) (node (lf 123708011454609) (lf 127557309087880) (lf 14020088513050138345532) (lf 123708011454609)) (node (lf 12685025453) (lf 14094467220) (lf 3424565) (lf 12685025453))) (node (node (lf 13355901063) (lf 855785096552530070) (lf 1071984270166999206) (lf 3441021)) (node (lf 118208171532423) (lf 105015911309471) (lf 9445818464107210014896) (lf 118208171532423)) (node (lf 1368103) (lf 14027432133) (lf 141303956250849) (lf 1368103)) (node (lf 12819243183) (lf 1794139) (lf 3506497) (lf 12819243183))) (node (node (lf 112710479093893) (lf 1116998273120780456) (lf 136905372803303) (lf 1490998)) (node (lf 51129505521685) (lf 7121298999747529801888) (lf 1859795) (lf 51129505521685)) (node (lf 127005875364007) (lf 16040845519) (lf 3449251) (lf 127005875364007)) (node (lf 91882494582086001678942224) (lf 6510338135) (lf 3359063) (lf 91882494582086001678942224)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 53332690051105) (lf 3539303)) (node (lf 14161191059) (lf 33538661785629) (lf 139104127393965) (lf 131952670539816)) (node (lf 35736342749201) (lf 127008023109831) (lf 1007707) (lf 35736342749201)) (node (lf 8560118009301034123400) (lf 16174948497) (lf 3457321) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 13134604257418583752740) (lf 3375481)) (node (lf 30238650327059) (lf 103915996946589) (lf 131957436039342) (lf 126458870415456)) (node (lf 29140078370853) (lf 181425459019852) (lf 139105000063164) (lf 29140078370853)) (node (lf 11611185293) (lf 6376054855) (lf 3408183) (lf 11611185293))) (node (node (lf 92918464454791) (lf 106115288719541) (lf 1908841) (lf 3359103)) (node (lf 963857191810515078) (lf 1581121) (lf 1007733) (lf 963857191810515078)) (node (lf 56627600613383) (lf 15906480269) (lf 1157563659344281824) (lf 56627600613383)) (node (lf 16040583343) (lf 14967070875) (lf 3227973) (lf 16040583343))) (node (node (lf 96217938927759) (lf 12819341499) (lf 136904835915945) (lf 1884262)) (node (lf 85837127663781805736280076) (lf 9445602264933327044768) (lf 8389599349) (lf 85837127663781805736280076)) (node (lf 1035927981531660455) (lf 62128917192781) (lf 3178765) (lf 1035927981531660455)) (node (lf 132504104607919) (lf 6376087583) (lf 3277145) (lf 132504104607919)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 12986944728738600452128) (lf 3211631)) (node (lf 29139004465171) (lf 106115557187765) (lf 7584211047) (lf 123157516910646)) (node (lf 53330676293649) (lf 1035945575865442438) (lf 16980598971) (lf 53330676293649)) (node (lf 1532079) (lf 6107586579) (lf 3244331) (lf 1532079))) (node (node (lf 4764917767) (lf 1396146124410372118) (lf 1892455) (lf 3473785)) (node (lf 47830836371463) (lf 9298023808194401697964) (lf 62129856913457) (lf 136354877866086)) (node (lf 3557138469) (lf 14631420108) (lf 25636585566) (lf 3557138469)) (node (lf 1433647) (lf 52232641372183) (lf 3522871) (lf 1433647))) (node (node (lf 11342520453) (lf 136902151184567) (lf 66528037642343) (lf 3473791)) (node (lf 10404369013426366930962) (lf 175926222913568) (lf 1007667) (lf 10404369013426366930962)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 3195139) (lf 10847144907794660253702)) (node (lf 35737416622097) (lf 68725718605853) (lf 3227975) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 16175145129) (lf 86871887822876)) (node (lf 846764701413179532) (lf 1679557) (lf 8389566517) (lf 846764701413179532)) (node (lf 57727649128457) (lf 12396644407632502292496) (lf 3211543) (lf 57727649128457)) (node (lf 132504104607913) (lf 123710025195735) (lf 3318163) (lf 132504104607913)))) (node (node (node (lf 13221568645) (lf 11363716796102272647188) (lf 1153045214564843680) (lf 3408241)) (node (lf 10537312403) (lf 139100906021045) (lf 7449927759) (lf 117660629778496)) (node (lf 123705863954577) (lf 15637979273) (lf 68726792364093) (lf 123705863954577)) (node (lf 7315267629) (lf 14698602707) (lf 3211569) (lf 7315267629))) (node (node (lf 13355786375) (lf 105015777091735) (lf 128108608413863) (lf 3219847)) (node (lf 100615985488019) (lf 106115691405471) (lf 13577312604388730732592) (lf 100615985488019)) (node (lf 95119098552453) (lf 7315529805) (lf 141304224751809) (lf 95119098552453)) (node (lf 7449468967) (lf 118211594469526) (lf 3375425) (lf 7449468967))) (node (node (lf 86321394720901) (lf 136901614280873) (lf 7584161833) (lf 1277980)) (node (lf 1286173) (lf 141300197744825) (lf 13651140117477859147826) (lf 1286173)) (node (lf 127005338443943) (lf 16040730831) (lf 3293443) (lf 127005338443943)) (node (lf 35737416572945) (lf 68725718491165) (lf 3244363) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 33539064504349) (lf 7584194637) (lf 131951865233436)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 17181909224) (lf 10551960966121102983182)) (node (lf 10920940892388331913224) (lf 132506252353743) (lf 3359007) (lf 10920940892388331913224)) (node (lf 1466419) (lf 123710025097375) (lf 3375461) (lf 1466419))))) (node (node (node (node (lf 1204357) (lf 3691405331) (lf 1843297) (lf 3359079)) (node (lf 10134659219) (lf 68723839311925) (lf 13429788193594314162220) (lf 131951999451166)) (node (lf 1318945) (lf 15503909063) (lf 1024123) (lf 1318945)) (node (lf 8560118009301034123428) (lf 14027432081) (lf 3375401) (lf 8560118009301034123428))) (node (node (lf 13221798021) (lf 846777897163571348) (lf 1884387) (lf 3391859)) (node (lf 12147925125) (lf 106115557073053) (lf 132507192058031) (lf 138551351017536)) (node (lf 864779649745649808) (lf 127557309071496) (lf 14020088509751603462204) (lf 864779649745649808)) (node (lf 11879686285) (lf 14094467220) (lf 3473717) (lf 11879686285))) (node (node (lf 13356032135) (lf 828762948696850582) (lf 1044962122311188646) (lf 3473789)) (node (lf 118209782210711) (lf 105015642808479) (lf 8892402629997261095088) (lf 118209782210711)) (node (lf 30239724216359) (lf 15906513101) (lf 141303956250817) (lf 30239724216359)) (node (lf 16040468655) (lf 6376104027) (lf 3522881) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 1116998273120764072) (lf 16175145191) (lf 1572928)) (node (lf 51131384602653) (lf 9445602264933595545776) (lf 1859763) (lf 51131384602653)) (node (lf 127005338427527) (lf 14966972559) (lf 3514795) (lf 127005338427527)) (node (lf 106114751783081) (lf 6510338127) (lf 3490135) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 12550856883) (lf 6510338081) (lf 3178857)) (node (lf 10403111059) (lf 68723570810925) (lf 131957301805228) (lf 131953475846196)) (node (lf 53330676293663) (lf 118211393151111) (lf 1007675) (lf 53330676293663)) (node (lf 163831125229612) (lf 132506252353681) (lf 3522857) (lf 163831125229612))) (node (node (lf 1543626759) (lf 1499191) (lf 13134604255219157598244) (lf 3408249)) (node (lf 47830836371475) (lf 139100905971885) (lf 131407076245678) (lf 136354475212896)) (node (lf 3020234789) (lf 1695949) (lf 140754468831420) (lf 3020234789)) (node (lf 15906218149) (lf 6376054807) (lf 3424567) (lf 15906218149))) (node (node (lf 9731907719) (lf 101717107974313) (lf 7584161895) (lf 3383707)) (node (lf 963870386419851410) (lf 175926223011888) (lf 958515) (lf 963870386419851410)) (node (lf 56628540203047) (lf 6376005711) (lf 1157563658807279808) (lf 56628540203047)) (node (lf 8781505959783715618958) (lf 1126021967331868826) (lf 3293509) (lf 8781505959783715618958))) (node (node (lf 96217938911367) (lf 12685107355) (lf 15638257833) (lf 1966192)) (node (lf 720662262378037388) (lf 9445602263833815416992) (lf 991349) (lf 720662262378037388)) (node (lf 1035923583082487942) (lf 53331750395921) (lf 3244303) (lf 1035923583082487942)) (node (lf 106114751766697) (lf 6376054863) (lf 3178845) (lf 106114751766697)))) (node (node (node (lf 4630814725) (lf 11363464594523139899412) (lf 140752589668560) (lf 3285391)) (node (lf 29139004465157) (lf 106115557187741) (lf 62129856897103) (lf 126456051843126)) (node (lf 88521357631633) (lf 14027382981) (lf 16846119099) (lf 88521357631633)) (node (lf 12483674284) (lf 1761491) (lf 3309867) (lf 12483674284))) (node (node (lf 4765048839) (lf 170427993604118) (lf 13208364209916567371846) (lf 3506553)) (node (lf 47832447049751) (lf 9298023808194401632412) (lf 13577312605488510992464) (lf 138553901154406)) (node (lf 3557072901) (lf 1679437) (lf 25636487262) (lf 3557072901)) (node (lf 3288719399) (lf 12617996332616565440534) (lf 3391803) (lf 3288719399))) (node (node (lf 11342585993) (lf 136901614297257) (lf 62129454243881) (lf 3539327)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 811091) (lf 87421711769747)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 3227907) (lf 10847144912193109417990)) (node (lf 62126769446959) (lf 68725987057741) (lf 3293511) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 35738222026805) (lf 16712016041) (lf 100066027552796)) (node (lf 1302559) (lf 1613957) (lf 958517) (lf 1302559)) (node (lf 10920940892388331929636) (lf 15101206735) (lf 3277079) (lf 10920940892388331929636)) (node (lf 132503030800529) (lf 123710025195679) (lf 3375457) (lf 132503030800529)))) (node (node (node (lf 11074117765) (lf 11363716799950764670996) (lf 1153045214564843680) (lf 3441009)) (node (lf 12147925139) (lf 139100906021021) (lf 7449927727) (lf 123158187999296)) (node (lf 123708011454623) (lf 127557309087940) (lf 14020088513050675347548) (lf 123708011454623)) (node (lf 4094009381) (lf 14430134419) (lf 3326257) (lf 4094009381))) (node (node (lf 10134610055) (lf 101717107859607) (lf 127008828350631) (lf 3375485)) (node (lf 118208171532435) (lf 106115691372719) (lf 141303419363537) (lf 118208171532435)) (node (lf 99517145063557) (lf 6241755205) (lf 141304224686305) (lf 99517145063557)) (node (lf 7449468943) (lf 122060220711062) (lf 3408193) (lf 7449468943))) (node (node (lf 95118293082253) (lf 136902151184553) (lf 8121032745) (lf 1294366)) (node (lf 18143888236565) (lf 106115557171361) (lf 2056419) (lf 18143888236565)) (node (lf 100616656707719) (lf 14027448463) (lf 3326211) (lf 100616656707719)) (node (lf 62126769446953) (lf 12839366271999406604316) (lf 3293515) (lf 62126769446953))) (node (node (lf 1204243) (lf 68723570860085) (lf 7584194605) (lf 136349911810076)) (node (lf 10551960966121102950414) (lf 1468220762757849094) (lf 17181909176) (lf 10551960966121102950414)) (node (lf 101716705222823) (lf 123709085573265) (lf 3227941) (lf 101716705222823)) (node (lf 3691421747) (lf 122610245099679) (lf 3391845) (lf 3691421747))))) (node (node (node (node (lf 1204359) (lf 12282405043) (lf 6510338141) (lf 3424615)) (node (lf 10403094675) (lf 68723839311917) (lf 139104396091597) (lf 136350046027806)) (node (lf 35736342749213) (lf 14430036103) (lf 8389615707) (lf 35736342749213)) (node (lf 8560081976655523119240) (lf 16175079633) (lf 3408169) (lf 8560081976655523119240))) (node (node (lf 1105927) (lf 828761849185206420) (lf 7315726373) (lf 3539315)) (node (lf 810733704834072708) (lf 139101174472877) (lf 132507191861423) (lf 123159664394326)) (node (lf 1008894837821505680) (lf 647245) (lf 140754468946156) (lf 1008894837821505680)) (node (lf 15906250925) (lf 1605780) (lf 3522869) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 855785096552431766) (lf 1071984270166769830) (lf 3506557)) (node (lf 118209782145159) (lf 864796144299327662) (lf 9445818464106941382832) (lf 118209782145159)) (node (lf 56628003282983) (lf 15906480325) (lf 141303956119745) (lf 56628003282983)) (node (lf 12819226791) (lf 14967070931) (lf 3547567) (lf 12819226791))) (node (node (lf 9961593105863934074886) (lf 1531963) (lf 132506789404841) (lf 1753174)) (node (lf 51129237020685) (lf 9445602264933595545760) (lf 1728691) (lf 51129237020685)) (node (lf 127005875298439) (lf 1712209) (lf 3547567) (lf 127005875298439)) (node (lf 97318524493969) (lf 6510338079) (lf 3178841) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 6510321745) (lf 3260777)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 138554371571884) (lf 105565330604086)) (node (lf 35736342732817) (lf 127007486173319) (lf 8255135803) (lf 35736342732817)) (node (lf 1433773) (lf 1728595) (lf 3162411) (lf 1433773))) (node (node (lf 4764852231) (lf 170427993702438) (lf 13134604257418180853796) (lf 3424633)) (node (lf 47832446984211) (lf 139100905971869) (lf 1974385) (lf 138553498501216)) (node (lf 29139809902597) (lf 1794253) (lf 210014909087838) (lf 29139809902597)) (node (lf 15906349229) (lf 5839052823) (lf 3473719) (lf 15906349229))) (node (node (lf 11342520455) (lf 136901614297269) (lf 8121032807) (lf 3408255)) (node (lf 963870386419851398) (lf 175926223011872) (lf 1007715) (lf 963870386419851398)) (node (lf 56628540137479) (lf 7449747535) (lf 3162371) (lf 56628540137479)) (node (lf 1450033) (lf 68725987057755) (lf 3342661) (lf 1450033))) (node (node (lf 927828394321764486) (lf 16845889723) (lf 16712081641) (lf 2031736)) (node (lf 846764701413228692) (lf 1613893) (lf 8121131061) (lf 846764701413228692)) (node (lf 1384489) (lf 62128917192721) (lf 3457297) (lf 1384489)) (node (lf 97318390276241) (lf 6376054815) (lf 3342685) (lf 97318390276241)))) (node (node (node (lf 10000343173) (lf 11363716799950764785700) (lf 123709957996704) (lf 3342703)) (node (lf 1243008891726479364) (lf 139101174472891) (lf 7584211023) (lf 131953610063926)) (node (lf 106113677910173) (lf 15637995717) (lf 138555311210682) (lf 106113677910173)) (node (lf 1417261) (lf 1794259) (lf 3326251) (lf 1417261))) (node (node (lf 10134560903) (lf 101717107957927) (lf 13208364209916567371814) (lf 3539321)) (node (lf 47832446984199) (lf 9298023808193998979228) (lf 13577312605488510992432) (lf 138555109113976)) (node (lf 10773132750418941878276) (lf 5436448837) (lf 141304224751857) (lf 10773132750418941878276)) (node (lf 7449485359) (lf 122060220809414) (lf 3522875) (lf 7449485359))) (node (node (lf 756683911430455428) (lf 106115288703145) (lf 66527500754985) (lf 1179664)) (node (lf 102815008792731) (lf 106115691421857) (lf 811059) (lf 102815008792731)) (node (lf 100617059377319) (lf 7449731087) (lf 3252619) (lf 100617059377319)) (node (lf 35737416605737) (lf 53332555702301) (lf 3162443) (lf 35737416605737))) (node (node (lf 7674638247921714299016) (lf 35738222026781) (lf 1941613) (lf 105563585773596)) (node (lf 52229017165847) (lf 1630279) (lf 2039929) (lf 52229017165847)) (node (lf 10920940888539839889416) (lf 16174948559) (lf 3162395) (lf 10920940888539839889416)) (node (lf 8855301943827497287824) (lf 123710025162959) (lf 3490145) (lf 8855301943827497287824)))) (node (node (node (lf 13221601413) (lf 103916265447573) (lf 140752589553824) (lf 3457393)) (node (lf 99516339626117) (lf 106115557138605) (lf 7449731119) (lf 126456722931776)) (node (lf 123705863938193) (lf 114362498449544) (lf 14020088513050675347516) (lf 123705863938193)) (node (lf 7315365933) (lf 1720516) (lf 3375413) (lf 7315365933))) (node (node (lf 11208351879) (lf 105015642742935) (lf 131407143297191) (lf 3391869)) (node (lf 118209782145171) (lf 106115691372703) (lf 141303419347153) (lf 118209782145171)) (node (lf 94569275629700) (lf 7315497029) (lf 141304224686273) (lf 94569275629700)) (node (lf 11142328842871013425166) (lf 8120967255) (lf 3440961) (lf 11142328842871013425166))) (node (node (lf 112710479126669) (lf 864792845495992488) (lf 66528037642281) (lf 1376296)) (node (lf 51129505521691) (lf 106115557105825) (lf 2056403) (lf 51129505521691)) (node (lf 127005875314855) (lf 14966972615) (lf 3350935) (lf 127005875314855)) (node (lf 62125695639569) (lf 1826911) (lf 3342667) (lf 62125695639569))) (node (node (lf 1543675923) (lf 68723570860061) (lf 68727060930605) (lf 138548935098396)) (node (lf 88521357582479) (lf 1468229558850871302) (lf 16712007864) (lf 88521357582479)) (node (lf 101716168335497) (lf 132505178595473) (lf 3211559) (lf 101716168335497)) (node (lf 3959857203) (lf 122609976598687) (lf 3424613) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90a35cc107059d 0x141429946bb840e 0x1afe26885328d7b 0x186c2fec6410bf9) (w 0x178e32685e28d83 0x1af2361c64d0b51 0x190431f46c587ce 0x1b2627284428d8f)) (q (w 0x8c2365c4930a61 0x1b3e29986cd89a6 0xe84011809b0011 0x137c1d046d1873e) (w 0x8c236ac5270da7 0x1b6605a86d783fa 0x18f436dc64d0c95 0xfdc18083bc8dbb))) (q (q (w 0x1b8617a83a28dbf 0x1b1c30d46e3814a 0x1a72372c4b50a3a 0x1a92373c53b0a72) (w 0x1abe37386af0a8e 0xaee15d82c10329 0x18aa160c4230869 0x1a8a373c64b0c9a)) (q (w 0x1ab63568687023a 0x1762374c6410b79 0xe1c20a46eb8c76 0x192c32685f48ddb) (w 0x15a431184da8beb 0x1bbe23484fe8c47 0x11a378c6310b45 0x1b0c2cf46f3860e)))) (q (q (q (w 0x1bde23a85008deb 0x198c32f82510cc9 0x1bee0af84448df3 0x16822fbc5f90bed) (w 0xc141dd45f98dd2 0x199412e866e8dfb 0x95c33246ff8cbe 0xbcc1cf47018cbe)) (q (w 0x1c1618383bc8e07 0x16ea383c64d0b75 0x11bc28047098d86 0x15ce2b980b88e17) (w 0x8ba386c1ed0329 0xbcc1d341b98372 0x1c462d4822e8e1f 0x86a389c387083d))) (q (q (w 0x133410a471583fa 0x193430c4215843a 0x13fa38bc605043b 0x17cc2ee471988ea) (w 0x1c6e0c6832b0b2a 0x89238ec15d0489 0x22105c09d0416 0x7cc172471f813a)) (q (w 0x1c86183800885cb 0x14a2391c2a30a51 0x157c2cb472584e6 0x19043164597831a) (w 0xe541d047278b42 0x1cae26b842c8e53 0x17d620985f50d79 0x1cb619083430645))))) (q (q (q (q (w 0x14b2397c6410b41 0xc1c1dd4731890e 0x1cd622c866c8e67 0x192a39bc2af0449) (w 0x1ce616987078e0e 0x14b239dc5f905a9 0x18c4317473d88ee 0x13e43a0c5bf0e7f)) (q (w 0x18123a2c2d30e87 0x1d262fd87478c9a 0x9123a5c50b0a65 0x16540c6474d83f6) (w 0x87610e864a8b2b 0x5840c5464b8a62 0x1c1c365474f88da 0x1cde10387368ea3))) (q (q (w 0x1d4e23981f30315 0x190a384c709059d 0x18c432146f18de2 0x1bc637885208eab) (w 0x85238fc0a50e3d 0x1cee09881dd0e76 0x16842b085bd059d 0x14823acc2190eaf)) (q (w 0x841d3475b87b2 0xe5c38783328ebb 0xe9a3afc71f0742 0x2417987618142) (w 0x1b441cb83990666 0x1d962fc82188ec7 0xee23b3c3050ccd 0xf2428b4769872a)))) (q (q (q (w 0x1b0c31e476b8326 0xb3c20885208edb 0x16a432685bb0c7a 0x8ba3b7c505045e) (w 0x1db628285210eda 0x1dc6330824f0cc5 0x18fa384c709045d 0x1dce16786e98dd2)) (q (w 0x5d42d086410b0d 0x4c40ee845b042e 0x162431885be8eeb 0xa14279876e8b13) (w 0x1dbe31c858e8b7f 0x4404b818d0ae2 0x86410b811103b2 0x1dde0fe8709059a))) (q (q (w 0x1b4406b84e704e1 0x1ddc13982830cb6 0x126405780b50cba 0x1afc29a84cb076a) (w 0x16ec32885e50a66 0x15a42b185650b3e 0x8bc2d485ad0b62 0xbdc2a683e30a26)) (q (w 0xb2c0228143080a 0x16c6257826703fa 0x44c048876505a9 0x16c427d45e583c2) (w 0x14dc2df86708b63 0x56c0ca85b10cda 0x50c331825f03fa 0x1d9c21d84fb09fe)))))) (q (q (q (q (q (w 0xcca2d8c2130596 0xe5c2628657070a 0xb5436881cf03b6 0x11dc1ec84110cb6) (w 0x16f4321851f0a42 0x16842d185610ac6 0x158e29b86710a0a 0x85c2b187750cd9)) (q (w 0x241a387608b43 0xe5c1cc852b0666 0x19c432d85130da2 0x168e13982850506) (w 0x28432d81110e75 0x14dc33683a70122 0x1dbc2b545bf85e6 0x76c0eb8059031a))) (q (q (w 0x15e416a80eb03a2 0x3442b085650b7a 0x1484138863f0c8e 0x36c1ec8111056e) (w 0x196a02cc2670596 0x16fc33880590ec2 0x137c1cc80090016 0x2e17983350426)) (q (w 0x153402cc5630429 0x13a41d185130122 0x13ec20282f30016 0x168c27a81310596) (w 0xe5c28a84e88017 0x1684269800b0666 0x65409884f50b46 0x9540b182370cbe)))) (q (q (q (w 0x10fc02281430b62 0x10ec27f84fb087a 0x24402c400b8606 0x19c41d0854d09e6) (w 0x10141cb84e90a22 0x16609882cb09f6 0x158c088873b0cd9 0x24405082150cb6)) (q (w 0xe6400483a70262 0xccc27a82f3073e 0x5bc0b4823700b2 0x1660c784ff09f6) (w 0x195c1d385e50cd9 0xbcc19283850706 0x84404483a081a3 0x44438440eb89d2))) (q (q (w 0xccc1cb86d10cb6 0x198c0fe84f501a2 0x16432f817f02be 0xcca02cc4ff0286) (w 0x137c1cb852b0916 0xa0c338865b0da2 0x2c02c8273050a 0x10f421f843b008a)) (q (w 0x168c163400b8606 0xe5c36840598596 0x34408883330cb6 0x16ec27a8059059e) (w 0x8bc0bf85a90ad2 0x71c331825f03fa 0x50c109800b0472 0xc0c21d84ff008a))))) (q (q (q (q (w 0x1d7c330400b8596 0x2e18180450016 0xa3c1ec86f1042d 0x1d8c32d405989e6) (w 0x4c40fe850500b2 0x14ec33086630ce2 0x1bfc332825904a6 0x13fc27d83030016)) (q (w 0x2e21d804509ee 0x184a02cc10d0cb9 0x1284068c32b0dd6 0x75e094817482ff) (w 0x16b211bc10d05a5 0x8bc11cc6510c62 0x18a42aa42678a66 0x65215bc0010b26))) (q (q (w 0x85a14dc29b055a 0x81c11342c783fa 0xe1606c83cc866b 0x65221dc1fd045d) (w 0x157214ec29d0562 0x6a40ca42b18abe 0x1aec11382250586 0x140c299443d840e)) (q (w 0x122e0988174887f 0x8340ca451588b6 0x157e28884e88abb 0x99a2b0c5050a41) (w 0x1a5a2b1c50507ce 0x1dcc290456588f2 0x131c0d384c08ad7 0x5a22bcc4c1091e)))) (q (q (q (w 0x147a0bec1c102fa 0x12c428f45a18dd2 0xbac15282ba8b47 0x22d6c11705da) (w 0x1c422aac5570aaa 0xcfc28e45578ad2 0x15762ae82428ad3 0x81c11145b182c6)) (q (w 0x83413784e88b7f 0x16c60b181950b62 0x16ca2c6c5670b19 0x159c2d345b38ace) (w 0xade15b818c8acf 0x63219ac24f0669 0x135c11745938b26 0x184e26784288bcb))) (q (q (w 0x6522edc5db0655 0xa640ca463f8526 0x188430f42998556 0x14560ee85148557) (w 0x16fa30fc1a90449 0x93c35d4647849e 0x1bc626985328dd3 0x153c0004711845e)) (q (w 0x18842c5454f8aa2 0x83610682708aa3 0x13fa138c0910741 0x13342b5458b84b6) (w 0x15da3afc5050e12 0x83c27445778c72 0x35404747618732 0xe64107808f8136))))))) (q (q (q (q (q (q (w 0x1d8e326858481ab 0x14723abc757042d 0xa3428f476588f2 0x1bac2f8447f88fe) (w 0x9b415945f18656 0xace14f863e84db 0x12da31fc1a90569 0x862375c52f043a)) (q (w 0xfe43b446f58dea 0x1dbe17783a687f3 0x17ea3bac3950745 0x16a621485a90c9a) (w 0x10aa3bbc3ef0a65 0x1dee10d877989ae 0x171c31885a70bfe 0x12da2d3c6490c86))) (q (q (w 0x124c297464b8c96 0x1dfe10e84b88efb 0x13f23c0c6310ca1 0x64416447838a8e) (w 0x1d542ff4785831e 0xeda3c4c51f0f0f 0xeea3c5c39b07e6 0xeea3c6c0bf073a)) (q (w 0xa940ca478f872a 0x4fc1114295852a 0x912152c1910412 0x12aa3c8c043008a) (w 0x127438d479386c2 0x18c430e47958936 0x11e421b8607096e 0x1af230ec4230926)))) (q (q (q (w 0x1b0425b479787de 0x1e6626784348d83 0x17fa3cdc381083d 0x1e0430345ff8c62) (w 0xbb40f882ba8f03 0x1884304479d85ce 0x18163b186048c13 0x18023b1c4790a3d)) (q (w 0x9ac31f46018c42 0x18ba31fc227044a 0x1d56290862f8eaa 0x1e7e21182f70871) (w 0x1e8600b80190455 0x23d1c03b0889 0x59c12242b18562 0x1e9e03480788f4b))) (q (q (w 0xad23d4c26b0591 0x72412042b58326 0x1aec0e382448f57 0x1c1c29a47ad840e) (w 0xb4624982d10f5f 0x1ea23d8c423086d 0x89a35dc6bb0f5a 0x774168461f8c3e)) (q (w 0x1ece24984b68f53 0x10e22e2c5c70b89 0x10f435d47b58846 0x10f610382250f5a) (w 0x1aee32b81df0cd9 0x1ede1c384650645 0xfe01c803f00e5 0x33606780070199))))) (q (q (q (q (w 0x33e08e82bb05d5 0x181a3dcc0410481 0xa5c0ca46078c62 0x124422442a7854e) (w 0x1ede18487b68c63 0x1eee35a82890cf1 0xbb239cc7390f2d 0x4fa14fc29f03e2)) (q (w 0x1c2a00ec01d0356 0x13bc38a470b8a86 0x1d3e027874e8e2b 0x169a3dec2550e31) (w 0x113430e45a789ea 0x156e2ad80008c3b 0x22a9c5530001 0x163c0c640018ab2))) (q (q (w 0x6362c8818c8ab3 0x9a20dfc599037d 0x16dc134458f8b6a 0x16462eb832a84d3) (w 0xcaa2ccc5d90655 0x177c19545b58bba 0x16de31284da8657 0x15ea26dc62709b5)) (q (w 0x19042c7457b8c9a 0x16de32085b68b1f 0x6fa2b7c6210add 0x171c13441bf8c42) (w 0x156631c855884d3 0x154a2c8c6390b21 0x18ec0c645538c76 0x166631d8598831b)))) (q (q (q (w 0x16022bec6290af9 0x18a42e545818c52 0x172e31485d28b8f 0x183a2e9c6290bd1) (w 0x185400045d78c2a 0x17362f985cc8003 0x156a2eac5f30ba9 0x17cc2da455b8be6)) (q (w 0x16762dc859c8b6b 0x10c22dcc1310ef5 0x1cac10b45d98262 0xbd400445dd8262) (w 0xe9c2f4c3990bbf 0x7fc15b45f38742 0x17f42ee460f8402 0x85a2eec4f50e5e))) (q (q (w 0x190c2b385ff0ef2 0x116c23c851f0c92 0x8c230ac4f30262 0x13c43b14621816a) (w 0x19542d982308c4b 0x189e05a81fd0f2e 0x18a624681af0a51 0xe841d3834709be)) (q (w 0x1c9c10c46398daa 0xe8a31dc1fd09f2 0x1d04167464185de 0x7843a2464d89f2) (w 0x1c9e3a186b88dab 0x1ac2395c13d044d 0x149a3a0c44f08b2 0x1bd436c46298c52)))))) (q (q (q (q (q (w 0x180421546f583fa 0x185410b84cf0b4a 0x11e409884f508b6 0xbae15e82ea8e87) (w 0x19023b1c4e10a51 0x134c3a14779872a 0x143429946158c2a 0x1dee23b85268e87)) (q (w 0x8243dfc0210445 0x133c28e42a5854a 0x13c42fe86c70856 0x1f0e282851c8f83) (w 0x4fa3e2c1ad0919 0x88c1128021035a 0x1f1e296852909c2 0x82610482a50449))) (q (q (w 0xcaa152c3e10e95 0x14aa1b4c36906d6 0x5243d8474b89c2 0x1f2e28185288f93) (w 0x14441fe839b0709 0x81610282308f9b 0x14a22dfc24b0b7d 0x68409f47cf8a26)) (q (w 0x1961a480648343 0x14d21a4c1490871 0x28c1d047d187ce 0xffc1fe83328fa7) (w 0xc041ff83b68fab 0x108c24984348faf 0x1f6e269822e8fb3 0x1f7602d805100f5)))) (q (q (q (w 0x1ca3d3c04d0f4d 0x1c123efc06900ba 0x1b6c36747058186 0x1f8e23c84288fc3) (w 0x1f4a3f2c5050c49 0x30c39947e7872a 0x1fa628485208e67 0x11e43e147eb84fe)) (q (w 0x6dc29847ed89e2 0x8a410382628fdf 0xc141db47f18456 0x12160cd84848fe7) (w 0x1fd617882b10b9d 0x135c21c47f78026 0x1fa613c87e88ff3 0x1ec2019c0330871))) (q (q (w 0x18ca3fdc1b7036a 0xc401946018c02 0x1ff619b82f08067 0x10c23ffc4230851) (w 0x8a2400c33d0682 0x165c30847638ec6 0x184c28f4485890a 0x200e13c82ce8c23)) (q (w 0xef2402c01102ed 0x14ca403c2f707be 0x1434298480987ca 0x185e30b84a09017) (w 0x203625281630885 0x1626169858902f1 0xeea407c307076d 0xe82408c307018e))))) (q (q (q (q (w 0x17141674813813a 0x205e3a1871a902b 0x14aa40cc7af05a5 0x1e0429a481b8a26) (w 0x1f8636187e0903b 0x137c1cf481f8b76 0x208e36d85329043 0xcdc28e87870851)) (q (w 0x10e2412c4f10902 0x108c22887c906a6 0xbcc1d148278292 0x1fce1ca87f29053) (w 0xef2415c4910a5d 0xc8a416c0a905ee 0x1dcc2b0482f860a 0x20c623184fe8ee7))) (q (q (w 0xee41db80430191 0xf64144856a8087 0x15ae2d082ce8193 0xf861f283e10bb5) (w 0x16862518303088d 0x1c422abc5570b09 0x24439447118db6 0x16260a185889067)) (q (w 0x7c60f881eb0329 0x8c241ac3010665 0x1b8a41bc5bb0d86 0x141c28e4839872a) (w 0x11040e481689077 0xe2c19141c9888a 0xf9c40c483d809a 0x1efe3df8224907f)))) (q (q (q (w 0xb4a420c7030c51 0x12da3a8c5050ea2 0xaac21587b102e2 0x28c14c82249087) (w 0x211e29b84fa908b 0x12aa424c53b09f9 0x74c169484b86b6 0x213601a82fc83a7)) (q (w 0x147a427c14f0465 0x9bc28b4851850a 0x145e05b815284df 0x1072429c36d0825) (w 0x193a20ec3fb06ea 0x141437548558b6e 0x14e427e46eb8926 0xd7e1af831290af))) (q (q (w 0x192e23c85050c95 0x1e8a42cc53d0a4d 0x18c429a47a38072 0x216e1ca88108c63) (w 0x14d242ec4590d15 0x9409f485f8926 0x1b26364824090c3 0x2e220800b0885)) (q (w 0x1ae03581c100e5 0xe9a039c1cb0f55 0x1ee437447ab90c2 0x1040b647b9840e) (w 0x108c27887e290c3 0x218e182831c8fc7 0x1df410ec21d0969 0xe541cf48658926)))))))) (q (q (q (q (q (q (q (w 0x21a63d5822690cf 0x14c2435c3870991 0x31c3c7486d8f02 0x108c226842a90df) (w 0x21ce17a839e90e3 0x14c243ac2850c29 0xe9a2d1c2cd0b46 0x10a243bc0a105ea)) (q (w 0x105a43cc4f90c02 0x110243dc11f0712 0xa242b0487d8606 0x220631684f890ff) (w 0x14a2441c2a90a59 0xe5443948858552 0x22262b38602910f 0x13ea445c3010775))) (q (q (w 0x20dc167488d88d2 0x223e0ed82d2906f 0x13ea448c46309f5 0x150c27d48938a8e) (w 0x225e1ca83b6912b 0xef244cc3470919 0x203a186c0c3061a 0xe6c199489b872a)) (q (w 0x1cb41dd83bd06b2 0xe601c80410646 0x106244ec0410775 0x96427e489f8232) (w 0x228e1f186bc9143 0x22960fe84f30431 0x1c0a453c2830431 0x137c40748a9872a)))) (q (q (q (w 0x22b60fe82189157 0xe82457c62b09f1 0xe5437e48b18732 0x22d61fd84169167) (w 0x111a45bc5410e45 0x17c07848b9860a 0x22ee0a4843a81e3 0x13ea45ec46f09f5)) (q (w 0x13fa45fc54308e2 0xe422248c188d6 0xe623483050392 0x162a0e4c0a90461) (w 0x50c0c248c388ea 0x231e1818322918b 0x622464c111059d 0xe6c1dc48cb82c2))) (q (q (w 0x233e1c38324919b 0x9120c4c15f0311 0xf7c20b48d182be 0x2356126822491a7) (w 0x1c3246bc1c50955 0xec189470d83ca 0xee18e832506c2 0xd861a083c50655)) (q (w 0x206e0ca829d1035 0x23661ba83810665 0x1d6a307c60f0431 0x1c0a3adc505051e) (w 0x1b6c3cb48db89c6 0x1caa46ec2cf0b76 0x31c38e48df814a 0x93410388de8e3b))))) (q (q (q (q (w 0x2386273822691bf 0x14ba40ec81d086d 0x1112471c50507c6 0x13e2472c1610612) (w 0x95427f445f88be 0x1cf6139873c91cf 0x6c61a581b10919 0x1dba1a5c53909f5)) (q (w 0x94c42448e98122 0x23b61ac841e91d7 0x86a477c5451179 0x24432048f184e2) (w 0x1cc615487308c83 0x1ee2479c7810ef9 0x14fc39847b9849e 0x1ed622787b48e63))) (q (q (w 0x1f6247ac44f0f61 0x13d42ec47d9889a 0x74e08581d28bb3 0x3223adc4f30eb5) (w 0xce441240c98222 0x2096086883e8673 0x18422dcc4f50b71 0x187c434461189e2)) (q (w 0x7dc0c781f8907f 0x7e622887c883ef 0x10b231dc4ef0c75 0x1f26211813109ea) (w 0x21a60a485b30875 0x11443fd855702e9 0x1fc2ad45578292 0x10b411980130066)))) (q (q (q (w 0x1cbc2fe86c30436 0x7f427a85870b0a 0x52422881310846 0x3c19f82f08027) (w 0x21a4301842d0856 0x16542e6801302ee 0x108c0a4845109ea 0x4e09881fd0aae)) (q (w 0x8ce287839309b5 0xcfc2ed85c705e1 0xe4c11987f48727 0x10ac19f819b0026) (w 0x13d44348603085a 0x5dc0158175104e 0x108c0a484510872 0xe4e09a821a8467))) (q (q (w 0x22f221cc3470a59 0xe2420f44db8a6e 0x86c444842c8a1f 0x179421b455789ea) (w 0x212a3fac1b70bcb 0xab429641c5838a 0x48420f42ad8912 0xe82090c549070e)) (q (w 0x23b420c47fb8e3e 0x212e2fe85b8904f 0x2e2434c20711a9 0x2e6118822f0062) (w 0x1af4373c6e709f1 0x1dfe3bf8534917b 0x10ac19f847d0e35 0xc143c548d5885a)))))) (q (q (q (q (q (w 0x2d605a82348f17 0x23b628583e90a5d 0x23de1f483ed0e35 0x23e632485c50599) (w 0x1d623e5c7cb0a65 0x14cc26586f1021a 0x160c0a948fb87ce 0x1ca433345838ab6)) (q (w 0x24433783bf11fb 0x174c2ed48ff91f6 0x3e2480c36b0782 0x15c2040c07f0102) (w 0x34e04b80d30aee 0x14cc28681330ab1 0x14d408680fd037a 0x13dc1e0455987ce))) (q (q (w 0x176c1b680668aef 0xed401785550ada 0x104c2ac85e70aee 0x6f41ab80d301c2) (w 0x4435f80f901fa 0x15ec08680810bc6 0x14cc2868535054a 0x4cc2c9402f87ce)) (q (w 0x4c4230842880cf 0xcec033c067093a 0xd3c3fe83690bb6 0x3ea07cc60d0b92) (w 0xf5c07085db06ae 0x155415880f90826 0x132c15285350166 0x25c299850d099e)))) (q (q (q (w 0xf9c08680810ae2 0x13dc2f383c10022 0x174c2eb806681f3 0xcec19b83c10bd6) (w 0x104c1a789010b22 0xb407d80d301c2 0xbc07c854f0166 0x4427b84cf0996)) (q (w 0xa942bd810d0102 0xf9c299850d0a6a 0x16f42e185fd0bee 0x23ec08682cf0b76) (w 0x1bc4086875711fe 0xb61f385330996 0x111a017c46b11cd 0x1bbc4598305047a))) (q (q (w 0x205432a406788d2 0x2072016c10d005a 0x2062118493089a 0x34e2c9858102a1) (w 0x86a070c3e30a69 0x14c00440f98262 0x3ee236874f0316 0x3f60c580190309)) (q (w 0x5462c885ed07b9 0x125c297834d0969 0x18cc155862b0db6 0xac60db84a0847b) (w 0xbd41d38017063d 0xcee3ca8530866f 0x192a1a6c5050d95 0xfac3ca434f8926))))) (q (q (q (q (w 0x13e21abc5310d7a 0x1f621b6c5050eaa 0x1b0c45d43c185ee 0x218412144138b0a) (w 0x48c20f44298482 0xe461c885b688c3 0x1d120b4c04102d1 0x21c00444a1820e)) (q (w 0x16cc38840238046 0x902043c6370c56 0xecc11a4559840e 0x6740cf842a8767) (w 0x67e2fc82cc833b 0x8ba1a7c44d069d 0x18dc2d981490ff2 0x15ca2b6c62b0e8e))) (q (q (w 0x13b427c45738aa6 0x4dc2be85928aef 0x13342658266826f 0xf7c133c08709f2) (w 0x21c2d983b2899b 0xece0a486370ada 0x1ec2022c0451139 0x4a245c48b0c0a)) (q (w 0x9f409888710e92 0x13cc23c8615051a 0x15ee282851e8027 0x1b1c28282850c49) (w 0x210a2bec34d0c9e 0x190c32287470bfe 0xd322c8c4230c7a 0x1b2a2dbc5fb0db6)))) (q (q (q (w 0x170e28286090ca6 0x172623e847b0e35 0x85a2e9c5c30fb1 0x18922ebc13109ea) (w 0x1c1c16645e791f2 0x7fc10b45eb869a 0xf9424d852e8bdb 0x83c05d808e87cb)) (q (w 0x9f428f408f8732 0x3141fc45098a12 0x17e6282877c87f3 0xb32302c4eb1179) (w 0x6342bf460d83b2 0x1b2a322c49902a6 0x191429a464b8f32 0x1afe26784368c8b))) (q (q (w 0x25e2a78571012d 0xb3421d8171042d 0x153e2e285b30ace 0x605c80010ae9) (w 0x165205cc113111d 0x5e2096c5b5025a 0xae17f802b006a 0x1f1a0bcc4830a3d)) (q (w 0x14ba17fc2a30a82 0x8522b8c52b0a06 0x8522bac1310506 0x5e2388c2810266) (w 0x14f43894179850e 0x5c60b887b08e93 0x1d5623283870639 0x1e5617c81470e35))))))) (q (q (q (q (q (q (w 0x6523ccc1670889 0x90c3e3c2b9057a 0x201600688048ff3 0x4ae09582810429) (w 0x17b240ac069008d 0x38c03845ed84fa 0x14fc34e407181ce 0x2bc10240e78a7a)) (q (w 0x3a407182ce815f 0x816125866281d3 0x2076334811d0cb9 0x12ea421c0c1048d) (w 0xae4386486183ba 0xbaa447c2ed05ce 0x223c14b82a70e1a 0xbae211842a852f))) (q (q (w 0x1652447c4d3042d 0x148244ec2750502 0x108c216488f911e 0x22f6239886a885b) (w 0x239e0fa84730315 0x1a02218c4790861 0xb0c0ca48f9823a 0x1b402342c3858a)) (q (w 0x27c00448fb82b2 0x131a04cc65b0132 0x85a47fc38708e6 0x2342480c2810266) (w 0x11dc21548d1840e 0x23e647c86929207 0x502482c15d1085 0x61c3ee807b0356)))) (q (q (q (w 0x14c415882cc80f7 0x1541c4807a8357 0xac63f782cc80f7 0x612483c499096d) (w 0x12b207ec0fd0282 0xfd4199490986ee 0x24360f882e89217 0x81c30f87f90879)) (q (w 0x1fe602a88e6887b 0x232a025c04b0fbd 0xbdc1da47df88da 0x184e30987649197) (w 0x2312473c7ef120d 0x202a462c1cf0252 0x2156286820310aa 0x12a3efc04f0fbd))) (q (q (w 0xd9c3bf404b83de 0x241e0ea8906921f 0x1ec2488c491088d 0x1e44004491390da) (w 0x158436e88a28f23 0x245e1628248922b 0xb4a1b7c36f0971 0x14a225cc11303c2)) (q (w 0x20ac005429d853a 0x16343a382329057 0x4c421586030bf6 0x16e248cc1fd0846) (w 0x131a48dc2150e7a 0x117442e491d8946 0x9440ab80fc90bb 0x24761bb891c81fb))))) (q (q (q (q (w 0x14b448fc4890329 0x14a426e8513101a 0x21f6251887c9243 0xbaa491c6f10435) (w 0x1c1c37842eb88a2 0x2496288852a8e0f 0x12da297c6db0a5d 0x1b04438461b8c36)) (q (w 0x249e1fd84148d83 0x8e442f492986ea 0xd14314492b9176 0x140c39243458a4e) (w 0x245e0b189168a4f 0x1d62496c1d51139 0xaac43047078e0e 0x1cbc3788218925f))) (q (q (w 0xb342dd85bd0db6 0x7f40cf82189263 0x7e00f80649267 0x1682032c24d11a1) (w 0x11443e445a188ca 0x1f0e27587c28f93 0x21f2456c4ef1159 0x66c242487d88ca)) (q (w 0x117e275845e890b 0x1eca1c9c4f50725 0x13cc23f47b388a6 0x234627a890088ff) (w 0x2142218c4f10861 0x13c43b2485189e6 0xa5e12882968ecb 0x122a3fac14d0fe9)))) (q (q (q (w 0x114448c448b88a2 0x1b0622686c09203 0x1642119c1310465 0x47c03d459188aa) (w 0x12e08a804a80f7 0x2232480c4f51201 0xfd420a49198a72 0x14b4289891e926b)) (q (w 0x129c263491f8a52 0xfbc42f493786ee 0x209c3cd890a9273 0x24e2413c119113e) (w 0x8ca44fc6d90472 0x215a119c7470aa2 0xd74255455184a6 0x11c47d8323088e))) (q (q (w 0x1b021aec30902c2 0x1cbc49148fb8926 0x4c42c385850db6 0x1c1e38382ce9217) (w 0x2242491c1110cb5 0x123440d493b8a6e 0x11742278688927b 0x24fe22e865e8d13)) (q (w 0x1a2e22984570d15 0x22d220cc3f50831 0xc2400448b586ea 0x250e227866a9283) (w 0x1cde32d80990e6d 0x1f3e14d87cf0329 0x246a4a2c4dd0a51 0x246e098872f0bfa)))))) (q (q (q (q (q (w 0x1c4410a81350c1d 0x1cbc425460f89ea 0x212e485817a8e23 0x186e22d87110c35) (w 0xcca014c02902a9 0x2494181815585e6 0xd9c23b8323064a 0x1dfe22d877f0c36)) (q (w 0x6ec0c6857f0051 0xa0448585150efe 0x13d4219827304ea 0x18a2014c04903ba) (w 0xa449840498a22 0xf8c42581dd09ea 0x77409884f508d2 0xa649d866d08b6))) (q (q (w 0x197c01489190cd1 0x105a014c66f0cc2 0x26c458437d86fa 0x1dfe12984fc8c53) (w 0x198c425c8eb0cc9 0x129426340298052 0x248415382df1163 0x15041c3871308ca)) (q (w 0x24c6091850e9217 0x2482014c0290cdd 0x16e4346494788ca 0x25261df80288d1b) (w 0x12240ee81730d19 0x11dc12285b105a6 0x14a429684df09c2 0x24b41694173928a)))) (q (q (q (w 0x2184346492d859e 0x106c244836710ba 0x10fc12283df0b62 0x14a423b84df09c2) (w 0x18dc2b3852d128a 0x18ac36d862d0bfa 0x1d3220dc6330556 0x4c428a821b0286)) (q (w 0x156a21fc5670b1a 0xe82097c89d025e 0x1d844398515814e 0x13e22d8c511072e) (w 0x197c20d868d927e 0x994332866109de 0x4c410a441b89ee 0x106c44ec2730e9b))) (q (q (w 0x19a433186610cbe 0x106e05480291292 0x14d410d8499025d 0x1ddc1f782cd09a6) (w 0x77427780b3015a 0x13e421f8636815b 0x106c29e885d0cda 0x198c33084ef0cbe)) (q (w 0x99433289490cd2 0x2ce054802909ee 0x4be33084ef0d19 0x19b412281dd0b11) (w 0x251c0b984e110ba 0x994332865f0a52 0x2b432e417389ee 0x196c29e81190cda))))) (q (q (q (q (w 0xb3c139828302e6 0x197c05480b3020a 0x159c2e286630cc2 0x1b6c31685fd0c6e) (w 0x2524334812f0c56 0x16e2056c0290cca 0x14b44a3847710ba 0x1d320b9c65f0167)) (q (w 0xa409786370ace 0x198220dc65f0cc2 0x73221fc65f087e 0x7dc0ca84a902c6) (w 0x16c03180610666 0x36406b81030202 0x2405080ef01e6 0x199421f80c10176))) (q (q (w 0x175401540618cda 0xed41a984990b2a 0x1ddc1f784d10a6a 0x464030402b83ba) (w 0x2174336802b0cba 0x9d40b9865b0a7a 0x2b420d82730506 0x10cc33282650256)) (q (w 0x13bc331865f09ee 0x18dc2b3858d0cc2 0x1b6c2f1862d0bfa 0x2524334812f0c56) (w 0x2cc330402b8052 0x227433485410cbe 0x18b42b385fd0056 0x197c331812f0c6e)))) (q (q (q (w 0xa601489490cc2 0x2502015c7030665 0x139c10786fb10e6 0x1cc3c9406189ca) (w 0x251427084430df6 0x622031c15f0a52 0x2411d82c30276 0x1652039c0c10176)) (q (w 0x2162056c27b0516 0x2ce243870309be 0x11b4060804f06b9 0x196c04280d481b3) (w 0x86443982830012 0x2206ac4d9071e 0x40e05081018c52 0x105c19183df1195))) (q (q (w 0x43c32b838900aa 0x18ac2f181030cb6 0x17cc06a873509f2 0x11b408284ef01b2) (w 0xc8c17a894081ab 0xe2402a8629064a 0x42c08386570cb6 0x1cd4440412b88da)) (q (w 0x4ac32e80d50e5e 0x4143a484ef0cc6 0x73c03d865681ab 0x13bc39a87450daa) (w 0x196a0b9c66d0cc2 0x1cd40b9864d0506 0x13bc331815f08da 0x5ce014866101aa))))))))) (q (q (q (q (q (q (q (q (w 0x9cc37683df0e0d 0x5cc29e84671242 0x198406a84ef0cc6 0xf3206ac6650052) (w 0xe7c199802307ea 0x110c26e84e311b6 0x22d406c84ab0be6 0x4ac030865d122e)) (q (w 0x2a40af810508da 0x73c03d865a81b3 0x195c16782d30506 0x13e431b86d50b8a) (w 0x19b406c846d0e6a 0x13bc014866302be 0x414383407b8cc2 0x248413983ad0e26))) (q (q (w 0x198c03d853d08ce 0x35433084ef0052 0x7fc10c407b8cca 0x3661df866881ab) (w 0xb5c120407b80f6 0x1504031829700c2 0xefc334846d1216 0x198c03d825102be)) (q (w 0xbc33740618052 0xa6014866300c2 0x206c06b80f10919 0x61c0f781e7032a) (w 0x9cc3e5406188d6 0x18e2d986f50caa 0x223203dc4f501f1 0x143c32b40d78a76)))) (q (q (q (w 0xa0c3838105021e 0x19741d688270cb6 0x13bc0fe86210dae 0x1b42078c3bf0cd2) (w 0x14a432d87df09be 0x1c5413982830252 0x3c42d5872f115a 0xa040ec893281e3)) (q (w 0x4ae3a1864481f3 0x1cfc0b9c73509f1 0x4aa0c4c4ef0ca2 0x1b5c21d80b7075a) (w 0x1b0c31581728257 0x3e40c4812b02e7 0x5bc078853d0cda 0x13bc1df86690866))) (q (q (w 0x4ae2b3807a81e3 0x3c432f812f0c6e 0x7f4116866504c2 0x3c633080290cde) (w 0x107420c879b0665 0x101432e881d025f 0x18a0f3c5410313 0x15040f386d907de)) (q (w 0x198433784ef0052 0x18e33780d901e2 0x246c2d586d90311 0x112c235865f04be) (w 0x8b429c88570696 0x223403140f18cc2 0x196c082806083df 0x9cc1418129125a))))) (q (q (q (q (w 0xe4c10c821b0ab6 0x18602a866d09ea 0x7de36b85170875 0x240b08309088d) (w 0xa0c32d862910e6 0x7dc2d5872f0432 0x164c005858109c6 0x1434248849901f2)) (q (w 0x10cc29985350996 0x11ac0b783e303fa 0x2dc0a1806083ef 0x10ec05786570cba) (w 0x159c25c86210dae 0x7dc32a85c50b66 0x19b4332866903fa 0x172449785a480c3))) (q (q (w 0x165c1b4807b08b6 0x143424c849701f2 0x14cc15285350996 0x4ac32a40f983fa) (w 0x19b4030865f01f2 0x7f433281ef0a6e 0x3c433483e30cc2 0x18c06b802900c6)) (q (w 0x18629c86388053 0xc941d083090bd1 0x22031c4690646 0x6c27183990f46) (w 0x11a403183a1074e 0x77408282d28037 0x11b41b1865f082e 0xc240b384450892)))) (q (q (q (w 0x18e332887d0cda 0x10ec1d681430c61 0x1b6c03186630dae 0x18dc31585c50b66) (w 0x18e439a854109f2 0xbcc46c833310fa 0xe9c18484e3072e 0xefc33485f30742)) (q (w 0xa4048866f09de 0xd6c19940638cc2 0xd0c18a844101af 0x6c1d384e3072e) (w 0x24403184690742 0xf5c38d40298052 0x35e1a180d680c7 0x3c648d86410bb9))) (q (q (w 0x3e62ee88e90429 0x156a095c5970c2d 0x2b60568093012a 0xe820b3c19f0bad) (w 0x2541c9419f872e 0x85410087f683df 0x159c402807a83ef 0x240417586030b1a)) (q (w 0x7f427a84510262 0x4cc15b42618292 0xa5e17785d884cb 0xade26f8477074a) (w 0x137c26b890310b1 0x4c42fe80f10bae 0x14b415b852881e3 0x246c04880f104e6)))))) (q (q (q (q (q (w 0x18dc31685670bfa 0xade444821481e3 0xb5e17f82cb0e01 0x19ac0a480b503cd) (w 0x2d421185a8816b 0xe7c17784650cd6 0x7c41bd84a7098e 0xbfc10283330f9e)) (q (w 0x1c8c288851309be 0xb5c22e84ed08ee 0xab4151852d090e 0xe84273883e816b) (w 0xbfe153891e85af 0x1094288839701d5 0x1bb447f8403094a 0xea4116818901ea))) (q (q (w 0x3ae17f819303e6 0x63c0f9847301f9 0xc540758662862b 0xc3c22440eb85fe) (w 0x10520b2c4a902ca 0x214053430f86ea 0xd0e1c08414862b 0x249a1a5c25d0ded)) (q (w 0xab43e7435386f6 0xd76051865a86b7 0x1dea1bdc4651239 0x208429443818a06) (w 0x5960b28332871f 0x1b6c3be83810f65 0xe0631982ab0c56 0x39607280e30429)))) (q (q (q (w 0x4c42eb81f70bb9 0x125417c82c083ef 0xe4e00880968583 0x10d21bcc379118d) (w 0x19aa1d2c4d50762 0x7a445843ad8052 0x3c433043b186b6 0x39c27684f90cbe)) (q (w 0xed61d984f881e3 0x3c61df80f101b1 0x47428889370805 0x19921ebc72303d6) (w 0x1a24078853d016a 0x149c3bb40b581b2 0x24d419940f1859e 0x3c432e83530833))) (q (q (w 0x18dc31585c50db6 0x3c629e84ed09f2 0x41434480b50166 0x36429e83870e26) (w 0xd4e4058794816b 0x6260c483ef0701 0x19940c489310d75 0x19b434584ed09f2)) (q (w 0x6242a086648313 0x11f423d83528313 0x1ecc3ec87b111da 0x1d1c36d82ab0926) (w 0x13b427c862b0c66 0x197c0ee80b50d16 0x36432f81890cda 0x24e205ac66b016a))))) (q (q (q (q (w 0x3aa0c4c62b0db6 0x1c4c37683d7126e 0x199417f81f308e6 0x2d41df83a901ce) (w 0x62427c40e781b2 0x19940f3866d09da 0x39e06c80e70e82 0x1062075c2830d71)) (q (w 0x62605983871252 0xd4e3ec83ab10bd 0x4920c4c53d0311 0x23fc0f481f5053a) (w 0x14d43bb84910a06 0x1bb41ef87130596 0x62432e86e70a7a 0x36407380b509da))) (q (q (w 0x1d1c36d8352816b 0x19b427688af01cf 0x19ac4a180b5024b 0x62615c820c816b) (w 0x23920f4c0290169 0x8a2106c4e308da 0xa6a14ec52b0f8a 0x18aa0b2c5f302ca)) (q (w 0x13e428183ef1046 0x199427688b703ce 0xc7c0d2801e83cf 0xa7200fc07900ea) (w 0x79c0f4407582ca 0xe1c078816581b2 0x14f438981050166 0x203414d40b381b2)))) (q (q (q (w 0x1eac27182630ec6 0xab423283a105ae 0xbcc03a40f18a7a 0x137c27384e3072e) (w 0x7a03ac3a1074e 0x195c1c48069009a 0xb4c32d8105021e 0x196c18484a10cba)) (q (w 0x27405280a30012 0x13e431b85c500ea 0x197c33684ed03ba 0x3640f480b50166) (w 0xe1c1d8401f82ca 0x1562034c46d0a7a 0x177a03ac15f049a 0xe841d38399041a))) (q (q (w 0x1d3c11081868167 0xc8c223837511ae 0x1a41848161009e 0x2cc04e80a50012) (w 0x7a400f806988da 0x1c7a00fc0d9016a 0x131c0e084470612 0xd6c1eb84a501e2)) (q (w 0x14f438986ed070e 0x1a422584f710ba 0x3641d4801f03d2 0x1fc04b401f816a) (w 0xa0c088875680d3 0x14ac1a3829c80ff 0x1f4c1d384df09ce 0x85a04ec0a3055e))))))) (q (q (q (q (q (q (w 0x15fc09a818d04ea 0x234427a81530b06 0x10ec0578231016e 0x2ce0fe85b30ace) (w 0x1e0a05ac62f09f1 0xf4c04b40b784a6 0x214204bc5550bb6 0x1b6c32485310962)) (q (w 0x864499859f0ace 0x36628284f303fa 0xdf2078c3f5082d 0x534489415387f6) (w 0x33c14981f082cb 0xd12067c29f0f3a 0x69620a8511070e 0x16c20e0c54107e6))) (q (q (w 0x70433341e7884a 0x70401481e68383 0x22142a085110e46 0x19ba0e0c5410a22) (w 0x7a62a881e7803e 0x204441a878d0011 0x7041ca88871152 0xcca0e0c1e90cce)) (q (w 0x132c29241e9861e 0xf1c200420d8a46 0x22149c3bd0776 0x10aa14dc0c7017e) (w 0x19442fe860702e2 0x17e424986eb0c9e 0x5c623c84f10846 0xcaa14ec4e71051)))) (q (q (q (w 0x14142f3429f879e 0xabe41185ba855b 0xb216bc2830059 0x4ec0c1430f850a) (w 0xc7e0ee85ea8277 0x2242065c0850195 0x1b9c298432b8a86 0xfc21a2c4eb0a0a)) (q (w 0x1c4a1a3c49b0be2 0x11440b843538a92 0x14ec154843882e3 0xdd6249882486b7) (w 0xdf621b884d0869 0x16921c0c3cf1075 0x8ce0fe859f0466 0x225a1a5c5470695))) (q (q (w 0x11d427d43ab87ee 0x13ac28285a28763 0x114c2498344878f 0xa44473871a87af) (w 0xfc61ed83d304fe 0x1ce21fbc3f3101d 0xe3423043fb8216 0x138c00544198a92)) (q (w 0x118c00d83a1097a 0x8f41f886248837 0x1b1c23c85050f86 0xaac31586db0c5a) (w 0x1b1c447423d8c66 0xf6c38d43f18e5e 0x107613f829107a6 0x233221bc0250eb9))))) (q (q (q (q (w 0xa143ab443987fa 0x841d1443b89e6 0x155a010c395004a 0x9b407940258846) (w 0x43c16a426d81da 0x4c401242d58512 0xe8e1f988cc804b 0x204a21fc24f09fd)) (q (w 0xd5429844418732 0xc436d80970d7a 0xf6c2dd80110126 0xb3c21d8759106e) (w 0x14140fe87090ee6 0xd3204bc28909e6 0xbb4139851f0dba 0x13c423c834f039e))) (q (q (w 0x21b40fc443b8a0a 0x1af436e87648887 0x142c3be44458a0a 0x17442e5859907c2) (w 0x5243ed844287c3 0x7e60fc860b0b66 0x1da41fe88350775 0x110e06283951152)) (q (w 0x1792229c003014d 0x1f82230c5b30c0e 0x7ac256448787be 0x11343ff44958982) (w 0x125624a84c88943 0x14c432a84610ca1 0xf861f0837c88c3 0x13a2253c7470db6)))) (q (q (q (w 0x2241dc84a98792 0xc641d34089810a 0x13061f385f48633 0x192a268c0910ee9) (w 0x135624987470db6 0x217a1b6c4eb06d9 0xcc42744d98dce 0x137e17b84348067)) (q (w 0x14d2270c6cd0a61 0x13a627c862b0db6 0x912285c3110775 0xbfa287c20f017e) (w 0x1c5c25a42ff8a7e 0x145e1f38604896b 0x226c3b480850011 0x114e0038452810b))) (q (q (w 0x8e1cf80230799 0x1ca21e6c4eb0af5 0x2161ca8873010a 0x184208fc11f082d) (w 0x22ca291c5fd0d8e 0x1f62292c2f50536 0xe02293c85f0f02 0x3c178438189e2)) (q (w 0x14a6188879885e3 0x1e9229ec39b0abd 0xd040bf4551818e 0xd541e281b70966) (w 0xb3427c856110a2 0x18b432485330a62 0x1cbc2b386db0b7a 0xa1428284eb0b3e)))))) (q (q (q (q (q (w 0xd541e2817e8967 0x14cc29881b70962 0x1b6c31b85c5059a 0x141442883410c56) (w 0x1b1c27582850ac2 0x24420d44b18c5a 0x1af432a8567042a 0x106e2a1866907c6)) (q (w 0xb522acc7710ddd 0xe0c19242d583b6 0xd04068432585e6 0x13ac1b6851f0356) (w 0x141429083c50a0a 0x18b436386370b8a 0x13ac27c862b0db6 0x3461a2860506aa))) (q (q (w 0xa1c166819b0a3d 0x12ae0e584aa8357 0xfda284c4f30a11 0x63c07e439b8736) (w 0x33e2a480ce81fb 0x921f8c4f307e1 0x116411e402588a2 0x7de39781f6847b)) (q (w 0xfde0f982510309 0x148215ac18f0569 0xb3a283c507078a 0x342ab451f903e) (w 0xb1c0bb8233001e 0x108c0fe81490826 0x554433400d8262 0x5562378894801f)))) (q (q (q (w 0x18242d9865309c1 0x73c0c241778c16 0x172446a84b70252 0xe841cb88d88467) (w 0x124c0fc44138036 0x524249846083f3 0x81c126872a896f 0x157e0a4848a8ab7)) (q (w 0x21e22bdc2070489 0x15fe276844f0846 0xae43e3870d0275 0x120c0ce83cc8277) (w 0x22320cec6c70bfa 0x11a443145818a9a 0x16542e687fc8b07 0x11e41c083688b13))) (q (q (w 0xe062a684fa86d3 0x228c32a85c50171 0x152408e87128b47 0x16a647b85328b4b) (w 0x8d22d5c53f1219 0x52422b856d105a 0x7c22b6c6370b66 0x8260f982a30412)) (q (w 0x10d2159c2b30cc1 0xa8c330435186a2 0xcf619e8568886b 0x143628682030b1d) (w 0xbb21a4c7810691 0x1b82104c2a30412 0x169c28e40a18142 0x13240e589088547))))) (q (q (q (q (w 0x19b216cc2d90986 0xfd41c242ed91de 0x2f605e8768870b 0x1c1405e80a10011) (w 0x1fd40df40a1872a 0x2f60dc849d029a 0x6e628d8297074d 0xe420dfc8df0cc1)) (q (w 0x2d41e642018402 0xa5e147865a816b 0xe46277828f0169 0x152437683f3001d) (w 0xc0618083aa801f 0x1194467400f801e 0xcdc1d38313002e 0xc4e17a8003070e))) (q (q (w 0x1bb2181c3030ea9 0xc0c001854906be 0xe1c19b82f50626 0x1812001c66d001e) (w 0x19c41f7800f927e 0x1c4c0e08405103a 0xbbc2bf43038a92 0xdec01d84770cd6)) (q (w 0x7cc23988ff117a 0xe1c2a483330606 0x12b40af83f68077 0x22f4247818f035a) (w 0x7040f9847311fe 0x16fc28a43038a92 0x15e1918057000e 0x19c432d893f0721)))) (q (q (q (w 0x15c18487fb0cc2 0x11dc24781ad035e 0xc0c0e083970242 0x15e1c384190662) (w 0x21ac16f818903e1 0xf241c3841f00ae 0x15e2a486ed0796 0x12540c4c18f091d)) (q (w 0x7042bc8057095a 0x15e19883870a92 0x15c22586050ce1 0x70401d86ed07be) (w 0xc33686670a92 0x1e341d188348077 0x1b7c1994057817e 0x220d6c0c70736))) (q (q (w 0xc01d81ad00ae 0xd0c2d284028007 0xc196832f1152 0xb92001c66d0a92) (w 0x10dc004403b84a2 0x2fc21e40578882 0x20e440880090e3e 0x92c1df8667072a)) (q (w 0x6b600186690cc2 0x14fc3e384890a59 0x6be15e82a70cda 0x7c632f813105d5) (w 0x1ba125c2ff0cd9 0x92407f803d0716 0xdec27281cd098e 0x119440684a502c6)))))))) (q (q (q (q (q (q (q (w 0x7c4300857680df 0x3fe34484ef0cd6 0x16ac037852d08ee 0xec125819303d6) (w 0x6bc336853f035a 0xa43b384468077 0x84c23284a502c6 0x3fe15380ff00df)) (q (w 0x7dc242814b02e9 0x17742eb833f03fe 0x18dc316858d0ace 0x197c33581310aee) (w 0x146403780ff0d12 0xec15381b304e6 0x3f2037c1ad0cda 0xa9c0f5806f08e6))) (q (q (w 0x19b40d682130076 0x68c0d481848077 0xbe017866280df 0x1f0438880910371) (w 0x40207ec1310bfa 0x28c20940ff90ee 0x52e061850a8203 0x19920b1c2130ab1)) (q (w 0xa1c2cb41a384a6 0x4c439780f88353 0x221c14d86fc81f3 0xa433841ad872a) (w 0x6be0d1866710ea 0x19b40d7802f0cbd 0xbe331824f0cc2 0xba0d7c8730535)))) (q (q (q (w 0xbe3778663035a 0x6b60ff827502cd 0x160a0d9c4e30df9 0x13ec2928067097a) (w 0x1312033c02f08c6 0x224401741898312 0x128c18584468373 0x198c0d1883083d7)) (q (w 0x10fc33041a3805e 0x199c033866283e3 0x4c4142841a80cf 0x95403386710cbe) (w 0x118c0b1866109fe 0xbc0dc85370cc6 0x1b1c309402f8346 0x19e23c84f10bfa))) (q (q (w 0x2ca0b1c2851149 0x35c19140b383aa 0x158206bc321088e 0x171436382cf0822) (w 0x13cc45186550c9e 0x1bfc12d8661050a 0x1b420d1c16f09ee 0x32432e865b0296)) (q (w 0x199c1ca8505005a 0x1bfc27982850346 0x96c330816f09ee 0x68c49d86708347) (w 0x6e608187288347 0x1d6400880930ae5 0x132c299407f80fe 0x1b6c3b4807f07be))))) (q (q (q (q (w 0x20dc2dd80a90062 0x196c49188c90e12 0xb432e814b0372 0xbc333839503fa) (w 0x124411c87d08063 0x2a4223865d0462 0x142c02283110296 0xc4141865b0372)) (q (w 0x7f40148667072a 0xe02018c02f0cc2 0x68c12e8031080a 0x13dc37f825b08d6) (w 0x2cc166403182de 0x19243f2407f8b8a 0x1984142843300fe 0xa1406c809111fa))) (q (q (w 0x13ec29c866d0ce2 0x198401886690656 0xbc27b86ff04b6 0xc6460846b02de) (w 0x2a429a82390dad 0x1fe1db83bb07be 0x19a2059c35502fd 0xab206cc4691126)) (q (w 0x1984080865b0512 0xcac33681dd10ea 0x246433880310cbe 0x36606c86690cca) (w 0x59a080c1fd0a9d 0xd041aa817f03a2 0x214435e8531078a 0x40432486550ac2)))) (q (q (q (w 0x13cc14281fd0a0a 0x108436d882a8203 0x1ec2ab859f099e 0xe7c1d082ef0122) (w 0x1ee098802f03fa 0xe541ec835d0741 0x14ec27d41678cce 0x1ea0bfc4690cca)) (q (w 0x1fcc1ca83df08b6 0xbb423480310cbe 0x1bbc12c866101b2 0x138c03d41a38cca) (w 0x193c47184910016 0x116c23c861501fa 0x68c33383e308d2 0x19c437782590cc2))) (q (q (w 0x197c33282ed02fe 0x1602005c0d90062 0x2c16580d9080a 0x5fe257807b8a32) (w 0x68e23c876f0a45 0x196c1c580a30035 0x168c12f80c90cae 0x36416586ef0a0a)) (q (w 0xbc116800b0cbe 0x5fc33686670062 0xda4430401b89e2 0xe20bfc47908b6) (w 0x2a4017822d0366 0x5e40958145046a 0x10cc28285311012 0xc432f84af005e)))))) (q (q (q (q (q (w 0x1fa42dd86db0d86 0x2c27885bd0d8e 0x6c1d4807b02ce 0x6240b4403981b2) (w 0xdfc445804502fa 0x67c19984a303d6 0x196c32b80a31052 0x141401c80c90172)) (q (w 0x8b432f84ff072a 0x36428c802f0062 0x1ec231801b0016 0x40432f401b89e2) (w 0x6c33084af0866 0xbc018800b00f6 0x10ac1b5812c8037 0x172426584cf0976))) (q (q (w 0xaac15285330e86 0x126424b86db0bfa 0x20642dd85bd0b82 0x199a01cc1dd05a6) (w 0xe41ef83e30fe6 0x19b404e845b1246 0x364116865f04be 0xbc018800b0596)) (q (w 0x19c426d846909fe 0x1b1c3f6400b8036 0x10406b401b8c9e 0x10dc470402f806e) (w 0x1c6a018c6e3014a 0x10743f6403987a6 0x1982022c5050c4a 0x96c330407b8146)))) (q (q (q (w 0x28e36e87e4813b 0x38c10c40b98bf2 0x13cc0fe80970ac2 0x230c33040c98512) (w 0x34a06cc28501af 0x1a52080c035036a 0x2c38c82550172 0x4b6338866d07be)) (q (w 0x4b20b3c7bd0cc5 0x1baa06cc67101b2 0x14243ec87b10202 0x198423c844d08fe) (w 0x194421f86c70c0e 0x141424985f90c9e 0x11d41a5869f0d1e 0xf7c0b7800b01b2))) (q (q (w 0x162206cc66d0ce2 0x21942508509026a 0x124c23c887102ca 0x141423f84f30bfa) (w 0x11342fc864f0d8e 0x364336867107be 0x3661a5800b0d3e 0x11d406c858b0cc1)) (q (w 0x21c4462834e81b3 0x17f427884790102 0x1af2080c5f90c9e 0x36406b82850146) (w 0x35e336867107be 0x22fc06b85390761 0xfa442a823281af 0x13c42118101074a))))) (q (q (q (q (w 0xb040b287b10286 0x193c2fe85c3089a 0x124c29886530556 0x15f4330825b0a0a) (w 0xbdc44b86630cce 0x19ac3de84750ba6 0x7a206cc0d70016 0x19c429c81a50686)) (q (w 0xd2c33280d701b2 0x19b42a186ec81b3 0x129a06bc0d701b2 0x1d94372863d06d6) (w 0x108c2498479089a 0x12d41f040d98a0a 0xf9406c83d50812 0x141422684230bf2))) (q (q (w 0x1b0206cc49308f2 0x4060ec847d0266 0x8e28880230741 0x1982096c2a10cc1) (w 0xcbc024413584b2 0x5a622687e28093 0x6e278801b01b1 0x22e206cc7bf0cc1)) (q (w 0x1c04330417d88ca 0x67e1b184aa8313 0x13820d2c395035d 0x18dc31585b30db6) (w 0x6ce3f38660835f 0x19820dac6e90cc1 0x84c10841398272 0x7a6111866083b3)))) (q (q (q (w 0x19820f5c2270cc1 0x93c33041f7844a 0x88e11486608423 0x29a112c22b0cc1) (w 0x27c33040a78426 0x87e10f8660813f 0x1982052c0a50cc1 0x95c33042218442)) (q (w 0x4f609e8660844f 0x1982114c24d0cc1 0x84c12f4207840e 0x50610981408457) (w 0x1982119c6470cc1 0xcd4330424b8532 0x93e3d08660849b 0x198212ac61f0cc1))) (q (q (w 0x1eb433042578c7e 0x96e3e9866084b3 0x198212fc7f10cc1 0x1c7c3304299908a) (w 0xa9e3dc86608543 0x1982156c7230cc1 0x10f433042bd90d2 0x81610286608583)) (q (w 0x198204cc0990cc1 0x2284330406580ca 0xb9639b866085bf 0xeb203ac0750cc1) (w 0x33c33043038426 0xa61098028819f 0x1982185c2130629 0x84c13643118882))))))) (q (q (q (q (q (q (w 0x82e105866084db 0x1982109c21308a5 0x238433043138af6 0xcae2ad8660862b) (w 0x1982104c2090cc1 0xc4330405780ae 0xcb609482228063 0x6a2197c5910a39)) (q (w 0xdc3c741a984f2 0xcd60a4875e8663 0xc0419983f30109 0xc2a180c3950e06) (w 0x14141ab433f90e6 0x250c1b686708687 0x18141e983468697 0xdb21a3c36d068a))) (q (q (w 0xd1e144834707b6 0x1cc004806f049d 0x1d405d80c10586 0x1be0af822900ca) (w 0x141435e81ab11ed 0x1fac00a813680e7 0x11e436387c100ce 0x1d600f867080cf)) (q (w 0x130209bc3010d39 0x28c1a6424f8212 0x118430486be8147 0xd5e0a488bb0b5e) (w 0x18a067c11d019d 0xe5c199406387a2 0xb6616d82d8823b 0x1d0a1aec387082d)))) (q (q (q (w 0x13bc453436987ce 0x1f54011833286d7 0x8e38187d70e66 0xdf201ac03501a5) (w 0x14c40c684cf0ba2 0x124c1ab40d39016 0xb7c1abc66b08aa 0x2c06b865f05da)) (q (w 0x1504333801f0cde 0x23cc3ec42df8602 0x2fc0df800886ff 0x46433443818e3a) (w 0x7432f80f302fe 0x196c03d8223057a 0x8f448382730352 0x1e5c32e84790fca))) (q (q (w 0x18cc36386db0556 0x1cd427c862d0c56 0x13ac1038665095e 0x17144008072803b) (w 0x18b436385fd0c6e 0x13ac27c862b0db6 0x120403940f384f2 0x88c09480f30f86)) (q (w 0x1714103827304f2 0x1b1c31586db0c6e 0x34427584f90c5a 0x3ce332843300f6) (w 0x5fe38780f10665 0x3cc32d828901a1 0xd72079c6650866 0x19a41ef82d3020a))))) (q (q (q (q (w 0x3cc45186bd0fde 0x18dc31585c50db6 0x1414275866509f2 0x82c07d40f38cda) (w 0xfec46e81cf04e6 0x19743fc86570216 0x24fc114815f00de 0x19b433280f30896)) (q (w 0x17140e8807280df 0x1b6c31686c70c6e 0x173a039c2790c56 0x5d417881470352) (w 0x10b419e807302f6 0x88c15e81290cbe 0x9cc144865b00f6 0x18dc2c68505040e))) (q (q (w 0x1ce31686c70bfa 0x1992079c8b502fd 0x1e9c004417f859a 0x45604781150fba) (w 0x19a4299811b11a5 0xe2c08a865b07b2 0x200c2d441158a0a 0x24120d4c505021e)) (q (w 0x23c14c8009058a 0x8a40df81a90cb6 0x45432b81db0cbe 0xac4240817f039e) (w 0x1974039834b016a 0x17140ce86db0f2e 0x13e431b862d0c56 0x81c33289430846)))) (q (q (q (w 0x19ac338850509d6 0x74338806f0cda 0x19200ec01f0ce2 0x24fc032c2290702) (w 0x192037c2071286 0xa843944065840e 0x199c42d801d0cce 0x1afc3654073803a)) (q (w 0x45624987470db6 0x143c33581430101 0xe7c43980090a4a 0x7c33383951022) (w 0x19bc336817f87ce 0x19a416d853b0a7e 0x67615f865d0382 0x704334817f0075))) (q (q (w 0x222c024833282ff 0xe54454823b095e 0x7c333817f0076 0x19740ce88eb0cde) (w 0x1da4333417f857e 0x24fc30283df07de 0x94c128823b0cde 0x5fc33882bf0cba)) (q (w 0xc22c8604833b 0x1974180866707de 0x6a60bf8671057e 0x250c0af850f01f5) (w 0x24029813a81f7 0x1e7c335413b8a1e 0x50c11f815f0776 0xe5407d88110276)))))) (q (q (q (q (q (w 0xae438683bf0cce 0x1af43288607033a 0x19740d4866907ce 0x3c0bf8671057e) (w 0x19bc0d4866907ce 0x5fc33882bf0cba 0xefc337400f8efe 0x152439a860481f7)) (q (w 0x19c433780fb0cd2 0x59e0b3865e8277 0x19ac336819d82e2 0xfbc09d800b0a8a) (w 0x67209dc671045a 0x19ac334866d07ce 0x67600585470a8a 0x199c18085170cd1))) (q (q (w 0x4ec0ce866f1286 0x19740bf8671001e 0xc720d4c22d057e 0x8fc232817d097a) (w 0x1bf429283050a96 0xe540ce81a90602 0x8b4007813b0cce 0x5fc33882bf0cba)) (q (w 0xf7c11d83b8801f 0x199c30281f7072a 0x81c00e894300f6 0x9cc14482850cb6) (w 0x3c33284eb0a42 0x10cc4a1413b8a0a 0x740d9866682fb 0xa24142865b02ff)))) (q (q (q (w 0x15d400e419d8cca 0x43c074834703c6 0x102c2ce8151020e 0x2d4166834106c2) (w 0x4ec1e2819d0c9a 0xd1424e81ab0936 0x18b42e285670d8e 0x5f430284f90c6e)) (q (w 0x3c33284eb0866 0x75c32f40e98a0a 0x1fbc0dd806504be 0x196c095866700f6) (w 0xa1c2c686db003a 0x12c4139828904f2 0x3441aa86370c56 0x13dc302834509f2))) (q (q (w 0x19ac282866509d6 0x74037866680cb 0x13140fa865680df 0xdc410a838700e2) (w 0x19a40a885e1127e 0xd042038599084e 0x21442b0850708ee 0x1b6c363856f0a66)) (q (w 0xb342dd85bd0b82 0x13ac0db81bd093e 0xa14225866d0a0a 0x37413440718922) (w 0x109c428856b0c92 0x13ac0ff85ed06d6 0x109c07240dd850a 0x1b1c16788510ac2))))) (q (q (q (q (w 0x14cc32a864f0b8a 0x13ac06e812b06aa 0x37625982850a0a 0xf7c206835d0cd1) (w 0x18f408286db0a66 0x13ac21388510ad6 0xf7209dc2850a0a 0x17141f882cf0822)) (q (w 0x17bc29986550c9e 0x165c193832906aa 0x37409d85ed0256 0xa14336850509d6) (w 0x10ba06ec4b300e2 0x6ac0cd86430bfe 0xd540a8419b859a 0x14cc42885070682))) (q (q (w 0x16f436d86c707e2 0xe9c177819b0b76 0x546142850509d6 0xf4c1ed80b30a65) (w 0x41c2dd87730db6 0xa1428284eb01d6 0x135c04881508167 0x2cc09d8217042a)) (q (w 0x65c161865d061e 0xa14275807101ba 0x19b4032806f0966 0x1c6074800f0cca) (w 0xb241e5826b01dd 0x13141b181cb0666 0x9b41c6805f023e 0x3d408587850cae)))) (q (q (q (w 0x3ca02fc1050cca 0x196c02f865d070e 0x85407286690122 0x41423b84270822) (w 0xb3c4288561039e 0x193c2e286c7059a 0x12cc03885310caa 0x194225806f050a)) (q (w 0x13ac28c866d01d2 0x17e282800f0cca 0x199c02281b30cb5 0x18b425886c7003a) (w 0x13e41aa84930932 0x12bc39a8605068a 0x3c33284eb00be 0x17e0ea8034808b))) (w 0x19632f8471108d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,767548818291424529548014829572),(1,1013416031312355440),(5,2040039),(6,35062686155495328312631337),(7,12953575607),(9,4612194981813821022249),(13,4612194981816639914070),(14,864791741889962036),(15,16979533911),(16,14429757573),(17,139102651039903),(18,3800335553099242741780),(20,139103723774005),(21,14631452878),(22,436884902009806879),(23,8560329701575210754183),(24,12349120564),(25,886458763716739102561779728391),(26,21460573363691889757585447),(28,309513120224685489812387758109),(29,1139516820878729328),(31,6494006103054195196039),(33,8191322758107861598354),(34,105015642398841),(36,140754468864219),(37,6383334645262242160775),(43,11074060340),(44,86867928686625),(47,2292088092345401916176670333927463),(48,1139547611030364308),(49,29319882571365127322697757),(50,139104932995112),(51,567611759564598816275360977403908052025373),(52,126113435359428612),(53,52896666541324006669254792),(57,105565398179892),(58,8322490455),(61,10537312308),(63,7933045816475888574517),(64,62129319952422),(66,1818839),(67,207264250519590),(68,8338914727846705537171),(71,100615985537171),(75,4611978782643293782045),(76,81922609283100),(78,136901614182452),(79,86321663090740),(80,122060220391581),(81,68727060881468),(82,10000310324),(83,702643465285042229),(86,2250741493063529701382),(87,170430141227027),(90,4612231017761222754364),(91,136904298733751),(92,563012082741264444),(94,1052357243690878499665100554287),(100,114859316620724867921518621),(101,963857191810539654),(102,117659959279767),(103,8892344059559383654452),(104,37783396479483339136835644),(105,7748766866912363860312357509382188),(106,11363716799951167463444),(107,16711950505),(108,846777896961876020),(112,210014103674967),(115,227056735281239),(120,1013430326641557663),(124,1878058223245107241),(125,16643792983),(126,126035128867289457305755689),(127,1286278),(128,35063018228437492647239725),(129,10537312390),(138,1860048775491149862),(142,14161658060),(144,132506252222621),(146,1080930438002565207),(149,33854018585804027250196524),(150,106115556941876),(151,140752589160607),(154,136902151184436),(155,118210385674304),(156,95119098552372),(158,92919806599220),(160,94569074032693),(165,1040449725516734599),(169,1013423726350557329),(170,16712081633),(177,11363757335096324431892),(178,4501501007125658656815),(179,16710549544),(180,1603350194404778052),(184,563012082741264425),(185,170990165237876),(187,197369719611414),(188,14020088513050674995245),(190,8121032807),(191,864791744306159668),(196,101709120962600),(198,216057927548972),(207,131957436178623),(208,97318054699140),(209,15385251158945677770812),(210,14429905047),(213,114859759342613977125888045),(214,292766414929264681),(215,207265324261398),(216,16108069005),(217,14429691956),(218,1121500773102043188),(220,14429692038),(223,100616656429108),(224,139103321989303),(226,131957436063921),(228,170434436194354),(233,1441187618040832017),(236,837769598262722613),(243,16980574295),(244,846777896962129972),(245,828760198978109492),(247,1387137825643929605),(248,136904768413748),(251,846777896961998900),(252,62129319632937),(256,126035018222850515277357075),(258,106115287662644),(259,12282388532),(260,77380587593311189632024628),(261,103366442246196),(262,1711436585126035516),(264,136901614297140),(265,85771907293237),(270,14130714927699797540944),(271,103916265185332),(272,101715899752500),(274,846777896022474804),(275,106115288604724),(276,101717107875892),(277,864792845495894069),(281,1121499673590530100),(283,1441205211434975263),(284,3137847),(286,1697925787116511261),(293,103915527053364),(294,1121496923536261172),(295,4612122918174146682909),(298,828760199582089268),(299,623979815286658157105034461236),(300,828762948495392820),(301,14094147636),(304,486445388296265769),(306,17531379946469861277876228),(307,544992735825158182),(311,138555311210687),(312,1720341),(329,8265109732204750291094),(330,106115557081245),(331,85770296074293),(332,828760199649271860),(333,118209782145156),(334,13758783636),(335,15053106167432971141196),(336,10000318516),(337,2535603292888878169749591465164820),(338,25636380763),(339,1121500773101920308),(342,1153060609606557748),(343,21542944862),(344,14094753691269427855407),(345,106115557081140),(346,1135012671898640540),(347,1607818055877165076),(349,106115691282591),(352,828762946817654836),(353,105015642783903),(355,11363716799950899028004),(360,34155954856766561480736800),(362,11806479192864413949969),(363,436884901539864605),(364,72846488539945769025134777),(367,139103321989175),(370,9334881264242776244252),(373,13134604257418516176932),(374,16711688304),(376,178125984538633),(383,139104395731118),(384,1843415),(385,139095066730549),(389,702644564997996597),(390,999917328669073543),(391,563003284097769503),(392,1204276),(393,828762947891413044),(394,950360687451996212),(396,14026965129),(399,4612194981814492168233),(402,132506722082952),(405,824251650474549300),(406,846774596413063205),(407,2535603292889062664220725773828137),(408,118210788663431),(410,309516143055693821953406476320),(411,13960265861),(412,4612235514763109081165),(413,115456917242671316058193964),(414,14020088513050675093573),(415,945841693789429813),(417,115457027923128060526034975),(418,68727597809768),(420,115758484614792717451845673),(422,210015110439015),(423,68727060881456),(424,108202919607636519910367311),(425,132506252222624),(427,1035890040393605161),(429,9335174010317412245661),(431,1035950524204638342),(436,210013230948383),(438,563016480854868028),(439,111225344864159682556985361),(442,4169428084750654242847),(444,1044962121035686024),(445,1153054011261837488),(446,886463599641382996314285588558),(447,549501283859152966),(450,9224385467181551575197),(455,140754468503740),(457,166648580784930822),(473,13909313462568936202281),(474,36574286156398625085120553),(480,196825936961639),(483,945901049773373143450099654716),(491,68727597834343),(498,1720442134777831503),(508,123709488029855),(532,69520245219352135872135336),(534,13134604255219493142564),(536,13134644792564008910884),(538,139101174472756),(540,120410952949910),(541,77378373727299019824046183),(545,14429905055),(546,68727060807772),(559,1693422187489140777),(579,227064116862998),(581,4058747596118000214054),(596,1017936126030790834),(603,4501514517924540768297),(604,1441214009675620369),(614,1004369244336873510),(616,14430011413),(618,1860048775491149894),(620,4464634545523873603678),(621,16980582641),(623,13208765033582005379170),(628,544999333969068126),(646,1878034033922203674),(647,968375087236694163),(655,3468280652822214869014),(658,127008023027895),(659,62129319952454),(660,8560329705974398378119),(663,227057339318366),(670,1139534965237276850),(680,8523364137141049639047),(681,216055242866692),(682,218254266122244),(686,7010591510958058078358),(687,4058747597217847443497),(688,1711436585662906428),(689,4612122897831168360479),(690,1080963974516547638),(691,3547445),(693,37783433390988081605607456),(694,113949449821387974007775273),(696,14094452012774811615326),(699,25233924200),(702,563012082741026869),(710,3547433),(712,115154464471885767787733033),(713,217707194990636),(714,222105241501740),(715,224854020571180),(720,132506654990502),(722,132506252222623),(726,9445602261634255151261),(729,3547447),(730,222657145061452),(731,196271215091815),(738,3547457),(739,3252549),(741,3252551),(745,68727060881478),(751,13221642374),(763,3514721),(766,3416421),(767,3449189),(770,68727597760606),(771,3449191),(774,1441214007528095789),(775,93089686457301146481623046),(778,563012079855247401),(781,34156213174227390322515988),(782,563012082740887590),(785,15237560107816880586802),(787,562997785868541983),(788,1286291),(797,4464580473187998277652),(806,4464634540573453680672),(854,9150310206077084893214),(855,1157562001754161216),(861,131951059410985),(862,25636610142),(864,35063018228440243976405028),(866,210015110307871),(867,3416445),(868,71939646596756617003720870),(871,1720545488266518550),(873,2056340),(875,170427993726998),(877,3383679),(888,25636356147),(889,7932847631706153353351),(892,101709120978984),(894,127008023134358),(895,101712879157288),(898,122060220391559),(901,136905372737720),(903,1679508),(906,11363739315200122454036),(909,3320765255823988736044),(912,118210855846020),(914,140754468945981),(915,36574286156377732552056861),(916,1761428),(918,127557107761288),(919,3416373),(920,1139543210634780829),(921,118211594150023),(922,16107118697),(925,34154552751087973879250964),(926,140754467790909),(927,3449209),(928,131956831363177),(930,4464634540573453582368),(931,3383655),(933,139104060145843),(936,4612194981814492069920),(937,8892199939422498898056),(941,1711436584387518493),(944,137454121574547),(948,14899929238),(949,138555311251631),(950,37783211921946417083858982),(952,136901613240372),(956,14429618245),(958,1720442135448969310),(959,140754200043703),(962,105565935476894),(963,3121509),(964,13171538285660035973180),(965,127008694296791),(966,118210789040275),(967,14430027926),(968,7342632904285098229892),(971,210015110225951),(978,8523224525002509566087),(980,34155954856766561480679456),(983,21542846558),(986,1612355193964904486),(987,1085494518889906311),(989,9298194926832661831741),(990,16711606441),(996,1603338096756564009),(998,1139531116677685405),(1000,210014103674911),(1002,122609976574111),(1003,118211594543263),(1004,196820165517382),(1008,227055459819542),(1010,208915598811196),(1014,208915598811228),(1015,210014908588079),(1017,15503966423),(1023,13134604257418583793732),(1025,1441220604597854240),(1027,118207567093831),(1029,25636487227),(1032,118211594346631),(1034,59847953106111429574983815),(1035,115455884166449796097622060),(1038,106113677393950),(1043,140752589152413),(1047,1044962121573073032),(1049,1761301),(1050,119861197504711),(1054,1085495066833854599),(1056,1153060609606942930),(1057,7010591510957521100935),(1060,139104932602040),(1061,139104932520000),(1064,14020088513050138124341),(1065,106389051217826614702506001),(1067,139104932864184),(1071,210014305050718),(1074,36876406948852789460844624),(1075,1761476),(1079,118210789040263),(1081,1720453),(1083,1286277),(1085,123709957578897),(1087,14020088509750529499165),(1088,228706539700328),(1089,1153060608667033757),(1090,1153060609606557853),(1091,1761413),(1093,118211594543254),(1100,131957301747884),(1103,4169428079252425056287),(1106,11363757332347545362452),(1108,1761485),(1109,138003609215111),(1113,15503909014),(1114,123708950970527),(1124,1441205211435073565),(1127,1085495068646211720),(1132,15101280465),(1141,139104932602039),(1144,11364140169102063190052),(1146,1612355194434936870),(1147,3505273228957730586668),(1148,7121262956101197283358),(1149,4280153591239049347108),(1150,1212502),(1159,7711247990048605061168),(1160,1044962120431878255),(1162,4612208489316651556924),(1165,126039962567258714640031764),(1169,85768417058849),(1170,139104060399804),(1172,140752589545631),(1173,4169428083100715753513),(1179,9445818460806728515759),(1180,1720437186975424543),(1182,9335133477369466421405),(1185,15436030057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1be16f81c10d21 0x32a038c21d0a61 0xa9c0da80090176 0x37629f82088167) (w 0x2292072c5fd0859 0x197a074c72f04e2 0x832075c0d70c2a 0x1e3a077c28f07b2)) (q (w 0x1d4c32f40f38e42 0x4ee1aa812a823f 0x54626986f10a62 0x10a2008c01100d1) (w 0x1a610380d9056a 0x36632d81070cb9 0x19ca02cc0590cd1 0x19a2086c111021a))) (q (q (w 0xb2c0bf41979246 0x7600e866682ff 0x8ca089c1130cd1 0x174025803f0342) (w 0xb0c04f80990496 0x6d4160824504b2 0x36c08282070cde 0x44c32b805902fe)) (q (w 0x640358240807f 0x7ac02d82c30496 0x264004825503ee 0x30405d80db040e) (w 0x1640898657007e 0x81c14c403f820a 0x16e385866c8097 0x7dc3388273063e)))) (q (q (q (w 0x36c103809905ca 0x1ae32f800b0cd6 0x12c1c481c300f1 0x1ac01e8037054e) (w 0x4140bf803f0cde 0xfc0bf866f01ae 0x50c30e805a806f 0xb0c32f824103b6)) (q (w 0x2412a86710656 0x30405d809905ca 0x2c085866b0cba 0x36c103866f0cae) (w 0xde01b803f02fe 0xde01b807b0581 0x65c16583f90039 0xc7a00ec03701b2))) (q (q (w 0x196c335866d0512 0x215c32f85430ce2 0x19bc122815d09fa 0x81c3d28197003a) (w 0xfe01b80d90182 0x1a2025c2a10581 0x81c150885704ae 0x2ec00481bf0016)) (q (w 0x65c06c82cb0096 0xdc00e866f007e 0xb2c039866e803b 0x197a00ec01d0422) (w 0x11cc32f40378f7a 0x12e1ff830c807f 0x5e202dc11b02a5 0x12740b2406989e2))))) (q (q (q (q (w 0x1ce045808880d7 0x3203cc4f50201 0x1414158400d88a2 0x26607e80f88113) (w 0x197a04fc4f10545 0x7b432f40d788e2 0x40609c865e81fb 0x197a089c1e50cbd)) (q (w 0x11d432f413983e6 0x596233865e82a7 0x197a0bcc46d0cbd 0x94432f417f84ba) (w 0x676113865e8337 0x197a0d0c1f50cbd 0x13c32f405580aa 0x4f609e865e809f))) (q (q (w 0x197a0d4c2290cbd 0x56432f415782ae 0x56e0ad865e82b3 0x197a0b0c1610cbd) (w 0x14c32f415f82be 0x6060c0865e80a7 0x197a0aec15d0cbd 0x61432f409d813a)) (q (w 0x60e0c1865e830b 0x197a0c5c18b0cbd 0x5bc0b54187830e 0x5b60b7816c82d7) (w 0x98a09fc16f027d 0x5bc11541b582de 0x19e278806682df 0x14c20dec1390315)))) (q (q (q (w 0xa520dfc6db093a 0xafc12382e302ae 0x13fa0abc19b018a 0x6ec0a841c3813a) (w 0x1a411882350406 0x61a0a8c5050a62 0x6860d0815f02ca 0x640c0850f0011)) (q (w 0x6060cd81bc8033 0x19b417684db0d49 0x6f628888848377 0x2620e5c00b0cd5) (w 0x137c1de409988f2 0x14c405483df099e 0x18dc2d986d709b2 0x13e431586db0e8e))) (q (q (w 0x18320e8c49309de 0x70433141d58502 0x83c254883483af 0xee4004878f084a) (w 0xbd4179829b0a4a 0x22020edc3951022 0x1174276828501f2 0x264316845e83cb)) (q (w 0x54c27f409988ba 0xc240b0844683db 0x2440d1862c83e7 0xcc20d1c63b0aee) (w 0x54c0e141f5860e 0x7fe45487d48387 0x8260a9817f09fd 0x1b6c42f880709a9)))))) (q (q (q (q (q (w 0x1b1c36d8150841b 0x18dc316862b0b66 0x1e44437800882a3 0x294010824c842b) (w 0xbdc1ef85268043 0xe7a10ec78f0ed2 0x9cc2b8422383b6 0x161c2c280f90db6)) (q (w 0x7fe0ff8084844f 0x143c12181c702d9 0x34205fc20f017e 0x9f406a41c7878e) (w 0x8a643b800881ab 0x10aa115c5050675 0x4ce27984830266 0x13cc14684830f12))) (q (q (w 0x83c053829c8477 0x5740638312847f 0x7433140c78352 0x75e0eb86708483) (w 0x922123c1e106dd 0x5840c340bb8176 0x19dc08486828497 0x40c1854109821a)) (q (w 0xc7401780530632 0xbcc18288b30642 0x4361e18332805f 0x13ea0dbc1b70255) (w 0x194337425181ae 0x6440c9893c84a7 0xd64199853d03b2 0x54c18384250646)))) (q (q (q (w 0x18a40fa88a9006e 0x94c00580850372 0x8c34341918cde 0x6441ca867d05ae) (w 0xccc21280728047 0xc2c053888b1152 0x1ca44398073872a 0x8c0c9c00b072a)) (q (w 0x23c00440238322 0x14cc074864e8323 0x26c399800881d3 0x3a41ca86750d02) (w 0x1ca4439803707be 0x14141428395010a 0x3a633783d9061e 0x19c20ecc2c30ab9))) (q (q (w 0x1f22011c02301d2 0x22074c131056e 0xcfc45942539022 0x19ba12bc3950e52) (w 0x1b6c37842598396 0xbbc01287c90bf6 0x20cc042886707be 0x19a2011c2590046)) (q (w 0x8e011825d8602 0x2fe0058007017d 0x94a12fc2af059d 0x94e43981930c52) (w 0x98e25782ed0cc9 0x5fc28042698046 0x9b6207886484d7 0x198c35d84930abd))))) (q (q (q (q (w 0x69c0dd80770cd6 0x6c444c835906ca 0xd6c0bf81bd0666 0x2124475853b1106) (w 0x64c0dc81f50cca 0x2c011808510ce 0x3203bc51904d2 0x3627a82610e7a)) (q (w 0x5a2038c49300e1 0xbbc3be864f0bfa 0x1414042886707be 0x8c35286a10d3e) (w 0x5c433640238016 0x1dc005866b0ce2 0x82404283df04d2 0x8e13480770046))) (q (q (w 0xe7c439852500e5 0x19ba039c3950e52 0x45c0ab40238046 0xb7c0e0869880ef) (w 0x55e1f3892a810b 0x31407e811303b1 0x164a03bc19b00ee 0x8a20d3c27d051a)) (q (w 0x23e1ca808f1022 0x7f404980950001 0x16cc2b381630003 0x1db40838649029e) (w 0x7f414180970ac2 0xaec173410789e6 0x2c405585548363 0x2c60b0818a8157)))) (q (q (q (w 0x16842d981c90525 0x158c36281430caa 0x3f40d841bb860a 0x220d8c5ad022e) (w 0x5fc42441c98096 0x2a40bb87d882ff 0xe5403f821d05ee 0xb7c0b7407f8926)) (q (w 0xb5c3424177845a 0x5fc33241d98cf6 0x13ec104854c82ff 0x5fe180817f02a6) (w 0xe5439981b90325 0x1fe03f82588327 0x149c040827500bd 0x1e41f3802d06ea))) (q (q (w 0x1a5424981930d02 0xdc349800b006e 0x19bc0bf807f0cde 0x197202fc66d0602) (w 0x19ac0ab807f8326 0x17c336866f0016 0x13f40bb866882af 0x19bc0ab86710d5e)) (q (w 0x4c335415780be 0x17c336866f0016 0x1de4218415782ae 0x190c04f85ff0122) (w 0x4c422d87ed08f2 0x1a5447586b50a0a 0x17ea0bbc00b0d3e 0x943e484d30a5e))))))) (q (q (q (q (q (q (w 0x1a041f3886705de 0x19b4249819304a6 0x19b40bb8833072a 0x4c423c809e804b) (w 0x1a4a04fc50508aa 0x1dfc09b41778602 0x4de01286af02ee 0x5de00583010d55)) (q (w 0x5fe2798565065d 0x5fc04f81db09a1 0x141433681770926 0x8c0ab8025026e) (w 0x19b2012c05f0cde 0x1a0204fc00b06ae 0x1a540ee83750326 0x1fa09bc00b0d2e))) (q (q (w 0x1fe0ee81cb06ea 0x204422181b903b1 0x27c09b807f072a 0x974012866f00be) (w 0x1dac0b68248804b 0x29c11f876104de 0xccc1d08325002e 0x1f5c04787690872)) (q (w 0x2c21284db018a 0x11bc27f816f1022 0x5e1ca84af05da 0x1b5c163814f0021) (w 0x7f408381630eda 0xea400b80370cc6 0x159c2d9800b0cd6 0xa1427985210c92)))) (q (q (q (w 0x19c4187865d0a0a 0x12bc176866509b6 0x19bc012802304ba 0xbe41f6837e8023) (w 0x21dc0c840178a0a 0x6c408982948047 0x7140c540258b5a 0x214351405f8646)) (q (w 0x43c04b407f8d6e 0x85c056821a810b 0x27e0088666811f 0x19bc00583030d69) (w 0x140429d8664815b 0x31633781530dfe 0xa0c24987af1191 0x2b44958671018a))) (q (q (w 0x19b4331809f07c6 0x31636d885e815b 0x19bc083c84b0ce1 0xf8c168866a821f) (w 0xdc141800b03ba 0x43e337810f0cda 0x2b40878111020d 0x7b204fc09f0cde)) (q (w 0x19b430a80ad8dfe 0x198a083c28f0cde 0x17144644097812e 0xa3c23c80ef0c92) (w 0x27e04f81070cda 0x196a077c15304d5 0x10ea04fc669013e 0x186a083c3ef11f2))))) (q (q (q (q (w 0x1964249847703be 0xb7409186950a5a 0x14e4005816f05be 0x193c3be410f90ae) (w 0x43c0e0869f1236 0x29c04588410a06 0xf7c109835f066e 0x12446c841f082a)) (q (w 0x13ec048844b02a6 0x44005866d00c2 0x27c33786710a72 0x14e40a984fa8117) (w 0x215a091c66f021f 0x27c338812302de 0x4de04582cb0cde 0x236420f81050e75))) (q (q (w 0x14e403080490122 0x55e04f866f006e 0x22c1418671026e 0xe6419b80a6826f) (w 0x1054109839f06be 0x12407488d905de 0x18427d809102a6 0x22c14181370d62)) (q (w 0x2c00886710a72 0x3ba045c09f0cde 0x3a633280a78a8e 0x19bc14780eb013d) (w 0x19d2045c66d0116 0x29a09bc2df0382 0x19e405b86750026 0x19bc09b867f0016)))) (q (q (q (w 0x4de0878670814f 0x13d4098847711f5 0x5bc0ab82730a5a 0x14e442b813703ba) (w 0x19bc00586790ce2 0x27c33d80a70cee 0x15f433c41378116 0x29c33b866f0016)) (q (w 0x22c33d809f026e 0x3bc29d86708117 0x198a04fc66f0cca 0x19c429d88eb001a) (w 0x1994337809f04b2 0x8c411c80e0801b 0x2052053c49303fa 0x8bc32b81430782))) (q (q (w 0x17142d986070972 0x38405486550ca2 0x124c44f80a70cba 0x3fc027866303fa) (w 0x22c33381cb006e 0x3400886690cde 0x1f2406285fa814f 0x89c2e3817b05e2)) (q (w 0x51c23b847b0b26 0x6b403c848b0d82 0x115424984f50262 0x96433483e303ba) (w 0x44333800d014e 0x1972006c66d0ce2 0x246c413864f1272 0x43c048866d08aa)))))) (q (q (q (q (q (w 0x14e4005866b00c2 0x44333800d0ce2 0x22006c08b0cde 0x19a2029c053009e) (w 0x1e6008866707c6 0x2e2045c0ad0cdd 0x22c0e58079050a 0x72a03cc00d0cde)) (q (w 0x199c33783e302e2 0x1e40088669001a 0x2dc33140798cda 0x72c07480130cca) (w 0x4e03c866f001a 0x34009828501d5 0x3633680790cde 0x1a4c009c8570ce1))) (q (q (w 0x8641c982c680f3 0xc3c338408b83fa 0x19400640a78cba 0x136c33840658cde) (w 0x942056c66f001a 0x19bc00686690a86 0x19bc131800c818b 0x2454208825e81c3)) (q (w 0x1943388505050a 0x38433483e309ea 0x312032c0110cce 0x1af2032c065080a) (w 0xa1422880f90c9e 0x4433383e3015a 0x2c33580e100ca 0x55433440118cde)))) (q (q (q (w 0x36006866f0022 0x46354806f0d35 0x1960eb82df0ce1 0x6429484e50aa1) (w 0x4e40cd8181030a 0x200a00cc15f02ca 0xf3c40b871b0816 0x8ea037c50507ca)) (q (w 0x4435340ad8846 0x18a40e483328023 0x3163e688a910ee 0xffc1fe802f0665) (w 0x7c008402f8fe6 0x14d426783508023 0xbf200fc53101a6 0xf5414f40d38936))) (q (q (w 0x4741c2833281c3 0x3a638788b50da6 0x1ffa075c3d70019 0x3a2077c33d0902) (w 0x6fc03740e98232 0x18dc31585c50db6 0xdb427c80ad07aa 0x29c017866b1286)) (q (w 0x1464336803f09de 0xc04334800d0a0a 0xbc4a184f880df 0x29e01f800d09de) (w 0x196c3ad86430e7e 0x188c041808a815b 0x16cc2b387470066 0x18dc31584230c76))))) (q (q (q (q (w 0xbc053866b1286 0x36c03b866303fa 0x19b401f84ef015a 0xc04334800d0a0a) (w 0x6ea041c06f0cca 0x19a400c866303fa 0x250c30240198cba 0x19741f380198032)) (q (w 0xc04336800d0cd2 0x1be041806f0cca 0x8ac1c183770219 0x124423b8481098a) (w 0x172c070837d0a3a 0x1b6c0d3859707ca 0x1ac21186c70e8e 0x19ac4a1862d0c56))) (q (q (w 0x1dc01780a70cc6 0x199c282803f09de 0x196c13e828d001a 0xa143328139051e) (w 0xf9c00c866480ef 0x3433386690cba 0x1bc142866900ee 0x6633686670602)) (q (w 0x13bc01789430c99 0x19740cb800d007e 0x19740628669005a 0xc043348671005a) (w 0xb6333866d0032 0x16cc3a380330001 0x18dc31584230c76 0xbc053866b1286)))) (q (q (q (w 0x7f401f800d0cce 0x198c336865b01ea 0x19c401686650076 0xb62000c00d0032) (w 0xba41bd82bb0912 0x1f3408b80250666 0x199c00087310552 0x199429f8139007e)) (q (w 0x19b400c8671005a 0xb1c1b482648003 0x159c36d814d029e 0x18ac04380950126) (w 0x250c27c863b0c6e 0x13bc32d82570cd6 0xcca012c00d07ce 0x14fc0de82ff126e))) (q (q (w 0x432e80250e62 0x199409c803b0cc6 0x19c401f800d005a 0x19b400c83010cd2) (w 0x34c3da40018cce 0x14c0c3814311ea 0x4a42e8855500fa 0x2f4047818d0b26)) (q (w 0x159c3a3803303de 0x18ac31984230b66 0x29c33589430c6e 0x3433384ef005e) (w 0x9ec0fe8139007e 0xec331866d0516 0x432d82830cca 0x9600680190ce2)))))))) (q (q (q (q (q (q (q (w 0x1b5c0f780ab0b25 0x21c2d98567029a 0x19ac4a184f90c6e 0x9432e83e704ae) (w 0x199401d866303fa 0x196c13d82830516 0x19a4338800d09de 0x433380190602)) (q (w 0x249425f8724804b 0xc8c1bb83330a22 0x21dc31480530e42 0x9cc338803f1152) (w 0x19b400c8001004a 0xc0433340018cce 0x9603986668033 0xb605481730dad))) (q (q (w 0xbe006866309de 0x22cc335874103a1 0x12bc0128663005e 0x9600686670002) (w 0x2841ff83fd0055 0xae3338025072a 0x1e3437e802d0cc5 0x23644178053073a)) (q (w 0x13bc0bc878b060a 0x199c00084af001a 0x21ec0e98656805b 0x135408a83df006a) (w 0x1b6c40581d510be 0x18dc31586650b8a 0x3ac0e884f900ca 0xb433587410926)))) (q (q (q (w 0x12bc006866709de 0xac32e80250002 0x1cd424884e8804b 0x13bc331815f088e) (w 0x19a41f38001095e 0x34015865d004a 0xb6333830502f2 0x1b6c0a189110fa1)) (q (w 0x1cd427c862b010e 0x13bc0bc8305005a 0x19a41f38001095e 0x199c015865d004a) (w 0x1d0426c402d801a 0x19a41f3802d0cd6 0x12bc00684ef004a 0x6015865d0002))) (q (q (w 0x141423c826d0035 0x9610780ba8037 0x14c46787b70bbd 0x114012402b807e) (w 0xc94199402582be 0x195c078805506f2 0xfc04b8085020a 0xac0128663070e)) (q (w 0x3400080290ce2 0xbe40e8352805b 0xb432d809b01d1 0xac07a802f0cca) (w 0x5040d0402d8cd2 0x3b432b805d00aa 0x234082810b01b2 0x924142825f0196))))) (q (q (q (q (w 0x57c022820f0cca 0xfbc31386630006 0x14003802d0cba 0x341d486690056) (w 0xa43388505095e 0x400683bf0002 0x3540718802800b 0x3427783d30456)) (q (w 0x9c048860e800f 0x1c32d802301d2 0x1584428865d0902 0x19943cb82850112) (w 0x18dc2b385c50006 0x4cc31586db0d8e 0x13bc27c862d0bfa 0x3403a85050846))) (q (q (w 0xa14064808a800f 0x1e5c019802f0cca 0x804003866303fa 0x108c03a84af0a0a) (w 0x1b1c31b85670b66 0x18ac36d87470c5a 0x13bc334817d09f2 0x143358001001a)) (q (w 0x160068001077e 0xa1424886f90d91 0x1cd423c80b5068a 0x1d4022822d09de) (w 0x14336800d0002 0x19aa003c15f02f2 0x140038741024a 0x40a003c00d0002)))) (q (q (q (w 0x197424880e903e6 0x196c36d8797068a 0x68c27c828f0c56 0x19b427781790e6a) (w 0x40068075000a 0x1d2003c0070cc6 0x1c335800d07ae 0x4002866d0cd2)) (q (w 0x60068001077e 0x18b4090829701f1 0x11740f284f90cca 0x199c03a800109de) (w 0x16334800d04ba 0x1d400280990cd9 0x34000825d0cce 0xf9c37888f0800b))) (q (q (w 0x1427784430cba 0x1c52003c395001a 0xe54003866304e2 0x1b6c31b85670262) (w 0x13bc22e84f90c56 0x6333800d0002 0x3400083bf0009 0x6bc054820c8003)) (q (w 0x852002c4930c56 0x44419a4007817e 0x7ec196400d8512 0x4ac0a2822f02ea) (w 0x6ac1398279036e 0x16cc2c686c701a2 0x18dc31683b30b8a 0x13ac282834509f2)))))) (q (q (q (q (q (w 0x12dc33640238002 0x6ca013c6630cd6 0xf6400640298002 0xb6000825a801b) (w 0x41088207000d 0xbe1ec824e800f 0x115c0a484cd0ad9 0xd639083228067)) (q (w 0xee02680510011 0x7aa026c00103d1 0x40fb40518002 0x196000813480bb) (w 0x1ea037c0010449 0x410f40738002 0x1ee00080a480ef 0x81a03ec0010441))) (q (q (w 0x421a40838002 0x22e0008188810b 0x1dc2046c0010465 0x4126408f8002) (w 0x24e00082b28123 0xab204ac00104a9 0x410240978002 0x26e00083108133)) (q (w 0xa82050c0010415 0x418a40a58002 0x2ae00081f0814f 0x15a056c00101b9) (w 0x410840578002 0xc60008030816b 0x33a05dc0010259 0x403340bd8002)))) (q (q (q (w 0x276000809c80cf 0x2ca062c0010339 0x409e40b38002 0x76000801c8193) (w 0x402065c0010351 0x40e140cf8002 0x31e00080c681a7 0x902010c0010041)) (q (w 0x13c19140018002 0x9e4143813a81ab 0x3660688605068a 0x17206dc0c50179) (w 0x1cc47e40bb8176 0x18c42981e281bb 0xa9424d85b50b36 0x53400f8595031a))) (q (q (w 0x9dc3a386db0bee 0x18ac31a80870332 0x15dc3a283e70e4e 0x19740da865b09da) (w 0x424331866f1286 0x62a00fc43301ba 0xfc0a180a100a6 0x73c019808704e6)) (q (w 0x1d142bb83e70e4e 0x250c32e865b09da 0x42400f86630cde 0x7e332843301ba) (w 0x24029807d0495 0x8dc0e7809b0742 0x1bf405487e10b76 0x198c1ca801f0cd6))))) (q (q (q (q (w 0x199401f888707ce 0x21fa019c1b50cba 0x13c058406389e2 0x15dc00481cf08ba) (w 0x16ec31580a1046e 0x2a428f87e104e6 0x7c33586fd08ca 0x197402c83e7110e)) (q (w 0xcc33186650cde 0x19a4333866d072a 0x221c3828008803f 0x7c0ff86668067) (w 0x16605283a0803f 0x14203ec3950445 0x7a028c07b0192 0x121a00fc66700fa))) (q (q (w 0x19ac45987f30152 0x1cd42bb862b000a 0x19bc00f8663095e 0x16333807d0cce) (w 0x2b200fc03f0cd9 0x112c39a883d024e 0x14ac29f848c80fb 0x3ca043c085012e)) (q (w 0x221c06280850142 0x2b6062811e812f 0x6541b181130399 0x144428988ab0802) (w 0x33c0c140b1810e 0x10a067c0c501fa 0x2c2021c0a1072a 0x104067803d03fe)))) (q (q (q (w 0x14c4438009012e 0xf606280850142 0x193a021c1ff0085 0x14cc094866b01ca) (w 0x1374281804d0892 0xe7c043874b05de 0x10c0cf808509da 0x2b4067848d007a)) (q (w 0xf9c03e80970082 0x14c39080090cba 0xe54454888703fe 0x19c404280a10052) (w 0x324037403d818a 0x10605080a50012 0x21402080c70079 0xd201ec0c50ce2))) (q (q (w 0x148413980a100a6 0xd9c33686c7007e 0x1b1401784450c9e 0x221c1ec850507ce) (w 0x6c00f872c805f 0xff433589430666 0xcc0a5804b07be 0x28402080530e42)) (q (w 0x16200dc887072a 0x1b4379401f872a 0x7c02780c302b2 0xf4062801b0126) (w 0x6c017865c8037 0xa432d84ed018a 0x2ea00dc005007a 0x6c334401f80e6))))))) (q (q (q (q (q (q (w 0x524459866a8037 0xf9c36782670152 0x18ac36d86370b66 0x7fc32e402f89f2) (w 0xbe276845d005e 0x20c00781a50485 0x1401786630132 0x19bc33386690036)) (q (w 0x35c04e84fe800b 0x6e0698004801f 0x19ac32d800d0cc5 0x1c00586650ce2) (w 0x1e002801b110e 0x1c006c4db0cd9 0x1e00282ed0052 0x8604180210429))) (q (q (w 0x19a2014c785027d 0x2fc0104007800e 0xbe0fc866a8043 0xba010c0210cc5) (w 0x23c01040338016 0x1400d80070066 0x1e2db82ea800b 0x19c2002c0050ccd)) (q (w 0x1200dc00503ce 0x574421402181f6 0x18c32d40338196 0x84007866c806b) (w 0xf60558662801f 0x8bc1d783490de1 0x19c201fc149046a 0x4fa006c021001a)))) (q (q (q (w 0x20c04880950062 0x114401f4031816a 0x19542d9866b0846 0x19b201fc00b0d7a) (w 0xf8c01f803d08de 0x34010800f000a 0xc8c0e7890e801b 0x1f6402a82f70316)) (q (w 0x194412386070cae 0x39c42f81430c32 0x19ac0a984930102 0x199404e800b07c6) (w 0x3401081cb089a 0x2c006802f000a 0x304014400f8042 0x50c1398245011a))) (q (q (w 0x29405980810f52 0x4041803100f6 0xea433286630cd6 0x59c047800b07c6) (w 0x840068005001e 0x19442486708003 0x102007c0010036 0xbdc1b3815301aa)) (q (w 0x11341bf886504e6 0x72c23c81710172 0x84032850507c6 0x40068005001e) (w 0x115c1da40018cd2 0x3603980e8800b 0x3e22784ed01dd 0x1c6a00cc0190001))))) (q (q (q (q (w 0xd541f580d9001e 0x1d141a286050fde 0x200c31586db0bfa 0x1b1c03486370b8a) (w 0x141427684f90c5a 0x3c10183428037 0x6c07b81510462 0x1a42fe86370b66)) (q (w 0x1af4282862d0d8e 0x13b427c862b0db6 0x6e04d802a801f 0xc92010c00d0001) (w 0x37c286402988ca 0x1934068822b0057 0x196c01a828907b6 0x1b1c36d81ab0042))) (q (q (w 0x18ac32e83e90b8a 0x3c30286370c5a 0x32c33184ed09f2 0x6403a85050116) (w 0x6e00d8942801f 0x1972007c001001e 0x1b6c03a87970042 0x23da010c4f90c56)) (q (w 0x18b435e864d0056 0x1714144808907b6 0x13e431586db0c6e 0x8ac012866a8057) (w 0x14440180330012 0x198c041801d008a 0xd41ed83d30056 0x1a432e80210cb6)))) (q (q (q (w 0x3c03a85050f2e 0x18b436386370b8a 0x13b427c862b0db6 0x1e5c32e40098032) (w 0x2403a866501b6 0x13b427c862b0db6 0x400d80190002 0x4433840098cde)) (q (w 0x62007c3a9080a 0xfb4011401180ea 0x13e431586db0d7a 0x6e00c84ed08ba) (w 0x19ac07880290665 0x8ac08d805b0076 0xf6c1e986570136 0x3432d803505aa))) (q (q (w 0x18dc2e28001070e 0x18b4363850500d2 0x1b6c00887970cba 0x13b422e84f90c56) (w 0x8600e88030032 0x6e039801b0cc5 0x196c0028289038d 0x18dc2e2801b0cc6)) (q (w 0x18ac36d862d0d8e 0x64276845d09f2 0x4431b85c50042 0x13b4004845d09f2) (w 0x640078000800b 0x16940da400f800a 0x6c05e86648037 0x1b6c00087970cba)))))) (q (q (q (q (q (w 0x2422e84f90c56 0x14007801909da 0x400186648013 0x55433780050012) (w 0xb2001c66d0002 0x3432d400589ce 0x411e87970cba 0x1b6c00180110032)) (q (w 0xc22c84f90c56 0x7a004c01109d6 0x240914005800a 0x17c0f9400d8002) (w 0x12bc0bc81610612 0x154a007c04f0006 0x5a421585e1002a 0x16cc2fe8373015e))) (q (q (w 0x195432781e10672 0x1014298834f00e2 0x11e427885050002 0xbec2118493002e) (w 0x198c00c80030ba6 0x19ba006c00d0ce2 0x113400640118012 0x3600180110396)) (q (w 0x9cc21887870fc9 0x13fc02e81290896 0xe9c27380a705de 0x560018073005a) (w 0xc005802f011d 0x19c428280268037 0x44005801b10ae 0x3422d8001095e)))) (q (q (q (w 0x334023400d8006 0x63c1b2892902d6 0x105419983170636 0x236417984fb1132) (w 0x294024852d071e 0x2c030853900ee 0xea400184af036a 0x27a00dc0010032)) (q (w 0xe4033401f8012 0xd34038864f0672 0x5c23c827f0522 0x113403584230032) (w 0x3400f85050006 0xc05180090d32 0x10200bc00d003e 0x5c3598273001e))) (q (q (w 0x1a8c06280050cfa 0x612010c009001a 0xb840ad817900ae 0x4bc00780410126) (w 0x1b6c3cb86ad0d0e 0x1acc01087e50c7a 0x1014002867d002e 0x6400f80030002)) (q (w 0x3400486a3018a 0x6c42b400581a6 0x4338807f05be 0x3e002800d0012) (w 0x140e5845b096d 0x44001800f0a0a 0x1e40838170801f 0x2c03285470d2a))))) (q (q (q (w 0x1400786990d1e 0xc0008405001a 0x2002c0090032 0x1400880b50026) (w 0x1401b80108013 0xc0ee8750801b 0x1400e8009001a 0x543dd856a801f)) (q (w 0x742828519016a 0x3c23c84f1000a 0x2400180110016 0x4405b8000801f) (w 0x4a40034001800a 0x16443f28273011a 0x3400280110926 0x24001847909e2))) (w 0x2c00780010d3e 0x22 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h31 h44 h50 h59 h63 h64 h76 h100 h106 h110 h122 h123 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1245 57),(R Z2432 u127 127),Z3780⟩,⟨(R u1 Z411 1),Z1511,(R u50 Z2770 50),Z3965⟩,⟨Z761,(R u100 Z1796 100),(R (R Z3104 u108 108) u122 122),Z761⟩,⟨Z1029,(R u100 Z2048 100),Z3501,Z1029⟩⟩,⟨⟨(R u65 Z69 65),Z1328,Z2488,Z3830⟩,⟨(R u106 Z503 106),Z1538,(R Z2829 u53 53),Z4075⟩,⟨Z819,(R (R u100 Z1868 100) u108 108),(R Z3181 u64 64),Z819⟩,⟨(R u85 Z1103 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3564,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1389 u123 123),(R Z2641 u123 123),Z3875⟩,⟨Z555,Z1587,Z2906,Z555⟩,⟨(R (R Z934 u81 81) u114 114),(R u37 Z1913 37),Z3306,(R (R Z934 u81 81) u114 114)⟩,⟨(R u85 Z1156 85),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3617,(R u85 Z1156 85)⟩⟩,⟨⟨Z290,(R Z1443 u76 76),(R Z2672 u36 36),(R (R Z3923 u12 12) u76 76)⟩,⟨Z678,Z1647,(R u121 Z2941 121),Z678⟩,⟨Z972,(R u101 Z1996 101),Z3331,Z972⟩,⟨Z1202,(R u63 Z2385 63),Z3690,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1268 121),Z2437,Z3789⟩,⟨(R u65 Z440 65),Z1516,Z2794,Z4027⟩,⟨Z781,(R u100 Z1801 100),(R u57 Z3112 57),Z781⟩,⟨Z1039,(R u100 Z2055 100),Z3510,Z1039⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),(R u50 Z2562 50),Z3854⟩,⟨Z512,Z1542,Z2851,Z4131⟩,⟨Z883,(R u37 Z1879 37),(R (R Z3207 u110 110) u122 122),Z883⟩,⟨(R u85 Z1107 85),Z2170,Z3572,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R Z1393 u123 123),(R Z2646 u123 123),Z3879⟩,⟨(R Z559 u76 76),(R Z1603 u127 127),Z2911,(R Z559 u76 76)⟩,⟨Z945,(R u101 Z1938 101),Z3310,Z945⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3632,(R u85 Z1168 85)⟩⟩,⟨⟨Z331,(R Z1470 u31 31),(R u100 Z2681 100),(R (R Z3931 u12 12) u76 76)⟩,⟨Z690,Z1656,(R (R (R u121 Z2945 121) u122 122) u123 123),Z690⟩,⟨(R Z983 u81 81),Z2019,Z3341,(R Z983 u81 81)⟩,⟨Z1215,(R u63 Z2394 63),Z3727,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1282 u81 81),(R u44 Z2448 44),Z3817⟩,⟨Z459,Z1520,Z2806,Z4055⟩,⟨Z793,Z1811,(R u121 Z3137 121),Z793⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),Z3519,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u50 Z2567 50),Z3861⟩,⟨Z529,Z1546,Z2863,Z4150⟩,⟨(R u50 Z898 50),(R u101 Z1895 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R u50 Z898 50)⟩,⟨(R u85 Z1112 85),Z2181,Z3578,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1425,(R u50 Z2651 50),Z3883⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),(R u57 Z2924 57),Z618⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),Z3318,(R Z957 u17 17)⟩,⟨Z1187,Z2333,Z3644,Z1187⟩⟩,⟨⟨Z377,Z1496,Z2691,(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z721 u110 110),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 (R u50 Z2951 50) 57),(R Z721 u110 110)⟩,⟨Z990,(R Z2032 u36 36),Z3412,Z990⟩,⟨Z1223,Z2404,Z3752,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1311 u28 28),(R (R Z2484 u108 108) u110 110),Z3826⟩,⟨Z491,Z1532,(R u63 Z2815 63),Z4062⟩,⟨Z807,(R u100 Z1857 100),Z3158,Z807⟩,⟨(R u21 Z1078 21),(R u121 (R u106 Z2100 106) 121),Z3540,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1372,(R Z2618 u59 59),Z3866⟩,⟨(R Z534 u12 12),Z1580,(R Z2884 u64 64),(R Z534 u12 12)⟩,⟨Z920,(R u37 Z1907 37),Z3302,Z920⟩,⟨(R u21 Z1141 21),(R (R Z2219 u108 108) u123 123),Z3613,(R u21 Z1141 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1433,(R u50 Z2658 50),Z3902⟩,⟨Z648,Z1637,(R u57 Z2928 57),Z648⟩,⟨Z968,(R u101 Z1986 101),Z3323,Z968⟩,⟨Z1197,Z2345,Z3663,Z1197⟩⟩,⟨⟨Z404,Z1504,(R u50 Z2764 50),Z3954⟩,⟨(R Z747 u31 31),Z1782,(R (R (R Z3074 u28 28) u59 59) u64 64),(R Z747 u31 31)⟩,⟨(R Z1014 u28 28),(R u100 Z2044 100),Z3456,(R Z1014 u28 28)⟩,⟨Z1234,Z2415,Z3763,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R Z2434 u127 127),Z3783⟩,⟨(R u1 Z415 1),Z1512,(R u50 Z2771 50),Z3966⟩,⟨Z762,(R u100 Z1797 100),Z3105,Z762⟩,⟨Z1036,(R u100 Z2049 100),Z3505,Z1036⟩⟩,⟨⟨(R u65 Z70 65),(R Z1336 u122 122),(R u57 (R u50 Z2490 50) 57),Z3833⟩,⟨(R u106 Z504 106),Z1539,Z2838,Z4076⟩,⟨Z823,(R (R u100 Z1869 100) u108 108),(R Z3182 u64 64),Z823⟩,⟨(R u85 Z1104 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3566,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1390 u123 123),(R Z2642 u123 123),Z3876⟩,⟨Z556,Z1591,Z2907,Z556⟩,⟨Z936,(R u101 Z1932 101),Z3307,Z936⟩,⟨(R u85 Z1157 85),Z2276,Z3618,(R u85 Z1157 85)⟩⟩,⟨⟨Z291,(R Z1445 u76 76),Z2678,(R (R Z3924 u12 12) u76 76)⟩,⟨Z684,Z1653,(R u121 Z2942 121),Z684⟩,⟨Z980,(R u101 Z1998 101),Z3333,Z980⟩,⟨Z1205,(R u63 Z2388 63),Z3716,Z1205⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),Z2439,Z3792⟩,⟨(R u65 Z441 65),Z1517,Z2799,Z4030⟩,⟨Z785,Z1808,(R u63 (R u57 Z3117 57) 63),Z785⟩,⟨Z1040,(R u100 Z2056 100),Z3512,Z1040⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),(R u50 Z2563 50),Z3858⟩,⟨Z524,Z1543,(R (R Z2856 u117 117) u127 127),Z4134⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3209 u110 110) u122 122),Z894⟩,⟨(R u85 Z1108 85),(R u44 Z2175 44),Z3574,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,Z1421,Z2647,Z3880⟩,⟨(R Z560 u76 76),Z1606,(R u57 Z2915 57),(R Z560 u76 76)⟩,⟨Z946,(R u101 Z1941 101),(R Z3311 u127 127),Z946⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),Z3635,(R u85 Z1170 85)⟩⟩,⟨⟨Z334,(R u85 Z1475 85),Z2682,(R (R Z3933 u12 12) u76 76)⟩,⟨Z695,Z1657,(R u57 Z2947 57),Z695⟩,⟨(R Z984 u81 81),Z2025,Z3372,(R Z984 u81 81)⟩,⟨Z1217,(R u63 Z2398 63),Z3729,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,(R Z2459 u64 64),Z3820⟩,⟨Z465,Z1527,(R u63 Z2811 63),Z4056⟩,⟨Z797,(R Z1817 u97 97),(R u121 Z3138 121),Z797⟩,⟨(R u85 Z1066 85),(R u57 Z2083 57),Z3521,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1365 u28 28) u59 59),Z2594,Z3862⟩,⟨Z530,Z1548,Z2866,Z4151⟩,⟨(R u50 Z901 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R u50 Z901 50)⟩,⟨Z1129,Z2188,Z3579,Z1129⟩⟩,⟨⟨(R u100 Z183 100),Z1427,Z2652,Z3884⟩,⟨(R Z643 u5 5),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u57 Z2925 57),(R Z643 u5 5)⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),Z3319,(R Z959 u17 17)⟩,⟨Z1190,Z2339,Z3645,Z1190⟩⟩,⟨⟨Z400,Z1500,(R u100 Z2692 100),Z3940⟩,⟨(R Z723 u110 110),(R u106 (R u100 Z1749 100) 106),(R u57 Z2953 57),(R Z723 u110 110)⟩,⟨Z1008,(R Z2033 u36 36),Z3424,Z1008⟩,⟨Z1226,Z2409,Z3756,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1312 u28 28),(R Z2485 u110 110),Z3827⟩,⟨(R u106 Z492 106),Z1533,(R u63 Z2823 63),Z4069⟩,⟨Z812,(R u100 Z1860 100),Z3178,Z812⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3546,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1373,Z2630,Z3868⟩,⟨Z550,Z1582,(R Z2885 u64 64),Z550⟩,⟨Z921,(R u37 Z1908 37),Z3303,Z921⟩,⟨(R u21 Z1142 21),(R (R Z2220 u108 108) u123 123),Z3614,(R u21 Z1142 21)⟩⟩,⟨⟨Z284,Z1435,(R u50 Z2660 50),(R (R Z3918 u12 12) u76 76)⟩,⟨Z671,Z1639,(R (R u57 Z2929 57) u59 59),Z671⟩,⟨Z969,(R u101 Z1987 101),Z3325,Z969⟩,⟨Z1199,Z2349,Z3665,Z1199⟩⟩,⟨⟨Z405,Z1506,(R u50 Z2765 50),Z3957⟩,⟨(R Z748 u31 31),Z1785,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z748 u31 31)⟩,⟨(R Z1015 u28 28),Z2045,Z3460,(R Z1015 u28 28)⟩,⟨Z1235,Z2417,Z3775,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),Z2435,Z3784⟩,⟨(R u65 Z434 65),Z1513,(R Z2777 u53 53),Z3977⟩,⟨Z777,(R u100 Z1799 100),(R u63 (R u57 Z3106 57) 63),Z777⟩,⟨Z1037,(R u100 Z2050 100),Z3508,Z1037⟩⟩,⟨⟨(R u65 Z71 65),(R Z1337 u122 122),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3835⟩,⟨(R u106 Z505 106),Z1540,Z2839,Z4077⟩,⟨(R Z824 u76 76),(R (R u100 Z1870 100) u108 108),(R Z3184 u64 64),(R Z824 u76 76)⟩,⟨(R u85 Z1105 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3568,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1391 u123 123),(R Z2644 u123 123),Z3877⟩,⟨Z557,Z1596,Z2908,Z557⟩,⟨Z941,(R u101 Z1934 101),Z3308,Z941⟩,⟨(R u85 Z1159 85),(R u37 Z2278 37),Z3619,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1446 u76 76),(R u100 Z2679 100),(R (R Z3925 u12 12) u76 76)⟩,⟨Z687,Z1654,(R u121 Z2943 121),Z687⟩,⟨Z981,(R u101 Z1999 101),Z3337,Z981⟩,⟨Z1213,(R u63 Z2390 63),Z3722,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1274 121),(R u44 Z2442 44),Z3793⟩,⟨(R u65 Z443 65),Z1518,(R (R Z2802 u114 114) u117 117),Z4046⟩,⟨Z787,Z1809,(R u63 (R u57 Z3118 57) 63),Z787⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2057,Z3515,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z99 1),Z1341,(R u50 Z2565 50),Z3859⟩,⟨Z525,Z1544,(R (R Z2858 u117 117) u127 127),Z4138⟩,⟨(R u50 Z896 50),(R u101 Z1889 101),(R (R Z3210 u110 110) u122 122),(R u50 Z896 50)⟩,⟨(R u85 Z1109 85),(R u44 Z2177 44),Z3575,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1422,(R u50 Z2648 50),Z3881⟩,⟨(R Z561 u76 76),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u57 Z2918 57),(R Z561 u76 76)⟩,⟨Z954,(R u37 Z1960 37),(R Z3314 u127 127),Z954⟩,⟨Z1180,(R Z2325 u110 110),Z3639,Z1180⟩⟩,⟨⟨Z343,(R u85 Z1481 85),(R u100 Z2683 100),(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z719 u110 110),Z1658,(R u57 (R u50 Z2948 50) 57),(R Z719 u110 110)⟩,⟨(R Z985 u81 81),Z2026,Z3385,(R Z985 u81 81)⟩,⟨Z1219,(R u63 Z2399 63),Z3742,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1309 u28 28),(R (R Z2482 u108 108) u110 110),Z3823⟩,⟨Z476,Z1529,Z2812,Z4058⟩,⟨Z805,(R u100 Z1845 100),(R u121 Z3150 121),Z805⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 (R u106 Z2093 106) 121),Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2615 u59 59),Z3863⟩,⟨Z531,Z1550,(R Z2880 u64 64),Z4152⟩,⟨(R u50 Z903 50),Z1905,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u50 Z903 50)⟩,⟨(R u21 Z1130 21),(R Z2196 u59 59),Z3591,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1429,Z2654,Z3886⟩,⟨Z645,(R (R Z1632 u28 28) u64 64),(R u57 Z2926 57),Z645⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),Z3321,(R Z962 u17 17)⟩,⟨Z1191,Z2343,Z3649,Z1191⟩⟩,⟨⟨Z401,Z1501,(R u100 Z2693 100),Z3945⟩,⟨Z724,(R u106 (R u100 Z1753 100) 106),(R u57 (R u50 Z2955 50) 57),Z724⟩,⟨(R Z1011 u28 28),(R u100 Z2042 100),Z3427,(R Z1011 u28 28)⟩,⟨Z1227,Z2412,Z3758,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1314 u28 28),(R Z2486 u108 108),Z3828⟩,⟨(R u106 Z495 106),Z1536,(R u63 Z2824 63),Z4070⟩,⟨Z813,(R (R u100 Z1865 100) u108 108),(R Z3179 u64 64),Z813⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),Z3551,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1375,Z2636,Z3873⟩,⟨Z551,Z1584,Z2893,Z551⟩,⟨Z923,(R u37 Z1910 37),Z3304,Z923⟩,⟨(R u21 Z1145 21),(R (R Z2221 u108 108) u123 123),Z3615,(R u21 Z1145 21)⟩⟩,⟨⟨Z287,Z1438,(R u50 Z2662 50),(R (R Z3919 u12 12) u76 76)⟩,⟨Z672,Z1644,(R u121 Z2939 121),Z672⟩,⟨Z970,(R u101 Z1988 101),Z3327,Z970⟩,⟨Z1200,(R Z2351 u42 42),Z3668,Z1200⟩⟩,⟨⟨Z406,Z1507,(R u50 Z2766 50),Z3958⟩,⟨(R Z749 u31 31),(R (R Z1787 u33 33) u36 36),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z749 u31 31)⟩,⟨Z1020,Z2046,Z3491,Z1020⟩,⟨(R u57 Z1239 57),Z2421,Z3776,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),(R u44 Z2436 44),Z3787⟩,⟨(R u65 Z437 65),Z1515,Z2793,Z3978⟩,⟨Z780,(R u100 Z1800 100),(R u57 Z3111 57),Z780⟩,⟨Z1038,(R u100 Z2054 100),Z3509,Z1038⟩⟩,⟨⟨Z88,(R Z1338 u122 122),(R u50 Z2554 50),Z3841⟩,⟨(R Z506 u76 76),Z1541,Z2842,Z4124⟩,⟨(R Z825 u76 76),(R u37 Z1873 37),(R (R Z3205 u110 110) u122 122),(R Z825 u76 76)⟩,⟨(R u85 Z1106 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3570,(R u85 Z1106 85)⟩⟩,⟨⟨Z139,(R Z1392 u123 123),(R Z2645 u123 123),Z3878⟩,⟨Z558,(R Z1601 u127 127),Z2910,Z558⟩,⟨Z943,(R u101 Z1937 101),Z3309,Z943⟩,⟨(R u85 Z1166 85),(R u101 Z2313 101),Z3620,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1447,Z2680,(R (R Z3930 u12 12) u76 76)⟩,⟨Z689,Z1655,(R u121 Z2944 121),Z689⟩,⟨Z982,Z2011,Z3339,Z982⟩,⟨Z1214,(R u63 Z2392 63),Z3725,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),(R u44 Z2446 44),Z3797⟩,⟨Z455,Z1519,(R (R Z2804 u114 114) u117 117),Z4050⟩,⟨Z791,Z1810,(R u57 Z3124 57),Z791⟩,⟨(R u85 Z1060 85),Z2064,Z3517,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u50 Z2566 50),Z3860⟩,⟨Z528,Z1545,Z2859,Z4139⟩,⟨Z897,(R u101 Z1891 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z897⟩,⟨(R u85 Z1111 85),(R u44 Z2179 44),Z3577,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1424,(R u50 Z2649 50),Z3882⟩,⟨(R Z563 u76 76),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u57 Z2923 57),(R Z563 u76 76)⟩,⟨Z956,(R u37 Z1961 37),Z3317,Z956⟩,⟨Z1182,Z2332,Z3641,Z1182⟩⟩,⟨⟨(R Z348 u69 69),(R u85 Z1488 85),(R u100 Z2690 100),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z720 u110 110),Z1712,(R u57 Z2950 57),(R Z720 u110 110)⟩,⟨Z989,Z2031,Z3395,Z989⟩,⟨Z1220,(R u63 Z2401 63),Z3749,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1310 u28 28),(R (R Z2483 u108 108) u110 110),Z3825⟩,⟨(R (R Z481 u12 12) u42 42),Z1530,(R u63 Z2814 63),Z4061⟩,⟨Z806,(R u100 Z1847 100),(R (R Z3155 u117 117) u127 127),Z806⟩,⟨Z1076,(R u121 (R u106 Z2096 106) 121),Z3525,Z1076⟩⟩,⟨⟨(R u65 Z116 65),Z1369,(R Z2616 u59 59),Z3864⟩,⟨Z532,Z1552,(R Z2881 u64 64),Z4165⟩,⟨(R Z904 u17 17),(R u37 Z1906 37),Z3301,(R Z904 u17 17)⟩,⟨(R u21 Z1133 21),(R (R Z2217 u108 108) u123 123),Z3596,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1431,Z2656,(R (R Z3895 u12 12) u76 76)⟩,⟨Z647,Z1635,(R u57 Z2927 57),Z647⟩,⟨Z967,(R u37 Z1974 37),Z3322,Z967⟩,⟨Z1193,Z2344,Z3661,Z1193⟩⟩,⟨⟨Z402,Z1503,Z2753,Z3946⟩,⟨Z731,Z1765,Z3052,Z731⟩,⟨(R Z1013 u28 28),(R u100 Z2043 100),Z3441,(R Z1013 u28 28)⟩,⟨Z1233,Z2413,Z3762,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1326,(R (R Z2487 u108 108) u110 110),Z3829⟩,⟨Z502,Z1537,(R u63 Z2826 63),Z4072⟩,⟨Z818,(R (R u100 Z1866 100) u108 108),(R Z3180 u64 64),Z818⟩,⟨(R u21 Z1085 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3563,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1384,Z2639,Z3874⟩,⟨Z554,Z1585,Z2899,Z554⟩,⟨(R (R Z932 u81 81) u114 114),(R u37 Z1911 37),Z3305,(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1154 u31 31),(R u44 Z2229 44),Z3616,(R Z1154 u31 31)⟩⟩,⟨⟨Z288,(R Z1441 u76 76),Z2665,(R (R Z3922 u12 12) u76 76)⟩,⟨Z675,Z1646,(R u121 Z2940 121),Z675⟩,⟨Z971,(R u101 Z1995 101),Z3328,Z971⟩,⟨Z1201,Z2382,Z3670,Z1201⟩⟩,⟨⟨(R u1 Z408 1),Z1510,Z2768,Z3959⟩,⟨Z755,(R (R Z1788 u33 33) u36 36),(R (R (R Z3102 u108 108) u122 122) u123 123),Z755⟩,⟨Z1023,Z2047,Z3500,Z1023⟩,⟨(R u57 Z1242 57),Z2426,Z3778,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
