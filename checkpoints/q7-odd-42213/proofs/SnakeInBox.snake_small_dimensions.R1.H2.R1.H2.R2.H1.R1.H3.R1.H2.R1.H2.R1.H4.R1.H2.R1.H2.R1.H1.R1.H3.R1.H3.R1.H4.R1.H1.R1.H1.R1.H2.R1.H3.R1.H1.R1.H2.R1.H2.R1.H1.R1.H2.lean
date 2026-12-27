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
private def s2695339 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 13087703092) (lf 548883) (lf 548883)) (lf 100617059360903) (lf 127557309087880) (lf 991349)) (node (lf 86321394720901) (lf 12819226767) (lf 16174948497) (lf 3359007)) (node (lf 118209782145171) (lf 1499191) (lf 123710025195735) (lf 3277149)) (node (lf 6509830175) (lf 105015911309471) (lf 1941613) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 5436448837) (lf 2072701)) (node (lf 96217938911367) (lf 91882494582086001678942224) (lf 14094467220) (lf 3326251)) (node (lf 1269787) (lf 106115288703145) (lf 140752589668560) (lf 3408231)) (node (lf 123708011454623) (lf 141300197744817) (lf 7584211047) (lf 10940039198))) (node (node (node (lf 4764852231) (lf 1597547) (lf 4764852231) (lf 4764852231)) (lf 1925295) (lf 7449731143) (lf 141304224686305)) (node (lf 1812111379) (lf 132504104607889) (lf 991329) (lf 3522871)) (node (lf 51131384602653) (lf 35738221977629) (lf 13208364209916567371846) (lf 3391859)) (node (lf 1859747) (lf 811075) (lf 62129856716849) (lf 12214255651))) (node (node (node (lf 2751537159) (lf 15033262176) (lf 2751537159) (lf 2751537159)) (lf 11611185293) (lf 62128917192721) (lf 3547567)) (node (lf 12147925139) (lf 1482805) (lf 12839492374438441861196) (lf 3293511)) (node (lf 88521357582479) (lf 106115557138589) (lf 7584161833) (lf 3473789)) (node (lf 1368103) (lf 15503843527) (lf 1007733) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 12080472116) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 745551) (lf 958517)) (node (lf 918828891648401540) (lf 1450033) (lf 6107586579) (lf 3211559)) (node (lf 118209782145159) (lf 170427993604118) (lf 123710025097375) (lf 3318163)) (node (lf 4362346525) (lf 1581121) (lf 68727060930637) (lf 86871887822876))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 7315497029) (lf 14020088513050675216444)) (node (lf 927837191354310790) (lf 132503030849705) (lf 6376054855) (lf 3227955)) (node (lf 10404369013426366930962) (lf 4094124083) (lf 1153045214564843680) (lf 3539303)) (node (lf 123708011454609) (lf 106115288670369) (lf 7584210991) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 983107) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 14966989007) (lf 141304157569216)) (node (lf 14161191059) (lf 3691421747) (lf 6376087635) (lf 3408193)) (node (lf 85837127663781805736230924) (lf 33538661785629) (lf 1071984270166999206) (lf 3375481)) (node (lf 29139809902597) (lf 1859779) (lf 13577312605488242360368) (lf 1335363))) (node (node (node (lf 9740061023700435124228) (lf 138553498501216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433647) (lf 15101206735) (lf 3326223)) (node (lf 12147925125) (lf 11363716799950764785700) (lf 12839492374438441746460) (lf 3244363)) (node (lf 7010483411371519295630) (lf 139101174472861) (lf 132506789404841) (lf 3383707)) (node (lf 56628540153895) (lf 15503777927) (lf 1007667) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 1794253) (lf 8389615707)) (node (lf 25840603766799) (lf 62126769446959) (lf 1728659) (lf 3424553)) (node (lf 963870386419851398) (lf 855785096552530086) (lf 1004422578034032798) (lf 3539297)) (node (lf 4362346513) (lf 175926222913568) (lf 110016824881924623630434348) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 12885884992) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 15906480325) (lf 140754468946108)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 122060220809414) (lf 3473717)) (node (lf 120407060603027) (lf 12819325083) (lf 1053968771877191842) (lf 3342703)) (node (lf 1335331) (lf 9445602264933595545760) (lf 132507192058063) (lf 126454441230366))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 4094009381) (lf 16040714439) (lf 3195139)) (node (lf 1220629) (lf 3691405331) (lf 16846119067) (lf 3522881)) (node (lf 846764701413228692) (lf 95509714830349899919622172) (lf 1908841) (lf 3473785)) (node (lf 3557072901) (lf 13758931077) (lf 141303419347121) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 15436021862) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 123709085573265) (lf 3408153)) (node (lf 3691241495) (lf 103915996995733) (lf 6510338127) (lf 3178833)) (node (lf 8191210140627843072142) (lf 139100905906333) (lf 893035) (lf 3506559)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 2056419) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 1794243) (lf 8255135803)) (node (lf 96216999387271) (lf 35737416572945) (lf 14161584277) (lf 3195179)) (node (lf 188425) (lf 855784546461073558) (lf 6510338129) (lf 3457381)) (node (lf 106113677910173) (lf 141300197744829) (lf 1135039063399415980) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1695823) (lf 25636585582)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 999917328870719638) (lf 3408183)) (node (lf 981886983818403986) (lf 68723839311931) (lf 13134604257418583752740) (lf 3457393)) (node (lf 811043) (lf 1597507) (lf 1080995317913600174) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 1712209) (lf 3326211)) (node (lf 3556941829) (lf 12148170899) (lf 68725987057741) (lf 3293509)) (node (lf 1302559) (lf 103916399665309) (lf 66528037642343) (lf 3375485)) (node (lf 99517145063557) (lf 56630687883271) (lf 8892402629997261095088) (lf 1925155))) (node (node (node (lf 756683911430455428) (lf 16913358972) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702671) (lf 132506252353741) (lf 3244315)) (node (lf 5838921751) (lf 846777897163571348) (lf 6376054863) (lf 3490135)) (node (lf 35736342749213) (lf 106115691405471) (lf 1941739) (lf 10939924496)) (node (lf 127005338443943) (lf 15637979273) (lf 1859763) (lf 11275272232))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 127557309071496) (lf 8121131061)) (node (lf 95118293082253) (lf 16040583343) (lf 132506252353681) (lf 3490079)) (node (lf 100615985488007) (lf 170427993702438) (lf 123710025195679) (lf 3293533)) (node (lf 35736342749201) (lf 105015642808479) (lf 8389533805) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 12214796342) (lf 4630814725) (lf 4630814725)) (lf 128105521160359) (lf 6241787981) (lf 68726792364093)) (node (lf 113810124955783) (lf 91882494649641645491191824) (lf 1605780) (lf 3391789)) (node (lf 17044376608787) (lf 105565532897460) (lf 123709957996704) (lf 3424615)) (node (lf 106113677893777) (lf 106115557171361) (lf 62129856897103) (lf 98966650126366))) (node (node (node (lf 2617434119) (lf 1925315) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 5302181903) (lf 141304224686273)) (node (lf 10134659219) (lf 8855301943827497320616) (lf 1794139) (lf 3277117)) (node (lf 51129237020685) (lf 68723839311925) (lf 13208364209916567371814) (lf 3506547)) (node (lf 1351717) (lf 1614019) (lf 13577312605488510992464) (lf 12215148598))) (node (node (node (lf 1140924421) (lf 15772418144) (lf 1140924421) (lf 1140924421)) (lf 15906218149) (lf 12396716473473078771788) (lf 3383707)) (node (lf 99516339626117) (lf 33538661834789) (lf 12839366271999406604316) (lf 3342663)) (node (lf 122606352326807) (lf 139101174472885) (lf 8121032745) (lf 3506557)) (node (lf 30239724216359) (lf 13893165191) (lf 958515) (lf 983075)))) (node (node (node (node (lf 1597573) (lf 15772057652) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 206716307144808)) (node (lf 918828892453707908) (lf 35737416622121) (lf 12470404365078690807826) (lf 3227943)) (node (lf 819742003734659206) (lf 1396146124410372118) (lf 122610245099679) (lf 3342687)) (node (lf 6509830173) (lf 175926223011888) (lf 68727060930605) (lf 10940022812))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 7315628109) (lf 14020088509751603462204)) (node (lf 1187857) (lf 106114751783057) (lf 6376054807) (lf 3375413)) (node (lf 87421711769747) (lf 12819341499) (lf 140752589553824) (lf 3342701)) (node (lf 864779649745649808) (lf 141300197695665) (lf 7449927759) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 1597560) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 16040730831) (lf 141303352131776)) (node (lf 10403111059) (lf 3959857203) (lf 16846151899) (lf 3440961)) (node (lf 103914386186381) (lf 68723570810925) (lf 1044962122311188646) (lf 3408249)) (node (lf 3557105701) (lf 1613893) (lf 13577312604388730732592) (lf 1597603))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 16174948559) (lf 3457297)) (node (lf 810733704834072708) (lf 11363716799950764785684) (lf 1826911) (lf 3260747)) (node (lf 8191075032088930599054) (lf 103915996946589) (lf 15638257833) (lf 3408255)) (node (lf 56627600613383) (lf 127008023109831) (lf 811091) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 1925325) (lf 8389615675)) (node (lf 43432789811215) (lf 26941055115281) (lf 14698602707) (lf 3457321)) (node (lf 1543675913) (lf 855785096552530070) (lf 1843297) (lf 3375461)) (node (lf 6509830161) (lf 1441187618913386528) (lf 139104396091597) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 13758931085) (lf 139105000063164)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 122060220809366) (lf 3506485)) (node (lf 102815008776339) (lf 1548349) (lf 7315726373) (lf 3375473)) (node (lf 303139) (lf 9445602264933595480224) (lf 132507192058031) (lf 15771877406))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 13893165199) (lf 3227907)) (node (lf 1946329107) (lf 92484965266054652776169490) (lf 1126021967331868826) (lf 3547567)) (node (lf 846764701413228684) (lf 106115557187765) (lf 7584161895) (lf 3539321)) (node (lf 88253503491431971867082756) (lf 1613957) (lf 132506789224625) (lf 15033720928))) (node (node (node (lf 9731907717) (lf 16108052592) (lf 9731907717) (lf 9731907717)) (lf 7449468943) (lf 15101206733) (lf 3424537)) (node (lf 5838725143) (lf 103916265447573) (lf 6510338079) (lf 3211601)) (node (lf 1318945) (lf 7084401006900703232156) (lf 909419) (lf 3539327)) (node (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 2056403) (lf 126455112319016)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929608) (lf 1925339) (lf 16980599003)) (node (lf 113809185431687) (lf 62126769446953) (lf 1720516) (lf 3244331)) (node (lf 2214764553) (lf 106115288719541) (lf 6510321745) (lf 3506533)) (node (lf 123705863954589) (lf 106115691389105) (lf 1080994218401956012) (lf 15771861020))) (node (node (node (lf 1006706695) (lf 15435874371) (lf 1006706695) (lf 1006706695)) (lf 1925293) (lf 6376005711) (lf 25636585566)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 8120967255) (lf 3424567)) (node (lf 981886983952621714) (lf 68723570860085) (lf 13134604255219157598244) (lf 3482023)) (node (lf 1351843) (lf 565315) (lf 1076488969238724782) (lf 11275624488))) (node (node (node (lf 7305658333200028598407) (lf 14362280022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 62128917192783) (lf 3350935)) (node (lf 29139004465157) (lf 12550856883) (lf 53332555702301) (lf 3342661)) (node (lf 52229017165847) (lf 139100906021045) (lf 62129454243881) (lf 3391869)) (node (lf 99517413499013) (lf 12027664488512300269574) (lf 9445818464107209818288) (lf 1335403))) (node (node (node (lf 1155085) (lf 16107110512) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 123709085556881) (lf 3277083)) (node (lf 47832447049751) (lf 828761849185206420) (lf 6376054815) (lf 3539287)) (node (lf 53328528793629) (lf 106115691372719) (lf 1958123) (lf 13087408144)) (node (lf 100616656707719) (lf 127557309087940) (lf 1728691) (lf 100067638165556))))) (node (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 647245) (lf 1024117)) (node (lf 112710479126669) (lf 16040452239) (lf 6107619411) (lf 3522847)) (node (lf 118208171532423) (lf 170427993702422) (lf 123710025162959) (lf 3211615)) (node (lf 53330676293663) (lf 864796144299262110) (lf 7584194637) (lf 9664659472))) (node (node (node (lf 9463472261) (lf 12885450816) (lf 9463472261) (lf 9463472261)) (lf 128104984289445) (lf 7315529805) (lf 14020088513050675347548)) (node (lf 113811198697607) (lf 106114751783081) (lf 1761367) (lf 3178801)) (node (lf 32437673631771) (lf 105565532897448) (lf 140752589668512) (lf 3457383)) (node (lf 123705863938193) (lf 106115557105825) (lf 62129856897071) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 7449862223) (lf 141304224555201)) (node (lf 10403094675) (lf 8855234388183685070992) (lf 6376104027) (lf 3350935)) (node (lf 51131384569869) (lf 68723839311917) (lf 13208337187768711561254) (lf 3539315)) (node (lf 29140078370853) (lf 1630403) (lf 13577312605488510992432) (lf 12886237248))) (node (node (node (lf 2751537157) (lf 131956428636256) (lf 2751537157) (lf 2751537157)) (lf 15906349229) (lf 12396644407632502292496) (lf 3178761)) (node (lf 10537312389) (lf 33538661720085) (lf 12839492374438441861148) (lf 3162443)) (node (lf 122606218076311) (lf 106115557073053) (lf 66528037642281) (lf 3539325)) (node (lf 56628003282983) (lf 15503909063) (lf 1007715) (lf 1335416)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1695949) (lf 2056315)) (node (lf 1171471) (lf 62125695688745) (lf 1761491) (lf 3375401)) (node (lf 963857191810515078) (lf 105015642841239) (lf 122609976598687) (lf 3375457)) (node (lf 35736342732817) (lf 175926223011872) (lf 8389501005) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 15772155968) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 14027432133) (lf 140754468946156)) (node (lf 44533509398543) (lf 132504104607919) (lf 5839052823) (lf 3391797)) (node (lf 102815008792731) (lf 12685107355) (lf 1859683) (lf 3211631)) (node (lf 1008894837821505680) (lf 7121298999747529801888) (lf 7449927727) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 14027448463) (lf 3162371)) (node (lf 14161240211) (lf 3557187603) (lf 14967070875) (lf 3473729)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 1071984270166769830) (lf 3424633)) (node (lf 2751766533) (lf 1459208065340948484) (lf 141303419363505) (lf 14362001443))) (node (node (node (lf 9731907719) (lf 15772467302) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 14027448465) (lf 3522833)) (node (lf 1237015) (lf 11363716796102272647188) (lf 6510338139) (lf 3293515)) (node (lf 8191210140627843104918) (lf 139100905971885) (lf 16175145129) (lf 3441023)) (node (lf 56628540203047) (lf 118211393151111) (lf 811059) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 1794255) (lf 1007707)) (node (lf 9961593105863934074886) (lf 62125695672361) (lf 14430134419) (lf 3522857)) (node (lf 188437) (lf 828762948696850582) (lf 6510338141) (lf 3391845)) (node (lf 6510092321) (lf 106115691421873) (lf 139104396091565) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 15906480269) (lf 140754468831420)) (node (lf 7674638247921714299016) (lf 132503030833321) (lf 118211594469526) (lf 3522869)) (node (lf 837756402579759250) (lf 35738222026805) (lf 7315431461) (lf 3408241)) (node (lf 319523) (lf 9445602264933327044768) (lf 132507191861423) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 14362173526) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 16040845519) (lf 3252619)) (node (lf 3556941843) (lf 12282405043) (lf 68725987057755) (lf 3178821)) (node (lf 846763051944411276) (lf 106115557187741) (lf 8121032807) (lf 3187075)) (node (lf 99517413531813) (lf 1630279) (lf 9445818464107210014928) (lf 15435874339))) (node (node (node (lf 11342520453) (lf 983147) (lf 11342520453) (lf 11342520453)) (lf 11879702695) (lf 16174948557) (lf 3490073)) (node (lf 3691175943) (lf 101716973625493) (lf 6376087639) (lf 3227987)) (node (lf 2214846493) (lf 9298023808194401632412) (lf 876643) (lf 86871082516496)) (node (lf 100617059377319) (lf 15637995717) (lf 2056371) (lf 15771959336)))) (node (node (node (node (lf 4630585349) (lf 12214689846) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 1053962173398220994) (lf 16980598971)) (node (lf 96217938927759) (lf 62125695639569) (lf 1720468) (lf 3260715)) (node (lf 270357) (lf 101717107974313) (lf 12986944728738600452128) (lf 3539301)) (node (lf 106113677910161) (lf 141300197744825) (lf 1135037413930401964) (lf 131951865233436))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 5436465167) (lf 25636487262)) (node (lf 1204243) (lf 106114751733905) (lf 794711) (lf 3473719)) (node (lf 1286173) (lf 68723570860061) (lf 13134604257418583506980) (lf 3539313)) (node (lf 1368227) (lf 581699) (lf 1974385) (lf 12080021539))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 62128917192781) (lf 3416479)) (node (lf 99516339626131) (lf 12282388627) (lf 68725987057693) (lf 3211591)) (node (lf 10551960966121102983190) (lf 139100906021021) (lf 66527500754985) (lf 3416479)) (node (lf 774711505958748292) (lf 12027736546106338197510) (lf 9445818464106941382832) (lf 1925283))) (node (node (node (lf 24740957921293) (lf 138554572243056) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 16175079633) (lf 3490077)) (node (lf 100615985488019) (lf 846776247694688404) (lf 6375989279) (lf 3178845)) (node (lf 2214846481) (lf 106115691372703) (lf 1925347) (lf 117657408552976)) (node (lf 127005875314855) (lf 114362498449544) (lf 137454121795762) (lf 105565196386356))))) (node (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 745549) (lf 8389566517)) (node (lf 774704907479523460) (lf 8781505959783715618958) (lf 5839151123) (lf 3227941)) (node (lf 118209782210711) (lf 1396146124410372118) (lf 123710025162911) (lf 3244383)) (node (lf 2214830097) (lf 860289795624386718) (lf 7584194605) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 6241755205) (lf 14020088513050675347516)) (node (lf 927828394321764486) (lf 97318524493969) (lf 6376054867) (lf 3211569)) (node (lf 50029859676187) (lf 105565532881064) (lf 1153045214564843680) (lf 3506535)) (node (lf 123708011454621) (lf 141300197728433) (lf 7584211023) (lf 105563719991326))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 7449731087) (lf 141303419248833)) (node (lf 12013707411) (lf 1466419) (lf 6241869907) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 1071984270166999238) (lf 3252619)) (node (lf 3020234789) (lf 1728707) (lf 13577312605488510795824) (lf 1597475))) (node (node (node (lf 2751602697) (lf 15033368672) (lf 2751602697) (lf 2751602697)) (lf 15906218125) (lf 12396716465226540220432) (lf 3244303)) (node (lf 12147990677) (lf 11363464594523139899412) (lf 12839492372788972978204) (lf 3195211)) (node (lf 105014032031887) (lf 139101174472877) (lf 16175145191) (lf 3359103)) (node (lf 30239321546759) (lf 14430036103) (lf 1007699) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 12080578612) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 1679555) (lf 1024123)) (node (lf 17043571204103) (lf 35737416622097) (lf 1794259) (lf 3408169)) (node (lf 963870386419851410) (lf 105015642742935) (lf 1008928926708908190) (lf 3514795)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 8389500973) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 15906513101) (lf 1153060609606910140)) (node (lf 82209907429036952849055752) (lf 132503030849681) (lf 12617996332616565440534) (lf 3424565)) (node (lf 120407194837147) (lf 16845873339) (lf 843875) (lf 3285391)) (node (lf 1008911880453079196) (lf 9445602264933595545776) (lf 110620845065368920025317422) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 14966972615) (lf 3187075)) (node (lf 7748434236364146507923) (lf 3959873587) (lf 14698569883) (lf 3506497)) (node (lf 720662262378037388) (lf 68723570745373) (lf 1071983720075411622) (lf 3449251)) (node (lf 3557138469) (lf 1679557) (lf 141303419347153) (lf 14362632278))) (node (node (node (lf 11342520455) (lf 131956831289446) (lf 11342520455) (lf 11342520455)) (lf 3154436111) (lf 132506252353743) (lf 3375385)) (node (lf 3691175955) (lf 11363716799950764670996) (lf 6510338135) (lf 3342667)) (node (lf 8191210140627843104910) (lf 139100905971869) (lf 131957033582760) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 13651140117477859147826) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 1925327) (lf 1007675)) (node (lf 87420906365063) (lf 62126769446957) (lf 14698569875) (lf 3162411)) (node (lf 270359) (lf 855785096552431766) (lf 53332690051153) (lf 3424613)) (node (lf 88521357631633) (lf 106115691421857) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 1062963875027648652) (lf 210014909087838)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 122060220711062) (lf 3359031)) (node (lf 981871590655615122) (lf 35738222026781) (lf 13134604257418583752772) (lf 3441009)) (node (lf 417827) (lf 9445602263833815416992) (lf 131407143362735) (lf 10604183582))) (node (node (node (lf 13355901063) (lf 15772336214) (lf 13355901063) (lf 13355901063)) (lf 90673421238059478307602444) (lf 14966972559) (lf 3293443)) (node (lf 3557007381) (lf 12550840499) (lf 68725718605853) (lf 3227973)) (node (lf 846764701413179532) (lf 139101174472891) (lf 7047274537) (lf 3219847)) (node (lf 95119098552453) (lf 56630687948871) (lf 9445818464107210014896) (lf 15436374118))) (node (node (node (lf 11342585993) (lf 1925240) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 14027432081) (lf 3522841)) (node (lf 5838659591) (lf 846777897163571364) (lf 6376087583) (lf 3359063)) (node (lf 18144022470673) (lf 106115691405495) (lf 1007723) (lf 9663963152)) (node (lf 96218610196615) (lf 14027366537) (lf 1859795) (lf 131952670539816)))) (node (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 1679437) (lf 1135045110511911098)) (node (lf 113810124972175) (lf 62126769446929) (lf 14094467220) (lf 3309867)) (node (lf 1261025489326342152) (lf 106115288719529) (lf 141302345490593) (lf 3359079)) (node (lf 123705863954577) (lf 106115691323553) (lf 1957999) (lf 10469965852))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 6375989319) (lf 210014909087838)) (node (lf 1543675923) (lf 132504104607913) (lf 991319) (lf 3506487)) (node (lf 51131384569883) (lf 35738221977645) (lf 1892455) (lf 3359091)) (node (lf 1466531) (lf 680003) (lf 62129856946257) (lf 12080930868))) (node (node (node (lf 1140924423) (lf 126458870415456) (lf 1140924423) (lf 1140924423)) (lf 12684992677) (lf 62127843418129) (lf 3514795)) (node (lf 10537312403) (lf 6863008549520194945170) (lf 68725718491165) (lf 3227975)) (node (lf 10551960966121102950414) (lf 106115557138605) (lf 8121098345) (lf 3441021)) (node (lf 810742502000967812) (lf 14430101703) (lf 9445818463007429755056) (lf 16107044899))) (node (node (node (lf 42333143965709) (lf 16912449656) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 15101206673) (lf 3522845)) (node (lf 118208171532435) (lf 846777897163456660) (lf 105784551419033653416149022) (lf 3195229)) (node (lf 4362346527) (lf 106115691307167) (lf 2056427) (lf 123154966773776)) (node (lf 127004935774343) (lf 127556637982856) (lf 8389599349) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ca440c1790719 0xb5418948838666 0x221e307863a910b 0x53612f82610299) (w 0x1c52444c5e70c75 0x222e39a87158eba 0x1bda219c4330111 0x1da435b46f78ed2)) (q (w 0x223e2798886911b 0x18e2448c75d0eb5 0x26c05a48938b42 0xc1244ac41d0116) (w 0x226631d88978bd2 0x226e28485030839 0x18b444ec5f30939 0x22861648304913f))) (q (q (w 0x1da43b348a381f6 0x18ec453c759114b 0x22a630784fb0c52 0x22ae28283df096d) (w 0x3a4456c3d3093d 0x1cd2458c5f3115f 0x170c31288b39122 0x22de06b82ea916b)) (q (w 0xde61bc837f048d 0x1d2245cc52f0a81 0x20c245dc7670ed2 0x22f643387b70342) (w 0x1b9a45fc75d0d91 0x11f429048c18eae 0x1d9c3b4870c9187 0x198c39f85ee918b)))) (q (q (q (w 0x1abe3a786ae8e7f 0x16a463c5590b91 0x223435548c987ce 0x23360fe854a9197) (w 0x12d2467c8bf0d59 0xf3c24d48d187ca 0x23561f384b691a7 0x1d6246bc7690d8d)) (q (w 0x223436348d98ed2 0x2376158824691b7 0xc0a46fc3cf0945 0x11f429546b78d6e) (w 0x238e16482ec91c3 0xb9a472c5810c65 0x1cca173c2ef0bc6 0x1cce38f82ef8ed2))) (q (q (w 0x236c1c848e78b92 0x197e32f867c91d3 0x1bb233ec75d0e69 0x8cc205869f0e12) (w 0x23ae0fd83148ddb 0x384476c2d905f1 0x23c6070801691df 0x18c2479c3e7002d)) (q (w 0x196c35048f586c6 0x1d743a546a18466 0x123424e48f78d5a 0x23ee2f6853a91f3) (w 0x91a47ec36f0c61 0x231444348ff8c3a 0x10b420048c58a3a 0x964123490187fe))))) (q (q (q (q (w 0x24163ae86ac9207 0x212e3f2884b002d 0x1aca483c5930c69 0xf9c25a49098e1e) (w 0xf3c06f84a29217 0x243e0fa8316921b 0xe4446bc8d70ecd 0x244e46783929223)) (q (w 0x18c2479c3c511e5 0x6f4116451f8a3e 0x160431a49158376 0x24663a7874c922f) (w 0x2476305891b8d96 0x140446a491f8722 0x248e28384b69243 0x1c4c492c7690e3d))) (q (q (w 0x24a630a863a924f 0x134a495c5fb0629 0x1a7c119492d8c36 0xbbe17787668d3f) (w 0x7fc11747678c72 0x191c2ee492f8ad6 0xc1432e86b89263 0x180c47182c90d5a)) (q (w 0x1e843d580169267 0x6fc18a87c28f57 0xafc1174935837a 0x236c1c649378ada) (w 0x1abe357875e9273 0x13741a6862905d6 0x1d7a49dc60701ae 0x1abc314493d8e9e)))) (q (q (q (w 0x23c24a0c2e7127f 0x244c17348f181d2 0xe32489c1cb0536 0x1ab6356865d0d92) (w 0x2516164894385d6 0x12ca4a3c0330945 0x1b1c1c64949891a 0x253649c83029297)) (q (w 0xe3445fc8bf0eb5 0x1a443a786ca929f 0x12bc33086fa92a3 0x230439646fb8d82) (w 0x1d3c35d472d8816 0x194a4a9c76d0d77 0x2556001869b0e8e 0x1a424abc36d048d))) (q (q (w 0x256639b86918e9e 0x18a24abc35b12ad 0xba232ec65d0eb6 0x179429c495b8592) (w 0x257e09784d292bb 0x91a4b0c2c90605 0x19621aec35d06e2 0xb6406743718cb6)) (q (w 0xe0412f82468cb3 0xb5444282fb05f2 0x1be638786f88cb7 0x18ea476c0dd11d9) (w 0x72c10b49638c1a 0x91a4b3c56112cb 0x186c2fe496985b6 0x25b6307862892d7)))))) (q (q (q (q (q (w 0x18a24b7c3770761 0x9742ea4971929e 0x25ce2ea859d0bba 0x19da4bac8bf0c4d) (w 0x2a405c46778cc2 0x195432980028153 0x195633186b68ca7 0x1892331c12d02d9)) (q (w 0xa241c846b78852 0x80c4b4831292ef 0xb5417b4969837a 0x1a56330869492f3) (w 0x1ad2360c6610d81 0x255411946618cc2 0x1a6e34d82328d6b 0x14da4aac5ed0605))) (q (q (w 0x1ba4205497b8bca 0x25f61a982468dd3 0xd661b58359048d 0x1a3a39cc73b0e71) (w 0x97c17c497f8e2a 0x23a647483029303 0x1e3a4c1c0f10611 0x18ea3c7c1950316)) (q (w 0x193400149858bd2 0x1cec349464d8c9e 0x1a4e097841c8c9f 0x1e92339c74f0ce5) (w 0x9941b947a581e6 0x2626068849c930f 0x18a24c5c12b02a1 0xbaa4c6c2eb0bd2)))) (q (q (q (w 0x2da484c6751212 0xb742fe42bb8576 0x4ac067498f8922 0x124416e899181be) (w 0x1d8c359898c9327 0x1da434647638c0e 0x26560978150931b 0x1892356c6ad05d1)) (q (w 0xd2c31349978b06 0x230438249998b16 0xd7c4be47058816 0x25f612f83749183) (w 0x266e31b82ef0b89 0xbaa4cec5a9051a 0x236c184499f9196 0x114c34949a18722))) (q (q (w 0xf1444d817102da 0x1a4e283852288a7 0x128a44dc5071291 0x123424f49a38796) (w 0xd1c0c48392934b 0x26a627d863a934f 0xbb44d5c5ed0a71 0x1d9e3b385c4935b)) (q (w 0xed41d882ab1181 0x17d412c82f6935f 0x18da4d8c25d0c5e 0x49c37649b38b42) (w 0xbbc2e449b5824a 0xffc23e856e936f 0x1d3c3b649b987fa 0xe1411c82c29377))))) (q (q (q (q (w 0x8e41c249bd84ee 0x1408649bf846a 0x24f438b49c1800e 0x271628284b09387) (w 0x271e24985010961 0x4044e4c4950969 0x273624684b49397 0x91a4e7c1011095)) (q (w 0x1c7a1aac35506ca 0x160c2a1862711b2 0xbda46cc6050a5e 0x274611c82d703ba) (w 0x15e02b80590629 0x25e406180331095 0x16e24e9c2d505f2 0x16b437649d588a2))) (q (q (w 0xf1447849d78b56 0x183c2d088d891e3 0x276627d888691b3 0x1af431f85e90615) (w 0x1c943a7873b0eda 0x222c2e2430b8e46 0xedc1bd835493b7 0xd544b749dd876a)) (q (w 0x277415c82ad048e 0x277e2f2854092df 0x150a4f0c4730a55 0x1d3c38b430b8616) (w 0x1c6e387871a8e2f 0xde24ddc9bb0e45 0x278e1d883b70572 0x14a2392c73b0e49)))) (q (q (q (w 0x263438f49e58a0e 0x263604889b48e3f 0x48c04780910d69 0x5dc0ae815f024a) (w 0x2462c18626811f 0x25f238cc73b0e31 0x25f617d82f90656 0xde44f3c2750769)) (q (w 0xde24f4c35f1182 0x27ae1d883b7056e 0xde4155809d050d 0x27ac1af88c113d2) (w 0xdec15c824693d3 0x27b61d883b706ee 0x1d324f7c2030621 0x24f6314874d927a))) (q (q (w 0xbe24f8c377048d 0xf2c29d49f38186 0xc3c02a820893eb 0x18bc43c49f784fa) (w 0x240e13b890293f3 0xedc17c82ff05ae 0x189445985ca93f7 0x27fe2fc82fa93fb)) (q (w 0xa500c4350115 0x7a4438437186e2 0x27f630789fc9407 0xc42502c2ad1181) (w 0x23024f3c37b13ce 0x281e1db83b506f6 0x2e2504c09d02e1 0xcac1c24a0b812e))))))) (q (q (q (q (q (q (w 0x283622c8528870b 0xc52507c27f0621 0x284616a888504fa 0xe3c509c8d70c79) (w 0x14bc2a1438f8b42 0x22145088384942b 0x26064c082fa870b 0x171250bc5a10b89)) (q (w 0x1b4233ec75b0cfa 0xbc0ab46d18da6 0x286629785448eb7 0x286e2c0860d0c65) (w 0xbe4508865b0709 0x77417d438585aa 0x249e493853a943b 0x287e23e85670801))) (q (q (w 0x2c238dc71b0ce9 0x43a029c04d00a6 0xed2087c111001a 0x1c8a088c1a106f2) (w 0xd5c12347238e9e 0x169c4da474f86ce 0x1a1636986849443 0x287a511c60f0c71)) (q (w 0x1b441c84a2587d2 0x244648889d8944f 0x28165038a0513d9 0x28a61af82b9076d) (w 0x27ec2fa85790c5d 0x27ee1b183b105f2 0xbe017826103b9 0x27da219c0310865)))) (q (q (q (w 0x6ec01749f7837a 0xb7e0df82de805f 0x16ea30fc57f0c3d 0xf141f945bb8af6) (w 0x14c61e4853087e7 0x82a104c1bd0411 0x15ec2dc420b837a 0x166e2bc859a8b73)) (q (w 0x16722ccc5790b31 0x6ec0ee459d8af2 0x77e0dd81de83bb 0x2752481c1bb1205) (w 0x15c42c849d58af6 0x7be0da81ee8b23 0x7c20f9c1b503e5 0x6dc16941f1836a))) (q (q (w 0x122e1df848a85a7 0xf721edc3bd07b5 0x6cc0e943dd877a 0xf361dd83cc83a7) (w 0x238a2d7c5730b5d 0x1bc49748e38c06 0x26c61b689b0925f 0x2742229c19b08a5)) (q (w 0x6744f542438486 0x23662a988d893a3 0x27a24ebc57313ad 0x284432d419d833a) (w 0x225600888948cb7 0xa32bc6570005 0x1a5c11940038ca2 0x1a5e34c82328ca3))))) (q (q (q (q (w 0x95a119c69d0465 0x1aa416942578d46 0x1a66372840a85a7 0x102a34ec6e70815) (w 0x1bbc20546a38dd6 0x122e37a848a8817 0x17ba354c7410bdd 0x1d0c2f746e58e8a)) (q (w 0x1a063b486808bdf 0x1aa212bc75d04ad 0x1cec33546a98eba 0x19d638786748cd7) (w 0x19fa341c70f0d05 0x1b4c336467f8da6 0x19463aa86508cdb 0x1bfa34cc7550d31))) (q (q (w 0x1d5c00146d38eae 0x1a5e3ab86968007 0x1a1a34ec7570d39 0x1d1c34546878e8e) (w 0x1b5e3a386d68d17 0xb4a36fc7470dbd 0x1d1c24542d38e8e 0x8ce39782328917)) (q (w 0x1b62351c72f0d45 0x1c2437046d98e12 0x1b9e38487028dc3 0x19a232bc7090cad) (w 0x210c00b46698d8a 0xf1e1e380168d8b 0x5a1e1c3c3002d 0x210400b46eb8f8e)))) (q (q (q (w 0xee61dc80168ddf 0x5a1e2c3c5002d 0x103c00b43c98792 0x106620c8016881f) (w 0x5a37ac7ed002d 0x213c00b46ff904e 0x1c2642380168e07 0x5a387c835002d)) (q (w 0x20f400b472f902a 0x1d0641c80168e77 0x5a3a1c801002d 0x1e4c00b47458ef6) (w 0x5600a841c802f 0x10723a3c7cb0839 0x4420e400b8016 0x10763ee87468023))) (q (q (w 0x14c2362c7dd0d89 0x6c437545318382 0x1bbe3ed86ee8dd7 0xf221dcc7c90771) (w 0x1eec37a43c98382 0x1bfe3e286fe8deb 0x1c22381c7e70e05 0x1f3c38747098fc2)) (q (w 0x1cbe3e1872e8e1f 0x1d0239dc7d70e75 0x1efc3a147418fa6 0x1d163bc87448e87) (w 0xc5a00bc78b002d 0x1444a474792d2 0x1d5e0e589ac8eab 0x14f23aec91d0725)))))) (q (q (q (q (q (w 0x23ec174453d8396 0xf4c1e347698396 0x1de624e84a30922 0x1dee16682cb0d69) (w 0x182448287150ed1 0x4400a884a8ed3 0xba23c9c8770016 0x1d7c33087171356)) (q (w 0x15842c186270eca 0x2423e1c6070396 0x1b0418240918c0a 0x27643e5c7730f8f) (w 0x18c23edc0fb0592 0x17cc3eec59b04ca 0x227c24e84a30862 0x24409f86248fdb))) (q (q (w 0x1dac342889102ba 0x183c27d89d90ee6 0x9640ef48018b06 0x7fc2b5892f045a) (w 0x182c47b82ea902b 0xf2c24f48278592 0x20e648d838c906b 0x182a41ec3410eb9)) (q (w 0x15b420048399072 0x1684403484188fa 0xa7c48f4843901a 0x213e0ec82fa908f) (w 0x21ba44ac55f1019 0xf1a44fc5550abe 0x18b247bc92b03f6 0x126c21887dd8fba)))) (q (q (q (w 0x2006302880091f7 0x24c0ae898d02bd 0x267c451409382be 0x25642e5491b8592) (w 0x24760338461043a 0x1edc44780f10f95 0xa2448e878513a2 0xccc1a18831076e)) (q (w 0x158443b860f0f86 0x1f2e2c182c90396 0x14e248ec29d1239 0xba42f286b10e32) (w 0x72c30485610f86 0xccc31a49598b06 0x1a3c48282e912d3 0xa7448e821d0b02))) (q (q (w 0x199a4c6c2c900ce 0x78c22380950ca6 0x18f406a80d903ce 0x1db4176896702be) (w 0x1aec482864f0d06 0xc1435c86bd0d7e 0x1edc0c080f109e6 0x1f8c1db89d10512)) (q (w 0x1e14164884910ee 0x72c3e5887f131a 0x1eda333c5610c12 0xdfc18289ab81e2) (w 0xaac35583b5111a 0x199c199874f05d2 0x26343c282c910ee 0x18240e587cb10fe))))) (q (q (q (q (w 0x44c10e46678ac2 0x2414348830505da 0x1b1c36486cb111a 0x20c40ca829b0722) (w 0x72c30485610cce 0xadc4f841138592 0x199e1db83b10556 0x1e1419983431062)) (q (w 0x160c307891d0f86 0x1f2e0e5856110ee 0x1d3c17482c713cd 0x1a3c48286350666) (w 0xa7448e821d0b02 0xed24c6c87700ce 0x1d3c15589ad86f6 0x21dc4c687850cce))) (q (q (w 0x1b344b483928ccf 0x247410e85810c9e 0x25a614d819500ce 0x166c04284770175) (w 0x5644de89bf0c6a 0x26f62fa8630931b 0x26343db8107062a 0x259c10e81e100ba)) (q (w 0x6541c886cb0d22 0x72c4b487850536 0xccc3fc887b0ac2 0x263641883410f3e) (w 0x259c0f089bd0621 0x6541c886cb0d22 0x20c4199898d0536 0x20d24b3c7f910f6)))) (q (q (q (w 0x3443648769091a 0xa6c4b389130726 0x21fc3338831032a 0x72c30485610f96) (w 0x1fe443d81131046 0x1f0c2f489588227 0x44e089880e8ccf 0x14e08480530629)) (q (w 0x7841c88951042d 0x26c402989d3062a 0xcc4b481dd0f0a 0x25e417c81c3005e) (w 0xa6c0ca856105aa 0x167c31c40538ff2 0x17c4306854f0f87 0x21c41f286310f97))) (q (q (w 0x158410b81e103d2 0x1b2c34886c7114a 0x21ec14d81950722 0x259e30b863a92b3) (w 0x194c2e585190d36 0x79c0f180ef0b02 0x17d447483050c5e 0x71c0e682f7058e)) (q (w 0x229439c89590386 0xe4436386cd111a 0x21d43f180531046 0xa6c0ca85611092) (w 0xbea029c87b0ff2 0x212c058802f005a 0x40408482770502 0xb616a8a110622)))))))) (q (q (q (q (q (q (q (w 0x11dc05d82790165 0x1f2c31687dd086a 0x208c0f4887107ca 0x1e140f0805d005a) (w 0x15844b48217043a 0x1b2c34886c7114a 0x65402983330726 0x1fe443d829b10ce)) (q (w 0xb3c16886b4805b 0x2c6108806111d2 0x40408480e91095 0x84616a8a1105f6) (w 0x34408f80ed0969 0x167c2a785f713fe 0x1f2c31685810b8a 0x7840f4887107ca))) (q (q (w 0x84441180b10436 0xb40e181c7039a 0x229433986910e72 0x9a436386cb0d9a) (w 0x14c19989570726 0x212443b88750fc6 0x1fe414d81950ac2 0xbda016c86710f6)) (q (w 0x90c16b80538066 0x26c413b82470163 0xd8c4fd83b70762 0xb643b802d1062) (w 0x1a640e686d50799 0x116c29c85370423 0x172c2f2861109b2 0x224439c80910c56)))) (q (q (q (w 0xe4c36486cd0e2a 0xa6c2c186050ac2 0xbfc01781568487 0x1794312427981ce) (w 0x181438a88910a72 0x9e613c879e8c23 0x6541218333068e 0x90e3fc884910ea)) (q (w 0xa0c13e83e50a9d 0x14b429789af10e2 0x21dc48e85390f0a 0x1ec0a3427d8ac2) (w 0x1edc14089b5016e 0x1e140ce89af0556 0x118422d845d0b3e 0x1f8c2e585c508b2))) (q (q (w 0x9a4424887710ea 0xdfc4d5830880f7 0x83c50383b51046 0x9f40e3807b0512) (w 0x1b0433f87170e72 0x18ac3b2875f0ec2 0x23043cf818b09ba 0x158443b833306c2)) (q (w 0x1eda03dc5830c0a 0x1e140ce8147911e 0x172c2e284610b3e 0x1d643b088a50e72) (w 0x6761db828910ee 0x189213cc4dd04f1 0x67413c827d8c1e 0x160c121883100f6))))) (q (q (q (q (w 0x219c016887f0c0a 0x44c3fc887b0ac2 0x166a016c85b10ce 0x97447f407b84c6) (w 0x1ad2089c6350c62 0x7720cec1e503d6 0xbdc17c803304c6 0x90e31a86310bea)) (q (w 0x2c616b80b105f1 0x97615b82ab048d 0x18e213cc0ef0ca5 0x7a42a1428192ba) (w 0x24a2296c52f0b42 0x1174205462b89da 0x17d4319467f88b6 0x21417e859b11ff))) (q (q (w 0x24760ab802f0106 0x1a824acc5f30969 0x170433f86390c2e 0x7a450a45c18c56) (w 0x2636306863092d3 0x186c285849312bd 0x125407f80ce9357 0x37409582d9135f)) (q (w 0x21dc12e87849363 0x1841b8425d8fca 0x3bc18249bd80ca 0x78c3508371059e) (w 0x86c0e681c703ce 0xb4418249d1843a 0x26f44e849d381de 0xdf418949bd93a6)))) (q (q (q (w 0xc6c4bc49d1820e 0x27a630e863093cf 0x128448e82670865 0x2476073863302ae) (w 0x39c0ab802f05f9 0xbc2fa891c805f 0x24760f48544805f 0xee24f5c4f30c79)) (q (w 0x1e7a4f8c0e101d2 0x27ee0b9818b005e 0x26f636086951379 0x12d427580ed1131) (w 0x39c24e49ff8962 0x14342858792940f 0x234c08384b31457 0x14342584a2d891a))) (q (q (w 0x130c3c98a2f87be 0x1f8c2b089bd0cfe 0x1234469884910ea 0x26f4093867e9463) (w 0x28c43db80f102ba 0x21d43f185610d0a 0x1234503879f1092 0x71c29c49bd8a32)) (q (w 0x17842f286170d42 0x18ec2df85a90cfe 0x28ac3db89eb0c56 0x14b443883e50962) (w 0x26f438e87290ee6 0x21d43f185610a32 0x146624688d31092 0xf9c07f88af0789)))))) (q (q (q (q (q (w 0x16fe3f284b10966 0x19fe24688d31456 0x239e2d088e70a59 0x17242c385851441) (w 0x78c3b787390b96 0x1a144c189ff02ba 0x13ac25a80ed0d82 0x286c31d49bd8962)) (q (w 0x26f439e87730b96 0x19fc25887b709d6 0x1464473887107ca 0x212443a87e30ac2) (w 0x1e7c10685bd13f6 0xc5228cc48d140e 0x85c42581e10212 0xbe40e1803301c2))) (q (q (w 0xe44418831b12f2 0x239e16a86d10d2a 0x26f629785a10a81 0x286e1ea83e510e2) (w 0x12d408488af1095 0x239c3948a1b1396 0x27ec2b085191046 0x16f4260885b091a)) (q (w 0xbcc4564519841a 0x6bc084802d1096 0x208c51689cb096a 0x12343258a1b13fe) (w 0x1b1c4468925114a 0x1f9442d88310726 0xd8c1b7878f0982 0x83428985190666)))) (q (q (q (w 0x2ea016c5610b7a 0x282a28cc08100e6 0xc6c1d6478f80da 0x239e23680ba915b) (w 0x22b24ffc31b0625 0x3d413c48ad86fa 0x9e6078830481eb 0x212c08480570969)) (q (w 0xc6c17c80e101d2 0x15e246836305aa 0x16fa46ac10511a9 0x68c01745bf891a) (w 0x111c4da402f86c6 0x1db40af815d13d6 0x13cc35f86bb0d06 0x18ec452866e8347))) (q (q (w 0xc1410985e9023e 0x127406881a31306 0x68e27980f109b6 0x84e3b9868502b9) (w 0x116c22e85c1136a 0x229444c445b89e6 0x1c4438686c109b7 0x13cc0d1845b0a3a)) (q (w 0xa3433f87b701e2 0x212443a87e3052a 0x15c411836313f6 0x216c246802f0f3e) (w 0xa6c418829d0f0a 0x130410685bd005a 0xbe2c18536805b 0x281a02bc60f0121))))) (q (q (q (q (w 0x41448541a3891a 0xcf4309862888b7 0x14643c7884a8a3b 0x13740d1879e8b83) (w 0x38441a85368cff 0xf9c438884b0a5e 0x1aee24688af07ca 0x9f2386c8f910b5)) (q (w 0x212a388c6050b06 0x273a3c7c0ff020a 0x1e3c0a348358212 0x1c5c35d84b5028f) (w 0x1c443ac875f114a 0x216c2b0848d115e 0x130443f86050b06 0x216c43f867f005a))) (q (q (w 0x18e2016c02d0982 0x9b431e467f84da 0xfb61f680108d77 0xa8e15186510d49) (w 0x119e23386990de1 0x1642378c3e50961 0xdc436d4591849e 0xeec010890b879a)) (q (w 0xb5418d82f8939f 0x282e1b886e293f7 0x15122bac5750a71 0x9ac1844a1b8bda) (w 0x6d40d982189443 0x11602285449463 0x28ce136826b1429 0x11251ac7190ea1)))) (q (q (q (w 0x10841e640458086 0x28e62978536946f 0x28ee18d836312f1 0x15c42c886a10e55) (w 0x1cae094815c8b23 0x15d251ec3e50a8d 0x25ec31345758ae2 0x27fe16a89fe947f)) (q (w 0xe32520c0370785 0x7c10c4a438672 0x734032821c803f 0x291e0748702948b) (w 0x18e2520c1bb1481 0x541e24a498c2e 0x1cc639885ae9497 0x29362d982030a91))) (q (q (w 0x5400580110e1d 0x65c2e04a4f90ae 0xe444a8821a94a3 0x294e41a84b292a3) (w 0xb6407089811439 0xf9c2584a1d915e 0xc9450e884b14ab 0x22bc3f284eb14a6)) (q (w 0x42425a4a57891a 0x38424e4a5987ce 0x22bc52c884b14b7 0x1b441c64a5d891a) (w 0x284e509839094bf 0x208a530c61d0c65 0x26ec31e4a6394ba 0x234341815e94cb))))))) (q (q (q (q (q (q (w 0x3c44c180b90d7e 0x12da0d7c7b7035e 0x280a533c78f1456 0x1b420081af0ace) (w 0xa2414c87850902 0x223426d41af9062 0xe44501c6c709b7 0x299c3db80f1035e)) (q (w 0xc9450e884b07ce 0x22bc50388d31046 0x20c42468a5714ba 0x216c3f2820d0a26) (w 0x6be01684c110f6 0x27ea52bc5f30935 0x18ea4fdc36101ce 0x270c29b4a5d914a))) (q (q (w 0x18142c684210c4a 0x13cc2df87b69387 0x29a6260885b09d6 0x155c4b484410a89) (w 0x260a220c1e90a5e 0x1bc2535c7290d82 0x19a404a4a6d891a 0xf6c34186e302be)) (q (w 0x11042a285ad0d7e 0x7a4535830b1306 0x1edc53688710a5e 0x29a453181190b7e) (w 0x19c03084c110b6 0x155c5368870812b 0x130442d80950cd3 0x3b41ea84b6812b)))) (q (q (q (w 0x151c13f824694df 0x16542f8861d0a96 0xf6a538c6350c62 0x73402080c11416) (w 0x151408f815f02ba 0x1c9433a86830432 0x1af435f85ab0c9e 0x14bc0f489830616)) (q (w 0x1edc53680f110e2 0x216c42487e30b7e 0x216c53180950cd2 0x100204aca690982) (w 0x1e4a060c56707ca 0x223a2dfc46b08ea 0x234c515466992a6 0x48c0014a0b891a))) (q (q (w 0x281c0ae86dd0f3e 0x11042a2868307b6 0x1edc4c18a6b0d7e 0x155c29781e91416) (w 0x1e1424080c110e2 0x19403080670232 0x123442487e300ba 0x262408f411990b6)) (q (w 0x282e44787730cee 0x21fc1b1864314e1 0x3b43c787b71416 0x1f942b383e5096a) (w 0x282e24688af10ee 0x34c09280410d69 0x5740af81cd038e 0x1a0c10c8545023e))))) (q (q (q (q (w 0x16b432787250cea 0x260c18586bd0d7e 0x28ac3cf87b701e2 0x14bc0f488d3140e) (w 0x46450588710aae 0x29a404a8a63091a 0x212443a87e3035e 0xb4260887b10b6)) (q (w 0xb0424085c0812b 0x20c43db87851362 0x6540c081930f3e 0x21ec04a81730316) (w 0xb601684c110b6 0x1ca204ac94f12d9 0x46618180d38d82 0x60626e834712e1))) (q (q (w 0x1ba20c9c9750719 0x15320d7c4f109da 0x1a32276c5b107c2 0x25fc29d45c18caa) (w 0x19560d981b91462 0x221a35ac0d111f1 0x19d408f494f914a 0xae4156824692e3)) (q (w 0x6fc0dd82f692eb 0x39c074801692ff 0xf7c1f38a4a9363 0x292e15780b69417) (w 0x21cc00a80110e11 0x1b1c446830494c7 0x29ae11a859a94d3 0x12da538c48d115d)))) (q (q (q (w 0x1b42004a7387ca 0x26c607089b094eb 0xf140df896b0839 0x15f4298496b8792) (w 0x100401583fa8a63 0x29e6070849e94ef 0x1f72029c05305f1 0x29e41e24a7b91a6)) (q (w 0x29c424683e707ea 0x285410785c487eb 0x12da53ec7390a72 0xf1a53fc3e70212) (w 0x183c31b4a81892a 0xabc04e80b69507 0x2a1e1c189ee950b 0x2a26073835905f1))) (q (q (w 0x16e2545c0f10f59 0x28cc1c84a8d8896 0x2a4602383da951f 0x57a549c4c11061) (w 0x9405b4a9581e2 0x7d418840258172 0x2a662348528952f 0x183c45a4a9b8a12)) (q (w 0x183c4cd4a9d8b42 0x3ec400499b8b42 0x2a7e22783f29003 0x1d9e2c1860f0ecd) (w 0x26b2550c6410c59 0x27b41ab874f12ea 0x2a8e2af87f693db 0x221c307865d0ed5)))))) (q (q (q (q (q (w 0x27b232ec4dd069a 0x168431e49ed8c86 0x2a9e01b81dc954b 0xba507c283141d) (w 0x170a017c52f0c0a 0x16844d982ef85de 0x2aae246849a9553 0x572556c47d0bbd)) (q (w 0x26ec31c4aaf827e 0x2ace08489cc9563 0x2ad629785530a71 0x2ade0da81b70605) (w 0x84a55cc3d30935 0x128a55dc88f09e6 0x20da55ec0e507a6 0x28d429b4abf8982))) (q (q (w 0x2b0632088c2946b 0x157c51aca350c15 0x2b0e1e083bb0c02 0x2b160d2847f0a45) (w 0x252a561c5831585 0x148c0b9860f0e7e 0xd0c16483c1077e 0x2b1e1f085469297)) (q (w 0x2b2628284690a45 0xee210fc21f0a91 0x182a565c0150016 0x183c3548acd8e96) (w 0x2b461b48634959f 0x2b4e1e083bd1239 0x211256ac3690c61 0x127256bc6471586)))) (q (q (q (w 0x12fc41940cd819a 0x33606280cc95b3 0x20cc56dc48d1571 0x212406683b9097e) (w 0x2b76330871c819b 0xbaa56fc3df0969 0x9e2570c73f0d56 0x29a41c64ae38592)) (q (w 0x2b9e14c839095cb 0x12ba506c1731419 0x2ba61df83bd01f2 0x20cc2838ae30f51) (w 0x1b9437c86c115d2 0xefc16486070bde 0x17be275860f0782 0x166a574c48d0961))) (q (q (w 0x123452a4aeb8862 0x57434186be95db 0x2bc60788aef84f2 0x170a579c0550969) (w 0xbaa29bc5371116 0x234a445c2c90c0e 0x134409c4af5891a 0x133c24e4af78c3a)) (q (w 0x2bee260884895f3 0x212257ec1a10a49 0x10bc1f64aff897e 0x141c08285270972) (w 0x17cc30e84d10276 0xda431a8631001a 0x4ee322883f034e 0xfb62668507026d))))) (q (q (q (q (w 0x18c225cc64515f9 0x191425c8135065a 0x4ec00683ed15ee 0x4ee5768832826b) (w 0x4ea196c5f314a9 0x18ea25cc0cd15fe 0x2bc434185e90ee2 0x1ea4078817f02ba)) (q (w 0x209425c84eb0a0e 0x204c0668121026a 0x2bfc4198afb106e 0x12e60c4838c826b) (w 0x133425f8a551065 0x2b8a267c849099e 0x68c3ff83431272 0x13463d4813702fe))) (q (q (w 0x1344578c50711a9 0x213425f8833001a 0x20dc09a84cf1092 0x133e40980cd15f6) (w 0x1492268c2c905d5 0x4dc57bcad7099a 0x20dc2678825001a 0x212409a884d15f6)) (q (w 0x235456c4afd819a 0x3344248afd02ca 0x2b5c461884482cb 0x68408783ed1586) (w 0x133c412800d02ca 0x2bec41b8135109a 0x2b620b2c849019a 0xfb446a4afd9242)))) (q (q (q (w 0x2bf409b84bf1066 0x2bec41b800d02ca 0x2b6209bc0cd1092 0x68c3ff416595e2) (w 0x20cc1f384b70bde 0x11cc29143ed897e 0x2b243ff80110bde 0x21340d3883f0346)) (q (w 0xfb40d3810f15ee 0x21342678825026e 0x212457d8837026a 0x20dc0b280cd1026) (w 0x336066884915f6 0x182a09ac17f0719 0x2b4c09bc9250e92 0x420b2c83b0fd6))) (q (q (w 0x5921f6c8ab1242 0x100450f88410aa2 0xf3c1f383ed0096 0x123424e849b13e2) (w 0x20fc25f883308fa 0x12720b2c6011026 0x123446843ed8922 0x20fc0088aca899f)) (q (w 0x1fae5558ad88bdf 0x2b62420c5090a45 0x24b2490c49d091a 0x26f441d4acb8a02) (w 0x2b2c008850514da 0x20cc4268749124a 0x126425f8ac30c16 0x24844f887eb079e))))))))) (q (q (q (q (q (q (q (q (w 0x1804066883f077a 0x5960b288450abe 0x2b3a24cc64511e9 0xee23f5c3c1077e) (w 0x127455c80c30276 0x12fc419848d1156 0x3ec37d88a28277 0x142428287a91066)) (q (w 0xefc1de813b09d6 0x2bd42f7413b8ffe 0x4ec25f88330a02 0x24b21dcc81302ca) (w 0x20ca37dc5ef091e 0x37c20c84bf065a 0x1aac175834d0f22 0x127455c873f01a2))) (q (q (w 0x1f2424784d30c1a 0xefe30183c1077e 0x252c2908ad71049 0x180c561884508f2) (w 0x4ec1dc83bf0bde 0x204c0b287ff0592 0x2bd441943bf819a 0xefc42686fb097e)) (q (w 0x594066813b0772 0x2140a940cd9026 0x5960cd85228277 0x21221dcc1e912c1) (w 0x3364248abf019a 0x12ca1dfc3e10801 0x11f420143c18926 0x17be0f085448833)))) (q (q (q (w 0x143a37dc1fd0629 0x1a2c0f947918822 0x125c09880ce8f53 0x125e1a1838c8263) (w 0x2a023e4c07307f9 0x204e25b84b307e2 0x2372412c27b0b71 0xaa42eb483f854a)) (q (w 0x175e31a835d0b66 0x100c228804f07e5 0x9c40f7484587f6 0xc12426c5410a8a) (w 0xd7453045e38bc6 0x38432c48a3848e 0xcc409c46598922 0x11a4239801091bb))) (q (q (w 0x21cc0058a629243 0x1dee3bd82ea925b 0x26a24a5c5f711a5 0x27c62f086c7114a) (w 0xe3436388a513b1 0x272c55986ea94c3 0x12fc3e683f514e2 0x213e074884e87eb)) (q (w 0x1f32475c10911d5 0x2a060848a63897e 0x2afe32787510c15 0xfd63f181b107e9) (w 0x384561c84f0dd5 0xc7416a831503f6 0x764013822c9597 0x2b3c54086ea959f))))) (q (q (q (q (w 0xc741fa87e3061e 0x1545614a818186 0x2b2c0618a810622 0x1f8a540c31d05aa) (w 0x7641144acb897e 0xc4408082770dd6 0x23ac1fa81f51422 0x2b0a508c2d5063a)) (q (w 0xb5418e88eb0202 0x213a561cacb0f9a 0x91a427c31d05aa 0x125406783311302) (w 0x2b0c442884f0dd6 0x2b2c3e688eb1422 0xc7416a87d90362 0x29c437543319502))) (q (q (w 0x12fc3e681090202 0x158c3f1484f8fc6 0x1f42442c3310f72 0x140450548eb8982) (w 0xf9450c87d49423 0x249c540c1b507aa 0x6cc20184010796 0x23aa493c6010372)) (q (w 0xfd43f1892708fe 0x1c7c5184ac3910a 0x1cc37589cb1502 0x1ee4561805d00da) (w 0x1e2518c8850662 0xcc4538848d14b2 0x252450883fe9503 0x1f441e5847314e2)))) (q (q (q (w 0x130442780670caa 0x28c43bb8a81124e 0x1f8c3ec81b10c02 0x221419887b907ea) (w 0xbea0d8c7e314c6 0x13ac53643318bf6 0x1bac0378a2487eb 0x3843dc87d50fbe)) (q (w 0x12742b185550abe 0x1956531848d14e2 0x123424d860113e9 0x1c5432a84bf0f9a) (w 0x6e40d98ab70d72 0x23ac3f181b10f82 0x1c8c2a141b18fc6 0x195653285428373))) (q (q (w 0x1f523bbc9530c71 0x124450e47b98aaa 0x1f562b2860a8fa3 0x245a3ecc2db0621) (w 0x99c2cd47df8666 0x17cc2504435886a 0x221606889a2909f 0x139a475c4490a55)) (q (w 0x1ad43e649178846 0xf7c25849279596 0x27d62af860a9347 0x26ca4d1c5051345) (w 0x2ae43754a119376 0x1f342468a590202 0x133c3dc46eb9596 0x24143a5860b0dd6)))))) (q (q (q (q (q (w 0x1aac44683030f82 0x6dc0d9860305da 0x1f8c0d887bd036a 0x6c64938acb0f9a) (w 0x6ce0d2847f0a31 0x14b20dac5551431 0x154c4de41b78ab6 0x14b6304853c8a33)) (q (w 0x2a5229ec0130fa1 0xc6c50246eb82fe 0x1ef600288148f73 0x270a0c0c18f0301) (w 0x180c41e47c18846 0x1d5e30487568f9b 0x175a3e8c605147d 0x155c4b445d78ad2))) (q (q (w 0x1ef603787bc8fc7 0x1faa40ac603104d 0x181c32e47eb8bfe 0x1fe403b87848cbb) (w 0x1fe4037884a904f 0x249e06189c8907b 0x272c25a893511ed 0x25a60ea8a3a91ef)) (q (w 0x14bc0e586090a75 0x39c44e88fc937b 0x270e21a815691fb 0x1b044b049c98c6a) (w 0x170410b4a0583d2 0x17060f485571466 0x8402280bf0cad 0x2234176853b060e)))) (q (q (q (w 0x1a3c34689050e2a 0xc0406682c90c12 0x7a42ab81cb0a5e 0x10a41e640218362) (w 0x1c7429d8539003a 0x1b640108219140a 0x7a42ab86090d3e 0x72c16485c10a5e)) (q (w 0x860d887e30ae6 0x11630c84890dc9 0x2fe37486d70799 0x11448544898852) (w 0x10a412780210912 0x281438e853b0a72 0x110418080cd0c12 0xfc10b87e30ae6))) (q (q (w 0x7a42ab85450432 0xbb2010c1b10a5e 0x18410c403f83a2 0x10c431a404583d6) (w 0x170623f852a8913 0x18241768add0a75 0x1b9619483028c33 0x2a323f1c9550a85)) (q (w 0xdb431a427b84f6 0x69c295490b8b2a 0x12724aac64708fa 0x25740484a0591e2) (w 0x28662c18a9c92bb 0x4400580150e89 0x23ac2924a1d8f02 0x9ac13885c891d7))))) (q (q (q (q (w 0x28ce38a87569463 0x28fe1648a690715 0x221c45dc8bb0c15 0x141c07f881294c7) (w 0x18f2532c013000e 0x161c37649b7936e 0x6c429d85390852 0x2a061f289c694d3)) (q (w 0x1f2207dc0fb0611 0x13d431b47c987a6 0x1b8c1ee4a958c2a 0x13d427c86ec8dc7) (w 0x1b441c54a9d8362 0x23a561c765156f 0x6c44da408f8362 0x275e0d889d6936b))) (q (q (w 0x19320cec1b10339 0x6c4001464d8362 0xdc60d883708007 0x195a329c1b10ca5) (w 0x6c434f46578362 0x24e0d880928d3f 0x1a6a350c1b10d41 0x6c4328469b8362)) (q (w 0x1a5e0d886968ca3 0x1bb2119c1b10465 0x6c415146ed8362 0x273e0d889ce8547) (w 0x3d22c8c1b10b21 0x6c43bd40f58362 0x1dee4c6863a8363 0x17844c281851285)))) (q (q (q (w 0x1c324c6c4f30c76 0x1a8c380470d897a 0x1c32380c9170d47 0x73c119470d8982) (w 0x57c09482730cf6 0x35406b811502ba 0x1a042b9818509e6 0x18f40c2838d0d8e)) (q (w 0x13cc31d86170c56 0x26140c286ad131a 0x9ce279863b0bc2 0x1dca315c1cb0fdd) (w 0x61413986ad94be 0x16842a98654830b 0x193433242738a5e 0x1a2c0f7406980d2))) (q (q (w 0x13e431e464d8d36 0x2c00887408cab 0x2582332c863002a 0x245e0f685ad0eee) (w 0x263624a81010965 0x8a252fc1cb05d9 0x18b2014c22f0052 0x15ac2a44acb8bea)) (q (w 0x9940ab4acf8bf2 0x1bf42714ad384ce 0x10ec2e144e38d32 0x1d2445285a70c6e) (w 0x16ba34cc7510e72 0x236c44045af84da 0x236e01383fc8dfb 0xc1256bc3d30946))))))) (q (q (q (q (q (q (w 0x1fd256cc2c901f2 0x158c57bc873057e 0x11f42ea4afb8abe 0x18ba2eac5790af6) (w 0x133a57ec5790afe 0x1b041828aff81da 0x180c164860b0ea6 0xdf42878a6c9603)) (q (w 0x207a581c41b082e 0x12ec5278b031602 0x104c20b866510ee 0x144429244bb8836) (w 0x2c0620d841706fa 0x182c3a986c115b1 0x180c2528b01103e 0xb7c53283869603))) (q (q (w 0x133a122c2450482 0x12342fe8245061a 0x104c2bf8b01149e 0xb842be841b082e) (w 0xe8443b839f0976 0x2bf2122c87715f6 0x87a16fc3950742 0x87e2be857b044a)) (q (w 0x8962a480590a8d 0x17ec24f821f154d 0x87e11d82ff05f2 0x8962be857b0449) (w 0x12d4186c4bf10ad 0x153c110805913ee 0x15ec2fd822507d2 0x123418642218afa)))) (q (q (q (w 0x8842be857f0bfa 0x38407486c510ee 0x202c1cd8395043e 0x275c31c421f848a) (w 0x15642ae8af68443 0x9160f48982844b 0x19921cdc60f1125 0x174c29484bb8982)) (q (w 0xe6c443887309d6 0x105c20d83a1073e 0x22ec10f886d0826 0x15fc4fc85510bfe) (w 0xe561ca83a10af2 0x175443985a10ecd 0x21e411284c110c6 0xe84144839505be))) (q (q (w 0x87e43b821f10da 0x18e444384f713ad 0x183c49e860a85bf 0xe7e55f821c872b) (w 0x7840f48311103d 0x191425d452985aa 0x104c30585ff10f2 0x18b22e9c41b082e)) (q (w 0x86a2eac5790afe 0x3544e7493d83d2 0x10041ea851893ef 0xb0423f88730ade) (w 0x14fc02e80670f02 0x24f440f42c18fea 0x86c0e5880b0a52 0xb0210dc557043a))))) (q (q (q (q (w 0x1fd43008557026e 0xb0455f821a8583 0x87c14484c110c6 0x86e30087f50aae) (w 0x207c0e5831b1015 0x1d4c34a893d043a 0x155c14482c10c16 0x106c25d86010fea)) (q (w 0x86e10d8413082e 0x87e346888d0771 0x85a10dc21b10ed 0x175443c4217843e) (w 0x1cdc48c85d28583 0x19143328461118e 0x287414482250582 0x104c20d8417057a))) (q (q (w 0x86c15f88730b42 0x285a112c87710f2 0xaf63a887390b06 0x15f42bf848d0bf9) (w 0xaf430542c185aa 0x21dc43982890bfe 0xafc43982250aa6 0x1f24362421b8436)) (q (w 0xb14104847f0202 0x153c2b5856700aa 0x218c26783e5147a 0x8ec25f84c1149e) (w 0x105c20982410af6 0x89643b857d0836 0x14aa10dc21b10da 0xdc4371423b8352)))) (q (q (q (w 0xaf631988788483 0xf12162c4870d51 0x247a062c035018a 0xd0c15e43b982fe) (w 0xaf619985790afe 0x14e2209c17f0721 0x20b220bc25104aa 0x1d4c368821b12ee)) (q (w 0x68c3cd441b8c16 0x12fc42b841b0312 0x21b42aa821b105a 0x1d4a20dc601044a) (w 0x1554243c60b156e 0x8944368289057a 0x20b420d880b0c06 0x233c1c5421b8436))) (q (q (w 0x7a40e58216844b 0xb340ce42178aae 0x286c181419d8596 0x24943a986c103d2) (w 0x6541c842bd8e92 0x106e300860a8607 0x1a6a25dc4c110ed 0x21da0e9c1d30d0e)) (q (w 0x1645794529897e 0x86e10d88768adf 0x174e4b2871f1429 0x189a343c93915b1) (w 0x1c5c53e468d8c1e 0x1d643af8761124a 0x161437646e38a5e 0x1824174471f8b0e)))))) (q (q (q (q (q (w 0x2b0c04847378396 0x12ec23e88628f37 0x248c3d947c98bb6 0x3b407c80f110ae) (w 0x233e2608862918f 0x86c2bc857b0f91 0x16ac31b492390e6 0x3641e644f189e2)) (q (w 0x248c32388ce9273 0x248e4398877105a 0x15b42ec847d119d 0x21dc10d85790af6) (w 0xb0424b880a927b 0xb7407e89908583 0x1a4c3d949918922 0x27e60b9817f0f67))) (q (q (w 0xaf418483d5118d 0x27e4160881f03d2 0x1b4436084bf10ae 0x159c305886d0ea6) (w 0x218c23e85d90aa2 0x15ec49e87f50976 0x248c439821b0af2 0x233a160c8770bfe)) (q (w 0x21e443b88730c82 0x15e42bd87c90582 0x138a10dc8730436 0x194a160c423098a) (w 0xe2a25dc69b03ce 0xcec31347c98536 0x19142ea46138c26 0x41c44d45d5905a)))) (q (q (q (w 0x18042af84868feb 0x15e42bf86330666 0x218c2ea821b10ee 0x5cc3d9448790f2) (w 0x1d4c368838d026a 0xccc300855f0c16 0xa7c3c0847f0c66 0x21dc10d85790afe)) (q (w 0x121c29488570baa 0x26ca243c87910c6 0x17fc53145d58c1e 0x156451e886c8f03) (w 0x21dc2be857b0aa2 0x121c29488570f02 0x21dc260821b10ee 0x125e0ca8496890f))) (q (q (w 0x1b122bdc31f0769 0x17f2362c98d14aa 0x207c40a880b05e2 0x127419980d10d8a) (w 0x215c246863315b6 0x15f42bc857f0a52 0x21e424384eb10ee 0xbc610d88770abe)) (q (w 0x21da294c6970d11 0x160c2e1430d861a 0x7c629481f08af3 0x13ac1cd8a6d10d9) (w 0x2294178821b090e 0xbc42ff860b0e92 0x15ea178c30d10ee 0x157c178430d86fa))))) (q (q (q (q (w 0x2b4210dc8770436 0xc40ab42f18c8a 0x14a62f28542890f 0xe2c4b0820f05d1) (w 0x15ee36886c10cc2 0x10ee222843b0b91 0x14aa2bec191108d 0x163c313457f833e)) (q (w 0x1ece033821c8d8b 0x90a405c0470431 0x1b0a40fc3630c8a 0xb9a1a8c3510466) (w 0x1b12361c33f039e 0x83c50a46c5868a 0x159c23e83fa841f 0x215e239892c905b))) (q (q (w 0x152a3d4c7a90d35 0x6f41234863840e 0xc4c18a837706f6 0x6c00f486d8436) (w 0x71419f82e6803f 0x21de127821c90e7 0x16a43cc5a90c79 0xa3434d489b812e)) (q (w 0x190c4154295852a 0x190440648c78c82 0x86c123480d900a 0x1d5610d8754848f) (w 0x1d1a1bcc21b06f1 0x86c32d47478436 0xd7610d835c8cb7 0x23021acc21b06b1)))) (q (q (q (w 0x86c1aa48c18436 0x114e10d845286ab 0x2772467c21b12e5 0x86c4f149238436) (w 0x1ee610d87b8927b 0x442481c21b1205 0x86c3a741118436 0x255e10d89568e9f)) (q (w 0x2a1c2c21b0709 0x86c089400b8436 0x4610d80108227 0x2a2200ac21b0029) (w 0x86c4ba49738436 0x277610d89ec92eb 0x282a4b7c21b12dd 0x86c41f49e38436))) (q (q (w 0x175e10d85d6907f 0x228a490c21b1241 0x191c3dc421b8436 0x27b600587429147) (w 0x172a4fcc103062d 0x4439d4a0b8536 0x27b250dc00b002a 0x20fa4f6c0150022)) (q (w 0xddc41f4a1d86ae 0x26b251ec3b70762 0x28f41ab874f107e 0x298e2978538935b) (w 0x299619a833f0d3d 0x29f60df81bb05f5 0x2ab2544c52f0a75 0xad41234aa78ada)))))))) (q (q (q (q (q (q (q (w 0x69c3d34ab78552 0xe0412347a78336 0x14bc4264abf8706 0xc3650e830c9587) (w 0x2860fb80a100b5 0x287623e856d0bb9 0x2b4619f81cf05d1 0x91a579c2910715)) (q (w 0x17e44664af786ee 0x1f9a57dc56b0df6 0x28f251dc1bb1476 0xc3632281a1061a) (w 0x18e257bc37b15ed 0x16bc1c54afd8b52 0x191c4b745af8c72 0x2afc331824692df))) (q (q (w 0x2c0633f838a8cc7 0x8a2581c5a90b89 0x240a582c02903be 0x25d41d943818702) (w 0x248c15283549207 0x3f44254a3d947a 0xa0c4ea4b078206 0x2bec37d8acf062e)) (q (w 0xf441fe46fb83fa 0x21b41c24acf88e6 0x24257dc2d51302 0x16cc2a448b39166) (w 0x11c423d87929613 0x2c3628487929617 0x277a587c5b50bb5 0x104428849df8b42)))) (q (q (q (w 0x25ee4bd89969623 0x1cf2105c0590415 0x19fc5814b138da2 0x2c5e2f48638962b) (w 0x16962d281ed0a85 0x29a258cc58f1539 0x209c1154b1b8bca 0xe341c581910512)) (q (w 0x11cc3ee4b1d841a 0x28f60d38a3c963f 0x212a581c2911605 0x11cc3c94b218256) (w 0x2ac450a4b2388d2 0x2c960e18ab49563 0x1e4a593c2dd1095 0xe0c18c4b2988de))) (q (q (w 0x11e623c852a9657 0x53a51ec31f1479 0xa7c1c8414f825e 0x2cbe04f80b8965b) (w 0xe3a147c28f1425 0x504557438f853e 0xb6c5848246955f 0x2c2655f83190bf2)) (q (w 0x18c2128c25106a1 0x2494010435186ba 0xbac12882ec9663 0x1c4c34a8b3084a3) (w 0x14bc0e585390e3a 0x27842cd47138592 0xb9c3ef87569663 0x2cd630d86309667))))) (q (q (q (q (w 0x2c6a59bc5b10bb9 0x18f431d85a90b4e 0xa941d74b1b92ce 0x2cee2b187f09673) (w 0x8ba551c5631545 0x219248ac915107e 0x15944374b3d8abe 0xc7c1864b3f8fe6)) (q (w 0x2d064b48af6861b 0x2c1618f81f51609 0x91a59bc46b166d 0x293431a8b438b2a) (w 0x2d1631885f10c3a 0xbb2563c5b1158d 0x155c5314b47930a 0x2d2646b898494c7))) (q (q (w 0x18ca4a6c94d071a 0x29341234b4b8c36 0x2ad25a6c5f10c3a 0x142429049db93b6) (w 0x29925a8c469169f 0x2d560f18b538cae 0x1f725abc9531549 0xcac1b9442f885e)) (q (w 0x10be217862c96b3 0x2992595c2031655 0xa6c5134b5b8522 0x2d265a48942944f) (w 0x896164822505d5 0x26f25aec56709d9 0x17fc13e49bd8aae 0x2d7e0cd869284fb)))) (q (q (q (w 0x2b1a268c60309a1 0x93c2c84ac78ace 0x2d862ff87d48b23 0x285a01fc609007d) (w 0xef41204a178ab2 0xef630389988483 0x25ba4ccc60915a1 0x18144cb496f834e)) (q (w 0x26b618f89ac932f 0x23da32dca7d0cb5 0x15c438f48f78602 0xe1653e83848e3f) (w 0x1c4a2e9c5570ba5 0x154c4ed47138aae 0x860e5802093b7 0x24a2adc55b0dc5))) (q (q (w 0x15d4534409382ee 0x15d61b788ec82ef 0x39c17c85fb0939 0x182438946e386de) (w 0x23b628185208e27 0x18c431a861d1685 0x1772568c35d14d3 0x2a925a1c46b0b6a)) (q (w 0x193c0104b6389f6 0x12b42a24b65924a 0x151635c87210612 0x2c32390c5f50631) (w 0x11342dc4b0d8a06 0x16c05084010a9a 0x1712050c3e903fe 0x2824331425584aa)))))) (q (q (q (q (q (w 0x11a4005444d957e 0x24145a3466388e6 0xe4451386c90ee6 0xbb2504c1cb0536) (w 0x2d241c641c98392 0x22842568518944f 0x1dcc3b686c10e46 0x150406988a0895b)) (q (w 0x12b455284a90956 0x34e29785a10aa6 0x149a256c52f10e1 0x86a293c19b161a) (w 0x15543f94b478b36 0x15743fb47f38ac6 0x140c2924b498ab2 0x2106234884096cf))) (q (q (w 0x201a5b4c3e90789 0x155442f4b6b8aaa 0x255c4f4824696db 0x5400583c893d3) (w 0x17c431843c98022 0x2c7e58f840296df 0xf725b8c55f0fc1 0xcd42c84b738dc2)) (q (w 0x241438a8b328b23 0x7440d84b338396 0x6c630486c305ce 0xb0a519c9051465) (w 0x10dc5438a510b2e 0x234c04285fb0922 0x1edc3cf8b0d079e 0x5cc0bf81890a46)))) (q (q (q (w 0x7ca161c47f0712 0x186c3ee403d807a 0x2d141998a2683e7 0x219c32087e50c12) (w 0x1484275882302e6 0x219c320847d0a56 0xb0c3c24a518ace 0x13ac50442c38322)) (q (w 0x1e1423f81a50a46 0xd043cf860900ce 0x1b341c849139226 0xb0c489821d0c9e) (w 0x158443381cb0536 0x29441c4832710f6 0x1fe44078823097a 0x244e23885228587))) (q (q (w 0x226a1f6c0df07d9 0x81c1f4810300da 0xe942d985dc9137 0x23842b38b450e9e) (w 0x1f94504c64508fa 0x2784586852494a3 0x219c32288bd0f6e 0x6a42e04a879062)) (q (w 0x47c0338785168b 0x19143fc8a8701e6 0x2cca5bac83110ce 0xaac0894b778ac2) (w 0x2ddc33841138766 0x203c528887b16ea 0x20c443386450ff2 0x5f423f87848557))))) (q (q (q (q (w 0x219c3228a870a56 0xaac1d9c1731062 0xaae1618823097a 0xe42161c47f0afd) (w 0x1de22bfc38d16b6 0x3940ab4a5181ca 0x27c0b84b5b8102 0x3ac24e4b778a12)) (q (w 0x123c4c78ab916f3 0x12fc1554b7b8c36 0xa413181de8557 0x9dc1234b7d8452) (w 0x2dfe25e886684ef 0x17cc30d88d30f25 0x234c22983729703 0x17e42fd82db119a))) (q (q (w 0x18b41328abf0632 0x7f45a88b810c62 0x58c46143738fca 0x1d458f416391c2) (w 0x2d445838b8107a6 0x18344d4445386e6 0x58c2294b1f8c62 0x23320b1c56b06e6)) (q (w 0x18c45b78b8107c2 0x27c451343738ad6 0x114e0bf84fb026a 0x58c3db83730666) (w 0x2820b1c831101e 0x270c072884b107a 0x21045c088830143 0xd043cf819b1326)))) (q (q (q (w 0x2843194373841a 0x66c4c988411702 0x2ae45b440a1841a 0x17e42fd82dd119a) (w 0x241457e81b09327 0x1b1c36485e9114a 0x1e7c0c4838d1286 0x3dc1b980a10c12)) (q (w 0x21ec424887501da 0x40c5288b0693e3 0x1f941a083730f3e 0x18cc018884e86e7) (w 0x66c07289c302ae 0x8ac15987848063 0x6c40e1805d00be 0x19cc57e82e7023e))) (q (q (w 0x1b2c2f488a5120a 0xe344a186c70d92 0x2afc3cf86090312 0x21d40fe83190142) (w 0xdcc43d87e51092 0x123c59140a18ad6 0xf4c03a8ab90806 0x15ac4f880a08363)) (q (w 0xdce255811e8143 0x1743658a270ce6 0x1e7c1158b1d0312 0xccc1ae825b04be) (w 0x2cac55f86090142 0x264c0d88b070632 0x20c43f281fd0ad6 0x220a050c641101e))))))) (q (q (q (q (q (q (w 0x10042f88a8d14d6 0xfa4466854d1202 0x8340d8884b107a 0xd043cf83ed03fa) (w 0x2843db84530ad6 0x203c41881630c82 0x2861558b7f1046 0x15244668a0f13a9)) (q (w 0x7f43188b6f0bea 0xa40258b2682c7 0xe9448a890f0622 0x58c1ab874f072e) (w 0x26b40fe831f1412 0x2dfc2b587e50c8a 0xa615580a11046 0x17d42fd88fb1595))) (q (q (w 0x234c2f98aa08143 0x195c2bf41638b26 0xa625f802884bf 0x1d0a155c2cb05d5) (w 0x4ec2cd48fb81be 0xa9c123821b025a 0x37c4c5412d8566 0x7fc10dc84b0277)) (q (w 0x70c018812d044e 0x182417582ed0666 0xc8c3c287b70f3e 0x212a018c5690fca) (w 0x92c1c9412d81be 0x2c32153c33f05ce 0x11fc2918403079e 0xc63db87850062)))) (q (q (q (w 0xace36087730c75 0x6440c488270061 0x219c418820d02e6 0x24bc0cd821a8063) (w 0xccc1a082890f3e 0x1edc01886870722 0x6c418083230592 0x241425e88670ad6)) (q (w 0x228444686c70d72 0xa407c84bf1062 0x12bc5b98a648063 0x222435d803b088e) (w 0x57c08f83910c7a 0xc40bf845309f6 0x1a0c37c86c70ee6 0x1afc44686c10cea))) (q (q (w 0xa407c853f1142 0xc625f883110ea 0x246c3b983330ef5 0x13ec56c86090d82) (w 0xe244338645150e 0x12fc01484bd0062 0x297a018c4bf101e 0x1ae4482821b8c12)) (q (w 0xb2407c88a1088f 0xc425f80290ff2 0x219a014c4bf101e 0x3443f64031897e) (w 0x1a1e2068b1088a7 0x2b4235dc4bf0f3d 0x1f942b385f7149a 0x1aec25f849d1046))))) (q (q (q (q (w 0xa406b80d108a6 0x46c030825e88a7 0x2df208dc0d501b2 0x17dc466425f8552) (w 0x15ac3bc849d07d2 0x1dee3de87788d77 0x12fc41187e50d75 0x2d1a35dc02901a2)) (q (w 0xc4408185b7137e 0x123c495854f0f26 0xfa41e785fb0bee 0x1de4251849d040e) (w 0x12fc41187e50f3e 0x35c06886bb064e 0x190401846bb8052 0x1aee25e84530d76))) (q (q (w 0x44a3dec1a71391 0x55c569843315ee 0x2274318411386d2 0x233625f879f06d2) (w 0x191448dc4bf16fd 0x213a229c6bb08a6 0x69c17886310226 0x203a089c3690c8a)) (q (w 0x114e22982f1897e 0x1aee30d848f12bd 0x1dee25f87e50ef5 0x46c10a81e716a9) (w 0x28fc32786c705ca 0x228414d86bd111a 0x21d4418887b0ff2 0x3e4068877b097e)))) (q (q (q (w 0x35406c8301019a 0x175c0fc825e8237 0x79e2b4864115a2 0x1edc30d8b290a4d) (w 0xccc58f8631120e 0x1fe430481cb05d2 0x12f4433864103ce 0x1ae436089050ee6)) (q (w 0x12fc3f2879f1142 0x3e416480d70236 0xc04014832305e2 0x19143de411b88a6) (w 0x12fc3cf8b7f06d2 0xa406b811b01a2 0x79c32188cc83cf 0x46c01480d101ae))) (q (q (w 0x3e43d2402985e2 0x153c11185468237 0x78c4b041e78be2 0x18b416d8986842b) (w 0x88e39083190c62 0x42059c0970165 0x126a12fc42d0896 0x221417342e58786)) (q (w 0x1a8439842e98ed2 0x10b657b87468647 0xfa229c48f0939 0xb344e7403f81b6) (w 0x123c24d40db85ce 0x175e2fd83108ad3 0xeba390cb330ce1 0xbda398c2bf0642)))))) (q (q (q (q (q (w 0xe1a3a3c32103aa 0x86a3bdc2350472 0x7c10d47a58d56 0x298c38e86950cc2) (w 0x18242ab81cb0e26 0x14b200fc1e90592 0x2b7417347138796 0x1d3c4ba8b0e8f7b)) (q (w 0x26405a435786ae 0x213e157806d0133 0x1002442c74f14d1 0x35c26848cd88d6) (w 0xafc2b68b04920f 0xc8417b492f846a 0x250e0dd81bf06c6 0x16dc10283ef0a9d))) (q (q (w 0x14840d08510840b 0x151c22a852087df 0x14822dbc3e108d2 0x30c075498788d2) (w 0x6c4248883c9317 0x10c43fc88d30806 0x21ec3ee842f0ac2 0x166c31a41b18aa2)) (q (w 0x1f742fa83630e8e 0x264e23985208beb 0x207a4cfc99f15b1 0x16dc5c0481f8636) (w 0x6c431645b78be2 0x21ec2a988710b6e 0x11bc5a741b18aa2 0x16de20e83c688df)))) (q (q (q (w 0x27a24e1c7151649 0x159c59b49c99216 0x27561e78664939f 0x1efa4f8ca570c61) (w 0x6243cb4a0992fe 0x139e35184e6941f 0x72c39b80db0ed1 0x168c1eb88b881b7)) (q (w 0x1cde2d08a948b47 0x2cba1dfc46d077d 0xb8c55a446d88da 0x28fe148864c8ed3) (w 0xd8c5a086430e61 0x24541bb87d88e63 0x24565998acc8fb3 0x40c18c4a518c02))) (q (q (w 0x1d3c1cb8a9694bf 0xd455c89f10bf6 0xf3c4f84a65935a 0x29a632285f506c6) (w 0x2a92440c3411101 0x249445285190952 0x2a3614b85c494d7 0xbf23d9c29d0f65)) (q (w 0x297a03dc63300f6 0x250c3e24a5f840e 0x2a5e3218830952b 0x1ea494c9291635) (w 0x17cc2fd86330862 0x39c1b78a070946 0x10c6244859a80f7 0x2a861f2856b0a95))))) (q (q (q (q (w 0x182a565c3430325 0x2ae4377474d8e9a 0x2b4e4c6848d14fe 0x4400580150ddd) (w 0x207456988548ddf 0x1bbe57a86ee903b 0x1bba565c17f1595 0x215440e85050a02)) (q (w 0x15cc2bb86388ddf 0x1bbc2608860903b 0x78c25d46ef90ea 0x2b4e28185228977) (w 0x1712489c5091225 0x2ac256ec5830ac2 0xd4c4ba4ab183da 0x446514893d0222))) (q (q (w 0xd4e30d847d085d 0x2c4c2e3442f8a42 0x24f61a088388b8f 0x28a60df81c10bf9) (w 0x2c3e0c8817f0ee9 0x2c462ca83670c69 0x1914589c501085d 0x2c760ef82269637)) (q (w 0xb7458e806f0219 0x7d448783111382 0xd9c1cb83a50e9e 0x270647a8631121f) (w 0xc4408f82c71211 0x10b6216820301da 0x10b4484c53116f5 0x1fbc06b860300ce)))) (q (q (q (w 0x200c3ca877d10b6 0x27040d4817311ea 0xd9c1998b1b0342 0x1914318874f072e) (w 0xa4484442d8c36 0x191430d88f5085a 0x242625f87ce885b 0x2c6c21689c18fca)) (q (w 0x10b41d18630885b 0x14aa216c6450c36 0x2b54216864506a6 0x2cc21a9c6450c36) (w 0x18c431688e106ce 0x23ac5c043678c8a 0xd9e3228367097e 0x2212216c4bf0fc9))) (q (q (w 0x24be3228731125e 0xc543b681e10371 0x234c3ee89630b42 0x299407584910186) (w 0x6c4050887b0fda 0x14bc322831f125e 0x2dd42ab87208143 0x21c406b80a10ff2)) (q (w 0x1e7c322802905e2 0xe2445e84fb034e 0x10b41b381730a26 0x20fc1d740a1897e) (w 0x207c1b18b410c3a 0x191405084990636 0x2b6c5bc40a1885a 0x23ac20e41b1891a)))))))))) (q (q (q (q (w 0x6c41b481a70912 0x191400987cf1556 0x278c4e583c28373 0x2aac56d8af514b2) (w 0x1e52178c353091a 0x245406880d70226 0x1fbc42d86090ac6 0x6e432282f11006)) (q (w 0x44e1a980a1103e 0x293a178c505130d 0x18ec2cb84eb130e 0xebc3a48af7114a) (w 0x183430e883f0c16 0xc7c1a986350c62 0x21642af86450c02 0x216c08987cf125e))) (q (q (w 0xc3418f890f0142 0x44c3e78645135a 0x2ce44f4430d8142 0xc341b189691682) (w 0xc7c05086450f9e 0x12242fa430d8226 0x188451d83630e62 0x122400a43678c8a)) (q (w 0x26341898505072e 0x26b40d882dd0202 0x2aac1b381b9147a 0x2841a98645061a) (w 0x18e2050c113063e 0x29dc1e341138a52 0xf7c4d18a7f131a 0x2a620d8c50508d2)))) (q (q (w 0x278c41641b98a0a 0x2c4968a1b0786 0x216a186c011002a 0x153a1a9c7ef0ac6) (w 0x42a1b3c4b10bee 0x122646884b10a0e 0x2c4c17282f10021 0x68408544998c8a)) (q (w 0x3c20e81b91156 0x165c24684988b2f 0x2bd43228b130142 0x2c4c00a800b0933) (w 0x5978c8a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,486445388296265769),(16,886454532439260765690788126724),(18,7674638256168252850309),(20,139103724535895),(22,99512312578089),(23,13134644792564009197636),(24,15033172055),(30,10847144912193109417993),(31,1387137825643929605),(34,10920940922624901677063),(41,846777897163571333),(43,208915598811196),(52,19948751844240868136501252),(61,139104328523933),(71,47522051017481405818504279895360806916),(72,1711436586065731644),(73,47522051017484428944768603606655090705),(74,4612208486566060326944),(76,62870636662084321626095751),(80,139103321989303),(84,4219251282054889275498432847478918),(88,846779546632364200),(89,62870046294216368882516103),(95,32039854985043497856811012),(96,1085494518219407496),(98,7342691439533838475398),(102,1491011),(105,508963388580618293),(109,1032535083889382549604494811142),(122,1787965339640979460),(125,1396163716931960863),(135,117659959279767),(136,5192893613642961807120188782674079),(137,14094924821460815765542),(140,197366028582950),(141,100066162040855),(150,707147064107106424),(152,8080475631340185878675),(154,175926223011871),(155,197370458308712),(157,846764701547470995),(163,115460348553264901181603937),(166,6383316631413488566420),(167,8080394567646874599564),(177,139104395993293),(178,1013431975908991133),(187,484581366593525059614816008997171622166564),(192,4612235521360111607837),(194,436884902009806879),(201,37783433390988081605607456),(206,2150190453584401461496005454520324),(209,14429888669),(215,14610298741271156064322),(216,8560302678328783331490),(217,1013406683718885509),(218,1612355193964904486),(219,1612350795918270505),(220,1153045214095073440),(228,93091567993669817861308421),(233,262460819671553603842240454660),(238,94569275629700),(239,98967590576260),(243,9261337508720391168169),(247,10846928735012546469894),(248,262474118076930293647676858374),(249,1153060608935682252),(258,1040455772629491847),(260,819750800968704134),(261,1035937327917416615),(263,108202919607636516621590565),(264,262470492037476334442996113445),(265,14130629316420755996694),(266,1396146124611772457),(267,463901001746087977),(269,1387137825644027924),(271,1337625717869289513),(272,945823066051963421149261938732),(273,5192923314230155959457504298238102),(274,35061247115800046077345812),(281,1806001728584532012),(285,1153045213625196689),(288,3763487110841554223108),(289,9445872479811457687720),(290,1396172513025007647),(291,102266259734690),(296,419248481433552829839782970026420777222164),(298,111225344864159680141066285),(299,126034501461787381667758092),(302,869296994543140880),(303,1076480171736342663),(313,62129319952422),(315,860289795288826018),(316,170427993702431),(317,131957436063921),(318,1711436585998581852),(320,115465550377455604548304932),(327,4058707070318356463633),(330,14610330271413866733609),(337,277330607695589446404865884176),(339,96725429056282854917668884),(341,11363716799951167463444),(345,20871856222),(349,72845455256526777146785932),(350,13909313462567795351593),(352,262472306053471622684423503900),(353,140752589152401),(354,126035018222850515277332499),(361,14646976032994075500562),(367,7748189990480797316851808225034271),(370,945844991988646020),(371,1387141674136010772),(372,126041880357581846699384868),(375,14130714927699797540944),(376,140752589611215),(385,175928370536496),(389,272378244514564324464737435670),(390,557138912068617926374031491174),(401,277332120402588641210264829996),(406,138003609215111),(408,950360688592978068),(424,9445872513895646904477),(425,117659019321430),(426,869298643609600157),(427,5192923329041194462796328870584482),(428,851279847053607069),(430,1139514621251829917),(435,8781690632659889864870),(440,1842008532686258180),(441,10330604571072852557832),(444,869299742987010207),(448,860288146021327007),(450,7084378487253365866644),(455,34155954856766561480605713),(458,4612231017760954220604),(461,210015110439015),(463,36574286156368385428193288),(473,1139476682865377313),(476,4464634540573453582367),(478,14020088513050473570349),(479,1044962121035686024),(480,122060489285782),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124809201172684),(486,178125984538628),(493,1468220762757849094),(494,1468229558850871302),(502,1286291),(503,633893310235212324460085911713),(505,1035945575865442438),(506,15503908959),(517,15053020595190753755202),(519,923326993851793540),(521,175926222913567),(523,13134604255219157540909),(524,1085495068646211720),(525,25233924200),(526,119860593524899),(534,1335383),(535,1153060607929073883),(536,77380587588831780133109932),(537,108313439240333),(538,16108069005),(541,13577312602189103489072),(544,1612345296749518889),(547,1400648624526139412),(550,4503148070054836992469201363058833),(553,1794196),(557,118211594150023),(563,277330608654923736974124138512),(566,7637744768021773295752),(567,1153054010859184287),(572,1153054010859167904),(579,7268863929742976516229),(580,571996308160244826375193772166),(581,1787978535861379090),(587,1441220606745387061),(588,9335065929423644672132),(598,15436021859),(604,175926223011869),(605,2150098843603716459575852614696964),(615,15503909014),(616,11363739317949035880468),(621,227055459819542),(625,262472305979671133941301526556),(627,307041169708493860410606764060),(630,1085495069048955046),(632,1720442134777831503),(652,196820165517382),(654,14020088509750529450013),(655,9335178524913900683425),(659,77379554427030319830114424),(660,13208422760010325221414),(662,13134568226420125245481),(664,1884387),(667,287236245327382479207821606980),(670,101167217836179),(674,125732122626613409284022310),(685,115154464471885767787733033),(692,1794244),(695,118211594215559),(698,1139511872942481555),(700,13577366650333441097808),(701,1072091135268255118108718940201),(702,4464634545523873292305),(703,122113314206249757130006560),(712,2515296122367639840116399866781742),(715,9335065929424517562561),(716,138554573168812),(717,131957301805228),(718,138554371571884),(721,13208377720715449393231),(722,108203030288100962167349295),(727,7748786737422262079492633850814524),(731,65894242622850078675615876),(732,131957436039342),(733,131407076245678),(735,132505782591608),(736,140752589160593),(739,11843318662559812943920),(745,4058747596118000214054),(746,1720443784716410974),(747,950363987329343654),(753,170432154492950),(759,13208620915095327490118),(776,15385147566807795335204),(777,14020088509751603191861),(780,31435687178092720689545236),(783,138555311210682),(789,963862685005815845),(806,262460819745340580137078677510),(807,3481897),(808,1751958533056086060),(809,1787965337157812228),(810,210014103593039),(811,1823994134176776196),(812,99516138307731),(813,6789226077373397647508),(814,563003286043926557),(815,3514653),(816,3547445),(817,123709689569413),(818,1008926177124515936),(819,563012079855247401),(820,170982447521823),(821,3481873),(822,3547409),(825,3449113),(826,3514649),(827,3547417),(830,14056927951404959334448),(831,210014908588079),(832,3383583),(833,3514655),(834,3547423),(835,122609909473438),(837,3252519),(838,1711436585663037500),(840,3449129),(841,1013428127618302111),(842,3547433),(843,1769972931565568044),(844,13909394532861196697679),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(849,12876304794493026664514),(852,15385134060406556999730),(854,210560839286816),(855,3121461),(858,1761301),(859,114852565098911131373248581),(861,1139532766213562525),(864,3547447),(865,1387144422915153940),(866,14020088513050674995245),(872,3547457),(873,3219805),(875,3252549),(876,3318085),(879,3252551),(880,3318087),(881,139100570427549),(882,1396149423549374502),(883,3318109),(884,14610298737421724516418),(885,10551960984264655495182),(886,262470492037476332793191841836),(887,7181353014),(888,127008492937426),(890,756685010740740136),(891,3383639),(892,3514711),(893,8855477588061859422358),(894,1400655222266912797),(895,864771401797632064),(896,2515281262251981717995589676318748),(897,1134987379439861884),(898,12950091770787864870978),(900,1080944183911415920),(902,1212513),(903,963850593599782998),(904,208915598811228),(905,13134969048988400394281),(906,3416421),(907,3449189),(908,3481957),(909,2924825),(911,34156176199688194714189870),(913,3449191),(914,3481959),(917,47525620721578902583929921150044520466),(918,13540387581146570522690),(919,819735405523927094),(920,76473450290564168848580770),(921,3023207),(923,1720437186975457367),(924,3481969),(925,1035908187637710950),(927,15237560107816880586802),(928,1008886589873487968),(929,810728206269186100),(930,657604719426961424),(931,7121289988699581685929),(934,209465086214248),(935,1139516821281816738),(938,4422080338314117699579800034803847),(939,107605761626497339550408724),(941,6936718953624775065733),(942,36574286156377732552196128),(945,15790975927630359339028),(947,563012083211108400),(948,881448370989410186021300510771),(955,20871856238),(956,10872848518),(957,105015575683230),(960,68727597760606),(967,968361341193584760),(968,1008928925903593630),(969,119860593524856),(973,4612235519708696641584),(978,1855512186890559508),(979,1013398437381013534),(980,262474118076966323544475885574),(981,711649014467035166),(985,10920981455571303825425),(988,77380144655275140729553056),(990,1607818055877165076),(992,4612235514763109081165),(993,25637544058),(995,238047958810646),(996,1441214007528095785),(997,1720513061868585126),(998,36573843258872980180303901),(1000,114861087508179586826928188),(1002,1693419988130340905),(1004,70124818809623892112752776),(1005,562997785868541983),(1006,1153060609606942924),(1007,140754467790909),(1009,108210298332288151586267174),(1013,563016480854663218),(1014,140754468864148),(1017,126455112474729),(1018,123709488029855),(1024,37783101218961226366967837),(1029,89464347894028006462652423),(1030,9482765963555997745204),(1033,8523395679379461947524),(1034,4464580473187998277652),(1038,3129451),(1042,131957436039345),(1043,75324599894032),(1046,1085494518890414276),(1050,968374535333118072),(1052,4464634540573453680672),(1054,657600871001948200),(1055,869296994543542434),(1056,123708950970527),(1057,1080990366486618164),(1058,8818588628804915822788),(1059,36574286196931570010685457),(1061,80273342496888),(1062,7261830578286269596025549368918022),(1063,8892267488467496304775),(1067,8855450585157538005104),(1073,8560329705973257527431),(1078,7121271975400583823510),(1081,11363487112520941248532),(1083,89464532510089730620424200),(1084,210014304976943),(1088,1441187618443485213),(1089,139105000063037),(1090,9445872508949119746210),(1091,25636610142),(1092,25636356179),(1093,11363757332347545362452),(1094,3383607),(1095,210015110307871),(1096,3416445),(1097,210014909112423),(1098,1080962874736451636),(1099,170432557146134),(1100,1720545488266518550),(1101,1040432129908023431),(1102,2056340),(1103,131956831363177),(1104,170427993726998),(1105,72846082535909922618753184),(1106,3383679),(1107,3137917),(1108,4612208486567536721951),(1109,123709488226454),(1110,58337607596435821894566047),(1111,14094344325),(1112,16845807749),(1113,1661896990164656188),(1114,2535603292889062664220725840937040),(1115,11363716799950764785693),(1116,1612349146718330950),(1117,210564597842024),(1118,725145517147291678),(1119,3121473),(1120,869298644079460514),(1121,140753663434974),(1122,4612122919274464018464),(1123,1157564208629153856),(1124,7932847631706153353351),(1125,2548021),(1126,1085495067438268552),(1127,77380550699847784446165196),(1128,127008023134358),(1129,1720525),(1130,122060220391559),(1131,3137857),(1132,563012082740985894),(1133,936857587298771077),(1134,981889732597473426),(1135,1679508),(1136,140753663434912),(1137,11363739315200122454036),(1138,139104999669869),(1139,7637744768020833730696),(1140,2398324455052759318560),(1141,140752589545632),(1142,1153045214363517087),(1143,103366442524819),(1144,896315842521899142),(1145,968383332164452484),(1146,1153060609606557877),(1147,64987068543702455215636612),(1148,1761428),(1149,6641535013599545688116),(1150,140754468380829),(1151,139104060145843),(1152,127557107761288),(1153,633898145016045481903791554720),(1154,3416373),(1155,11363739317949035880477),(1156,14362632313),(1157,1153060609002479789),(1158,13758603411),(1160,4612077867332318527519),(1161,1013423726350557329),(1163,549495783079452719),(1164,3449209),(1165,1835095),(1166,108202698242201285109932073),(1167,4464634540573453582368),(1168,123709689569415),(1169,633883637574137181230851162269),(1170,3383655),(1171,118210788761747),(1172,7748761916965927503127224007540772),(1173,950360688727212182),(1174,1080983771162443888),(1176,72846562326919316090921136),(1177,4464359792956691103764),(1178,101166009729078),(1179,8892199939422498898056),(1180,1459208065340842005),(1181,4612235510911798231069),(1182,36574286156377732082303005),(1183,11400650854583918886972),(1184,309521886338902304169849552916),(1185,1139516820744904867),(1186,35061247115800046077214740),(1187,13154689157),(1188,14899929238),(1189,1859789),(1190,3468280652822214918176),(1191,27716984926),(1192,31434469602905265436622856),(1193,3137847),(1194,132506252222621),(1195,1139514621721690274),(1196,138003139313814),(1197,11363716799950899028004),(1198,7708197100478817968404084491255844),(1199,9224371956382669463709),(1200,170427993727014),(1202,10920940895137580785702),(1203,25636356155),(1205,626461136084909589234153734276),(1206,1711436585662906428),(1207,72846082535910472508784797),(1208,1932061833804546056),(1209,6789217068525882196125),(1210,1085473625552068770),(1211,175933739245600),(1212,846777897297813668),(1213,7708197100478817968404084491518020),(1214,623979815286658158755778363540),(1215,103366442524835),(1216,828761849185280148),(1217,170427993604127),(1218,25636356147),(1219,140752589668559),(1220,1720341),(1221,810733704968315012),(1222,122060220588179),(1223,137454121574547),(1224,100615985537171),(1225,140752589668557),(1226,8080520668986331078804),(1227,1711436586065731676),(1228,1387144422915194925),(1229,37783101313563761341874224),(1230,36876406948852788856479785),(1231,35062058772539289297633300),(1232,2398324453952576552982),(1233,123709488251087),(1234,14430011540),(1235,1441220604597764125),(1236,210014908899359),(1237,1139531116677685405),(1239,7932901679850289528979),(1240,99515802632220),(1241,1720442135448969310),(1242,2150128559605231334346751075393563),(1243,4169459613798282952752),(1244,8486515692687357968520),(1245,3137895),(1246,1603338096756564009),(1247,105565935476894),(1248,1753251),(1249,15385327715191540777063),(1250,1013428127752904902),(1251,123709756727494),(1252,9445872508948314439842),(1253,118210789040275),(1254,14430027926),(1255,1153054011261837488),(1256,7932969247590541836447),(1257,20804198419),(1258,1008926177124458592),(1259,33551491928950896100589612),(1260,210015110225951),(1261,35063018228440243976405028),(1262,76473450290564718738555040),(1263,13208422761659592663110),(1264,140752589529248),(1265,8043748802220791185540),(1266,9445746393866908729503),(1267,869298094457921700),(1269,210014103674911),(1270,981897982156111924),(1271,8523251547150365376687),(1272,140754468503740),(1273,6936804533563976507539),(1274,206716307144817),(1275,342311508388257798),(1276,7010591510957521100935),(1277,106115154485405),(1278,309520072839564499569741529136),(1279,869299193969549462),(1280,1067447680156934276),(1281,176477924941846),(1282,945865335302799494),(1283,14094344349),(1284,103366442377268),(1285,111225344855152482161532969),(1286,1153045214563803169),(1287,1008892084880941089),(1288,1616859344019447902),(1289,495447640419729440),(1290,1612349146718330918),(1291,13577348635934797389872),(1292,37783212016546201736020048),(1294,9445818464106471358633),(1295,1085494518890414216),(1296,1396146124343336982),(1297,25636610158),(1298,1085494518889906311),(1299,35062317049477068147130388),(1300,16778936483),(1301,1004420928095117432),(1302,118209782210680),(1303,118211594543263),(1304,13577312602188096593959),(1305,15385071003411683811348),(1306,4464634542775094493252),(1307,178126320082948),(1308,13134604257418583793732),(1311,18777495536829660305784121529328787462),(1312,108312969494662),(1313,1441220604597854240),(1314,1333122667527872517),(1315,9297974246605583335548),(1316,25636487227),(1317,72845455265533976401526924),(1318,8892375605650314944687),(1319,981902380337037398),(1320,77380587052830297287893012),(1321,8191322758107928494200),(1322,122060220809351),(1323,2056388),(1324,118211594346631),(1325,14094344339),(1326,27716960350),(1327,8523251546600273862791),(1328,4612077867333123833887),(1329,13134604257418516176932),(1331,7933018794881413316728),(1332,9335133488915613655209),(1333,227056735281239),(1334,15503966423),(1335,122060219670551),(1336,14429888645),(1337,127008492937366),(1338,1044949476047986823),(1339,127557309087877),(1340,115461875736723),(1341,1153060609606942930),(1342,101167217795220),(1344,127008694296791),(1345,210015110414430),(1346,72845455265533977341075596),(1347,1139476682865377310),(1348,13134604255219493142564),(1349,963857187447693335),(1350,111225344864161882050142253),(1351,108210667240147475707060256),(1352,1468220762757849127),(1353,12885696576),(1354,1139510222869782592),(1355,1157564208629350464),(1357,1153045213557817503),(1358,262472003526792244406432153644),(1359,1035950524204638342),(1360,1040455773166313638),(1361,131952670613609),(1362,210014305050718),(1363,9445818463006959730857),(1364,36876406948852789460844624),(1365,1761476),(1366,9445818463007429894320),(1367,86441664509200145917911062),(1368,4501501007125658656815),(1369,118210789040263),(1370,13134604260167631298596),(1371,1085469776657326242),(1372,1720453),(1373,4612122885185509474326),(1374,1286277),(1375,860288145685758111),(1376,139104395993310),(1377,886453928013460628651850924038),(1378,123709957578897),(1379,132506655146191),(1380,123709488226464),(1381,37783433390988081605550111),(1382,228706539700328),(1383,1013422629388877957),(1384,9445872508947844579485),(1385,1013430326641557663),(1386,1153060609606557853),(1387,13960265861),(1388,170430141227061),(1389,1761413),(1390,13577366650333440639017),(1391,118211594543254),(1392,302092432050332777926875299860),(1393,170427993727007),(1394,2398346975799809409046),(1395,1441187617638187025),(1396,14899929286),(1397,131957301747884),(1398,14899929223),(1399,28411786127989469291429910),(1400,123709487833223),(1401,1441214007528095791),(1402,1761485),(1403,869299743725289634),(1404,14698111124),(1405,6789226077373598974100),(1406,210014909112367),(1407,15503908887),(1408,14094753691269427855407),(1409,13577312604388730609711),(1410,574462515651531929090264498345),(1411,824246153117728888),(1412,4888635188480499354405059534512278),(1413,1013429776952729720),(1414,1013432525396369528),(1415,86871082803233),(1416,1153060609002578093),(1417,1153060607929049303),(1418,115465993126336620609208367),(1419,25636487219),(1420,2535571103425062508909965817102382),(1424,5866771765802279403640),(1429,8523220018653901873302),(1430,1441214007527866385),(1433,126039962567258714640031764),(1434,140754468692156),(1437,1008898683628757088),(1438,1080987063992262752),(1439,8855473075661977755750),(1441,9445818460806728515759),(1442,140752589430929),(1444,1080956277666685031),(1445,139104060399804),(1446,626473528865958842727098843298),(1448,140752589545631),(1449,2150098845719558045365482201071620),(1451,170981642264670),(1452,7084410015749225414812),(1453,846764701413154949),(1454,132506654990502),(1455,1013428127618293917),(1456,1693422187489140777),(1457,1720437186975424543),(1458,1052373858783725450430630928388),(1459,1153045214363123871),(1461,1035926878462746676),(1462,1035951067718557792),(1463,140754468757692),(1464,131952335069289),(1467,68009715161141307633746065),(1469,9335070435221624488092),(1470,71637414930178279128506534),(1471,15033368663),(1472,139105066926200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695339,get4 s2695339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc22fac0050215 0xf0a2cbc5970c8a 0x241a390c1090202 0x6a405c481f869a) (w 0x1c8c1078538920f 0x266c3b5876d0e2a 0x181429785d50b42 0x4cc1ba420f8b06)) (q (w 0xb7408080ce8267 0xf1c25840cf892a 0x13ac3c04375878a 0x1e6e307879a892b) (w 0x243e30089190c15 0x18043e887151599 0x1c3a3e8c90f0ebe 0x10ba487c4bf11f2))) (q (q (w 0x2974363442f8a06 0x24661c685e1122b 0x612497c3410309 0x75c11341858686) (w 0x69c1aa83b092c7 0x436061810c8763 0x200a4b4c2c9133d 0x6f42a74803897e)) (q (w 0x1234514499b8382 0x22ee45d8638933f 0x138a4d6c5ff0c1e 0x1c1427f49e98856) (w 0x266e1f2899a8e0b 0x23822c8c29b0b21 0x155c1074a1b8c8e 0x1efc1b18a08841f)))) (q (q (q (w 0x6fc4d882fa9413 0x199a51dc1bb001e 0x26c417e4a3d869a 0x13044254a5d8f7e) (w 0x299600780090026 0x29fe2a18a910a81 0x1ac236dc6db0799 0x2a4616486ab16ca)) (q (w 0x2ba24f2c1a113c9 0x22cc2e24a998a0a 0x160c2a985a10c1e 0xd0c1a38a5c9167) (w 0x6ec00781bf0666 0x18d421889f0837f 0x1d76300875c8863 0x1d7452ec3330861))) (q (q (w 0x5c0c482370b7a 0x4c004884b0ab2 0x8dc2184b1b801e 0x89c1fc82288863) (w 0x6ec555890f05e6 0xbce25f870f037a 0x3c00980091096 0xa2414d87bb0862)) (q (w 0x1f2a1fcc5bd1636 0xe3436388a507ca 0x5c0c481bd133e 0x2442584bf0e1e) (w 0x2974218c00f0026 0x8dc2de83f90fae 0xfe424c87c487f3 0x12fc3878a650fa6))))) (q (q (q (q (w 0x3c00980091096 0x18ec1fa87d687f3 0x2bac319860d1126 0x18043058749114a) (w 0x8dc2de8aab16e2 0x3c42584bf0e1e 0xbca11bc0090026 0x1eec00780130012)) (q (w 0x15643ae82890536 0x8dc19984310e76 0xfe432286ff0312 0x5c4258a650fa6) (w 0x8de0048013001e 0x17fc306874d0121 0x212c2de8b710fce 0x28a400780130012))) (q (q (w 0xbce11b8333091a 0x12221fcc4bf1095 0x24940db443187ca 0x1f9c2ff860b0e92) (w 0x10c439d823716e2 0x1cbc19086f5091a 0x1f4c425897f0636 0x1c3c17985bd14ca)) (q (w 0x4c0078009085a 0xf2c2c187d085e7 0x4c004884b0936 0x16f45b8848d001e) (w 0x212c11b87e7068e 0x10b438782f30dfe 0x24009800f002e 0xa7c0c88392802f)))) (q (q (q (w 0x1f5c55087ba846f 0x7040de85590aca 0x3c00980091096 0x24240d18016837b) (w 0x3c00980091096 0x1cec2d08578802f 0x1e2c5af845914da 0x1d4439c8661103e)) (q (w 0x1b0457187a10a0e 0x1d0c301860b0ea6 0x1f4c42581bd002e 0x24216870f14ca) (w 0x1f9a0e0c00f0026 0x29943e981c10932 0x4c004842d0e1e 0xdf418c41c1801e))) (q (q (w 0xe6c39d42f3820e 0x8f456485b91336 0x1e2c0d38749114a 0x1d2c4488091069a) (w 0x1c3c0de86030c16 0x16f4425860f085a 0x2843f380170e86 0x3c00481c10e5e)) (q (w 0x70653287d30026 0x1dc0d28ac90151 0x1e2c3a287bb08fe 0x220442382890536) (w 0x8f40ac817f0772 0x1d4c3688a650fa6 0x1c3c0de86ff0c16 0x5c3a18603085a)))))) (q (q (q (q (q (w 0x4c004884b0382 0x67c34940a9801e 0x15f43a2815988fe 0x6f437f8a650fa6) (w 0x1d0c301842d0e1e 0x2442581c1002e 0x2a43d0800f0026 0x15642d089ac802f)) (q (w 0xb241a18ae48153 0x5c1e382e4837b 0x151c13f85b88383 0x1b7c53f423d8a96) (w 0xd3c58a86ec85cb 0x10c626f84d7067a 0x2952244c50514a9 0x60c48844998a02))) (q (q (w 0x151e0bf89108a0b 0x152e21d85a71505 0x8ea2bcc8790d3d 0x24211dc6470906) (w 0x183c13e86990862 0x22943a588910b06 0x2463a887390e92 0x702218c0d50005)) (q (w 0x54349c92d0016 0x2ca37ac4731242 0x137c376472f80da 0x1d7601b89468e87) (w 0x127a3c5c50b0781 0xce24680370066 0xde2288455096d 0xb9a1f5c3eb1389)))) (q (q (q (w 0x29e224fc0d7069a 0x6341c947a18922 0x14041e0418d868e 0x1eee1f2882c8783) (w 0xb9a3e2c49114b5 0x2b9a3e8c24d0496 0x262c1e041838306 0x1f9e249849d1572)) (q (w 0x211e4f183df0015 0x25207dc95301f5 0xa642824881868e 0xa0e14182468a0b) (w 0x1a740d786151365 0x1a6a484c6dd0dbe 0x79438f42e585ca 0x1ce450a8a490b8a))) (q (q (w 0x13dc27e8925114a 0xe4450986c70d9a 0xdd22e2c29b02fe 0x204e409810501fe) (w 0x1f8a487c00501d5 0x47a3f1c6c10e46 0x99414149118cee 0x99619585df0bba)) (q (w 0x2ad2141c2f113d9 0x18042c38a170496 0x251e2a98a389243 0xf541f28519100d) (w 0x12ee16784ba900f 0x18e43b987e30ed9 0x24264848a7e8fc7 0x27b24bfc925114a))))) (q (q (q (q (w 0xfac3dd8a81079e 0x17f21f5cb6b091a 0x31c25987bb8996 0xfac44a40c78186) (w 0x20121f5c4c1100a 0x1d3413e48958982 0xfde1fb84a284fb 0xe52462c4f31189)) (q (w 0x173c31943958bfe 0x20144068b129337 0x200a4cfc80f1006 0x200a4e2c80f07d6) (w 0x18e24f1c80f15d2 0x13ac4f14897912e 0x278c09b880693c7 0x203c30089c51006))) (q (q (w 0x1d24452863c826f 0x4dc30089c50c16 0x2bfc26d4137901e 0x1fec40181371086) (w 0x16f44e2860b0e92 0x210a403c80f0c02 0x16f4401813714e6 0x278e40384eb101e)) (q (w 0x3b418481e106cd 0x1b0440384eb13c6 0x27143fd860b0ea6 0x210c1f2859f0c02) (w 0x203c40185bd026e 0x1fa40fe83668ff7 0x41c3d183b90536 0xf942cf8601138a)))) (q (q (q (w 0x200c2de81371086 0x12dc27587fb101e 0x4dc42183e509d6 0xd9e40788030b7a) (w 0x200c09b84cf1085 0x74a3f4c80f0b7a 0x24a400c82970536 0x4243d181c10772)) (q (w 0x259c3f481070202 0x1d2438a88a506ce 0x16a43fd860b0e96 0x200c40487ff026e) (w 0x4de4078601138a 0xd9e4078af51005 0x1ff440788030b2e 0x4de4078895026e))) (q (q (w 0x203a2cbc40d0f21 0x259c4eb47918982 0x267c1b382828f47 0x200c4028137101a) (w 0x12d209bc791101e 0x40418a428387e2 0x190c442436785ba 0x203c1f5878087e3)) (q (w 0x295427581371022 0x1ccc2e14137891a 0x170e07288fa87d7 0x2bb44a480c30789) (w 0x4dc2e1473395d2 0x3448741378f1a 0x126c06284d28b87 0x262c01a88da818b))))))) (q (q (q (q (q (q (w 0x27b442388ab08d2 0x1e4440288f90f7e 0x1f9a01ac13d15ea 0x1e444028035027a) (w 0x1a3201ac8f9026e 0x1ccc47c41378bfe 0x133a269c48d1572 0x1462346c3d30e42)) (q (w 0x10c2399caa51376 0x96c13b443181b2 0x11dc397425b8656 0xcae06b879484ef) (w 0x139223bc1a50b81 0x218a272c4e9080e 0x70438444e987d2 0x5e00b87e08b83))) (q (q (w 0x1e22384c4fb1425 0xa640c6472f82fe 0xf3c23a8402831b 0x16bc215872c8f1b) (w 0x183c2ff83950c4e 0x1b443078629098a 0x22943a588910ea6 0x11142ff860b0e92)) (q (w 0x2cfa2d7c9ad0f02 0xd7c3a346299692 0x1d1e0cf8b768e5b 0x184a398c9430e61) (w 0x124c24c46138c0e 0x96e12d82648927 0x82132c5730645 0x29f457d40218592)))) (q (q (q (w 0x11360cb844c8647 0xd5a24cc2351609 0x191c08843578c86 0xc3620e830c8223) (w 0x2b2a380c4230e01 0x157c04847918c0e 0x36e48280da8123 0x1efe15f831f0451)) (q (w 0x217a098c2dd0261 0x198c40947e1937a 0x198e54089e50a0e 0x4d23f3ca030719) (w 0x1fee4ec87e991ae 0xc423fec24b0a71 0x22da3ffc31b15ee 0xc12402c607069a))) (q (q (w 0x21413b43298652 0x7400d861884ef 0x87c4ad82191522 0x72c29782c903d2) (w 0x201e32086348037 0x160445287c30bb1 0x20e40c986c70aa2 0x17662ff860f071a)) (q (w 0x1ab60c486ad0c71 0x18ca3e1c4831495 0x25c4359435d86ba 0x1b043b788969013) (w 0x2cb2406c7290e4a 0x32c0b748118322 0x7a42d087e29027 0x86c06c80209087))))) (q (q (q (q (w 0x1c9432786b9120a 0x218e18380218d7a 0x2d2442ca6b0d8d 0xa644a84285850a) (w 0x225e16a8314912b 0x28d2100c201050d 0x22de30085550a5e 0x258a3ecc1fd0fb1)) (q (w 0xdde1bb8af7107e 0x1c542c78417026d 0xfa453a48d79122 0xd601a880291b7) (w 0x1b6634f86d9146d 0x200e19c82cf15c9 0x238247dc0750805 0xaea487c6470342))) (q (q (w 0x67c05c42bb8106 0xd601a880e9253 0x2802407c6431205 0x29bc184426784ce) (w 0x1b040f4855d057a 0x107442342bd8ea6 0xd8c05889749207 0x230401a40b1857e)) (q (w 0x17742d888529287 0x13424b1c5510aaa 0x134638e86611312 0x95a38ec43f0a81) (w 0x105c0e3829300fa 0xd203ec7150b1e 0x109c35b425786c6 0x105e0708a468527)))) (q (q (q (w 0x122624984890021 0x23a35bc4bf10b9 0x52c54241cd839a 0x52e04e819702de) (w 0x1ae4482811d1115 0xd0c16488a115ca 0xdfe1bf835482df 0x26ca4b8c68d07fd)) (q (w 0xb4425d499f93be 0x1f1455c86fe85a3 0xd8c05883b68977 0xb240f48862876f) (w 0x14ac280885690c7 0xa8a0dcc1b90a4a 0x37c2e042a380ce 0x1b9415140e581ca))) (q (q (w 0x8642b8824f042a 0x85c10f80210036 0xb240e58557003e 0x3d40d7402183d2) (w 0x6be0be811e81eb 0x219210bc66915c5 0x2bc42e0421f8982 0x69c55e87b50276)) (q (w 0xd34360879d15c6 0x182c40a87530666 0x219425f88590c06 0xbc449642a38982) (w 0xbc63228b1315ea 0x182c08a87c70ea5 0x21f416486030546 0x2164260886505e2)))))) (q (q (q (q (q (w 0x257a151c89f097e 0xa8c43d46698a06 0x1b9625f88588547 0xb8401482f110b1) (w 0x1ed433186e485e3 0x5c355888d15c6 0x2d9c3ed87b48cc7 0x6e4239892d10b2)) (q (w 0x1e740d3852b11d6 0xbc443e8663100a 0x254c44341b98592 0x141c37242f195c6) (w 0x191443e82f10f6a 0x29b4372447389d6 0xa8c10f81b908e6 0x1c4c25141b990f6))) (q (q (w 0x12fc43d42a38c46 0x1f1453885c088e7 0x6e401a847310b2 0x123446984888373) (w 0x87c43d81b90dca 0x130443d41b990f6 0xc6c01a421f90ca 0xb1616682c48c47)) (q (w 0x16602c804d07f9 0x234427586290f01 0x123443e8101131a 0x127c4828acc8c53) (w 0x21f42ff8aa30396 0x29c401a820d10f6 0x18a42e08abd0f3a 0x28443d848d14b2)))) (q (q (q (w 0x4042e04629841a 0x18a442c46638212 0x1e02314c82108e6 0x17044c684eb113e) (w 0x198c37d88f707ce 0x1b9418f80a110fa 0x1d7411346fb8fee 0xddc18882db107e)) (q (w 0x5c1ea81b503c2 0x1d244928075063e 0x2b3c54c892c836b 0x106c0da8075138e) (w 0x1f620dac86f113e 0x1b921bbc31f0ad6 0x1bec03a8377036a 0x208443d86290fee))) (q (q (w 0x4da0dac1b9043e 0xf9453b41378e9a 0xd3409b41b98ace 0x2bd4005421f8c06) (w 0xdde32388c30a02 0xddc314c3df1531 0x9c2b3841886ef 0x11f456b84a307e6)) (q (w 0x20b2013c3d3000a 0x2a7c46143e187c2 0x9c1f080050c8e 0xddc23e8ad707a6) (w 0x1ee401a4027836a 0x233c2d887f286ef 0x7f43df43e18aa2 0x167411a82630b76))))) (q (q (q (q (w 0xafc2b68a1d154e 0x1e021f9c6470142 0x230c1f984eb06a6 0x28442e8647082a) (w 0x137c26b821087e7 0x17fc13e8a631472 0x176c2cf89ac8423 0x1df4033821d0512)) (q (w 0x127c01a88a30352 0x217423e86470a6a 0x25543ca87cf0142 0x80229ac5810fde) (w 0x23041d285b5014a 0x14f44bc870f072e 0xd40e1831b1146 0x1fbc3e789bd1512))) (q (q (w 0x191c15f8962814b 0x11f432383e108fa 0x11f422888ce8403 0x2d74052885287c3) (w 0x10041e58079009a 0x191c05083e107f6 0x115446143e188fa 0x1c541f082bf143a)) (q (w 0x191c100860b0e96 0x6a4050885d0bfe 0x14d410842019436 0x1a543308715014a) (w 0x1fbc42987530e96 0x15442b685670c16 0x20cc18086ef0402 0x21742ff89550f2a)))) (q (q (q (w 0xfcc52784390142 0x29601381b5097e 0x40439083c507f5 0xf0c1fd42018212) (w 0xf044238011002a 0x211a0d8c1b10402 0x80608089cb0782 0x42424988ab0021)) (q (w 0x26e45a280788423 0xf0c2b68567078a 0x11f432381b10402 0x140446141b18422) (w 0x84624689a3083a 0x6d432380a50362 0x243c2884027804e 0x10342088af51326))) (q (q (w 0x9e0da8647004e 0xd2052c6130dd9 0xd8c12141b193f6 0x90e321831b0e62) (w 0x1272129c25305cd 0xd8e2468a591362 0x12743e2875d078d 0x4045388740878b)) (q (w 0x1ffc02a84bf10a2 0x27ca1f0c7d305aa 0x21421f9c2d50636 0x1d04084841d897e) (w 0xf841af83f300a6 0xf8601a82d50636 0xb5418d872d10d9 0x13ec4a488508637)))))))) (q (q (q (q (q (q (q (w 0xc6c59d878109d6 0xf844ff837d0f5e 0xd401384c110d2 0x90e0da80350486) (w 0x190c57b85950c69 0x13043e9431b836a 0xf843a7831a87c3 0x6d218dc02706f6)) (q (w 0x12fc42943f187e2 0x1146260841c87e7 0x5840288481014d 0x17e414385dd0632) (w 0x29342d98203139e 0x249c3a040a78ace 0x23e455c8a59108e 0x12fc428848d16f6))) (q (q (w 0x90c17080270982 0x8fc40780a70a62 0x164c18d83f1055a 0x29e0da86430c6a) (w 0x2ae41f68a590e81 0x29c22884c1091a 0x11ac1ab40a7804e 0xf2c2c085690cca)) (q (w 0x2bd438c87e114c6 0x72c06b82e70d62 0x1fc442f88510f2e 0xccc30184c1097e) (w 0xf94228416186d2 0x159c2d982030a9a 0x29c013874f02c2 0x12620b0c243036a)))) (q (q (q (w 0x1d3c15681610ada 0x6d412182e1014e 0xe4a053c02707c2 0x34415141618b8e) (w 0x72c38a86111466 0x8fe4ce86ec8407 0xa8e55e83ed0381 0xc6e151847f11b5)) (q (w 0xba60e5890505d1 0x13a21abc37b13dd 0xb401a437b8bee 0x1c54448895c805b) (w 0x1fea1c9c5830c0a 0x5fc51343e18686 0xb240e5861887e3 0x1c54448897a88a3))) (q (q (w 0x1002249c5830c0a 0x97e1ff854d04be 0xc22052c3bd0149 0xc04066830505a2) (w 0x1266164857a85a3 0x2a2a29ac6590069 0x2244388453d81f2 0x2c2db457b8ed6)) (q (w 0x12c02a825e8b27 0x16c614d89a684bf 0x22bc074875d0661 0x20a41a387948663) (w 0x5400886928b6b 0x171e30a87048b6f 0xd230cc4d70dd9 0x442c940e781ce))))) (q (q (q (q (w 0x111e2238ae28b27 0x1dcc32cc6c115c5 0x12c4285810a8d27 0xbc43d746b191a2) (w 0x1b96448805685e3 0x108629684210b95 0x181c31386af1115 0x15a377c0d7069a)) (q (w 0x1c4e2ea86fb914e 0x251c30981d10db1 0x160c55a8ab11552 0xef430387150b42) (w 0x17543b588910c1e 0x2d5c56c41d18aa6 0x241430482ea8c27 0x1d6422e897e8db3))) (q (q (w 0x160c2a98997116a 0x1176307852f0b42 0x136428b83eb1211 0x14bc2ea84f108ba) (w 0x16842c1860f0aa6 0x161c0e789da87d7 0x31424e41cf852e 0xd8401a40c58c36)) (q (w 0xcbe197861e86c3 0xba0f9c41103e5 0x15ec1f5402f8aa6 0x1a4c4f543eb8c0a) (w 0x14e029803488bb 0x1fc2278c4bf0fdd 0xd9404445178982 0x10440cc8995029e)))) (q (q (q (w 0x182c26d87488113 0x10e41ed414f8c02 0x68e0d1803486cb 0xd22c3c94f0d8d) (w 0x190c58842d985b2 0x62406b82a68d27 0xdae1b58034854f 0xd20edc1db0069)) (q (w 0xbdc01a41d583aa 0xbee17d803485ef 0xd217cc2f90069 0xbf401a435f86be) (w 0xbfe17f803485fb 0xd2075c2e101d5 0x37401a40e381c6 0x386070803481bb))) (q (q (w 0xd2074c0e90069 0xc8401a42f585ea 0x7660ec80348643 0xd218ec31d0069) (w 0xb5c01a42d585aa 0xd6e1ad803485af 0xc9a38cc8b10069 0xb840ef432785c2)) (q (w 0xdbe1b7803483bf 0xd21b6c36d0069 0x196c01a472d92f2 0xd661ac80348cb7) (w 0xd2398c9810069 0x255c01a474d92fa 0x1e7650380348ebb 0xd23dac9e70069)))))) (q (q (q (q (q (w 0x25cc01a47b9915a 0x1f1e4d880348f7f 0xd23ecc8f50069 0x242c01a47db94e2) (w 0x1fc650280348fdf 0xd23f9c8fd0069 0xc8c01a47f791e2 0x1b8e37180348647)) (q (w 0xa22bac5750069 0xb84111402985c2 0x203e1708b588447 0xd240ac2e116f9) (w 0x272401a4821952a 0x215e5348034905b 0xd2088c1110069 0xb844c5486d9476))) (q (q (w 0x1ee03d803490df 0xd23e2c7c50069 0x23bc01a47a18f42 0xe161c2803490fb) (w 0xd2170c2e10b85 0x225c01a45c38ffe 0xede1db80348fff 0xd225dc4bb0069)) (q (w 0x105c01a436386c6 0xf161e28034882f 0xd2058c0b10069 0x111438240358662) (w 0xcc63078639110e 0x1ce43a488a50a95 0x3f4387454b8ea2 0x3640e440fd8206)))) (q (q (q (w 0x1c16307893a8393 0x7b60f6829111d1 0x1bd244bc6031279 0x12f442d46f588d2) (w 0xec0478068913f 0xbac08f815f0692 0x12c4e6403b807e 0x1a655e812c807f)) (q (w 0x23ea096c55f10b1 0x37c207434987a6 0x2ae40e0440f957a 0x2ae442541c1804e) (w 0x123452c81c1091a 0x4c57a82008383 0x1eda0e0c1c10403 0x6fc1ba48a387e2))) (q (q (w 0x15543c0883909d6 0xf0a1bac17f0c0a 0x1c0c3208aab0422 0x1bfc2e0884b06ea) (w 0x1fd456d87ab0e76 0x8040e0848d14b2 0x16f42db41c195ea 0x14fc5408201861a)) (q (w 0x12344d18af50382 0x14043eb84d28383 0x234c31482011502 0x2ae44374201891a) (w 0xf0448184b48423 0xc364d184890216 0xdd657a81c1091a 0x30c45583c10029))))) (q (q (q (q (w 0x6fc41c43c195ea 0x181442584bb0aaa 0x1d1420b890f030e 0x1f1c3f8896b0b82) (w 0x2bc457a82010fb6 0x2ba424689a302b2 0x2ae407541598a0e 0x12341e0837502b2)) (q (w 0x170423e8b5e82b3 0x2af406f8489061a 0x2bd40e0848d02b2 0x20120acc48d093a) (w 0x6fe1648ae31196 0xb7a0e0c3db1239 0xafc55342018c1e 0x6d441742df8c8e))) (q (q (w 0x93e12787fc836b 0x124c28e802303a5 0x74e2c188910c22 0x1324245870709fd) (w 0xc36452873f0c76 0x205a0a0c14109c9 0x71443b437582b2 0xb241a08ae4838b)) (q (w 0x5ee0bd88c48783 0xe6a20bc5a110b1 0x46429444898df6 0x214208cc7e30bd2) (w 0x293a245c4c108fa 0x6845b38a9b08f2 0x14f4315893288f3 0x21444aa832b08f2)))) (q (q (q (w 0x205c42c885b0982 0x124e1a9841a88f3 0x189a088c1a10221 0x12fc24544bb8bd2) (w 0x46c29e88168917 0x124424785928237 0x13260cf85228923 0x1fe428b815909e1)) (q (w 0x11e023864c89a7 0x55a272c3350555 0x256a278c08101c6 0x1b7453f424b8496) (w 0x292431c86970bca 0x19fc13585288a03 0x258402188a08a2f 0x28e051805a8a3b))) (q (q (w 0x2442003c0070be9 0x18ec3c2877300ce 0x3e447584fb0352 0x216c3c98a870766) (w 0x18340ac83890a26 0x95c4f883cf0c36 0x1f642f9849d01a2 0x22621d9c4d30c8a)) (q (w 0x1b0445284eb0236 0x1d4c3a4898716a2 0xecc25f8493149e 0x1f6430d81590602) (w 0x191412b89f1079e 0x287422a80108767 0x215c15f83c31186 0x1c641e783b31042))))))) (q (q (q (q (q (q (w 0x1f143ec89f10c36 0xece322838904ae 0xfca249c2bf1439 0x117c4da4529916e) (w 0x2bbc2a989171552 0x2a1c3cf878510e2 0xebc0f3852910ea 0x16042cd82490ef6)) (q (w 0xb2428980cd0c6a 0x113c27584390766 0x23ac0d481a702e6 0x5641808b510236) (w 0x20fc3068389036a 0x126c1e580170c3a 0x115424987dd0be6 0x79e322840d130e))) (q (q (w 0x78418386d90d71 0xccc1cb874f050e 0x34430e883f03ce 0xecc16487ed0fba) (w 0x46c22b88eb081a 0x5c0ac830116a2 0x19144c384550926 0x1bd41f7852a83cf)) (q (w 0x20520f9c64503e6 0x4c1d1874f04fe 0x186c24e80eb0c62 0x124c28884910692) (w 0x58c2b682df057e 0x243c23e895511c2 0x19140f381f31186 0x21c20f3c3b302b2)))) (q (q (q (w 0x46c25f802910c6 0xc042de890f08f2 0x134c1d981590c8a 0x1ecc3ba411b83ce) (w 0x2ccc35c868f15c6 0x1e420085510396 0x69c0d48ad705c2 0x23ac5a880d1089e)) (q (w 0x7cc3f6898708d2 0x19141c4811b036a 0x79c26983b302b2 0x46e1b886da80f3) (w 0x14ec29c801d0b0a 0x79e5088518803b 0x7ce02b88a713b1 0x205a13fc4c509fd))) (q (q (w 0x18e216fc0790142 0x84c31d42e185de 0x2adc4cc835a8427 0x167c1388a1d03e2) (w 0x259c4c2863d0086 0xd4c45284db120a 0x1b1c36485630aaa 0xccc1c68839129a)) (q (w 0x20a432087cf10aa 0xfca021c60105be 0xf2c52788b7158e 0x18c44f885810c36) (w 0x13ac021880716de 0x23840b188c302e6 0x22ea021c8170c82 0x177c2ed85510b3e))))) (q (q (q (q (w 0x8c611884d285df 0xeda183c36105fd 0x78c4d043498c86 0x8b611684d286a7) (w 0x7021adc93709a5 0x9120e0c52f0882 0x142c33243978d72 0x31442343a38a1a)) (q (w 0x3161f3848d15ea 0x5c40b680971641 0xede5c086308767 0x18e41f7c44504c9) (w 0x171a206c5e9130a 0xf41cf4425884a 0xf630181cb12ca 0x1eb2159c2b31141))) (q (q (w 0x624397439f897e 0x6540bf87ae8883 0x11e60ca8a0e889f 0xe7a249c4bf0f29) (w 0x14a60bf839f8346 0xf12026c04d0165 0x21b417d865b0206 0x14a409e82d501ce)) (q (w 0x14ee0ca877e8a53 0x14f6294819510cd 0x9604e847f0049 0xe0c1888275160e) (w 0xb543df459385aa 0x1eda2c9c5930fca 0x14f42c985c782fe 0x1e1229ec52902e6)))) (q (q (q (w 0x14a6294853d0322 0x14a629480e70645 0x124a29ec1890f3d 0x11e422081890fea) (w 0x14a6294853d0a52 0x22da2c9c7f508f1 0x17ce2ff858d0526 0x14f40c485930925)) (q (w 0x1ec32087f28b27 0x68c2c945f58b26 0x11341b584f08c53 0x13442543b38766) (w 0x214542835909e2 0xb5418c83b3161a 0x59c0a9404d8906 0x2afc1ac80830576))) (q (q (w 0x1320a9c4830706 0x1360a984f1160e 0x2743e180851619 0x59e24183590296) (w 0x37609580dd02a1 0x1e140a98167009a 0x5460738150809b 0x54e08187470021)) (q (w 0x54c1e183c70941 0x4bc0738157010a 0x37606e84f102a2 0x2afc04180e702ad) (w 0xf1c2fe40dd81ba 0x441e4832f002a 0x942848503010a 0xabc0a5809d0f86)))))) (q (q (q (q (q (w 0xb541b58359157e 0x164c2fa80dd0906 0x12fc3be402582e6 0x164c0b9804d004a) (w 0x18a44e086290322 0x192423b8592804b 0x13601283890bea 0x140c2db80e711bd)) (q (w 0x19242c981730a4a 0x27601283890bea 0x142450685831415 0x182c3a88739013a) (w 0x1e0c3c385650bfe 0x94324804d0f0a 0xc7426983890bea 0x2142012c1910a52))) (q (q (w 0x164c09e84bf06c6 0x960ca802510ce 0x171c0bf839f0881 0x13043db4025804a) (w 0x1eda026c1590f5e 0x13602687ad097e 0x27624680c50961 0x1c3a06ecb350a1d)) (q (w 0x4be1e18159085a 0x1f9409784c10e81 0x15b4269412f8786 0x54623e86f48297) (w 0xe8a07ec10701f9 0x64429d41538a0e 0x5ce2a985a282cf 0x2c20cbc19704ed)))) (q (q (q (w 0x67c48940b19412 0xaee30286c484ef 0xf1218cc2d50b85 0x16b455841bb8376) (w 0x31e06480c6865f 0x2fa064c60111ad 0x18240e740bf8776 0xd660bc8896839f)) (q (w 0x1e42136c26d0a2d 0x155c00d43638c1e 0xdae3078b008037 0x108203ec60500f9) (w 0x16842e2439f8b0a 0x80e10182e88747 0x134a158c2b109a5 0x75c26942b5856a))) (q (q (w 0x7560ea84d283af 0x134a152c2a509a5 0x15ac26942bf857e 0xc7e18f84d28767) (w 0x134a190c32109a5 0x1dc26942a98552 0x1c603884d280ef 0x134a035c06b09a5)) (q (w 0x764269406f80de 0xc7618e84d283b3 0x134a0fac1f509a5 0x7e426941f783ee) (w 0x7fe0ff84d283f3 0x134a0fec1fd09a5 0x7ec269407580ea 0x8a611484d283f7))))) (q (q (q (q (w 0x134a113c22709a5 0x8ac269422f845e 0x82610682088457 0xc920eec20d03b9) (w 0x8341934325841a 0x74e30281d2841b 0x2aaa193c2bf045d 0x7d41aa412f825e)) (q (w 0xdf449a8317075a 0xd56180831f020e 0xeb609783f90e1d 0xc2416782710819) (w 0x183c31c82bb060a 0xc9e18f83268613 0x8b418881d715ed 0x186c56a43bb863e))) (q (q (w 0xf1619083ae8787 0x267a1e3c5ab1171 0x228a1e4c7710e4e 0x1a21fcc87f0686) (w 0x1036246849d14b2 0x1b0457184219046 0x10b6497879f0ee6 0x2da220c31f0621)) (q (w 0xc1a05bc0bb0092 0x37c1d6430781ce 0x75e0eb8226889b 0x272101c5830405) (w 0x16f400b89b309d6 0x13ac31d4017883a 0x107400b885f14da 0x12862758886802f)))) (q (q (q (w 0x2a442f44d394da 0x5c43484d309e3 0x27dc10d4017883a 0x1740e28219033a) (w 0x298c1e5842907fa 0x198438a80450fc2 0x20dc3a9874b0d2a 0x2db442f860110c2)) (q (w 0x2db40a5860b0396 0xeb400c81b914ee 0x6630089cb0212 0x1d2430085630c15) (w 0xfb43cb419d911a 0x5f408f80d7038b 0x1bc03b810b0efe 0x6740a5840100ba))) (q (q (w 0x1ebc57186bf0cea 0x52a085c81901da 0x6e453b885f10c6 0x42c07f8105075a) (w 0x41607680191032 0x1d4c33086b511c5 0x72c2b186010c16 0x86c2f480168217)) (q (w 0x1d4c33088f901a2 0x21943058749114a 0x5e20e85630c02 0x46e2b18a450235) (w 0x123452c844d0945 0x35416682ec82fb 0x1ebc0a984b6833b 0x1b041828ae301da))))))))) (q (q (q (q (q (q (q (q (w 0x2acc40c860b0ea6 0x214457a86030546 0x1eba0dcc4c1097e 0x21bc25b8ae302a6) (w 0x2bd424688f91572 0x180c30587530d82 0x86626084bf10a2 0x29644e58ab90759)) (q (w 0x12340dc82191032 0x2cf443284bf10a2 0x7fc15141b98982 0x217c10183b30a9a) (w 0x182c2cf85a10e96 0x2cf42608603135a 0x128a10cc4c10b7a 0x1bc03a87410186))) (q (q (w 0xbc440c40c387fe 0xf4c1e7872102a6 0x1bc41f284eb0186 0x15442b18b6d099e) (w 0x12fc428848d0fa6 0x125437840c38982 0x2b6c42842ed891a 0x2142178c4c1097e)) (q (w 0x1e843a0444d9556 0x1eec42344d38fb6 0x1d044e6853105ba 0xf3c390868d0966) (w 0x123452c87d307a6 0x199423583fa8a07 0x1f4c57a8569108e 0xf1c4e9830c8a0f)))) (q (q (q (w 0x130425f860f15c6 0x1b041648749124a 0x180430587530a5e 0xd0c1748acc861b) (w 0x2d82174c5630c02 0xf1e2b182030e96 0x145e1f481ff0a99 0x14a61d983e512e1)) (q (w 0x1d5201fc3e7007d 0x6b43bd841508d6 0x27401f845b01ba 0x2bd443e83af075a) (w 0x1b8c12b83490162 0x2763ed848d0fa6 0x1d02058c49514a9 0x123405883498f8a))) (q (q (w 0x274058c8690fb6 0x14fc5b684bf10a2 0x2c21f3c8650486 0x12fc42883e7118e) (w 0x2194415853f16da 0x3fc3a040b190ce 0x11321f3c8d5096e 0xf541f38153079e)) (q (w 0x24944c1891d0f5e 0x106c3a987490d82 0x14fc5b684bf10a2 0x2912226c1e90a5e) (w 0x1b7434b8003049e 0x10409281230382 0x1a0c48e815f02ba 0x1c542d6864f0e4a))))) (q (q (q (q (w 0xe5c18586bd0d7e 0x1ebc07881751306 0x218441b84eb02a6 0x7a4300852f10a2) (w 0x2c422683208007 0x1f6c41582431032 0x10643384bf10a2 0x1b044528b1704f1)) (q (w 0x178a058c7530e92 0x2c430585e10eee 0x2be44ea40b181e2 0xf7c3fb82d9135e) (w 0x23541f3874109a6 0x54a0e0c7db0fa6 0x2c43d781c115ea 0x15642d084bf10a2))) (q (q (w 0x296428184d28383 0x1040e08819049f 0x219c25f8851091a 0x90c2de86628083) (w 0x16f459e814e8487 0x13ac26780ed10ce 0x9d4104414f94da 0x10545ae89cf04be)) (q (w 0x95c04e80dd0642 0x159c53683e5118e 0x90c40c814f10ca 0x214441587db099e) (w 0x10442f8867097e 0x1bc07086b0813b 0x13b4117849d0cca 0xc8415f898303c2)))) (q (q (q (w 0x1e043b985630d82 0x1ebc04e8869110e 0x13ac1f2848d02a6 0x53c432856714da) (w 0x1f6c26782431032 0x219c25f88511056 0x134a04ec04110be 0x27420883cf04be)) (q (w 0x20640a788650ace 0x1f6c26783e50486 0x217c43384bf10a2 0x23e2020c82b0082) (w 0x21a446383c310de 0x1b043b9863b0c1e 0x20ac40c800715c6 0x1ebc53684eb099e))) (q (q (w 0x21a406182ec800f 0x54c3328007014e 0x29b4082847508d6 0x16f443384cf07ca) (w 0x2a0a003c0411056 0x1d044c684eb0f46 0x296441b84c305e2 0x229429780c9091a)) (q (w 0x1d2c44885f30e92 0x183c42f8b6d0836 0x11ac00c8ade813b 0x663e98665108e) (w 0x165c1ea85ef05e5 0x1d044c689cb05ba 0x249404e801905e2 0x29c434841b0e92)))))) (q (q (q (q (q (w 0x219c5b6848d14b2 0x6642f852f0b7a 0xf9c3a986590f5d 0x47a04ec4950836) (w 0x61c0768a390e36 0x1e5c01b858101ae 0x231c1f685dd0bbe 0x1d043bf809d10d2)) (q (w 0xf2c02e806f00ee 0x11ac1fd840114ee 0x18243e98665108e 0x2bd408582bf0296) (w 0x217c5b680191032 0x1044158867000e 0xccc2688a38806f 0xf2c31686310b02))) (q (q (w 0x182446385690c36 0xf54178809c814f 0xdc0538869061a 0x217c5b680191032) (w 0x1044158867000e 0x160c10f4007891a 0xf9410c8797167a 0x6643284f110ca)) (q (w 0x1ebc0dc81530189 0x1d4c16486c115c6 0x2cf4281841b1032 0x1f4c00c88690ad2) (w 0x1c02088670822 0x198c03a83fc8033 0x226440c80170a06 0x1d4c3a486c1114a)))) (q (q (q (w 0x3b43018b3d0c16 0x2b7c25884eb0892 0x19944238867091a 0x1f4c003801915ea) (w 0xc442840078082 0xeea003c007002f 0xa940ef824705b6 0x7f4117822d0562)) (q (w 0x211c46640198766 0xc22018c7d30cca 0x1d243608891114a 0xe4201bc7530e96) (w 0xc15e4041910a 0xe20d84bf10a2 0xf2c30d88e5116d 0xc0a585070062))) (q (q (w 0x2db430088390666 0x11e43cb81c110ca 0x12fc4288af5000e 0x93a001c53f10ce) (w 0x266c06e409d891a 0xccc018846b0c36 0x21943f385670182 0x53c275815301da)) (q (w 0xc42f86f1099e 0x27440c848d15ea 0x11e443384bf10a2 0x158c28b4003800e) (w 0x15443e28b6d075a 0xd1c35688390b3e 0xc434860f0bfe 0x21443ed879708f2))))) (q (q (q (q (w 0x1e740038867097e 0x219c25f8851091a 0x211c0a983e68007 0x21a44d58af5157a) (w 0x45c227847902de 0xc600180070fa6 0x22343a48b6d0c15 0x31425b80ed1142)) (q (w 0xc30187d314da 0x145c5b6409d90ce 0x1d042a8859f0216 0xfb455e860b0c7a) (w 0x1b043cb87490ee6 0x3c457183c109b6 0x27427581530f5e 0xc301800715ea))) (q (q (w 0x20e204ec03110ce 0x27443483430186 0xc43386030062 0x140c24d4003800e) (w 0xc40c848d0063 0x1f6c1a44003802e 0x251408a8ae4813b 0xd040e240a78592)) (q (w 0x42c03b8167014e 0x1c001802b0e82 0x126c433809d0c06 0xc440c402b891a) (w 0x2252015c48d0056 0x7a42ae877f02ce 0x2acc40c806f00da 0x12c141804f10be)))) (q (q (q (w 0x1c24688670056 0x5c001c00300ba 0x2b741388964802f 0xcec155402b851a) (w 0x13e55e83ac8063 0xc6204ec60f0441 0x30e1af894303ea 0xf440a580750805)) (q (w 0x52c0fd832681bb 0x21c21b410580de 0x4400583ac810f 0x2d9c284800b802a) (w 0x560e382d08023 0x1ffa085c1d50e59 0x42618e81fb0212 0x42e18e836d0215))) (q (q (w 0x2e4042809b0b6d 0x11c42db409b816e 0xec204dc09b08f6 0x2de0d383b5054a) (w 0xbf208bc1ff0455 0x1702071c0e30eb6 0xeb2035c06b00e2 0x260098009001e)) (q (w 0x21ba001c4c10005 0x97c03a83f7081e 0xf9426783ff07f6 0x1d3a007c009079e) (w 0x14745a9401383ea 0x1b0410a86030932 0x2d2c2e783b6829f 0xccc0a9c5bf08d6))))))) (q (q (q (q (q (q (w 0x208c30489450802 0xfb4068883d11e6 0x23e455e814b081a 0x5be0ca81678012) (w 0xcb407684eb0565 0x23cc411860d12b2 0xa8c20683ed14f6 0x2443d848d157a)) (q (w 0xe240b781b98c96 0x314533416f8a26 0x31657a8ab91456 0x12343cf892f0f6e) (w 0x211c53341c18012 0x8262a98870838b 0x31a0b7c16f0381 0x2b7c57a800b0a62))) (q (q (w 0x31e246886f01d6 0x125a075c0f115c9 0x36407a41c18b0e 0xd0c4a281bd0382) (w 0xeb207ac1950c0e 0x208c52c81bd9322 0x6143db8abd01ea 0x1e7c26c884910ea)) (q (w 0x5bc43f848d09ba 0x91c16d831281eb 0x26f20b7c009157e 0x2a0c2c1cb0f7a) (w 0x136c3d241c18a16 0x34441180ed0592 0x13ac47c840d099e 0x29b4438879f01ea)))) (q (q (q (w 0xf2c228421590e2 0x208c24d85570a5e 0x85447c840d01a2 0x85624680f50f3e) (w 0x123447c8211099d 0x612110c13d0433 0x884438849b0796 0x123410a834101ae)) (q (w 0x56400b40f581ea 0xe3207ac0f5042b 0x2041d64221922a 0x1ac0d288e70136) (w 0x2ec042800a8103 0x1ac0d28b0b0102 0x21fc30383f880d7 0x2164df880e8103))) (q (q (w 0x127204dc91907e1 0x1f7c00d40bb8422 0xb8200dc609003e 0x1f4433e401f8b42) (w 0x31a108c58b077a 0x23e424d8ab90d1a 0xaca063c009091a 0xedc22b88c901da)) (q (w 0x1a4196803f0ade 0x1034411870d0a2a 0x2b543068369091a 0x269201fc0f51062) (w 0x39607283ad090e 0x3940028af50389 0xda40cc89ab0276 0x185c12840e58012))))) (q (q (q (q (w 0x1ae415985a9120a 0xb2457180f108ba 0x23e420680d11046 0x20c407287b709e6) (w 0x21ec09e862110ea 0x3d4433803f152e 0x1234062403f8c12 0x4fc17540c58012)) (q (w 0x3c435c8aef120a 0x39606b82c915c6 0x394063c0c71045 0x62c06287b709e6) (w 0x219c304803f0f3e 0xd9c03a883c807f 0x39600481fd0032 0x4ac09d837f02d9))) (q (q (w 0x21c43c788d08257 0x21d410b81d10f6e 0x21c41048aa88277 0x4ec411831f01ca) (w 0x146c28a8abd0b06 0x13743cf80f51062 0x21ec43f860f091a 0x66407f812a827f)) (q (w 0x1a340be40ff8012 0x83c09d88711046 0x21ec09f8515157a 0x21fc24684dd0f3e) (w 0x4ae0048867007e 0x2af407f88f3096d 0x20f43c640ff8012 0x1e3c07f8a2b121a)))) (q (q (q (w 0xd5209dcabd0296 0x4c43c9413f8332 0x4bc03483cf15be 0x208c52c817d106a) (w 0x2af409d87b7042e 0x13743cf80f51062 0x5b6433887f091a 0x208a098c131108d)) (q (w 0x21c41e7802102fa 0x1e3c07f84cf1456 0x4c207ac0f51062 0x12d40978069079e) (w 0x208c52c817d106a 0x2af407a87b7042e 0x181c09585bd02da 0x21fc24684dd0f3e))) (q (q (w 0xfe0048867007e 0x1e603c80a11045 0x1bb201fc159007d 0xac457b40a189fa) (w 0x1e4a07ac0091246 0x3fe56f84b3099a 0x168422e80c50f6d 0x31c095c87110f6)) (q (w 0xfaa097c21910ce 0x212443a803f094a 0x21fc098c87b10e2 0x4be4338219025e) (w 0x219a0b6c5a505c9 0x167c22e412b8256 0xa8c3db80550a9a 0x31426783b307ca)))))) (q (q (q (q (q (w 0x1084433887b0256 0xac4152816e8257 0x4fe18f813f020e 0x3a095c12b025d) (w 0x29b41d98a2b0a16 0x21fc09882170f6e 0x4c20b7c8670256 0x5bc411831f01ca)) (q (w 0x396433812b10fe 0x19d434181230075 0x1ae435f8aef120a 0x35c0c58ae309e6) (w 0x1edc07886090592 0xee4248875018a 0xb2401d870510fd 0x4c1d7403b8f3e))) (q (q (w 0x41c1be8013862e 0x4a095c009063e 0x2bda009c009063e 0x2a5c15f80130d26) (w 0x89a009c0090712 0xafc3a781f50066 0x4c41a8071063e 0xc3c0eb40338012)) (q (w 0x1c401983af15ee 0xc7c15f8013106a 0x6b40048389152e 0xafc1c48a970256) (w 0x4e004831f13ba 0x1e4c2df80dd11e5 0x28bc3c589cd05ba 0x123418f810713a2)))) (q (q (q (w 0x13cc32e40338012 0x4c43f80330f6e 0x219c072803b1046 0x2d0c56840138f3e) (w 0x2a5c004814b076e 0xafc00983690712 0x24fc445403381ca 0xd2c34d403b8c0e)) (q (w 0x4ec07240718676 0x85c3db40dd8026 0xcc43f886701ba 0x165c55e8a528067) (w 0x37c06740dd891a 0x2af441a83ad01fe 0x4fc082848d01ba 0x39400980331046))) (q (q (w 0x21fc1a180948027 0xfc30481b90067 0x219c0098831032a 0xd0c303809481cb) (w 0x1edc5168822820f 0x654095c92f128a 0x35c098c3410c12 0x4ec072879e8277)) (q (w 0x39643380131062 0x4c418813110cd 0x59c019413181ae 0xfc07281310f3e) (w 0x18240098831032a 0x28ac536401390ce 0x2b8c0db87b710e2 0x86c355888d124a))))) (q (q (q (q (w 0x127441180d10592 0x123443d840d15ea 0x21c2019c013025e 0x28ac4118a6d0042) (w 0x39657a8609145a 0x241445289850435 0x4be27986710cde 0x31a098c0f1018d)) (q (w 0x1204060887110c6 0x47c02e80670f0a 0x3943db8131025e 0x219c0c585bd0026) (w 0x306019879f01ae 0x62c06083410255 0x1e7c30480d710ce 0x264452c804e8183))) (q (q (w 0x2af43c7404f891a 0x208c0108871099e 0x21c2010c609009e 0x6c1db82ad139e) (w 0x2a5c1b4882315a2 0x6e0048831081a 0x2af403480cf0759 0x123452c80dd01fe)) (q (w 0x13c55e8834809f 0x6c43f82171046 0x4c43380210f6e 0x6e06080330b7a) (w 0xfc08380c510fd 0x261422388228043 0x1edc279842d081a 0x219c00d81950042)))) (q (q (q (w 0x12344c480c10026 0x35c404888a8027 0x24123401b869a 0xce00483788043) (w 0xdda01fc0091285 0x243ae404f8012 0x31600487788183 0x25d2063c0090f7d)) (q (w 0x2457b40cf8012 0x3960048abe81bb 0x2c2207fc00912dd 0x245a641078012) (w 0x4be00483508257 0x96a098c0091059 0x241ae413b8012 0x4460048110827f))) (q (q (w 0x2da0b3c00911e5 0x2429440b78012 0x66004801882df 0x6ba004c0090185) (w 0x3c400d40c380ce 0x8c452084188037 0x5f60a583ad00ea 0x299a009c1590025)) (q (w 0x2da0ccc1671202 0x286205bc1a701ea 0x1fd43d840f58aa6 0x15a0d6c85f1036) (w 0x6be1a688050d5e 0x13bc26a84d9047d 0x109c29b41b78c1e 0x6e627387010856)))))))) (q (q (q (q (q (q (q (w 0x216c43f807916fd 0x227a0e2c8310026 0x84437641d18026 0x2943b286610062) (w 0x9ac45940a58c0e 0x35c1a680a511b2 0x160c2d0860f09c6 0x108c29b40a58aa6)) (q (w 0x212405241d7884e 0x154c29781d710ea 0x29630385a10b06 0x183c1eb84f903cd) (w 0x1c543b486a88423 0x131c39b87130ed6 0x14bc10880a509ea 0x181c009885b0b06))) (q (q (w 0x61c08f40a58c1e 0xc5402e882701da 0xc7c0fe86770032 0x15c16388230eca) (w 0x35c1a681af0dde 0x8f20d7c5830c1e 0x19a403485f107d2 0x544234848f0112)) (q (w 0x13ec2918ac50f6e 0x22655e81a709d6 0x4c42d80f90565 0x1bc15142178c1e) (w 0x85c411831f0032 0x21ec009885b0112 0x8663cf83b310ce 0x86e56c89531445)))) (q (q (q (w 0x434065814d0451 0xc541be80dd0742 0x20f416e806f0622 0x7f405b801900ea) (w 0x69c1d98013063e 0x21c40d78218816f 0x71441881d1014a 0x18440540a590f6)) (q (w 0x1284562406187ba 0x1a3c3b587b30f0a 0x28f43cf81cb0406 0xcec1a581b710ce) (w 0x4c42d85830cce 0x14b2065c84910ea 0x1b5438a8a331272 0x267454186510ed6))) (q (q (w 0x32c20285a709f2 0x160c333833b0696 0x71430780a50ac2 0x4c42d887b10ea) (w 0x32e35184e0814b 0x32a0a6c42b03ad 0x289a0dbc4c509de 0x32c0c7834101ae)) (q (w 0x32e304814d0372 0x11940a086d30de5 0x28c4181838b0322 0x28543268291151e) (w 0x1aa439187390596 0x1db43b783d90da2 0x1cdc0f387730ed6 0x184c0658615098e))))) (q (q (q (q (w 0x14bc0a681cf036e 0x13820a0c5a10c12 0x1dbc2bc84bd0dce 0x13e40f387250c2e) (w 0x63e20483d702e6 0x1c54162801d0439 0x1dcc3b581eb0d2a 0x72c30a87370ba6)) (q (w 0x6dc0a080cb0536 0x14bc0e7814d031e 0x21c410485a10c12 0x21d4424887f0052) (w 0x219a00ec01310b6 0x1e14065c4bd0586 0x15c3b286d1046e 0x216c1a187fb0f6e))) (q (q (w 0xe2431086490026 0x7643d80a5003a 0x219c3db847f0991 0x29627584ef09f6) (w 0x66c29186bb02a1 0x13bc27d88670f6e 0x117c0b0414189d6 0x13220a8c191053e)) (q (w 0xa7c5094161961a 0x9ca0c7c5a10322 0x171c1d18709147e 0x1e1423f81610f6e) (w 0xa7c02041b7831e 0x2940a087850a7a 0x6e60c8838e814b 0x1c8c0f783d90a31)))) (q (q (q (w 0x26dc3b6829b0522 0x1bcc2328aa504e6 0x1684374869d0d16 0x12bc08a82ea83af) (w 0x1be42f485e70cc2 0x5cc1e481e70e52 0x2940dc81d707ae 0x182410488751092)) (q (w 0xa443880d3097a 0x2d8a052c01310b6 0x11fc0b087b70fd2 0x107c2c281510f0a) (w 0xa443885a1014a 0x4c42d84bd002e 0x1e7c0a0818e814b 0x456009885b0682))) (q (q (w 0x4540eb83d70e65 0x1e7c0a088751092 0x456009885b0682 0xe408a841f036d) (w 0xd043cf81410546 0x34c00b80a5066a 0x21d442481cf097a 0xa443885a10412)) (q (w 0x21ec009885b10fe 0x2bcc32640a5838a 0x295c44140d381b6 0x2ad454485810796) (w 0xf6416580d305c6 0x73c0f38a150d52 0x1c5439186090a5e 0x1dcc3b5876d0da2)))))) (q (q (q (q (q (w 0x13d424287370c26 0x71405284070c2a 0xa443882090b42 0x216c43d887510fe) (w 0x16a410d40a58026 0x34e1a5833b153a 0x4560098ad910b5 0x2de05b81d110cd)) (q (w 0x6bc3cf81151046 0x183c4cb87650d82 0x34c44341158cce 0xf3436b807081a7) (w 0x1d5c296802b01b2 0x34c41180b70ac2 0x1ce408a834d0f3e 0x1a5433088a50e2e))) (q (q (w 0x1d943ac875f0ec2 0x21d44248583132e 0x74307801310b6 0xae43880a510f6) (w 0x12f44338089042d 0x6bc3cf80b71046 0x29443d801310b6 0x21ec33380718766)) (q (w 0x13ac5624089814a 0x3dc25784bd000e 0x1e1436f865300c2 0x1ecc14a80d90bd6) (w 0xe7c3ab8539033a 0x1e7c03885610396 0x2124044834d0676 0x21c4009885b10ea)))) (q (q (q (w 0x1d943308695080a 0x1d7c38b87590dee 0x162431287610e72 0x181c43d88310056) (w 0x1e00e80a50c1e 0x2ad43e08023017d 0x160c29780f5005e 0x14fc30788750412)) (q (w 0x229438b85d509f2 0x4c42d87590ebe 0x29400387110c0e 0x1cda015c87b003a) (w 0x216c003802b0af6 0x21ec052801d0026 0x4c065885a800f 0x1edc36882370f0a))) (q (q (w 0x25b432488a90eca 0x181c00383890686 0x216c00e80a50c42 0x1e12003c87b0026) (w 0x21ec144829f00d6 0x7444878866803b 0x1002015c831000e 0x6c02e822b0416)) (q (w 0x263a00dc1751046 0x5f42dd84150c3e 0x98c00d831f020a 0xf3c2ce82350472) (w 0xac3db88450a62 0x25543cf807910fe 0x11f415f85dd155a 0x20c40e888670c8e))))) (q (q (q (q (w 0x6e00980070296 0x208c18f81fd0451 0x10442ce826312d2 0x6c4e788c30a22) (w 0xac0a582bf155a 0xd3406b86070c8e 0x216c00389550f3e 0x219c03c887f0026)) (q (w 0x1e1200dc83103a2 0x1acc33a80c30476 0x35c00d81cb093e 0x1e443f89550f3e) (w 0x1edc07981d110ce 0x4c42d88310056 0xa9c3a1401b800e 0x13d427c896d06d6))) (q (q (w 0x19bc45288910686 0x35c01886750d9e 0xae33889050c0e 0x137c3b1865f0291) (w 0xd0c27a84f90dd2 0x25b44f48626805f 0x1fc01740318c1e 0x1e12017c6530816)) (q (w 0x7f4083406182c2 0x13d41b8802e80d7 0x2894256402f89f2 0x2f4166884b15c2) (w 0x35c00d8341000e 0x17c031802e80e3 0x18406b802b06e6 0x10641e783d300e2)))) (q (q (q (w 0x11f427d87b7094e 0xdcc02e860f0c0e 0x219c560887f0056 0x21d400384eb09de) (w 0x14f43cf80d71092 0xbe009885b0036 0x6144a08427017d 0x52c43880650396)) (q (w 0xac1b9802f0ace 0x2b0443f86070c1e 0x13bc27a84f910ce 0x4c42d88751092) (w 0xd0429e84eb000e 0xae3cf80d70036 0x219c3db847d02c9 0x13ac42d84ef09f6))) (q (q (w 0xae00980070056 0x2c343db860907e1 0xac0038ac102c6 0x1e7c06b801b0682) (w 0x289a017c1d110ce 0x6c1a0853d0056 0x21fc303879f01ae 0x16b4147402f805e)) (q (w 0x47c03186530d36 0x1dcc3b58677058a 0xcd4318860d1352 0x3cc1f88333067e) (w 0x1e1458787b70072 0xfb423b8527075a 0x11f43208163157a 0x182429781d110ce))))))) (q (q (w 0x212443f802910e2 0x1c009885b10ea 0x176017802b0036 0xac1a18607144d) (w 0x6f202fc05d0036 0x1a446f4061957a 0x6443c28161032e 0xac00d808100be)) (w 0x11f402e8621005e 0x17600381d110ce 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15034146937),(3,16107110453),(4,869298644212678696),(5,14631420108),(7,70126220915313475970310184),(8,9445746398264686805151),(9,14429388853),(10,93695661977597909441626116),(11,1835104),(12,69822587354720232603557928),(13,8053588021),(14,4868335443786329427099000391475240),(15,4501514520123631525968),(16,12483674284),(18,100609676443681),(19,1013416031312355440),(20,139103723774005),(21,8053841973),(22,53332085735465),(23,10469965877),(24,63140865388218089612342069223534067740),(25,106115691282591),(26,12349120564),(27,113945870689156464824999958),(29,37783433282875301598502932),(30,49187399172078286230296523163287535657),(31,106115557081140),(32,4169428079253096103968),(33,76473450434696399421382742),(34,10920940922624901677063),(35,262464748901864310168371920935),(38,1294366),(39,9445818439364641030196),(41,846777896961876020),(43,208915598811196),(44,114362363994247),(46,8053497876),(48,100615985537158),(53,596757225156310956347804008488),(55,9195020328),(58,9195003944),(59,9731907624),(60,139103321989240),(61,139104328327220),(62,1032479775533234251264411541521),(66,7084410015747748888629),(67,584370570249367320785822285956),(71,47522051017481405818504279895360806916),(72,113945870729694911536840733),(73,47522051017484428944768603606655090705),(74,4612208486566060326944),(76,62870636662084321626095751),(77,28412155107918484695408660),(78,945823972746328132121142968364),(80,2150170653798176430888464083681311),(81,62569216823395208158838919),(83,4279937392065435312160),(84,68727597834343),(88,544996035031130143),(89,62870046294216368882516103),(93,115459191136309),(96,139100905914420),(97,10330361345905977884689),(98,1212550),(99,828760199649271860),(100,15385147573954620964909),(102,1491011),(103,132504104681649),(109,126034353959898983635951622),(110,106115691372716),(112,10000425012),(113,6936777500419930759220),(114,105015642783903),(115,10537312308),(116,10000310324),(117,2398346975799809409055),(125,1724926489730007071),(126,824246153117728854),(127,8892344059559383851165),(130,1085473625350397992),(132,968374534258720808),(133,1139511322648936488),(134,963857191810539654),(135,117659959279767),(136,8892344059559383654452),(137,14094924821460815765542),(139,70126220726134249444401192),(140,495453140528062502),(141,6003892847142538028139004643393542),(149,76473819441645366543835308),(150,1080981566434123862),(151,1153060609606402205),(152,1153060609002422324),(153,623979815212817127169307402387),(154,175926223011871),(155,4612231017761222754364),(157,9445818460806795747517),(159,1139548160517324957),(163,115460348553264901181603937),(165,16175145000),(166,35063018228438044617973837),(167,71946919705883851475888571116633079812),(169,1139543210903175288),(172,1843415),(177,139104395993293),(179,118210855846020),(182,3991987216445864941503620972782266136431878188),(183,1040449723704606760),(187,484581366593525059614816008997171622166564),(189,4612122918174146682909),(192,4612235521360111607837),(193,1441187617638178833),(198,11806479192864413949969),(201,37783433390988081605607456),(204,70125630353752801468776568),(206,1387172460461588499),(209,14429691956),(214,8486470603907814309918),(216,106115154288692),(217,1013406683718885509),(218,16107044928),(221,90719642501172),(223,562980193548099613),(224,1004420928229703839),(228,11363716796102272688133),(230,389300641935207676465556031818015548030993),(232,8053858357),(233,567611759503734256303855970808217710428189),(234,95118829191208),(236,90718635196456),(237,95118829854772),(238,94569074032681),(239,94569074032693),(246,34155954726156674057756704),(248,262474118076930293647676858374),(249,563012081667244063),(250,100617059360808),(251,96218475716648),(252,127005338427432),(253,100616522227752),(254,127005875298344),(255,127004801294376),(256,945823972746265076228264656927),(258,1040455772629491847),(260,126451891183721),(262,105565531840553),(263,563012082741264425),(264,563012082741207119),(265,4501428909944370053142),(266,1761376),(271,4612231013362907389981),(272,549490835948273696),(273,5192923314230155959449807045705781),(274,35061247115800046077345812),(275,6789194543930004275240),(276,8560118009300832780328),(277,8560081975006121230376),(278,8560118003803140194344),(279,8560118009300832550952),(281,1806001728584532012),(283,1441214007528095761),(288,3763487110841554223108),(290,1396172513025007647),(293,93091568025197764837515309),(297,11363685274753373151252),(298,111225344864159680141066285),(299,139101174472756),(302,869296994543140880),(306,33854018585804027250196524),(307,130302598029444),(310,14094924818162213330991),(313,62129319952422),(315,123708950962321),(316,170427993702431),(317,131957436063921),(318,4612231017761222754396),(319,105784551419035302683590686),(320,115465550377455604548304932),(322,72240992360238507778736264),(329,14020088513050675093573),(337,10537189489),(338,106114751782952),(340,132503030849576),(344,106114751766568),(346,132503030833192),(349,1711436586065338413),(351,132504104607784),(352,262472306053471622684423503900),(361,14646976032994075500562),(362,12282388532),(363,12550823988),(367,1139534415145738326),(371,1387141674136010772),(372,563016478237302825),(375,633898146602546530434740592756),(378,101715899752500),(379,846777896962129972),(380,846777896961998900),(381,828760198978109492),(382,846774597487591476),(383,846777896022474804),(387,869295894159401012),(397,8560329705420749938801),(398,101717106917416),(399,106115288719400),(400,106115287646248),(401,828762946817654836),(402,105565532897321),(404,1396149423549374486),(405,963856087936049173),(406,138003609215111),(407,549496336056508463),(408,7748189985644835847037650700091422),(425,19647073926784455528415254),(427,8523265057949247488175),(428,4464580475936642949149),(429,8892199939422297325608),(431,106115557072948),(432,106115556941876),(433,563009331411722271),(434,1468287283748200454),(435,968375087236694163),(439,139100905775156),(441,10330604571072852557832),(442,123707272642614),(445,1044962121304432775),(448,860288146021327007),(450,7084378487251285475380),(457,15385147569556574142500),(458,563016480854868028),(461,210015110439015),(470,9798992004),(473,15638257704),(475,1153060606653726840),(476,4464634540573453582367),(479,1044962121035686024),(482,77378373754336014173110312),(483,563016481458528297),(493,1468220762757849094),(496,562997786539630623),(501,309519165886922849719499276354),(502,1286291),(503,33854018585813373099032620),(504,35062317049477068147122196),(505,126458199482470),(506,15503908959),(521,175926222913567),(523,1080981565763018838),(524,1085495068646211720),(525,25233924200),(526,123159664599136),(530,20439091480312185631412341289232384030),(535,1153060607929049247),(536,1769950940997263366),(537,108313439240333),(538,16108069005),(541,13577312602189103489072),(544,7121298996998347997224),(553,1794196),(563,277330608654923736974124138512),(566,7637744768021773295752),(567,1153054010859184287),(569,16107044951),(580,68727060881468),(581,132505514156153),(584,14161658060),(585,117658214146076),(604,175926223011869),(605,14020088509751603200051),(615,15503909014),(621,227055459819542),(625,262472305979671133941301526556),(626,11363716802699946532884),(628,1044962122311065735),(630,1085495069048955046),(640,63477898173746689243558693772724650028),(642,4612077867331848757265),(651,1071984270166253608),(654,170427993726983),(655,9335178524913900683425),(666,84672462872628),(670,85769960562721),(674,125732122626613409284022310),(675,562997786539589663),(677,13909408043659810168880),(685,115154464471885767787733033),(698,1139511871331786804),(702,4464634545523873292305),(703,122113314206249757130006560),(712,2515288684753360269625641346121769),(716,138554573168812),(717,131957301805228),(718,138554371571884),(727,2535600815799799992403616084795452),(728,11806479219254303727645),(730,7896071240446439505981),(731,131956026753228),(732,131957436039342),(739,86869472190497),(747,950363987329343654),(748,596749969571990183642462126112),(753,170432154492950),(776,15385147566807795335204),(780,20771337599837721755952508793843449885),(785,106115288719412),(808,1751958533056086060),(809,1787965337157812228),(810,210014103593039),(811,1823994134176776196),(816,3547445),(820,9224385467181551575197),(821,3481873),(822,3547409),(825,3449113),(827,3547417),(831,210014908588079),(832,3383583),(833,3514655),(834,3547423),(835,122609909473438),(837,3252519),(840,3449129),(842,3547433),(843,1769972931565568044),(844,13909394532861196697679),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(854,549499632041295901),(859,138552827412601),(864,3547447),(865,1387144422915153940),(872,3547457),(879,3252551),(880,3318087),(881,139100570230836),(882,229256563925052),(885,10551960984264655495182),(886,262470492037476332793191841836),(887,4612235516959246426141),(891,3383639),(894,1400655222266912797),(900,4058675545121031979039),(904,208915598811228),(905,563012082741264444),(906,3416421),(910,108202919607636519910367311),(911,34156176199688194714189870),(917,47525620721578902583929921150044520466),(918,846777897297674292),(920,828760199582089268),(921,62129319952454),(924,3481969),(931,8301967182756440096913),(934,623979815286658157105034461236),(938,4422080338314117699579800034803847),(947,563012083211108400),(957,105015575683230),(960,68727597760606),(966,132506722082952),(973,563012080190849072),(974,14094147636),(979,1013398437381013534),(980,262474118076966323544475885574),(985,10920981455571303825425),(986,869298094457782324),(988,58337607596433072041746484),(992,4612235514763109081165),(994,1204276),(996,1441214007528095785),(997,1720513061868585126),(998,36573843258872980180303901),(1002,1693419988130340905),(1004,1153060609606557748),(1013,563016480854663218),(1015,1153060609002414132),(1017,140754468184116),(1021,562997786539687967),(1024,37783101218961226366967837),(1025,4611978784842451255318),(1030,197369719611414),(1032,175929444278289),(1033,67102393472023290514137230),(1038,3129451),(1039,11363757365882650009629),(1042,131957436039345),(1043,75324599894032),(1050,968374535333118072),(1052,4464634540573453680672),(1054,657600871001948200),(1056,123708950970527),(1057,4501514517924540768297),(1062,7261830578286269596025549368918022),(1063,8892267488467496304775),(1081,11363487112520941248532),(1084,210014304976943),(1086,103366442246196),(1088,4612208486566060097565),(1091,25636610142),(1092,25636356179),(1094,3383607),(1095,210015110307871),(1096,3416445),(1097,210014909112423),(1101,1040432129908023431),(1102,2056340),(1104,170427993726998),(1106,3383679),(1118,725145517147291678),(1119,3121473),(1121,140753663434974),(1122,4612122918174146691103),(1130,122060220391559),(1133,1044962121102794887),(1134,981889732597473426),(1135,1679508),(1136,140753663434912),(1142,1153045214363517087),(1148,1761428),(1151,139104060145843),(1152,127557107761288),(1154,3416373),(1155,68009752068149049088393352),(1159,132506252222623),(1165,1835095),(1167,4464634540573453582368),(1168,13578406986245611511853),(1170,3383655),(1172,68009751991578509574258824),(1173,950360688727212182),(1176,72846562326919316090921136),(1186,35061247115800046077214740),(1189,1859789),(1192,31434469602905265436622856),(1194,132506252222621),(1200,170427993727014),(1211,175933739245600),(1217,170427993604127),(1224,100615985537171),(1227,1711436586065731676),(1232,2398324453952576552982),(1238,68727597809768),(1241,1720442135448969310),(1246,1603338096756564009),(1247,105565935476894),(1249,15385327715191540777063),(1253,118210789040275),(1254,14430027926),(1257,20804198419),(1260,210015110225951),(1264,140752589529248),(1274,206716307144817),(1276,7010591510957521100935),(1278,309520072839564499569741529136),(1285,111225344855152482161532969),(1289,495447640419729440),(1293,132506252222624),(1295,1085494518890414216),(1296,1396146124343336982),(1297,25636610158),(1298,1085494518889906311),(1308,13134604257418583793732),(1313,1441220604597854240),(1314,1333122667527872517),(1316,25636487227),(1320,77380587052830297287893012),(1327,8523251546600273862791),(1328,4612077867333123833887),(1329,13134604257418516176932),(1333,227056735281239),(1334,15503966423),(1343,886463599641382996314285588558),(1350,111225344864161882050142253),(1351,108210667240147475707060256),(1353,12885696576),(1362,210014305050718),(1364,36876406948852789460844624),(1366,9445818463007429894320),(1367,86441664509200145917911062),(1373,4612122885185509474326),(1374,1286277),(1376,139104395993310),(1377,886453928013460628651850924038),(1379,132506655146191),(1385,1013430326641557663),(1388,170430141227061),(1389,1761413),(1393,170427993727007),(1397,131957301747884),(1402,1761485),(1406,210014909112367),(1409,13577312604388730609711),(1411,824246153117728888),(1414,1013432525396369528),(1420,2535571103425062508909965817102382),(1429,8523220018653901873302),(1453,846764701413154949),(1454,132506654990502),(1457,1720437186975424543),(1472,139105066926200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695339 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1caa02fc3e30145 0x88434086150c2e 0x19e41c680f30d8e 0x18c432987b70666) (w 0x2b043208039161a 0x4f442d8849018a 0x148a031c89d11be 0x1a60cd8065961a)) (q (w 0x171c03183e110fd 0x11f446f80690f6e 0x4c42d81d110ce 0xbc015801b000e) (w 0x17406a80d901a2 0x4e1588020800f 0x6e200827b045d 0x761f684530039))) (q (q (w 0x20c2015c17914c1 0xeb2017c87f00f2 0xeb202ec07500de 0x2b4c00540638206) (w 0x1c6476800a80d3 0xaa40fb81df0455 0x4bc02e83ad046a 0x2a03acabd07da)) (q (w 0x14740f8407f88de 0x22612682548103 0x53a051c2df1051 0x1b0400388a101de) (w 0x15040238542814b 0x28e051885c816f 0xbaa009c2a50025 0x94c00386030976)))) (q (q (q (w 0x180c27240bd8696 0x92c1c540bf800e 0x32e19f80070c06 0x2582069c0a310a1) (w 0x130421240818102 0xee42e4843b15fa 0x180c58185a910f2 0x34a077c291000e)) (q (w 0x1c260801702b2 0x3de0ac83f281eb 0xecc0fe80770455 0x70c0ac88170efa) (w 0x1f3411b82e70512 0x1b4426080170682 0x180c30587530cc2 0x2cac2dc4107800e))) (q (q (w 0x40c28b805f0bf2 0x1840fe84e900de 0x1e543d688170766 0x41a02fc01702b2) (w 0x13042de805f0312 0xecc18d405f800e 0x5c0ac87950efa 0x17c1dc8359053e)) (q (w 0x17e00384c10c06 0x17a030c15910b9 0x198436080bf0102 0x1c301860b0ea6) (w 0x195c01c80c48103 0x36406a811d0afe 0x1ce4077808101a2 0x1d243a886d1114a))))) (q (q (q (q (w 0x1c301860b0ea6 0x130400b80f501ee 0x130410a4081800e 0x88a06cc00701ab) (w 0x147c03a80850176 0x1244005861b11da 0x238429081fd09da 0x52c32081630086)) (q (w 0x5c06c88590916 0x1841c480070982 0x130400b80f501ee 0x18da030c0070102) (w 0x182c3a488a507ea 0x15dc2b9886b10aa 0x186003860300c2 0xf944e5805d02dd))) (q (q (w 0x1d6066883b1066 0x20600c836700b9 0x1434285800f0015 0x1304003400f94da) (w 0xfa450f812c810b 0x2af41f683ad00ba 0x26c21787ac81ef 0x58c27684eb0016)) (q (w 0x21640fe86411186 0x624053855f102e 0x3dc249832b0682 0x180c04280d310a2) (w 0x1d40308551000e 0x12fc06c885d10a6 0x3742204061800e 0x29c08e82248137)))) (q (q (q (w 0x216414b80070c06 0x5c07a8043067e 0xa403083010982 0x29e00380d907e6) (w 0x26c16e805d0031 0x205c0fe8829063e 0x122c32080708033 0x130400b816309da)) (q (w 0x21642af805e80e3 0x7f41d987ad00e2 0x17e0038029102e 0x4d436489050d85) (w 0xa400c833f00be 0xdec06240198492 0xecc00c80d1093a 0x1840538029102e))) (q (q (w 0x1adc00380d907e6 0x29200cc00701b2 0x1c30186610392 0x17e18080cd0592) (w 0x10c3a987d510b1 0x2154301830100be 0x1a2c01e405f800e 0x2fc43980ef0d36)) (q (w 0x1a5433088a50e72 0x182c3a987490ea2 0x20cc30185650536 0x294201ec00710aa) (w 0xf442c86410ac6 0x4fa01ec05f000e 0x26fc563820515d6 0x24ac2eb849101fa)))))) (q (q (q (q (q (w 0x227455e82070bee 0x31424e88df0946 0x205c01e80d10656 0x3d416f820d00be) (w 0xa400c84c1002e 0x1adc00380d907e6 0x215200cc00701b2 0x12fc0694029897e)) (q (w 0x44a01ec007042a 0x17e2ae85ad03ca 0x1d4c36883410971 0x18600386030c16) (w 0x140431e85e50e39 0xf6a038c81d0c72 0x1b8405b884d0b56 0x26e34b86890d3e))) (q (q (w 0x29fc27f86df0e0d 0x179430a8541087e 0x9b431c863d0772 0x1d2445289250b5a) (w 0x29600386030c16 0x105a04dc6c30135 0x2b6406580710086 0x198436086d10602)) (q (w 0x1d2445289250ea6 0x1c600386030c16 0x1d4c33080bf0135 0x180c3058749124a) (w 0x2b0a04dc52f000e 0x1a2436e849106ca 0x344218849d11be 0x2af41d680390136)))) (q (q (q (w 0x2494030879507da 0xa4301860b0e92 0xf4003841d00e2 0x292014c007097e) (w 0x1c01e8029097e 0x155400c808501b2 0x20ca014c019000e 0x12fc41b806182b2)) (q (w 0x164408d4071800e 0x674531842901b6 0xf40e589bd008a 0x1d4c330869500e2) (w 0x229402f874b0e2a 0x15743058749124a 0x1c401480070c06 0x4200cc019010a))) (q (q (w 0x1ada008c52513c2 0x214434800702b2 0xecc00740198032 0x1e243cc8795001f) (w 0xf628681c08053 0x22443a986610179 0x68400840458e96 0x1c64aa882880bf)) (q (w 0x9fa04dc1ad10a5 0x229435088870e16 0x1d2402285a90676 0x9f44d68699026e) (w 0x180c2c1855f0836 0x21400380190c1e 0x135c4528330808b 0x1bbc01d86ab0856))))) (q (q (q (q (w 0x1c03a834d103e 0x1c4014403b8c1e 0xa6042801702b2 0x3544148027102d) (w 0x6d4014803b00e3 0x21400c8017008a 0x3c4284029800e 0x2a007c85f0f5e)) (q (w 0x210444e84910cd2 0x1eb43d3803b91be 0x35c00781590f2a 0x3e042802901a2) (w 0x1eb2014c0a9000d 0x5c0ac8829121e 0x640428029036a 0x163451c400f801e))) (q (q (w 0x12fc00740458526 0x56442a400f800e 0x1c0078861097e 0x1d244fa400f810a) (w 0x1c3018ae3111a 0x7f418f808080eb 0x217c41588511032 0x160c2af821e8103)) (q (w 0x145c15140a5800e 0x56442987950766 0x157c05289ad0b3e 0x6403a8081000e) (w 0x24c203ac00f010a 0x56441440a7857e 0x167c23e80a9814e 0x182c51180170aa2)))) (q (q (q (w 0x223436087490ee6 0x2f6003860315c6 0x6d405e80710101 0x21400c800700ea) (w 0x167c0544075801e 0x2b8c36087731446 0x5c038847d0296 0x1c03a8029036a)) (q (w 0x12fc00780850032 0x66c01d400f800e 0xee25f80068053 0x5643d680290655) (w 0x13f4018407581a2 0x15c4110889109ee 0x5fc09a83630d92 0x1c06b83430c06))) (q (q (w 0xec03080750c1e 0x5c00c8085001e 0x1840184075810a 0x15c427b84fd1122) (w 0x4d41b183f10d92 0xc61a180070c06 0x52c23e878d00d1 0x44420805d0c92)) (q (w 0x1eb4014819b01be 0xe2431081590f2a 0xb9a018c03100c3 0xd6436489050a66) (w 0x1c1a1813506c6 0x1ac15a85d880d3 0x62409e84910176 0xec03a80310686))))))) (q (q (q (q (q (q (w 0x1c00c8085001e 0x15242e685d880d7 0xecc290806b1296 0x29442c847d16ba) (w 0x5643d6809b03fa 0x6244a2837500d2 0x1d401883430c06 0x1c00c8085001e)) (q (w 0x13ac11040698076 0xd0c0c4860f00d2 0x1d401d80850062 0x20e2034c019001e) (w 0x1c1a186030aaa 0x214018818900d2 0xec00c800f00ea 0x1a007c085002e))) (q (q (w 0xf1c0da403185d2 0x68400886470077 0xc441480070f5a 0x1a60ac8019001e) (w 0x1c0df83c700e1 0x1a400c800f0062 0x1e544aa803a80d3 0x564018882900d2)) (q (w 0x3e003800f0032 0x3c00cc4c1002d 0x1e00384bf000e 0x106451283d30759) (w 0x8ba007c14b00ba 0xc618b822d0702 0x18ca01dc66d015d 0xbf2034c00706de)))) (q (q (q (w 0x39c1b7879d0bf6 0x2274034406b800e 0xc1a034c00701ce 0x2162038c0070642) (w 0x1bf44c1407582b2 0x21627982208103 0x1e7204dc0070345 0x13740bd40a5800e)) (q (w 0x1b403983ac8153 0x2ee00381da80e7 0xbea05ec00705ed 0x1c17c40bf800e) (w 0x35600386228197 0xbf206bc00706bd 0x1c17f40d9800e 0x37600380e681b7))) (q (q (w 0x3a206fc00701c1 0x1c17a40e1800e 0x3a600382d481cf 0x95a077c00705ad) (w 0x1c39640f5800e 0xfe003803e81ef 0x1cc2027c007009d 0x1c3a640fd800e)) (q (w 0x30600380c0820f 0x1ed2089c00705a5 0x1c3dc4115800e 0xb6003802c8237) (w 0x14a063c007018d 0x1c3ec4053800e 0x4b60038534823b 0x1fca097c0070fdd))))) (q (q (q (q (w 0x1c191413d800e 0x5060038574827f 0x1ea098c0070261 0x1c3e2407b800e) (w 0x53e003887c8293 0x6ea0a8c0070709 0x1c0d84161800e 0x5be00386e282cb)) (q (w 0xd8201ac0070069 0x1c0884173800e 0x5e600381d28223 0x7620bdc0070641) (w 0x1c012417d800e 0x616003831c804b 0xf120c7c00703a9 0x1c0854191800e))) (q (q (w 0x42600381088217 0x38a004c0070011 0x3ec4ec4007800e 0xce41a283ee81c7) (w 0x3ee2d78781135a 0x32a0cbc17b0221 0x1ce4044419b82e6 0x3ac0f685010d7a)) (q (w 0x2a942f484fd04f2 0x3c4406817f1126 0xa6c20940898b42 0x67630682ee81d7) (w 0x600081130fd5 0xeb402e80e7022d 0x21fa073c149093a 0x135446241138982)))) (q (q (q (w 0x19ec1508129015a 0x57c32882330d4a 0x1a141c889d31442 0x1dcc1a286c70d82) (w 0x60455d880309b6 0x1814279888f010a 0x208c43a87b701e2 0x2160ca860f0006)) (q (w 0x59c41e81530801 0x2b60a58adb0292 0x136c36381350666 0x21ec3db80f109e6) (w 0x21408980031046 0x130442d4003805a 0xe00b8a930006 0xf456d88d50759))) (q (q (w 0xf647c8af501be 0x6442d40038006 0xeb2001c003010b 0xeb208bc14f00a6) (w 0x2fa094c0df01c2 0x5420a9c0e102fa 0x54c41a83ad01be 0x6401681850212)) (q (w 0x45a001c00301d2 0xc5c0fa81fb0182 0x614074810b01ca 0xe00180848343) (w 0xeb406f810102a1 0x3a40c2810902a6 0xe00180168203 0xca40af844302d9)))))) (q (q (q (q (q (w 0x20343b986c10d0a 0x16842978aa50e66 0x54643a88710412 0x183c30281810f3d) (w 0xefc1db81130136 0xb441381510766 0xe4414b88110f0a 0x1b1c09a8333032a)) (q (w 0x208c07884f309b6 0x192c00c803d0f6e 0x5c04280030b7a 0xc549882a8007) (w 0x5c01681008007 0x166a001c0850006 0x3d408e86330c86 0x53c0b389cc802f))) (q (q (w 0x21656d817b01ea 0xa1a080c17b06b5 0x143c0108455054a 0x5c30d861d065a) (w 0xac40c78226802f 0xf400b411382f6 0x21402a811300a2 0x53c02e8adb075a)) (q (w 0x36a00bc17b01ea 0x4761d6811382fa 0x54603781f70201 0x3a40848009022d) (w 0x384089410982f6 0x53c08e40e1875a 0x45e06e819a8227 0x402070c14f01c1)))) (q (q (q (w 0x82080c06f03fe 0x44c0c780ef02a2 0x3740388173022e 0x24c233407182f6) (w 0x189421e858f0b1a 0x49c342889102be 0x2a455d87730ed6 0x183c27980f1111e)) (q (w 0x24e26e818b0c0a 0x2a656d883d0331 0x1edc05480df0939 0x52c038879f0126) (w 0x21fc43a884910f6 0x219c0848823091a 0x22940a384ce80e3 0x265c1f5875910e2))) (q (q (w 0x1c404d879f09ba 0x21fc30788751092 0x216c433800315b6 0x64433802d0032) (w 0x24e07a863280e3 0x1c7c43884611551 0x9a410285510f0a 0x49c092822f016a)) (q (w 0x4c1c384390892 0x18745c0832d0426 0x21ec04985f10c1a 0x1dec056859b0116) (w 0x14403780ed00aa 0x4240708085002e 0x2b6c07a884902f6 0x26c3cf818b15ea))))) (q (q (q (q (w 0x219c01e87b709e6 0x6442d8867005a 0x4a2001c00300e2 0x772009c31503f6) (w 0xe0c18b401784b2 0x27e200cc18503ea 0x8ba016c18503f6 0x384319806f0ba2)) (q (w 0x18740a580c10262 0x52402e40218042 0x52c01082a9045e 0x1ac2ca81dc8043) (w 0x88201ecabd00d2 0xa028c617066e 0x3f40ee40039236 0x10cc13080d880ab))) (q (q (w 0x37405284a30bf6 0x3a4009813e80bb 0x1a626f8b188027 0xa2035c1590005) (w 0x18c00c402981ba 0x3a40a980c71322 0x1554300804480c7 0x19040ce862e808b)) (q (w 0x11437640718006 0x111427b80fb010b 0x247c4d687810cfe 0x290c3a488a50e2a) (w 0x224415d87530da2 0x183c300860b0e96 0x11416782008127 0x24c0ad8037060a)))) (q (q (q (w 0xaec38a87530d82 0x221c307874b1122 0x18043058749114a 0x35c3bd8190806f) (w 0x19fc000869a808b 0x5fc1dc8a430126 0x1d2445287530da2 0x182c3a588910576)) (q (w 0x992000c60f0c02 0x17b416780c9010a 0x15cc27e84f704e2 0x2c43c0898304f2) (w 0x1d4c3608301019a 0x182c3a588910e2a 0x2172042c60f0c02 0xc0403580030086))) (q (q (w 0x1e542da84b88087 0x1d4c3d686d10052 0x1804001860b006e 0xde41488551066) (w 0x214c049c149001d 0xc01b85550ac6 0x38201bc06b0086 0x16cc0808043807e)) (q (w 0x158c053885302f6 0x1eb404285510aaa 0x34c323847d00be 0xc28980370712) (w 0x70c140403780d6 0x177407b85810b3e 0x4d41448333155a 0xc23e86410772)))))))) (q (q (q (q (q (q (q (w 0x1d2c38a87530da2 0x18043058749114a 0x31202fc1850296 0x39401680858252) (w 0x17e085805f0f5a 0x26e00186410279 0x18c403684cb0ea9 0x58c04285951186)) (q (w 0xa24199877d00e2 0x19041dc81350306 0x1d4c368800308fa 0x2174300860b0136) (w 0x10bc0b1807e80e3 0x17c03887ad0c82 0x17e001885d102e 0x4ac188813b0c61))) (q (q (w 0xfcc085818503fa 0x17c2a885550ac6 0x190440b80e908fa 0x1ac01b800310ba) (w 0x186030800280bf 0x180403083471071 0xa030c817004a 0x215400087ad0052)) (q (w 0x1c6035803700be 0x214c03985670f19 0x2740a48ad30016 0x137c26b819f04ee) (w 0x16d40c683950efa 0xaec03080710f2a 0x1b4444888a51486 0x1d4c3a587490f5a)))) (q (q (q (w 0x20cc300860b0002 0xdc40b802510aa 0x1ac414805f0c1e 0x3a000c00308fa) (w 0x37c083400b87da 0x7f4188800f0016 0x15542b18853030a 0x205c07480030002)) (q (w 0x20a402f8621006e 0xdc40b802700d6 0xa000c00300d6 0x2f2000c00100ea) (w 0x3e029800b83ba 0x135c2c782710141 0x204356822109be 0x35407f40278326))) (q (q (w 0x22044018026806f 0x5d4302860f068e 0x442d402781e2 0xd1c015400180d6) (w 0x17e25f80008057 0x2c340d582670509 0x2ab42ee800500de 0x58c0428ac111c2)) (q (w 0x4f4154847d0296 0x1860bd86410262 0xa840aa80ab00b9 0x1a5c09086a701ba) (w 0x9ac19983450f3e 0x9c07188030426 0x171c27d85470ff6 0x3e442488750f6e))))) (q (q (q (q (w 0x88202ec60f0002 0x200c04a819300d2 0x43cf853d068e 0x1814307884910ea) (w 0x21c4049800280d3 0xd1c2d686ac80e3 0xc014879f00d2 0x1c4307800101f2)) (q (w 0x18443f805d80ba 0x208c0bd88310006 0x82030c05f030a 0x4bc098808503ee) (w 0x2c1c0d040218c82 0xc010887e80e3 0x17c030805d0043 0x32c06e879e80bb))) (q (q (w 0xc203ac333068e 0x4b2018c1fb00de 0x4a41d680fd0266 0x4a03fc15301c2) (w 0x1d43fd87b7160e 0x17441180e902a6 0x402f80610042 0x167434388c28027)) (q (w 0xc23e814b0bbe 0x1294180804500bb 0xafc32380210c42 0x382022c003032e) (w 0x191c082805d01ae 0x208c15f8003032e 0x18840098831008a 0x129402f80610042)))) (q (q (q (w 0x9840ee40138002 0x3740ab800701b2 0x8606a8110800f 0x2c340d5808b109d) (w 0x21456088e1006a 0x4bc09e847d02c6 0x236a022c6410262 0x21c409683ad0ace)) (q (w 0x7a409081b30906 0x84c14487850f3e 0x151c282802701c6 0x1edc2e3810f09f6) (w 0x183c07c884910ea 0x4c192804510fe 0x425288230712 0xd4a013c05f0006))) (q (q (w 0xa429e80690516 0xc94022887f004e 0x3e400980030712 0x9e000805f1046) (w 0x17c0138a1b1061 0x8c04740458006 0x1f43418a3914c6 0x9142a286bf0e2a)) (q (w 0x1604438852f03d2 0x17742ed85510ace 0x181407c884910ea 0x3e077800e8047) (w 0x33c15c83a50752 0x127406880c280bb 0x14443b9848f0cee 0x8c2cf84550c7e)))))) (q (q (q (q (q (w 0x3e425288c300ba 0x1e443f860f0c8e 0x1e7c411800109f6 0x1e1423e801312aa) (w 0xc3db80450352 0x243c02f80271062 0xc02f80271062 0x1e140d280068047)) (q (w 0x21fc3fd85050666 0x262013c003007a 0x6ac157808b00e6 0x4c40978149000a) (w 0x19040b180850a56 0xac43f403d88fa 0xc013879f007a 0x2fa013c8310f6e))) (q (q (w 0x71c0e6402b80aa 0x159c2c0887114c6 0x18fc2cf85dd0bb6 0x19bc38a8681114a) (w 0xac06880c30ce2 0x212443a803500ba 0x183c06a80f309f6 0x1e1403c887f0c0a)) (q (w 0x1e7c323804f0352 0x4c0748027006e 0x11f402f87b70046 0x2b02013c0030002) (w 0x47a015c163161a 0x19c14c80af0286 0x67c379878508c6 0x148c34e86730cd6)))) (q (q (q (w 0x12ac2c686cb0d9a 0xe3427584f909ea 0x144c1108193012a 0x442488750006) (w 0x21fc1a386050c1e 0x11f4014879f0056 0x8441880250026 0x8c02f8003004e)) (q (w 0x2c1c018807e8027 0x86074815300c6 0x600984730001 0x2da009c0dd0195) (w 0x14bc54789211492 0x24943a587150b42 0x1d4439c8749114a 0x212011c0010836))) (q (q (w 0xa5c19481f10072 0x3c44c180890522 0x21540bf8839123e 0x1d2445287530d82) (w 0x216c300855f0c16 0x2e2013c00100d6 0x124c04b818912ee 0x67c23f80850052)) (q (w 0x1dc36880270f5a 0x15f4305877d0ea6 0xc42d86010abe 0x2a013c06b0002) (w 0x2cc21a808311fe 0x11fc0398b5b075a 0x67c00085bd0282 0xb04505400b8006))))) (q (q (q (q (w 0x160c3c0854b0e22 0x6243ca800b10ba 0x1ce43e483910666 0x1d2c3a886d11122) (w 0xc943be87ad0ea6 0x18042be83b90c16 0x9c14d856110b6 0xe240018513102e)) (q (w 0x1ac42a88330002 0x12c1d9822e8017 0xccc14480cb021a 0xc5407288390722) (w 0x8c42981fd0622 0x157c30587530da2 0x217442d810b0c02 0xc0403588550002))) (q (q (w 0x2c0c2802501d2 0xccc00985b48047 0x3a41c4855f026e 0x160c302800b030a) (w 0x216c03580010046 0x180448f401380d6 0xa6c005802510b6 0x1ac00080130ac2)) (q (w 0x2c0ac80a28017 0x183c42140138006 0x145a011c0010ac2 0x9e0bd80e10766) (w 0x1c015c5fb0149 0x1e540d38027000f 0x167c2d0809110a6 0x4dc4d6860b0666)))) (q (q (q (w 0x215441980030abe 0x160c302800b1052 0x216c009800100d6 0x169c32a400b80d6) (w 0x2a009c00b0002 0x5c08d4027897e 0x3540748053017a 0xae0158116802f)) (q (w 0x1dcc04686850dd5 0x43c27d8b6300b6 0x2c25280010f6e 0x24a2018c0271046) (w 0xa243c2809708fe 0x12a43638a131022 0x9c005800314d6 0xf5401880010b42))) (q (q (w 0x464406854103c2 0x14f407c85a10a5e 0x21400085bd00f6 0xc6013800b1046) (w 0x112c248882501cd 0xfa428b84011202 0x1400085bd0766 0x824018403580de)) (q (w 0x1bc01a803190e2 0xd60008027010a 0x7fc1f4801b0a2d 0x1bc00085bd0766) (w 0x21403780310037 0xc60138001006a 0x16f4001801d0a8d 0x37400080270016))))))) (q (q (q (q (q (q (w 0x7401487b6803b 0x64a00ec0270006 0x743cf853d068e 0x21fc2c186050c1e) (w 0x7600080270062 0x17b4167801502ed 0xc1400984f5148a 0x136c38a86910bc6)) (q (w 0x1b2c0f1888d114a 0xe444d086c70d92 0x21d4411853d01f2 0x9c005832502de) (w 0xa6c2b08389019a 0x1e7a009c001003a 0x1e6c1a380158052 0x4c43f85470f6e))) (q (q (w 0x4001801d0536 0xa009c0270016 0x5e200ec027005e 0x7c3b587c10c32) (w 0x33419e834f0736 0x2c108858310ea 0x42a9832f0a5e 0x208c009801d0c1e)) (q (w 0x740008489004e 0x6c070401f8026 0x1e7c00f88710666 0x4c418817b0056) (w 0x5841144029804e 0xe9c0fc81290766 0x4400d80e1007e 0x22944ec88bd0f6e)))) (q (q (q (w 0x21c401480570eb2 0x144c015879f003e 0x2c00e80010006 0x4c013883102f6) (w 0x40ba8800803f 0x4c00e40298016 0x5cc0d38006803b 0x25c0368906800f)) (q (w 0x204c039402b88fe 0x16dc2368747013e 0xac09488df161a 0x42de847f15a6) (w 0xea018c003004e 0x172c4fe873d028a 0xf3c03240358002 0x21a01bc003004e))) (q (q (w 0x4e458682390b32 0x124025816902e2 0x16f4569803707fa 0x401380030c42) (w 0x1cd2002c005001a 0x18142e580350dca 0x1201ac0010b06 0x237c032400587d2)) (q (w 0x1164002803b8252 0x61c033829d006a 0xe741d580310f0a 0x1edc00085610022) (w 0xc003879f0052 0x2ec1d6403d804e 0xe6401980db029e 0xae01580310252))))) (q (q (q (q (w 0x4144829d0f0a 0xc60018011004e 0x5ac586894b0a9d 0x1d9c024804b0b3e) (w 0x237401b83fd00b2 0x9c00683e9000a 0xc56980010ac2 0x19c01a84590076)) (q (w 0x42b08785030e 0x9c3cf80290f6e 0xac00840058006 0xe9c007400d8006) (w 0x2ac00682b704ba 0x4401e8031000a 0x1e7c01488bd0f6e 0x21c44188513000e))) (q (q (w 0x74001801f0046 0x9c41180270026 0x1c7c5468046800b 0x57c093812504de) (w 0xf5c342873902ba 0x1ccc13987730ede 0x21c410485a116c6 0x212443a83010002)) (q (w 0x13ec0b7879f004a 0x1c43db80f3005e 0x140c280e902a6 0x2c013800310fe) (w 0x61400d8084800f 0x2a003c007000a 0xa6c00280250082 0x1c01788710002)))) (q (q (q (w 0x12ba006c003004e 0x222452281230482 0x1bdc452869102ba 0x169c36386cb0d02) (w 0x13ec079870901d6 0xa6c00280250016 0xdcc028400f8002 0x36458180d10f52)) (q (w 0x1ecc31981c30b02 0x1a4433987390f96 0x1b2c3668951114a 0xe4412480670d8e) (w 0x2cac07287850182 0x1340818a5f1136 0x14fc10383e9001e 0x2143cf8039001a))) (q (q (w 0x3a418085bd00f6 0x21fc002802510ea 0x9c017829b0016 0x400385610006) (w 0xecc2448870800f 0x1d40f987b70042 0x9c00580010712 0x61407480070c42)) (q (w 0x270c07b400d800a 0x1c4c4d983330ed6 0x160c302860f000a 0x382007c001000e) (w 0x140c2801b0012 0xb400c80428013 0x13ec3db837d160e 0x20c40048871001e)))))) (q (q (q (w 0x54c013800b001a 0x26002818501d2 0xd1c41888bd002d 0x1edc199814d09c6) (w 0x13d427d80570e22 0x83c108852f0ab6 0x2c00185130b42 0x18144248875000a)) (q (w 0x158401380070b06 0x151a006c0010012 0x1c00580010536 0x2abc1c9400f8012) (w 0x1dcc3b586850c22 0xfc08a81c313b2 0x3540b283570f3e 0x13ec079800f1062))) (q (q (w 0x42b0858301d2 0x2c00380050012 0x2e013800d10e2 0xd1c2d888bf00ad) (w 0x60048001000e 0x3541ab803f002d 0xc2898831117a 0x21c4004800501d2)) (q (w 0x9c00587b7001a 0x140008014800b 0xc013800b0f6e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h31 h44 h50 h59 h63 h64 h76 h100 h106 h110 h122 h123 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2695339 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4037,(R u1 Z16 1),(R u1 Z16 1)⟩,Z979,(R (R u100 Z1869 100) u108 108),(R u57 (R u50 Z2948 50) 57)⟩,⟨Z284,(R u85 Z1169 85),(R u100 Z2056 100),Z3460⟩,⟨Z554,Z1341,Z2409,Z3746⟩,⟨(R u12 Z784 12),Z1591,Z2753,Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4061,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u37 Z1906 37),Z3158⟩,⟨Z343,Z1205,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3525⟩,⟨Z618,Z1431,(R (R Z2482 u108 108) u110 110),Z3786⟩,⟨Z813,Z1641,(R u63 Z2811 63),Z3962⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1068 85),(R u37 Z1970 37),Z3304⟩,⟨(R u1 Z411 1),Z1228,(R u44 (R u12 Z2242 12) 44),Z3579⟩,⟨Z687,Z1512,(R Z2615 u59 59),Z3835⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1678 1) 37),Z2869,Z3985⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4135,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1108 85),Z2031,Z3339⟩,⟨(R u106 Z495 106),Z1288,(R Z2350 u42 42),Z3649⟩,⟨Z755,Z1538,(R u50 Z2660 50),Z3877⟩,⟨Z936,(R u100 Z1797 100),(R u57 Z2915 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u37 Z1879 37),(R u57 (R u50 Z2955 50) 57)⟩,⟨(R Z296 u69 69),Z1182,(R u57 Z2083 57),Z3500⟩,⟨Z558,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2417,Z3756⟩,⟨(R u12 Z789 12),Z1606,Z2767,Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u37 Z1911 37),(R Z3181 u64 64)⟩,⟨(R Z352 u69 69),Z1215,(R u44 Z2175 44),Z3557⟩,⟨(R Z643 u5 5),(R u21 Z1452 21),(R Z2486 u108 108),Z3792⟩,⟨Z823,Z1649,(R u63 Z2815 63),Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4097 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u101 Z1986 101),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u65 Z441 65),(R u57 Z1239 57),(R u37 Z2287 37),Z3615⟩,⟨Z697,Z1517,(R Z2642 u123 123),Z3858⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R Z2884 u64 64),Z3991⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4139,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1129,(R u100 Z2042 100),Z3390⟩,⟨(R u106 Z505 106),(R Z1310 u28 28),(R Z2355 u42 42),Z3665⟩,⟨Z771,Z1542,Z2680,Z3881⟩,⟨Z945,(R u100 Z1801 100),(R u57 Z2925 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R u101 Z1891 101),(R u57 Z3111 57)⟩,⟨Z308,Z1191,(R u121 (R u106 Z2100 106) 121),Z3510⟩,⟨(R Z563 u76 76),(R Z1389 u123 123),(R Z2434 u127 127),Z3764⟩,⟨(R u12 Z794 12),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2777,Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,(R u101 Z1937 101),(R (R Z3207 u110 110) u122 122)⟩,⟨Z400,Z1219,(R (R Z2217 u108 108) u123 123),Z3568⟩,⟨Z651,(R u85 Z1487 85),(R Z2537 u114 114),Z3825⟩,⟨Z830,Z1655,Z2838,Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z3319⟩,⟨Z459,(R u57 Z1251 57),(R u101 Z2322 101),Z3619⟩,⟨(R Z720 u110 110),Z1524,Z2647,Z3862⟩,⟨(R u50 Z903 50),(R u100 Z1751 100),Z2900,Z3999⟩⟩,⟨⟨⟨Z179,(R Z4151 u124 124),Z179,Z179⟩,(R u21 Z1142 21),Z2046,Z3433⟩,⟨(R u12 Z518 12),Z1320,(R u63 Z2390 63),Z3689⟩,⟨Z775,Z1546,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨Z959,Z1811,(R u121 Z2939 121),Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,(R Z1013 u28 28),(R u101 Z1898 101),(R u57 Z3124 57)⟩,⟨Z332,Z1199,(R u106 Z2152 106),Z3519⟩,⟨(R u44 (R u12 Z574 12) 44),(R Z1393 u123 123),(R u44 Z2440 44),Z3780⟩,⟨Z806,Z1636,(R Z2801 u114 114),Z3954⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u85 Z1062 85),Z1958,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨Z404,Z1223,(R Z2222 u123 123),Z3574⟩,⟨(R Z669 u69 69),Z1504,(R u50 Z2563 50),Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),Z1659,(R Z2856 u127 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z2011,Z3327⟩,⟨(R u12 Z473 12),(R u121 Z1271 121),Z2343,Z3639⟩,⟨Z724,Z1532,Z2652,Z3873⟩,⟨Z923,Z1785,Z2908,Z4006⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4159,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1158 85),Z2051,Z3445⟩,⟨(R u12 Z522 12),(R Z1337 u122 122),(R u63 Z2399 63),Z3722⟩,⟨Z780,Z1582,(R u101 (R u85 Z2736 85) 101),Z3899⟩,⟨Z969,(R u100 Z1860 100),(R u121 Z2943 121),(R Z4031 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R (R u100 Z1870 100) u108 108),(R u57 Z2950 57)⟩,⟨Z287,(R u85 Z1170 85),Z2057,Z3465⟩,⟨Z555,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2412,Z3747⟩,⟨Z785,Z1596,(R u50 Z2764 50),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4062 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1024,(R u37 Z1907 37),Z3178⟩,⟨Z344,Z1206,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3528⟩,⟨Z619,(R (R Z1443 u76 76) u124 124),(R (R Z2483 u108 108) u110 110),Z3787⟩,⟨Z817,Z1644,Z2812,Z3964⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),(R u37 Z1971 37),Z3305⟩,⟨(R u65 Z434 65),Z1230,Z2276,Z3602⟩,⟨Z689,Z1513,(R Z2616 u59 59),Z3840⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R Z2880 u64 64),Z3986⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4136,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1109 85),(R Z2032 u36 36),Z3341⟩,⟨Z502,Z1293,(R Z2351 u42 42),Z3651⟩,⟨Z757,Z1539,(R u50 Z2662 50),Z3878⟩,⟨Z941,(R u100 Z1798 100),(R u57 Z2918 57),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨(R Z298 u69 69),Z1187,(R Z2086 u42 42),Z3501⟩,⟨(R Z559 u76 76),(R (R Z1367 u31 31) u59 59),Z2421,Z3757⟩,⟨(R u12 Z790 12),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2768,Z3942⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u37 Z1913 37),(R Z3184 u64 64)⟩,⟨Z353,Z1216,(R u44 Z2177 44),Z3563⟩,⟨Z645,(R u85 Z1475 85),(R (R Z2487 u108 108) u110 110),Z3817⟩,⟨(R Z824 u76 76),Z1650,(R u63 Z2823 63),Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4098 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u65 Z443 65),(R u57 Z1242 57),(R u101 Z2316 101),Z3616⟩,⟨Z705,Z1518,(R Z2644 u123 123),Z3859⟩,⟨(R u50 Z898 50),Z1712,(R Z2885 u64 64),Z3992⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u21 Z1130 21),(R u100 Z2043 100),Z3395⟩,⟨(R Z506 u76 76),(R Z1311 u28 28),Z2382,Z3666⟩,⟨Z772,Z1543,(R u100 Z2683 100),Z3882⟩,⟨Z946,Z1808,(R u57 Z2926 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,(R u101 Z1892 101),(R u57 Z3112 57)⟩,⟨Z309,Z1194,(R u121 Z2102 121),Z3512⟩,⟨(R u12 Z567 12),(R Z1390 u123 123),Z2435,Z3775⟩,⟨(R u12 Z795 12),(R (R Z1632 u28 28) u64 64),Z2793,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R (R Z3209 u110 110) u122 122)⟩,⟨Z401,Z1220,(R (R Z2219 u108 108) u123 123),Z3569⟩,⟨Z656,Z1500,(R u50 Z2554 50),Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),Z1656,Z2839,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z3321⟩,⟨(R u12 Z460 12),Z1256,(R Z2325 u110 110),Z3620⟩,⟨(R Z721 u110 110),Z1527,(R u50 Z2648 50),Z3864⟩,⟨Z904,(R u106 (R u100 Z1753 100) 106),Z2904,Z4000⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4155,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1145 21),(R u100 Z2048 100),Z3434⟩,⟨(R u12 Z519 12),Z1326,(R u63 Z2392 63),Z3690⟩,⟨Z777,Z1547,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨Z962,Z1817,(R u121 Z2940 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1014 u28 28),(R u101 Z1901 101),(R u121 Z3137 121)⟩,⟨Z333,Z1200,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3521⟩,⟨(R u12 Z576 12),Z1421,(R u44 Z2446 44),Z3782⟩,⟨Z807,Z1637,(R Z2802 u114 114),Z3956⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4089,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨Z405,Z1224,(R u44 Z2229 44),Z3575⟩,⟨(R Z670 u69 69),Z1507,(R u50 Z2565 50),Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2858 u127 127),Z3982⟩⟩,⟨⟨⟨Z139,(R Z4130 u124 124),Z139,Z139⟩,(R u85 Z1104 85),Z2019,Z3328⟩,⟨Z476,(R u121 Z1274 121),Z2344,Z3641⟩,⟨Z731,Z1533,Z2654,Z3874⟩,⟨Z926,(R Z1787 u36 36),Z2909,Z4007⟩⟩,⟨⟨⟨Z247,(R Z4162 u124 124),Z247,Z247⟩,(R u85 Z1159 85),Z2052,Z3446⟩,⟨Z531,(R Z1338 u122 122),(R u63 Z2401 63),Z3724⟩,⟨Z781,Z1584,(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨Z970,(R (R u100 Z1865 100) u108 108),(R u121 Z2944 121),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u37 Z1873 37),(R u57 (R u50 Z2951 50) 57)⟩,⟨Z288,(R u85 Z1171 85),(R u57 Z2076 57),Z3467⟩,⟨Z556,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2413,Z3752⟩,⟨Z787,(R Z1603 u127 127),(R u50 Z2765 50),(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4065,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1028,(R u37 Z1908 37),(R Z3179 u64 64)⟩,⟨Z345,Z1213,Z2170,Z3545⟩,⟨Z621,(R (R Z1445 u76 76) u124 124),(R (R Z2484 u108 108) u110 110),Z3789⟩,⟨Z818,Z1646,Z2813,Z3965⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),(R u37 Z1972 37),Z3306⟩,⟨(R u65 Z437 65),Z1231,(R u37 Z2278 37),Z3613⟩,⟨Z691,Z1515,(R Z2618 u59 59),Z3841⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R Z2881 u64 64),Z3988⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4137,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1111 85),(R Z2033 u36 36),Z3351⟩,⟨(R u106 Z503 106),Z1305,(R Z2352 u42 42),Z3661⟩,⟨Z763,Z1540,Z2665,Z3879⟩,⟨Z943,(R u100 Z1799 100),(R u57 Z2923 57),(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 Z1889 101),Z3105⟩,⟨Z300,Z1189,(R u121 (R u106 Z2093 106) 121),Z3508⟩,⟨(R Z560 u76 76),Z1379,Z2426,Z3758⟩,⟨Z791,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u50 Z2770 50),Z3944⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,(R u101 Z1932 101),(R (R Z3205 u110 110) u122 122)⟩,⟨Z363,Z1217,(R u44 Z2179 44),Z3564⟩,⟨Z647,(R u85 Z1481 85),Z2488,Z3820⟩,⟨(R Z825 u76 76),Z1653,(R u63 Z2824 63),Z3971⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u101 Z1988 101),Z3317⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),(R u101 Z2317 101),Z3617⟩,⟨Z718,Z1519,(R Z2645 u123 123),Z3860⟩,⟨(R u50 Z899 50),(R (R Z1734 u36 36) u42 42),Z2894,Z3997⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4149,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1133 21),(R u100 Z2044 100),Z3399⟩,⟨Z512,(R Z1312 u28 28),(R u63 Z2385 63),Z3668⟩,⟨Z773,Z1544,(R u100 Z2692 100),Z3883⟩,⟨Z954,Z1809,(R u57 Z2927 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1010 u28 28),(R u101 Z1895 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z323 u5 5),Z1195,(R u121 Z2106 121),Z3515⟩,⟨(R u44 (R u12 Z569 12) 44),(R Z1391 u123 123),(R u44 Z2436 44),Z3776⟩,⟨(R u12 Z796 12),Z1634,Z2794,Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R (R Z3210 u110 110) u122 122)⟩,⟨Z402,Z1221,(R (R Z2220 u108 108) u123 123),Z3570⟩,⟨(R Z665 u69 69),Z1501,(R u50 Z2560 50),Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),Z1657,Z2842,Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z3322⟩,⟨(R u12 Z462 12),(R u121 Z1265 121),Z2332,Z3632⟩,⟨(R Z722 u110 110),Z1529,(R u50 Z2649 50),Z3866⟩,⟨Z920,Z1765,Z2906,Z4003⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4156 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1156 85),(R u100 Z2049 100),Z3437⟩,⟨(R u12 Z520 12),Z1328,(R u63 Z2394 63),Z3701⟩,⟨(R u12 Z778 12),Z1550,(R u37 (R u21 Z2719 21) 37),Z3897⟩,⟨Z967,(R u100 Z1847 100),(R u121 Z2941 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121)⟩,⟨Z334,Z1201,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3522⟩,⟨(R u44 (R u12 Z578 12) 44),Z1422,(R Z2459 u64 64),Z3783⟩,⟨Z811,Z1639,(R Z2804 u114 114),Z3957⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u37 Z1962 37),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z406,Z1225,(R u44 (R u12 Z2230 12) 44),Z3577⟩,⟨Z671,Z1510,(R u50 Z2567 50),Z3832⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),Z2859,Z3983⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R u85 Z1106 85),Z2025,Z3331⟩,⟨Z491,(R u121 Z1277 121),Z2345,Z3644⟩,⟨(R Z747 u31 31),Z1536,Z2656,Z3875⟩,⟨(R Z932 u114 114),(R Z1788 u36 36),Z2910,Z4008⟩⟩,⟨⟨⟨Z261,Z4163,Z261,Z261⟩,(R u85 Z1166 85),(R u100 Z2054 100),Z3456⟩,⟨Z550,(R Z1339 u122 122),(R u63 Z2402 63),Z3742⟩,⟨(R u12 Z782 12),Z1585,(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨Z971,(R (R u100 Z1866 100) u108 108),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u37 Z1875 37),(R u57 Z2953 57)⟩,⟨(R Z294 u69 69),Z1180,(R u57 Z2080 57),Z3491⟩,⟨Z557,(R (R Z1365 u28 28) u59 59),Z2415,Z3753⟩,⟨(R u12 Z788 12),(R Z1605 u127 127),(R u50 Z2766 50),Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u37 Z1910 37),(R Z3180 u64 64)⟩,⟨(R Z348 u69 69),Z1214,(R u44 Z2171 44),Z3546⟩,⟨Z622,(R (R Z1446 u76 76) u124 124),(R Z2485 u110 110),Z3791⟩,⟨Z819,Z1647,(R u63 Z2814 63),Z3966⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),Z3310⟩,⟨(R u65 Z440 65),Z1235,(R u37 Z2281 37),Z3614⟩,⟨Z695,Z1516,(R Z2641 u123 123),Z3854⟩,⟨(R u50 Z896 50),(R u101 (R u65 Z1703 65) 101),(R Z2883 u64 64),Z3990⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4138 u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1112 85),(R Z2034 u36 36),Z3385⟩,⟨(R u106 Z504 106),(R Z1309 u28 28),(R Z2354 u42 42),Z3663⟩,⟨Z764,Z1541,(R u100 Z2679 100),Z3880⟩,⟨Z944,(R u100 Z1800 100),(R u57 Z2924 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4047 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u101 Z1890 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z305,Z1190,(R u121 (R u106 Z2096 106) 121),Z3509⟩,⟨(R Z561 u76 76),Z1384,(R Z2432 u127 127),Z3763⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),(R u50 Z2771 50),Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,(R u101 Z1934 101),(R Z3206 u122 122)⟩,⟨Z379,Z1218,(R Z2196 u59 59),Z3566⟩,⟨Z648,(R u85 Z1482 85),(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨(R Z826 u76 76),Z1654,Z2829,Z3972⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u101 Z1995 101),Z3318⟩,⟨Z455,(R u57 Z1248 57),(R u101 Z2320 101),Z3618⟩,⟨(R Z719 u110 110),Z1520,(R Z2646 u123 123),Z3861⟩,⟨(R u50 Z901 50),(R u106 (R u100 Z1749 100) 106),Z2899,Z3998⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4150,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1141 21),Z2045,Z3432⟩,⟨(R u12 Z515 12),(R Z1314 u28 28),(R u63 Z2388 63),Z3670⟩,⟨Z774,Z1545,(R (R Z2695 u114 114) u124 124),Z3884⟩,⟨Z957,Z1810,(R (R u57 Z2929 57) u59 59),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1011 u28 28),(R u101 Z1896 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z331,Z1197,(R u121 Z2109 121),Z3517⟩,⟨(R u44 (R u12 Z572 12) 44),(R Z1392 u123 123),Z2437,Z3778⟩,⟨Z805,Z1635,Z2799,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R Z1957 u110 110),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z403,Z1222,(R (R Z2221 u108 108) u123 123),Z3572⟩,⟨(R Z666 u69 69),Z1503,(R u50 Z2562 50),Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),Z1658,Z2851,(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1102,(R u101 Z1999 101),Z3325⟩,⟨(R u12 Z471 12),(R u121 Z1268 121),Z2339,Z3635⟩,⟨(R Z723 u110 110),Z1530,(R u50 Z2651 50),Z3868⟩,⟨Z921,Z1782,Z2907,Z4004⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4157 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1157 85),(R u100 Z2050 100),Z3439⟩,⟨(R u12 Z521 12),(R Z1336 u122 122),(R u63 Z2398 63),Z3716⟩,⟨Z779,Z1580,(R u37 (R u21 Z2720 21) 37),Z3898⟩,⟨Z968,(R u100 Z1857 100),(R u121 Z2942 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,Z1905,(R Z3155 u127 127)⟩,⟨Z335,Z1202,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3524⟩,⟨(R (R u12 Z586 12) u28 28),Z1425,Z2471,Z3784⟩,⟨Z812,Z1640,Z2806,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨(R u1 Z408 1),Z1226,(R u44 (R u12 Z2233 12) 44),Z3578⟩,⟨Z681,Z1511,Z2594,Z3833⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1677 1) 37),Z2862,Z3984⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4134,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1107 85),Z2027,Z3337⟩,⟨(R u106 Z492 106),Z1282,Z2349,Z3645⟩,⟨(R Z749 u31 31),Z1537,(R u50 Z2658 50),Z3876⟩,⟨(R Z934 u114 114),(R u100 Z1796 100),Z2911,Z4009⟩⟩,⟨⟨⟨Z262,(R Z4165 u124 124),Z262,Z262⟩,(R u85 Z1168 85),(R u100 Z2055 100),Z3458⟩,⟨Z551,(R Z1340 u122 122),Z2404,Z3743⟩,⟨(R u12 Z783 12),Z1587,(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨Z972,(R (R u100 Z1868 100) u108 108),(R u57 Z2947 57),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
