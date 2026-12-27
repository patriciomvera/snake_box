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
private def s2696165 : Store4 := (node (node (node (node (node (lf 548883) (lf 1532067) (lf 1761491) (lf 3522869)) (node (lf 96217938927759) (lf 11363716799950764785700) (lf 12986944728738600452128) (lf 3449251)) (node (lf 270345) (lf 106115557138589) (lf 62129856897103) (lf 12215148598)) (node (lf 1351843) (lf 127557309087880) (lf 14020088513050675347516) (lf 14362894422))) (node (node (lf 4630683653) (lf 15906218125) (lf 5839052823) (lf 3227973)) (node (lf 10403111059) (lf 1396146124410372118) (lf 13134604255219157598244) (lf 85771570872336)) (node (lf 51131384569883) (lf 1581121) (lf 13577312605488510992464) (lf 1925283)) (node (lf 810740302977712260) (lf 7315529805) (lf 17248952545) (lf 15772336214))) (node (node (lf 4765048839) (lf 35737416622121) (lf 68725987057755) (lf 3539287)) (node (lf 12147990677) (lf 1531963) (lf 7047274537) (lf 10469269532)) (node (lf 8191210140627843104918) (lf 811075) (lf 811059) (lf 138549740404776)) (node (lf 127004935774343) (lf 7449731087) (lf 3383707) (lf 138554572243056))) (node (node (lf 11342520455) (lf 1466419) (lf 123710025195735) (lf 3457383)) (node (lf 118208171532423) (lf 35738221977645) (lf 1958123) (lf 98966650126366)) (node (lf 6509830161) (lf 15503843527) (lf 1900728) (lf 123157516910646)) (node (lf 10920940892388331913224) (lf 14027448465) (lf 3375401) (lf 10920940892388331913224)))) (node (node (node (lf 1335429) (lf 4094009381) (lf 14430134419) (lf 3473719)) (node (lf 44533509398543) (lf 11363716799950764670996) (lf 141302345375905) (lf 3391869)) (node (lf 32437673631771) (lf 139100905971885) (lf 7449927759) (lf 1597475)) (node (lf 1351717) (lf 745539) (lf 1153060609606910140) (lf 15436636262))) (node (node (lf 11074084997) (lf 3288719375) (lf 122060220809366) (lf 3227975)) (node (lf 1220629) (lf 855785096552530086) (lf 13208364209916567371846) (lf 92368640737296)) (node (lf 720662262378037388) (lf 1441187618913386528) (lf 13577312604388730732592) (lf 16912769148)) (node (lf 56628003282983) (lf 15906513101) (lf 3162371) (lf 15033262176))) (node (node (lf 11208351879) (lf 62125695672361) (lf 68725987057693) (lf 3375457)) (node (lf 3691175955) (lf 12685107355) (lf 16175145191) (lf 100066027552796)) (node (lf 35736342749213) (lf 1859779) (lf 2056403) (lf 13087703092)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 3424537) (lf 6715398561535624495238))) (node (node (lf 756683911430455428) (lf 3959873587) (lf 123710025097375) (lf 3342703)) (node (lf 963857191810515078) (lf 68723839311917) (lf 8389533805) (lf 13087522846)) (node (lf 123705863954589) (lf 15503777927) (lf 8389615707) (lf 131953610063926)) (node (lf 128104984289445) (lf 16174948557) (lf 3522857) (lf 128104984289445)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 14094467220) (lf 3277117)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 1153045214564843680) (lf 3539325)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 131407143362735) (lf 14362632278)) (node (lf 2751766533) (lf 1695939) (lf 210014909087838) (lf 1925315))) (node (node (lf 11074183301) (lf 7449468943) (lf 23086235734) (lf 3244363)) (node (lf 3557007381) (lf 106115288719541) (lf 13208364209366475784230) (lf 9664225296)) (node (lf 1302559) (lf 106115557171361) (lf 8892402629997261095088) (lf 11274838056)) (node (lf 56628540203047) (lf 1695823) (lf 3252619) (lf 15435915366))) (node (node (lf 13356032135) (lf 62125695639569) (lf 6510338135) (lf 3375461)) (node (lf 5838659591) (lf 16845856923) (lf 1974505) (lf 117658213859356)) (node (lf 35736342749201) (lf 13758931077) (lf 137454121795762) (lf 12080472116)) (node (lf 26940786663461) (lf 1712209) (lf 3293467) (lf 26940786663461))) (node (node (lf 112710479126669) (lf 12148170899) (lf 1008928926708908190) (lf 3457393)) (node (lf 1543675913) (lf 68723570745373) (lf 68727060930605) (lf 15771877406)) (node (lf 123708011454621) (lf 14027382981) (lf 8255135803) (lf 117660629778496)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 3260715) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 6376054867) (lf 3473729)) (node (lf 10134659219) (lf 846777897163456660) (lf 1053968771877191842) (lf 3441023)) (node (lf 981886983818403986) (lf 105015911309471) (lf 62129856946225) (lf 15436374118)) (node (lf 99517413531813) (lf 1925339) (lf 17249050865) (lf 16913031292))) (node (node (lf 1006706695) (lf 12819226791) (lf 16846151899) (lf 3293521)) (node (lf 10537312403) (lf 12953526453) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 122608365609119) (lf 1597507) (lf 1007715) (lf 126455112319016)) (node (lf 88859811120685952352403462) (lf 5436465167) (lf 3416479) (lf 16107044971))) (node (node (lf 2751537157) (lf 97318390276241) (lf 6376087583) (lf 3539301)) (node (lf 100615985488019) (lf 35738222026781) (lf 909419) (lf 138548935098396)) (node (lf 35736342732817) (lf 56630687948871) (lf 17248886969) (lf 105565330604086)) (node (lf 10920688686960707141640) (lf 12396644407632502292496) (lf 3522847) (lf 10920688686960707141640))) (node (node (lf 918828892453707908) (lf 6863008549520194945170) (lf 6510338141) (lf 3391859)) (node (lf 188425) (lf 103916399665309) (lf 1135039063399416012) (lf 11275624488)) (node (lf 303139) (lf 15637979273) (lf 1135045110511911098) (lf 15772155968)) (node (lf 1532077) (lf 132506252353681) (lf 3375413) (lf 1532077))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925307) (lf 1794259) (lf 3359031)) (node (lf 113810124955783) (lf 11363716799950764785684) (lf 141302345490641) (lf 3187075)) (node (lf 1261025489326342152) (lf 139101174472885) (lf 62129856897071) (lf 12885426211)) (node (lf 1368227) (lf 127557309071496) (lf 14020088513050675216444) (lf 15033172035))) (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 52232641470535) (lf 3293509)) (node (lf 12013723795) (lf 170427993604118) (lf 13134604257418583506980) (lf 86871082516496)) (node (lf 51131384602653) (lf 35738221944865) (lf 13577312605488510992432) (lf 16107044899)) (node (lf 810742502000967812) (lf 6241755205) (lf 17248952513) (lf 131955757547606))) (node (node (lf 10134560903) (lf 62125695688745) (lf 68725718605853) (lf 3227993)) (node (lf 12147925125) (lf 4094124083) (lf 62129454243881) (lf 10940022812)) (node (lf 8191210140627843072142) (lf 1614019) (lf 679987) (lf 100067638165556)) (node (lf 127005875364007) (lf 14966989007) (lf 3178761) (lf 127005875364007))) (node (node (lf 9731907717) (lf 3691421747) (lf 123710025195679) (lf 3539303)) (node (lf 118209782210711) (lf 35738221977629) (lf 1925347) (lf 100066161770526)) (node (lf 6510092321) (lf 13893165191) (lf 17181769912) (lf 126456051843126)) (node (lf 128104447402149) (lf 132506252353743) (lf 3408169) (lf 128104447402149)))) (node (node (node (lf 1597573) (lf 7315234853) (lf 14698569875) (lf 3506487)) (node (lf 6493974569610265067656) (lf 101716973740181) (lf 140752589668560) (lf 3416479)) (node (lf 50029859676187) (lf 139100905971869) (lf 7449927727) (lf 1335363)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 140754468946108) (lf 876611))) (node (node (lf 13221568645) (lf 7449485359) (lf 118211594469526) (lf 3293511)) (node (lf 1946329107) (lf 855785096552530070) (lf 13208364209916567371814) (lf 98965710602256)) (node (lf 846764701413228692) (lf 175926222913568) (lf 141303419363537) (lf 98967321215016)) (node (lf 30239321546759) (lf 15906480325) (lf 3187075) (lf 15772418144))) (node (node (lf 13355835527) (lf 62126769446957) (lf 68725718491165) (lf 3490145)) (node (lf 3691241495) (lf 12819325083) (lf 1908967) (lf 105563585773596)) (node (lf 2214846481) (lf 1613893) (lf 2056371) (lf 117659824472116)) (node (lf 8486322024707362447522) (lf 16040845519) (lf 3490073) (lf 8486322024707362447522))) (node (node (lf 86321394720901) (lf 3691405331) (lf 122610245099679) (lf 3375473)) (node (lf 963870386419851410) (lf 68723839311901) (lf 7584194637) (lf 117658348077086)) (node (lf 123705863954577) (lf 127008023109831) (lf 8389615675) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 14027432081) (lf 3162411) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 14094467220) (lf 3375425)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 140752589553824) (lf 3359103)) (node (lf 120407194837147) (lf 106115691405495) (lf 1080995317913600174) (lf 15033172003)) (node (lf 3557138469) (lf 1794255) (lf 25636585582) (lf 16107044931))) (node (node (lf 13221666949) (lf 11879702695) (lf 6376104027) (lf 3293515)) (node (lf 3556941829) (lf 12416639157) (lf 128108608413863) (lf 13087408144)) (node (lf 10551960966121102983190) (lf 141300197728441) (lf 1007733) (lf 13087604776)) (node (lf 56628540137479) (lf 5436465223) (lf 3293443) (lf 15772467302))) (node (node (lf 7305658333200028598407) (lf 62126769446929) (lf 6510338127) (lf 3391845)) (node (lf 5838921751) (lf 9224227824150620029082) (lf 16175145129) (lf 123155772080156)) (node (lf 53330676293663) (lf 1613957) (lf 1024117) (lf 15772057652)) (node (lf 22542605918217) (lf 62128917192783) (lf 3440925) (lf 22542605918217))) (node (node (lf 112711552868493) (lf 12550856883) (lf 1008928926440472734) (lf 3482023)) (node (lf 188437) (lf 95507501207548606221221916) (lf 8389501005) (lf 131951999451166)) (node (lf 123708011454609) (lf 15637995717) (lf 16980599003) (lf 123158187999296)) (node (lf 10994736881380318609442) (lf 16175079633) (lf 3309867) (lf 10994736881380318609442)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 5839151175) (lf 3522881)) (node (lf 10403094675) (lf 1499191) (lf 7315726373) (lf 3473791)) (node (lf 981886983952621714) (lf 105015642808479) (lf 62129856913457) (lf 876579)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 17249050849) (lf 123159664394326))) (node (node (lf 4764803079) (lf 16040452263) (lf 14967070875) (lf 3424599)) (node (lf 12147925139) (lf 12416622761) (lf 1071984270166769830) (lf 131951059927056)) (node (lf 122606218076311) (lf 565315) (lf 1007699) (lf 11275165736)) (node (lf 100617059377319) (lf 7449731143) (lf 3449251) (lf 16108052592))) (node (node (lf 2751602697) (lf 132503030800529) (lf 6376054863) (lf 3359079)) (node (lf 118208171532435) (lf 68723839311931) (lf 876643) (lf 10603487262)) (node (lf 53328528777233) (lf 56630687883271) (lf 2097384) (lf 12214362166)) (node (lf 10920940892388331929636) (lf 12396716465226540220432) (lf 3178789) (lf 10920940892388331929636))) (node (node (lf 1171471) (lf 1482805) (lf 53332690051153) (lf 3473779)) (node (lf 2214764553) (lf 139100906021045) (lf 1080994218401956012) (lf 12080021539)) (node (lf 319523) (lf 127557309087940) (lf 2072701) (lf 131954281152576)) (node (lf 1433763) (lf 8855446076609906966672) (lf 3391797) (lf 1433763))))) (node (node (node (node (lf 1106053) (lf 1053944579064430754) (lf 1728659) (lf 3408183)) (node (lf 1187857) (lf 11363716796102272647188) (lf 123710025113761) (lf 3219847)) (node (lf 1269787) (lf 139101174472861) (lf 7584211023) (lf 12886237248)) (node (lf 1466531) (lf 745549) (lf 14020088509751603462204) (lf 15033983072))) (node (node (lf 9463472261) (lf 1433647) (lf 12617996332616565440534) (lf 3342661)) (node (lf 14161240211) (lf 101717107859607) (lf 1892455) (lf 9663963152)) (node (lf 85837127663781805736280084) (lf 175926223011888) (lf 13577312605488510795824) (lf 16107462768)) (node (lf 1368103) (lf 7315497029) (lf 17248821441) (lf 138552827412566))) (node (node (lf 11208302727) (lf 62126769446959) (lf 68725987057741) (lf 3293529)) (node (lf 810733704834072708) (lf 8254873627) (lf 7584161833) (lf 92369446043676)) (node (lf 1318945) (lf 1630403) (lf 13651140117477859147826) (lf 105565196386356)) (node (lf 127005338427527) (lf 16040730831) (lf 3293455) (lf 127005338427527))) (node (node (lf 11342520453) (lf 3959857203) (lf 123710025162959) (lf 3342701)) (node (lf 118209782145159) (lf 68723839311925) (lf 2056427) (lf 105563719991326)) (node (lf 53330676293649) (lf 15503909063) (lf 2056315) (lf 12214689846)) (node (lf 101716705222823) (lf 123709085573265) (lf 3424553) (lf 101716705222823)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 1720516) (lf 3522871)) (node (lf 7674566190327676371080) (lf 103916265447573) (lf 123709957996704) (lf 3441021)) (node (lf 10404369013426366930962) (lf 139100905906333) (lf 110620845065368920025317422) (lf 1597603)) (node (lf 3020234789) (lf 1794253) (lf 139105000063164) (lf 1925187))) (node (node (lf 11074117765) (lf 3154436111) (lf 122060220711062) (lf 3162443)) (node (lf 3556941843) (lf 828762948696850582) (lf 13208337187768711561254) (lf 100065222246416)) (node (lf 846764701413228684) (lf 1441187618913386528) (lf 141303419363505) (lf 100066832859176)) (node (lf 56628540153895) (lf 15906480269) (lf 3195139) (lf 131956428636256))) (node (node (lf 11208417415) (lf 35737416572945) (lf 1826911) (lf 3514795)) (node (lf 5838725143) (lf 16845889723) (lf 15638257833) (lf 10469531676)) (node (lf 4362346527) (lf 1459208065340948484) (lf 1859795) (lf 123157382692916)) (node (lf 8486285992611741450374) (lf 14966972559) (lf 3522841) (lf 8486285992611741450374))) (node (node (lf 95117487743109) (lf 12282405043) (lf 122609976598687) (lf 3408241)) (node (lf 963870386419851398) (lf 68723570810925) (lf 7584194605) (lf 123155906297886)) (node (lf 123708011454623) (lf 127008023044231) (lf 1007707) (lf 12885450816)) (node (lf 8560118009301034123428) (lf 132506252353741) (lf 3195179) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 1605780) (lf 3408193)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 1859683) (lf 3383707)) (node (lf 837756402579759250) (lf 106115691372719) (lf 1974385) (lf 15033720928)) (node (lf 3557072901) (lf 1925327) (lf 25636585566) (lf 16107724912))) (node (node (lf 13221798021) (lf 12819243183) (lf 6241869851) (lf 3342667)) (node (lf 29139004465157) (lf 12953526455) (lf 1071984270166999238) (lf 117657408552976)) (node (lf 10551960966121102950414) (lf 141300197695649) (lf 958547) (lf 117659019165736)) (node (lf 88858040197222780681601030) (lf 6376005711) (lf 3326211) (lf 131956831289446))) (node (node (lf 1122313) (lf 91882494649641645491191824) (lf 6510338079) (lf 3424613)) (node (lf 47832446984211) (lf 1548349) (lf 1908905) (lf 126454307012636)) (node (lf 4362346525) (lf 13758931077) (lf 8389566517) (lf 131953475846196)) (node (lf 26940786663433) (lf 62128917192781) (lf 3359007) (lf 26940786663433))) (node (node (lf 112711552966797) (lf 12282388627) (lf 1004422578034032798) (lf 3539313)) (node (lf 2214780937) (lf 95509714816837451367415836) (lf 8389500973) (lf 138549069316126)) (node (lf 1008911880453062800) (lf 13356277897) (lf 16980598971) (lf 126456722931776)) (node (lf 1433773) (lf 15101206673) (lf 3326251) (lf 1433773)))) (node (node (node (lf 4630585349) (lf 12684992653) (lf 6376054855) (lf 3547567)) (node (lf 12013707411) (lf 170427993702438) (lf 13134604257418583752772) (lf 3506559)) (node (lf 1286173) (lf 864796144299327662) (lf 62129856716849) (lf 1925155)) (node (lf 99517413499013) (lf 5436448837) (lf 17249050817) (lf 126458199326806))) (node (node (lf 2617434119) (lf 16040452239) (lf 14698569883) (lf 3473751)) (node (lf 99516339626117) (lf 12953526441) (lf 1908841) (lf 138548129792016)) (node (lf 7010483411371519295630) (lf 581699) (lf 1007667) (lf 15771959336)) (node (lf 100616656707719) (lf 5302181903) (lf 3514795) (lf 16912449643))) (node (node (lf 9740061023700435124228) (lf 8855301943827497287824) (lf 6376054815) (lf 3408231)) (node (lf 118209782145171) (lf 68723570860085) (lf 1007723) (lf 10940039198)) (node (lf 53330676293661) (lf 12027664488512300269574) (lf 17181769912) (lf 13087719478)) (node (lf 10920940888539839889416) (lf 15101206735) (lf 3211559) (lf 10920940888539839889416))) (node (node (lf 9961593105863934074886) (lf 33538661720085) (lf 6510321745) (lf 3539315)) (node (lf 270357) (lf 139100906021021) (lf 1957999) (lf 12080930868)) (node (lf 417827) (lf 114362498449544) (lf 68726792364093) (lf 138551351017536)) (node (lf 1532079) (lf 1728595) (lf 3424565) (lf 1532079))))) (node (node (node (node (lf 1204357) (lf 7315267629) (lf 14698602707) (lf 3424567)) (node (lf 26939175854089) (lf 93091568025196665124454420) (lf 141302345490593) (lf 3375485)) (node (lf 17044376608787) (lf 103915996946589) (lf 7584210991) (lf 548899)) (node (lf 1859747) (lf 745551) (lf 140754468946156) (lf 15435874371))) (node (node (lf 10000343173) (lf 3288719399) (lf 122060220809414) (lf 3211591)) (node (lf 7748434236364146507923) (lf 105015642742935) (lf 57731273252903) (lf 10939924496)) (node (lf 103914654638229) (lf 175926223011872) (lf 13577312605488242360368) (lf 16912449571)) (node (lf 30239724216359) (lf 14027432133) (lf 1157563658807279808) (lf 126458870415456))) (node (node (lf 13355786375) (lf 35737416605737) (lf 53332555702301) (lf 3318163)) (node (lf 1237015) (lf 12819341499) (lf 16175145191) (lf 98966515908636)) (node (lf 2214846493) (lf 1728707) (lf 2056419) (lf 12080144436)) (node (lf 127005875298439) (lf 14966972615) (lf 3375385) (lf 127005875298439))) (node (node (lf 11342585993) (lf 3557187603) (lf 123710025162911) (lf 3285391)) (node (lf 819742003734659206) (lf 35738221912093) (lf 1941613) (lf 10603749406)) (node (lf 88521357631633) (lf 14430036103) (lf 1024123) (lf 15772074038)) (node (lf 101716168335497) (lf 15101206733) (lf 3457321) (lf 101716168335497)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 1720468) (lf 3178813)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 140752589668512) (lf 3473789)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 132507192058063) (lf 14362001443)) (node (lf 3557105701) (lf 1925325) (lf 140754468831420) (lf 1597547))) (node (node (lf 13221601413) (lf 7449468967) (lf 794711) (lf 3195211)) (node (lf 1946329093) (lf 855784546461073558) (lf 13208364209916567142438) (lf 105562780467216)) (node (lf 846764701413179532) (lf 141300197744825) (lf 141303419117745) (lf 105564391079976)) (node (lf 56627600613383) (lf 1062963875027648652) (lf 3227907) (lf 138553498501216))) (node (node (lf 13355901063) (lf 62126769446953) (lf 6510338139) (lf 3539297)) (node (lf 3691175943) (lf 12550824091) (lf 15638257833) (lf 13087506460)) (node (lf 6509830175) (lf 1679557) (lf 1728691) (lf 126455917625396)) (node (lf 1384489) (lf 16040714383) (lf 3277083) (lf 1384489))) (node (node (lf 95118293082253) (lf 12550840499) (lf 1008928926708973726) (lf 3441009)) (node (lf 2214780949) (lf 68723570810909) (lf 68727060930637) (lf 126454441230366)) (node (lf 123705863938193) (lf 8486466157489704943750) (lf 1007675) (lf 13087801408)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 3244331) (lf 8560081976655523119240)))) (node (node (node (lf 873787397950718084) (lf 12684992677) (lf 1761367) (lf 3440961)) (node (lf 1543675923) (lf 846776247694688404) (lf 843875) (lf 3408255)) (node (lf 981871590655615122) (lf 106115691372703) (lf 62129856946281) (lf 15435874339)) (node (lf 88253503491431971867082756) (lf 1794243) (lf 25636487262) (lf 16912449603))) (node (node (lf 1105927) (lf 16040468655) (lf 14967070931) (lf 3211601)) (node (lf 99516339626131) (lf 12416639145) (lf 1071984270166999206) (lf 123154966773776)) (node (lf 122606352326807) (lf 9445602263833815416992) (lf 958515) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 3350935) (lf 138553901154406))) (node (node (lf 2751537159) (lf 97318524493969) (lf 6376087639) (lf 3457381)) (node (lf 47832447049751) (lf 35738222026805) (lf 893035) (lf 131951865233436)) (node (lf 6509830173) (lf 1630279) (lf 958517) (lf 138550545711156)) (node (lf 57727112241161) (lf 62128917192721) (lf 3490079) (lf 57727112241161))) (node (node (lf 918820095555379332) (lf 12550824083) (lf 1843297) (lf 3359091)) (node (lf 270359) (lf 106115557187765) (lf 110016824881924623630434348) (lf 11274616867)) (node (lf 1335331) (lf 15638077637) (lf 16846119099) (lf 12885778496)) (node (lf 1417379) (lf 16174948497) (lf 3178801) (lf 1417379)))) (node (node (node (lf 2483200005) (lf 15906349229) (lf 6376054807) (lf 3178821)) (node (lf 14161191059) (lf 170427993702422) (lf 13134604257418583752740) (lf 3539327)) (node (lf 33537051025429) (lf 864796144299262110) (lf 62129722499121) (lf 1335403)) (node (lf 774711505958748292) (lf 6241787981) (lf 141304224555201) (lf 14362173526))) (node (node (lf 4764917767) (lf 1450033) (lf 1126021967331868826) (lf 3490135)) (node (lf 10537312389) (lf 864792845495992488) (lf 7584161895) (lf 86871887822876)) (node (lf 8191075032088930599054) (lf 680003) (lf 811091) (lf 131952670539816)) (node (lf 127005875314855) (lf 7449862223) (lf 3547567) (lf 16913358972))) (node (node (lf 9731907719) (lf 8855301943827363070096) (lf 6375989279) (lf 3424615)) (node (lf 100615985488007) (lf 68723570860061) (lf 1941739) (lf 92369580261406)) (node (lf 4362346513) (lf 14430101703) (lf 2097336) (lf 117659958689846)) (node (lf 10920940892388331929608) (lf 16174948559) (lf 3227943) (lf 10920940892388331929608))) (node (node (lf 87420906365063) (lf 11363464594523139899412) (lf 6510321697) (lf 3252619)) (node (lf 172041) (lf 106115557138605) (lf 7584211047) (lf 12214255651)) (node (lf 811043) (lf 127556637982856) (lf 14020088513050675347548) (lf 14362001475)) (node (lf 1925295) (lf 6107586579) (lf 3473717) (lf 1925295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa623e1c149064d 0x67605e819d060e 0x165214cc26d0555 0x14ec2ca47c58ace) (w 0x194e34586528a77 0x1a5430147c78cda 0x1f2e22a87c48f93 0x164a3e6c68b0d11)) (q (w 0xb2408d47cf89fe 0xa7a094c129025e 0x1f4e2ca87d18a7a 0x16ec2de86990c16) (w 0xe6a2dec63b0c7e 0x5a3eac46908c6 0x103420780330172 0x1f662a4840e8faf))) (q (q (w 0x98c14f47db8b0e 0x1f7e34a86928fbb 0xd7c21647e18d0e 0xd4c20847e388ca) (w 0x19b23f3c0c30fcb 0x14842bf87e98f9a 0x1fb605882828fd7 0x1fbe2ce859b0ee5)) (q (w 0x1fbc3d785a50ef9 0x1fc624b84a88fdf 0x174e2fe86810ba5 0x158a3f9c68b0c29) (w 0xfcc24547f5857a 0x170433b85448fef 0x1fe626585608cef 0x1a042fe47fb8eea)))) (q (q (q (w 0x1ffe3e485f88ffb 0x192a400c4d50ac5 0x1fcc2fd464b8c9a 0x16e42fd82849007) (w 0x201e1b2842a900b 0x1032404c4670851 0xd9c216480b869e 0x203e15d8800901b)) (q (w 0x1a1a408c6950c25 0x1f2430948138d2a 0x205e2688562902b 0xa7240cc34f0829) (w 0xfcc249481b8c06 0xa2429b827e903b 0xa2634a866a84ff 0x2086293881f8cb6))) (q (q (w 0xcaa411c4d50ac1 0x191c3194825902a 0x209e0f9838b0be6 0x5a414c0bb002d) (w 0x16dc2fa482b86ce 0x100420745f583e6 0x20be2a084a0905b 0xe02418c30b0b15)) (q (w 0x812419c37f074e 0x1a2c2fd420f841e 0x20de1b3842a906b 0x20e61a780b90829) (w 0x1a4a41dc30b0525 0x20f619588119022 0x20aa41fc8030659 0x139c2c7482b868a))))) (q (q (q (q (w 0x210e34a865a9083 0x15b42ca48458ca2 0x21262a782ac908f 0x7ca425c573087d) (w 0xa2434945f38be6 0x1f3a426c5930513 0x1ba400b484f9022 0xab438046dd8dba)) (q (w 0x20ea374c183030a 0x2054193483b84da 0x1ff63fe868c90a3 0x112417785830506) (w 0x1a32429c5550162 0x1ff42c148558d02 0x20a242cc27f10af 0x20fc13f48298186))) (q (q (w 0xc9a41fc18f049e 0x216e2fd85b90c2a 0x217e131885d8506 0x6fc15e875f0ee2) (w 0x11242c148618aae 0x21963d2856710c7 0x167443248678b32 0x219c3d1883f0ee2)) (q (w 0x9fc2fe85bb0d1a 0x155c4308735031e 0x1e942ce87708b77 0x10522fec2ef05c6) (w 0x17f42dd48618062 0x156c2b0874b0162 0x20641cd45bb82ae 0x16ec414840f0806)))) (q (q (q (w 0x10522ddc7a10306 0xe6c00b834f017e 0x1b443eb8403080a 0xd841b287a10b76) (w 0x12cc0288183068a 0x16ee12686b48967 0x10a20adc15b0901 0x10e42bc47d78802)) (q (w 0x1a1a414c1ff03fa 0x11fc2c148658f92 0x1a543098687064e 0x11fe2b3829d0c06) (w 0xa72433c613064d 0x1fcc344486990a2 0x178a435c3270fe7 0x185a436c5fb0d16))) (q (q (w 0x11fa437c5e50d02 0x1542438c2e50aaa 0x16fc34845778aee 0x112442b828090e7) (w 0x12ca43ac55505de 0x1a0431d44b3885e 0x183443985808c77 0x181e340860690e7)) (q (w 0x165414e88778d32 0x17bc33f85ae90f3 0xc24102487b8006 0x179634085e48613) (w 0xbec184487d8cde 0xc26131828085f7 0xa5243fc6890b01 0x44c21f488184da)))))) (q (q (q (q (q (w 0x220e131829c8227 0xbf617e830d0409 0xc72186c18f0941 0xc760a1813f0596) (w 0x8122dac5b70b69 0xa541498319042e 0x18fa2dbc26d0532 0x18c1c1463f8c9a)) (q (w 0x221e2b28594910b 0x1314444c18f03b5 0x20ee05e883a9117 0x160a446c5730aa1) (w 0x624142488f8ace 0x224e27487689123 0x72244ac86b0b05 0x16020f2c23303ca))) (q (q (w 0x155419688978fe6 0x13c42c0489985ca 0x21fe2dc887e9137 0x173244ec5190b01) (w 0x16bc00145cd8b7e 0x170440d45af8b62 0x14c627385308b63 0xa422e0c3a50afd)) (q (w 0x16fc2f4481b84da 0x18362df860c8bd3 0x7ca2dfc5bf0c01 0xacc440487b90f6) (w 0x17be2f781f29103 0x127244fc5410539 0x18c41c548a18a72 0xbde17b82048c63)))) (q (q (q (w 0xbe618382f90409 0x222a338c6730ce1 0x194c2f1488b849e 0x229601882929147) (w 0xa72453c2170525 0xacc40d4825904a 0x22ae15982989153 0x1b2a456c0cb0545)) (q (w 0x1652457c16302ae 0x22ce14e88b18a7a 0x16a62d585a90005 0x179a2d5c6150659) (w 0x1a042e445e78ce6 0x7960c181e48b93 0x22d63b882b50ebd 0x158245bc0a9081d))) (q (q (w 0x43c09548b98576 0xa0c29e85828257 0x16e62dc85fb0d12 0x1542298c23f0a61) (w 0x29a2fdc40504ea 0x1782087c0b9021e 0x180e30186898d2a 0x15fa42dc85b0501)) (q (w 0xb3c2a848bb89d2 0xbb42c042cf85a2 0x93419642d189e2 0xbde17f82f6917b) (w 0x148a17fc2170621 0xa0a45fc5910512 0x205415147ff8ffe 0x119c24648c18656))))) (q (q (q (q (w 0x231623387d69187 0x1582463c34b0829 0x100420848c9857e 0xbac0aa832c9197) (w 0x233e34a8650919b 0x127a468c45d0b29 0x235614288d38a82 0x187434086010caa)) (q (w 0x148a300c6910d1a 0x3c074484d909a 0x20404948d78026 0x236e27f859091b3) (w 0x42e084810b104d 0x1a62349c8cf0d25 0x16942af48cf8d02 0x1c00280e891bb))) (q (q (w 0x9c413680ea800f 0x6840cf82170526 0x1952003c00711ae 0x119421340e990aa) (w 0x9b445288a88343 0x101c2308426842f 0x2296204842a90ab 0x100421548d781ba)) (q (w 0x204e409865a91bf 0x125c27484ab0b02 0x67c14848e18aa6 0x144a471c1f904de) (w 0x142c41343c98792 0x1a0433748e58a12 0x13a4255865f0a46 0x159c27f88e08cdf)))) (q (q (q (w 0x125c27f866e91c3 0x239e22e87c48cdf 0x124a474c7c70a45 0x1a0432a48eb87ce) (w 0x23b626887ba8cab 0x1b82467c8cf0cbd 0x1f563a487530faa 0x12b4330c6730cc1)) (q (w 0x23c6233849091df 0x160232dc6890cb5 0x117437a468989d2 0x19cc32b48f38f4a) (w 0x19ce26385628caf 0xb1c17f48f58b42 0xb4a17fc2950526 0xd2c25042d38222))) (q (q (w 0x83e11a820e91ef 0xa023c0470971 0xb1c18f45b58b6a 0x23ee0fe831091f3) (w 0x9b414c82390559 0x23fe408859691fb 0x12aa480c4ff0652 0x23f447c4903892e)) (q (w 0xda41c048f98532 0x229e4538294920b 0x241e34e863f0849 0x148a480c24f1201) (w 0x93435d490989fe 0x187430d490b849e 0x243634f83290c37 0x23e2487c02d025d))))))) (q (q (q (q (q (q (w 0x9b414988fd0b6e 0x23e60cf82948b6f 0x244602280490115 0x3aa489c09f0aa1) (w 0xaa2075c0ed001a 0x1a0432f40ed809a 0x1a06128877a8cbf 0x1b222ecc61d0bb1)) (q (w 0x1b5230ec76b05d6 0xcaa48ac7b705d6 0x20f447349178c36 0xb410c819e9233) (w 0x60c0e5402d8302 0x9e60c282788397 0xdba2bcc4e50af1 0xd2424c436f868a))) (q (q (w 0x7260c181c88933 0x144a0e6c1830399 0x137c27c451389c2 0x13ee26f84fa89f3) (w 0x68a0cfc181033d 0x60410741a38302 0xf2627083c8841f 0x13da40bc5a1102d)) (q (w 0x5ec0da44f789ae 0x6e60bd81b8836b 0xd720dbc17b036d 0x5e40cb435d867a) (w 0xd3619d834c832f 0x85a286c4d90a19 0xae446e42178566 0x247615b88229237)))) (q (q (q (w 0x238a300c5570c01 0x12fc33748e38402 0x238625f88e08cdf 0xa472c4d911c9) (w 0x16b400145b38b66 0x16b62f581f28007 0x7ca2f5c5ed03e5 0x18b41c541f38be2)) (q (w 0x17c6317838a8bdb 0xe2a316c6330715 0x19e42a2438b8c6a 0x18ce33e85448c5f) (w 0x17522a2c67b0a89 0x1a2c31745d58d2a 0x172e32685ca8c5f 0x16b22ebc64d0bad))) (q (q (w 0x1a0c2f645ad8d06 0xe34280028bdb 0x17c22f5c6850bd5 0x19fc2ef45f18d0a) (w 0x188633f86208bbf 0x190a314c67f0c51 0x199c0f946358cfe 0x171632385c483e7)) (q (w 0x188a2e8c6470ba1 0x191c31546238c8e 0x18e632386388c57 0x16ca321c6470c89) (w 0x191c31645b38c8e 0x19163c880168c5b 0x5a1c8c391002d 0xd0c00b4347868e))))) (q (q (q (q (w 0x191e38480168687 0x5a326c78f002d 0xd1400b43398672 0xd261a48016868b) (w 0x5a1cbc397002d 0x1dbc00b46678e66 0x19ee3cc80168cf3 0x5a33ec795002d)) (q (w 0x1d7400b467f8f02 0x1a163c480168d07 0x5a345c785002d 0x1acc00b46958e92) (w 0x5e36780168d67 0xe6a00ac0150735 0x2c1cd46cf8e1a 0x46008839a8017))) (q (q (w 0x19121cdc7210d9d 0x61c24c46458e42 0x191e0bb86468933 0xce2326c71f0c99) (w 0x61c1a443398e16 0x199e37c86668693 0x19ea33cc7050cf1 0x1c9433e467b8e52)) (q (w 0x19fe388867e8cfb 0x1a12341c7010d05 0x1c5434546858e32 0x1a5637e86948d17) (w 0x5a353c6a70d65 0x63c46a40178d86 0x1b3e0c784a28d67 0x1c260c7882f0501)))) (q (q (q (w 0x10542028353068d 0xb9436c470d881e 0x99443d471f85c6 0x194c384472184ce) (w 0xa02384c557106a 0x1a342df865511a6 0x131427485810d22 0x1a22399c555031e)) (q (w 0x183414f46898aa6 0x98c473869f0e93 0x87c2c5475d81ae 0xeac2a4821f89f6) (w 0x1dbe3ed840f082a 0x4cc34481210afd 0x1a7c34b85d90f9a 0x13a42b3845d11ce))) (q (q (w 0x1e161a584108f03 0x1e263aa84ff0e9d 0x66e136819b0529 0x1e3e17282eb0d8d) (w 0xeac10fc21f0b0d 0x154c3c04791881a 0x1e561a5849c8f03 0x14a23ccc1bf096d)) (q (w 0xf5c0f087db90fa 0x127a417c25100b6 0xa0429c85ff0cae 0x63c2ab84c50e66) (w 0x10043c2487d89d2 0x2a430a87090f0b 0x21f2469c83f065a 0x1652399c7330a7a)))))) (q (q (q (q (q (w 0x98414f487d8ade 0x247e063842a91ab 0x9bc490c0310521 0x187c1a648e391c6) (w 0x127c24e85ed0322 0x14e42b4844507a6 0x19c434485850a52 0x185430c86530f9a)) (q (w 0x13a42a984c5065a 0x14e42bf4569849e 0x154c32987cd093e 0x248e2b3857e8bdb) (w 0x21ea492c1630ad1 0xa4a493c1a9035e 0x16ba137c26f11c6 0x6b425548e38192))) (q (q (w 0x211a494c49709fe 0xf541c5492b889e 0x13ac290492d87a6 0x164c2b785f4925f) (w 0x1476495851d125a 0xcb2498c1ad1205 0x13642914933849e 0x5e40ed493589ae)) (q (w 0x15c2da493782f6 0x14141c5493980b2 0x24ee294852709d6 0x16d413480c9053d) (w 0x6340d581a70bea 0x24f60f081df0322 0x324135c26b053d 0x24fc49c893c927f)))) (q (q (q (w 0x38c18b82aa9273 0x184249ec26d0562 0x24ea17ac2f503e6 0x184649c892b125a) (w 0x165a49cc1ad0959 0x30c19c493b88aa 0x31c3e949418176 0x250e213842b089a)) (q (w 0x16ca4a2c0c1081d 0x11b421340ab8156 0x2084494494786be 0x13fc254482189fe) (w 0x5433c4949892e 0xa724a5c00b0022 0x18c04a494d8a7a 0x5fc24f494f80d6))) (q (q (w 0x33c471495182f2 0x238e1b286d4819f 0x20324a9c0cb053d 0xf04085480d81c2) (w 0x1a6409a81331276 0x115430586070bae 0x16543ef85c68c0f 0xa7c0ea853d0206)) (q (w 0x103c0548607115a 0x111e22a80cb088e 0x42c34f85d90265 0x11541e983d50a3a) (w 0x181e3ef87d287a7 0x193e32786490c1a 0x13a424e47d38902 0xcec1a0879712ab))))) (q (q (q (q (w 0x25662b3868892af 0x15fa179c60f05e5 0x10044a2460f89ba 0x10044a286ca92b7) (w 0x257e070883692bb 0x10324b0c56b0b05 0x13a449149638696 0x8ac2cb49238aa6)) (q (w 0x58c0ab895c92cb 0x9542d685f692bb 0x17de1b2842684ab 0x189227bc20709ed) (w 0xa4a4b3c34d0b6a 0x127a158c26d0562 0x135c30744db89b6 0x258616d89608c1f))) (q (q (w 0x240a01fc03f0959 0xfa115c22b044e 0xe741a6403d807a 0xe861d084f6807f) (w 0xf6a27bc4970939 0x4d21c2c387070a 0xd9425a42298452 0x136e26b84da92d3)) (q (w 0xd0a450c8a10b01 0x256c35f496b806a 0x25be16d832692db 0x7824b8c01f03b9) (w 0x1b220c8c19100b2 0x6044b5497392b6 0x252e3bc894a92d7 0x164a4bac4530b29)))) (q (q (q (w 0x541a249778ade 0x90412385f292f3 0x2c008867e92f7 0x25ba4bec7a1002a) (w 0x77a4b0c9610fe6 0x69c4bfc32b10de 0x2ec45388f89303 0x109a47cc7e704e2)) (q (w 0x394215498386ce 0x2ec207498586ce 0x262630d8326930f 0xcaa4c5c87d104d) (w 0x15d42c648ff91fe 0x90412384468aeb 0x263e4678596931b 0x1f2430349919262))) (q (q (w 0x264e19586130c0f 0x7724cac5490819 0x125c0d684a11146 0xc0406082b09147) (w 0x265e3ef85948563 0xe742bf80e90939 0x12b24ccc55309e6 0x125c26089310776)) (q (w 0xd3c20843bb835a 0x17de20085f69337 0x10b24cec4fd0b21 0xd941c0499f86ae) (w 0x21dc3e549a18992 0x40a4d2c8ad1347 0x1f2c34f85cd116e 0x21ae435888e934f)))))))) (q (q (q (q (q (q (q (w 0x183419581d51159 0xc7c15441d58c36 0x223e0c181fb0402 0xacc40d8217033d) (w 0x26ae30686629353 0xbac44a49ad853a 0x225c19348958892 0x114c227862c912f)) (q (w 0x26061208980935f 0x26c6229844f0c61 0x26ce28783610975 0x22ca2d8c5b10bc1) (w 0x20b2459c7c90fbe 0x159c44a49b58152 0x1f7c3e249b78aa6 0x11ac236894a9373))) (q (q (w 0x182c2e581029377 0x26fe4b58410937b 0x27060c281810521 0x5a4e1c5a30abd) (w 0x25e24e2c0c10186 0x109a4bcc35f06ce 0x10044a149c788e2 0x1f7c49486ef06ca)) (q (w 0xcac30987c91086 0x16644db86f49393 0x131412789c89397 0x1b8c4b689cb0de6) (w 0x17ca4e4c2b30dca 0x13d41dc83db0c72 0x15fc240826909e6 0x192c14f81350c1e)))) (q (q (q (w 0x1a7430685d90f9a 0x5ec0d3869f0d2e 0x154c2b389a50f8a 0x269a1dcc0cb08aa) (w 0x1b643e2869f03aa 0x32c20084550d96 0x16644b9895b07b7 0x19f2307c9c90566)) (q (w 0x192e3dd80150022 0x1f243ef88e31285 0xcac47f861309fe 0x1b2c36486d7049e) (w 0x1a762008455128a 0x183e4e482b30c1e 0x250e30987c9053d 0x269e3ac89b70ed5))) (q (q (w 0x40a4e5c4490771 0x17640ea8133023e 0xe7424e411f8196 0x16541db85391316) (w 0x47c32c869f1276 0x18e433283850742 0x115416c897b0bea 0x130412382411396)) (q (w 0x19a41db850d03ab 0x1e5c4c685f50902 0x19244e587bd0e4e 0xcac12082e705b2) (w 0x1a7c2ca85331276 0x171c30987c3023e 0xe1622a80cb0c0e 0x269c1c289cb0ef9))))) (q (q (q (q (w 0x21ea1c2c5150b32 0x4240838057031a 0x694099897f03b6 0x64421584bb018e) (w 0x1d8c2ea85e506ca 0x13fc28386130c2e 0x93c47f832b09fa 0x1d9437f8455098a)) (q (w 0x4263ac87690eb6 0xedc286853303a9 0x1204334893b0b2a 0x9044c685f50d3e) (w 0xcac16c82e7023e 0x184c2e386490f86 0x1ee439184550c0e 0x181a08fc0cb0f26))) (q (q (w 0x93c195861308aa 0x7560658401023e 0x92422383d30901 0x32c22a864f0486) (w 0x144c0fa84fa8483 0x1dd421c84bb0b1a 0xf441f088211296 0x109c2158381009a)) (q (w 0xa3433c836700be 0x202c3f3882d0176 0x9043bd84c50802 0x1db43bb86af0ef6) (w 0x169c08481d50e06 0x15641598401070a 0x75630784771392 0xe0a120c4010fcd)))) (q (q (q (w 0xcb21c2c3eb06a2 0xd3c4bc439d8fe6 0x10443eb842b0876 0x9c405d80db014e) (w 0x1a0a053c2410802 0x100412080a712be 0xe02138c7010ece 0xacc13843a180be)) (q (w 0x2ec4e243d383aa 0x19ea286c82d088f 0x93c175867d0b32 0x181c309832b064e) (w 0x113406380db0cf2 0x19ea307c4270856 0x20b231cc679136e 0x18e612086390176))) (q (q (w 0x1926200895f0a1a 0xd140c2888d0735 0x19a64c386658692 0x143430786491016) (w 0x1004120894712be 0x12d411d81c88c1f 0x18c1c248218972 0x17c1fb8380870b)) (q (w 0x262e27f899090f7 0x7560ea860f07a5 0x25cc4d385990211 0x156415986e30802) (w 0xe0441983fa8213 0x25b406083da87a7 0x12642a843db905a 0x12ec14583990872)))))) (q (q (q (q (q (w 0xf7c295882d08e2 0x10ac021804d0702 0xf6c31c8367084e 0x156420084770b32) (w 0x18e634e86be87b7 0x109c1e983c30701 0x1a76271849887a7 0x1a41e9835f0cd1)) (q (w 0x19a6200880b0482 0xd9c215804307a5 0x10041ed85a70cd2 0x2142ac81cf08ee) (w 0xe04015837a810b 0xf6e0d689a487a7 0x19a6372877d0eea 0x2160ea80850211))) (q (q (w 0xcaa084c60f04e1 0x6b43db41d58c26 0x184c3ef88b30f8a 0x934340460f8656) (w 0xacc08480848d03 0xd141c889c6810b 0x261444788f9072e 0x223e120840104da)) (q (w 0x13fc459c45511fd 0x1da43b186e3049e 0x73c23b888f0eb2 0x2142b084cb09a2) (w 0x1ba447c8344911f 0x4244af80e30856 0x100404281cf111e 0x6b446046e98482)))) (q (q (q (w 0x47e08f86f2911f 0x25b608f824f1325 0x1fee3fd898b0ef5 0x10ac22680c712da) (w 0x10424b6c401084e 0xdcc332898d8176 0x25b44c8c35f06ce 0x169c4a2880b0c72)) (q (w 0x158426884bd08ee 0xa6c08482410802 0x18e60d6897e8213 0x113406389930ff5) (w 0x202c4c884270856 0x1ba408486810b4e 0x12f423b84010482 0x216042856109a2))) (q (q (w 0x164a084c9210525 0x202c10f46818fbe 0xdcc4c683448dd3 0x1fee120840106ce) (w 0x18c1a883eb06f9 0x15fc1d1834c9243 0x194c3e68191093a 0x19d433686230bd2)) (q (w 0xb6c29181a90be6 0x224c2b3866f05d2 0x15a412784ff092e 0x1da43b1876b0aa6) (w 0x1d643ad87650dfe 0x1f041ed86f292db 0x4c07343db8f6a 0x1f5c213804f0ff6))))) (q (q (q (q (w 0x93c307404f8802 0x13c226866907b6 0x1344265896d0c92 0x213c195460f897a) (w 0x204c2bf46498ace 0x157c159860e8cd3 0x1b8a307c0850ab6 0x93c27f88b304e2)) (q (w 0xacc3ac87690ec6 0x156c26584d10abe 0x257c33e4813810a 0x93408f80a7109f) (w 0x10ac22680c71326 0x1c9436b87fb084e 0x29e12084010f76 0x23fc06584ff0ddd))) (q (q (w 0x93c027844d1326 0x36c332411f814e 0x251c40587d7084e 0x247a4b6c40112be) (w 0x11ac1cd89930ff6 0x47c4a3896d089a 0x251412080a7049e 0x1b92053c4011016)) (q (w 0x198c4dd860d115a 0x1fec0d68929084e 0x29c382877b0eea 0x29e25e84011016) (w 0x204a08fc9ab0545 0x1344265860f014e 0x2142af855b0566 0x261447c867c810b)))) (q (q (q (w 0x90420087690e4a 0x10041b9840c814f 0x15e410083908c1f 0x235c213843908e2) (w 0x24f44c285510c1e 0xe46120840104da 0x127c48181d10a45 0x197c48fc6711027)) (q (w 0x1a5c34c869b0ca6 0x1b8c22a8591127b 0x13a427f84970ace 0x1d8c3b582710aa6) (w 0x73c23b80a70722 0x10b2053c69d097a 0x15e2138c36701ca 0x20a421c82f704de))) (q (q (w 0x168c053439189ca 0x1584265855f0b3a 0x213a053c0850572 0x73c39283db11f2) (w 0x23521edc2410802 0xe4434f85510c1a 0x1edc38c80cb0f8a 0xe46226869d0dde)) (q (w 0xe42427c5670b21 0x73c027844d1316 0x13e200829b097a 0x154c27484490cd1) (w 0x1a1433d89290ace 0x1434307842b01b6 0x9041ed804f12be 0x157c2ce85a30802))))))) (q (q (q (q (q (q (w 0xae42b084cb097a 0xe4628e8520809f 0x13e042804f014d 0x154c274893d0b25) (w 0x1bd427f84970ace 0x1432042c6f30dde 0x132c042840112be 0x15842d1859d097a)) (q (w 0x53c4ae82b90abe 0xa4a027c04f02ae 0x1052042c0c105f2 0x101400380df12d6) (w 0xacc20788810b6e 0x29e32f8616800f 0xab40d2832b1206 0x1baa1edc2b304da))) (q (q (w 0x19fc45983db01be 0x1c06180bb09fe 0x132c3d1879d049e 0xacc2b084bd09a2) (w 0x1c443d081cf0ebe 0x1e027877102c6 0x103c016854f052d 0x25f2016c0c1025e)) (q (w 0x1014201834706c6 0x69c0ec43638e22 0x766279849b104e 0x186c43d85bb0655) (w 0xd4c34f867f06c6 0x10542ca8405069e 0x103a1edc479081e 0xe0c1a7835306c6)))) (q (q (q (w 0x16c35a83f70702 0x225436880c100aa 0x58c3d285670aa6 0xb21b1c04f0ee2) (w 0x1ad41dc86eb02ce 0x1b4428a81cf049a 0x21ac16a8567112a 0x58c3d28553000e)) (q (w 0x16ba016c04f0ee2 0x17bc4bf81ab0322 0xcac30b85e51302 0x24ac4ba857f03b2) (w 0x1f7c3e685e5127e 0x184c30a86170f92 0x21ac174802d0656 0x3041ed896106c6))) (q (q (w 0x1c3c2b388950da2 0x1c0b1879f0efe 0x13c3d285530ee2 0x14a448b8674805b) (w 0x1fcc19541d988fa 0x13a40ec85670afe 0x1dc40b184c5049e 0x76602787a50aa6)) (q (w 0x7643d184d10059 0xd5c1c0402d809e 0xd8e2cc855a83b3 0x19c4308402d805a) (w 0x18643e487df0bca 0x93c19586130c2e 0x1c3c01687a3098a 0x1dc40b1879f0efe))))) (q (q (q (q (w 0xcaa016c007009e 0x1e741278929014e 0x12f426884cb0f46 0x1dc40b18007005a) (w 0xae42b14007809e 0x1c2d184d1000e 0x29e06586ea805b 0x1b421dcc2b90ac1)) (q (w 0x204a158c4490562 0x132c3ce849709fe 0x1a3c42186550ce2 0xee42bf86870d1a) (w 0x13a42a984c50ace 0x1c158802d0f46 0x16742af42b1809e 0xac41edc7a50773))) (q (q (w 0xac602780070572 0x924335869b0721 0x19bc42186610486 0x13140d684ff1252) (w 0xae43fc439189d2 0x1d7c1c8879d000e 0x1e7c01687a30562 0xb6027870f0efe)) (q (w 0xf6a158c3c50a25 0x13c00382b9005a 0x10043fd8426805b 0xd76020835c8723) (w 0xa821edc0cb0269 0x17bc2d980cf0366 0xecc25444798be6 0x9404843b7876e)))) (q (q (q (w 0x82c0cb40258126 0x82e1728580832f 0x124224dc2cd0af1 0x1476234850d87ba) (w 0x22fa2ddc62f0d2d 0x157a307c4ff0ace 0x1f3434446118b36 0x1e0606b87808cd3)) (q (w 0x21321b7c3c706dd 0x11a3fdc4e90ace 0x16642af4047808a 0x213627f85969027) (w 0x67a45fc035033d 0x12da46ac295114e 0x22a47cc4b50966 0x1052045c0810466))) (q (q (w 0x2ec33348bf917e 0x3b445549178186 0x1340e640ed84da 0x125c2a98954927b) (w 0x25761b2837a92ab 0x236c4b0c2890a41 0x1004206496b89fe 0x486090813292db)) (q (w 0x237a4bac8cf0b25 0x37c156497d81ca 0x12fc24f497f834a 0x10044df4981892e) (w 0x5f414e498b81ba 0x1744086498d82f6 0xd4c20649918be6 0x269e17287329327)))))) (q (q (q (q (q (w 0x10924dbc5a5091d 0xce24dfc45d0b7a 0x10f44c9840f0136 0xc9444e8592887b) (w 0x19dc30a86970d0e 0xcfc13182e50c5e 0x241a44ec5670682 0xcf406b88e708ba)) (q (w 0xd4c20a4907867e 0xfd424649c5817e 0x219a4e4c16f138f 0x12340a285670cee) (w 0xb941318341067e 0x272e1b084b490cf 0x35c19f833d137d 0x540058338937f))) (q (q (w 0x163a1f1c3e3139b 0xcf449c49cf860a 0xc142c549d18682 0xf8e1f683e293a7) (w 0xdfa1f6c0a5081d 0x2fc19c49d586ca 0x1d2432049d78136 0xfb604d83ec8c83)) (q (w 0xa0a3a4c4011325 0x251c08b49d98b7e 0x104440580bf0016 0x10bc3bf83530802) (w 0x1c3208bc3390f1a 0x162c164811913ae 0x1c2c2cd89930a92 0x45c3c142c98672)))) (q (q (q (w 0x132c3c341178592 0xd0419d830c8593 0x45e21e8116861b 0x1962248c3e50921) (w 0x10bc3bf470b8b7e 0x276e1af842a8e1b 0x4924eec42f0efe 0xa4a092c2830ba6)) (q (w 0x98c4a945d38572 0x2786265855a93bf 0x45a4f1c42f0f05 0x2c4092411787da) (w 0x496131855505de 0x1d1c4a0882d0e19 0x1e0c2248157024a 0x49608287970d9a))) (q (q (w 0x49419c89d70fc9 0x7ba0abc75b022e 0xfb60d28189047e 0x1e0c0ab84010e19) (w 0x29405089dc82af 0x55c052899b002a 0x1d6c3c6812513ae 0x2863c18117087a)) (q (w 0xcaa052c943064d 0x132c4194125849a 0x1e341f1415786ca 0x22743c9886707c7) (w 0x16ec3e248678aaa 0xd0419f844d0ace 0x12a24a0c55504c6 0x13fc3e789d7919e))))) (q (q (q (q (w 0x27961a0833d13bb 0x279e3cb855312ad 0xcf427f89d711b5 0x1f124ebc5670682) (w 0x1d1a4f4c6610d36 0x274439882bb1282 0x13442b1844d13d2 0x131c2ad49e98b42)) (q (w 0x16844f4878713d7 0x27b62d0848a93d3 0x1e1a4f4c3e313d2 0xd0419e87f913ba) (w 0x255a4eec7970ace 0x15544f7c6770ca2 0xcfc15c874704c6 0x27c63cb85670682))) (q (q (w 0x14a40a283d10919 0x194c30d866d0656 0x154c27489570cb2 0x1cc412789f38f2e) (w 0x219c3a382bb13eb 0x1e4c4ee89f10eda 0x1e5c21e80a113d2 0x10924eec75b022e)) (q (w 0x119c3bf89f781a6 0x93c195814d0dce 0xaec30d863b0e62 0x1f143a3869f0d32) (w 0xcf44f8876d1282 0x27c62268797067e 0x1f1434b865313cd 0x1e4c4ee844d0f2e)))) (q (q (q (w 0x1d6c050843d13d2 0x15824eec1170f2e 0x131439849e7897a 0x25043a382bb13d3) (w 0x16942ad49f993ce 0x27da4fec76d13f7 0x156a4fbc33f067a 0x27e43c989ff8b42)) (q (w 0xf8c4f649f9897a 0x1cc4262879287c7 0x27744fc82bb07c6 0x28421e81170f2e) (w 0x277425e85610eb6 0x1d1c43389fc87c7 0x277425e89f907c6 0x45c3cb843d0eb6))) (q (q (w 0x21144e840a18142 0x1004213411792ae 0x1264167811a87c7 0x10ec00684cb12be) (w 0x2843c684011306 0xb3e1d584fa8237 0x279221ec4011305 0x175c30544998986)) (q (w 0x22b40a688678266 0x257c37349dd8196 0x11340d6840113ba 0x219e433895293bb) (w 0x25044f6c8b90e8d 0x10f408289dd0e62 0x1e4c26189d6820b 0xaf4398855b0b46))))))))) (q (q (q (q (q (q (q (q (w 0x1134082876d0ac2 0x263c2544105887a 0x25062cc879309fe 0x275e1a0833d0ab6) (w 0x156c2cc84bf0f25 0x25024ebc44d13ae 0x1e5a4a0c341067a 0x1d6c21e810513ae)) (q (w 0x42082c11b0142 0x1841c088330786 0x1e3421d84c50e62 0x260a4ebc79306da) (w 0xdb425c89d70a9a 0x275c0e089e893af 0x101c00849d78f26 0x20cc215842d0786))) (q (q (w 0x2776022804d0702 0x11c24f4c36d0f1a 0x10f4215843b0276 0x12ec2a6850f13fe) (w 0xdb44eb89e90972 0x12ec1e584708277 0x260c070804d0876 0x275e2a6836d0856)) (q (w 0x260c3c9859b13e1 0x275c4ff855b0ac2 0x13446f49d78a9a 0xdb409d89d70972) (w 0x1d6c08d81050f0e 0x13421540a18142 0x12743e38520820b 0x4ee050870c8237)))) (q (q (q (w 0x27dc22880d30b79 0x155444e470d88a2 0x13144f889f293af 0xaec39889e9849e) (w 0x1d1c3c987f913e3 0x1e5c3c9876d13ae 0x1e0c2cd85a10b4a 0x1dfc3ad89e10e1a)) (q (w 0x12f445c40a18142 0x12644f287310e1b 0x159c4eb874713cb 0x16943cb87930eda) (w 0x157a4f9c59b0b42 0x14f44d649f98572 0xcf427f84990962 0x156a24cc1ad0682))) (q (q (w 0x2843c3878313e6 0x126439844b18eb6 0x134426a87930933 0x1d6c05087870962) (w 0x1cc42a981168143 0x12f426884d50f26 0x4ec05041178f2e 0x98c2aa82828143)) (q (w 0x12c6200880a8277 0x123a4f9c5490b15 0x55419349fd82da 0x2032501c2eb1403) (w 0xf9c246480d88ce 0x281e0a68326940b 0x201a504c405081d 0x444e64a0b8802))))) (q (q (q (q (w 0x11a4246478d8f1a 0x1184232878c939b 0x11a4231878c941b 0x28461ee878c941f) (w 0xea420685490b0d 0x100c4254a13874e 0x1dfa425ca130f1a 0x275c3b64a158962)) (q (w 0x16842d287970f26 0x19844a449d78b36 0x277c3c387930c12 0x1b9c25e84cd09a6) (w 0x275c19e84670ab6 0x27dc0698640942f 0x285c15f464184c6 0xc84320877f0abe))) (q (q (w 0x11343ad89d704f6 0x277c02d89bc8c83 0x275c2af82bd0e62 0x1b9c36680b10196) (w 0x5cc0b681710d62 0x124c0a286410eda 0x26f63ad89d70916 0x278425e89d10f0d)) (q (w 0x198440787310ab6 0x113450a89f70c7a 0xba411689908c7b 0x22b41ed813305d6) (w 0x32c0a68a0712de 0x27dc3bf84670dce 0x186c30685d90c76 0x1db43e2869f0d32)))) (q (q (q (w 0x18f42cd85a50f2e 0x43c58707089a 0x1c409640018712 0x1b34358816f025b) (w 0xcac16a82eb04a6 0x166c3cb80a1140e 0x1db40a685a10f26 0x18d4218422d8b4a)) (q (w 0xe263c587070bde 0x8bc1c482e91135 0x22b42c9853704d2 0x1f243ef87cd12a6) (w 0x241c11686130c2a 0x159c2d0879308ee 0x16943b6859b0f2e 0x5a4246422d8eb6))) (q (q (w 0xe263348614845f 0xbac31dc155064e 0x8b4373822f0d9a 0x1e5c3c9876d0ace) (w 0x42cd85a10b4a 0x122c3ad89bd0e8e 0x1d6c4de87470002 0x1d1c15d84988003)) (q (w 0x1db4320848a845b 0x6b4441422f857a 0x183411787310933 0x12f427f84a90cc6) (w 0xd043ad833d0ab6 0xb242af875b045a 0x13442ad422d8ab6 0x8b61168793045f)))))) (q (q (q (q (q (w 0x1dfc4838a0f0dcd 0x27943c9463d941a 0x27d2320c7970ace 0x1582334c4bd099a) (w 0x1e5c31e866913e2 0x1d1c32087870f26 0x16842d2876d13ae 0x8b42cd875b0002)) (q (w 0x45e08b82c88003 0x15842d289e90ed9 0xfcc3c981170ab6 0x45e2bd80010eb6) (w 0x28450883931095 0x45c3cb859b0002 0x118c4df86e68143 0x28341e1877f0f1a))) (q (q (w 0x286000875b0142 0x168408bc4d30ab5 0x227410f8796845b 0x27ba164c5570f26) (w 0x155c16485650ae6 0x1db4131855b097a 0xcfc15d82bd0e8e 0x1d6c11687930682)) (q (w 0xb262af80a10e62 0x1e1c31ec4cd0ac1 0x275c3a386410576 0x1d6c11682c90b36) (w 0x450880a10e62 0xc32000c00107ce 0x10bc01640a18aae 0x1d1c00087830593)))) (q (q (q (w 0x274432e86530142 0x135426587310f0e 0x278a050c4bd0eb6 0x2842ad430d8002) (w 0x190617282808143 0x19dc32884c512ad 0x1d1c2b382630aaa 0xcfc15e82b90e62)) (q (w 0x19a62bd875b0682 0x12e2027c04f0e61 0x132c1b2882113ba 0x13342ab89ec8d63) (w 0x93c28c8731093a 0x209428d83410676 0x13f425d81a502c6 0x1834328869f0b2e))) (q (q (w 0x31c226829f0c0e 0x201c2fb83650996 0x100413180010f06 0x16743b6830d0efe) (w 0xa7a366c75b0142 0x11343068429018e 0x12fc4a489410cc6 0x1b343c38401067a)) (q (w 0x1dfc3ad82630142 0x26d44ec433d861a 0x158425e89568d9b 0x159c33b86510cd2) (w 0x169c3cb8341067e 0x419e87970aaa 0x1d6c13180a10a2a 0xcf626a88b88143))))) (q (q (q (q (w 0x60008783009e 0x2843a3830d0efe 0x15543668632809f 0x1db43cb856705ca) (w 0x98c2ad85a30b32 0xd0419f80010e8e 0x13c3c984d10eb6 0x4186877e8003)) (q (w 0x13e03880948003 0x6940f640a187e2 0xcfe1b08380861b 0x10a21a0c15d064d) (w 0x13442b043f1880e 0x1b362a782aa8cd3 0x144a373c2e5064d 0x30414a475b846e))) (q (q (w 0xa7a3b6c26d0566 0xbf42ba47878a6e 0xb2c08c42fd840a 0xf741f380108233) (w 0x1eec005864a8597 0x27414582788aeb 0xc401381ea8517 0x7ae39082828063)) (q (w 0x192e2b382ef10c5 0x24da390c54d1015 0x13143c5c29d0c06 0x5ec2d08723049e) (w 0xb24389478d82fa 0xae4381878d1097 0xaec37b82b30dfe 0x1c8c127878a8f1b)))) (q (q (q (w 0x5ec25e84d10f17 0x1e342ad886382fa 0xacc37f82b90e06 0x19023c6c2bb0dee) (w 0x1c5a320c17902fa 0x1554320489b8996 0xcac43789368c83 0x147c240486f849e)) (q (w 0x184c3ef88d08a3f 0x2384391489d8a66 0x250615983b8920f 0x85c14980990c8d) (w 0xaa40dd82fb12af 0x1c740bb88ab01da 0x66a076c2b304da 0x13540f840318062))) (q (q (w 0x1844389419b8086 0x374387842f0377 0xacc018819b0c8e 0xb54480889a8063) (w 0x1c8c0a984551352 0x158430888130e26 0x1b6c01886f70566 0xc6c11c82350e06)) (q (w 0xacc0fa831511fa 0x66c0f485608063 0xa44190831f04de 0x26432380df054e) (w 0x85c159826d0526 0x5dc38e803105f6 0x66c4a087028337 0x1a7416689128337))))))) (q (q (q (q (q (q (w 0x6f40df82050c8e 0x9b438e81770332 0xacc16481ba8333 0x66c15681990dee) (w 0xbec14982170522 0x9b40bb871d0062 0x30c32340318566 0x212a0ddc0990337)) (q (w 0xc407686f70b36 0x191a018c2b30abe 0x1b6c36080df017a 0x3b604c814d02aa) (w 0xc9c30987df11cd 0x1b0417580ed037b 0x1b6c01887270182 0x66c072870f01be))) (q (q (w 0x3944c540ed8132 0x5ec2d089068337 0x7a62178712837f 0x1c3c2658717037e) (w 0x66e2af85610336 0x134437b89250e45 0x8e638d870709aa 0x1c9c14982d50335)) (q (w 0xacc01880ed1102 0x66c44040ed84da 0xacc018872705aa 0x1344ab804d0376) (w 0x1c4a0cdc2b304da 0x394387842f1236 0x85c14980990c8e 0x66c154831505ee)))) (q (q (q (w 0xacc136871d02ee 0x1c4a076c0ed0e06 0x158411c855f037e 0x30c32381c70e2e) (w 0xbe438182ff0176 0x1c740bb82d505ee 0xab447e80310e4e 0x3b445582b304da)) (q (w 0x134443787228337 0x86448841bb897a 0x2dc102820f0c8e 0x1b6c36086a50632) (w 0x5140a6815502be 0x1bda0bbc71d02ee 0x5dc2b081e30376 0xa4c10b8291055a))) (q (q (w 0xacc47e826d0336 0x111a0bbc0ed1156 0x15fc38b8449038e 0x195c3ef868f11b6) (w 0x131422a89510ca2 0x1694391871309d2 0xab40cc86f70b46 0xc5c36d8293042e)) (q (w 0x5dc38185530ace 0xa4407688fd1156 0x1c9c159826d0336 0xc6159855f0062) (w 0x127a076c2b30abd 0x1344391417789d2 0x66e27f84aa8333 0xe0a0ddc9850c8d))))) (q (q (q (q (w 0x5fc0bc853511ee 0x12ac27f8198837f 0x66625e817f02f6 0x17da0f1c54f0529) (w 0x166c2ad4239889a 0x27e4431870284df 0xc437f826f0b36 0xbde06982a0854f)) (q (w 0x9bc15384d50ded 0x1a18fc1e9054f 0x1bdc18f855f0572 0x1e1538713101e) (w 0xc7e19588151319 0xc7a29ac59d000d 0x1664391824f02c6 0x14d4381870d0dee))) (q (q (w 0xa9c38980310dfe 0x1e2c38142a7800e 0x5f40bd859d0b32 0x1c01886ff063f) (w 0x263c2554007854e 0x1c19e86f68063 0xa9e15d863c800f 0x66229ac8770b25)) (q (w 0x13a424f86511086 0x134438b87230aa6 0x1c9c0bf81790996 0xbda003c4bd000e) (w 0x66a0ccc17d02f6 0x16420cdc17f02f6 0x158236dc56708a2 0x270a003c0070f1a)))) (q (q (q (w 0x13a44a847078572 0x1c32086fa8e1b 0x1bec2aa870c8e37 0x23dc208470d800e) (w 0x1bec2aa817f02f2 0x168c2ad471d800e 0x12f426287230f17 0x203e15e85608f1b)) (q (w 0x1c7425e878d0dee 0x1c6c38182850152 0x5e40be862f07fa 0x1c37d855502fe) (w 0x12e21fec653106a 0x1c6a38ec1c106d2 0x159c1fe471b906a 0xfdc26881be87fb))) (q (q (w 0x93c02a86a50e46 0x5ec49b81dd049a 0x17fc32b85e302f2 0x17e40bf817d0cee) (w 0x1bec2aa86410ace 0x145c39141bf800e 0x156c38985910b42 0x6fc25e842f0832)) (q (w 0x5f42b386770b02 0xb9434b855502fe 0x19042df86910bf2 0x1bdc00386fb07fa) (w 0x6fe15a8703056e 0x5ec0df82f70dfd 0x6fe1fe860502fa 0x6fc2b042f78cd2)))))) (q (q (q (q (q (w 0x132c0cd8716837f 0x197417b8723037e 0x12f40df419b87fa 0xadc2b0419b8336) (w 0xbde16a8840837f 0x8861d6822109f5 0x7a40cd826f0e4d 0xeb605488c683d3)) (q (w 0x21e441a85330509 0x5f40bd829d0c0a 0xff600386fb02f2 0x178a28bc5bf0cc5) (w 0x1dbc44580a9100a 0x5e40be817b0e46 0x134400386fb0aae 0x1c9c21787130b36))) (q (q (w 0x7a2320c1e90336 0xbdc140466989aa 0xad41dc4677893e 0x1bdc32087030d4b) (w 0x19060cd87270cd2 0x181441a86530ced 0x5e40be85570332 0xc7c00386fb02fe)) (q (w 0x190437f86690dee 0x7a425e819b0e4e 0x66612b88d882ff 0x6ea0cdc3c30925) (w 0x1b0441689930172 0x159c23f88750dfe 0x1c9c389855505ca 0x5f40bd85990b42)))) (q (q (q (w 0x5fc387840102f2 0x6ee11780070df6 0x8ba0f4c0a90821 0x6ec381831f8b46) (w 0x5fc4da870e8377 0x10442ab82848823 0x1c37d817902fa 0x260428c89308823)) (q (w 0x132c37f87170aae 0x16741dc855b056a 0x1c0c00386fb02f2 0x5e60dd8723049e) (w 0x24dc0bc870d0e4d 0x17e442181bb0e46 0x10442ff86570bce 0x5e60dd8723098a))) (q (q (w 0xff4323844d0879 0x20b44c980a90172 0x58c43482e30d82 0x1c6c393859b0e26) (w 0x5f40bd88830c0a 0x156c20080070df6 0xaf438181bf0dfe 0x1bdc0bf870f0ac2)) (q (w 0x5e437b84d502f2 0x18241ab88ee800f 0x5ee20087e482f3 0x5f62df82d50501) (w 0x5fe232835f084d 0x24a20ddc8cf11b5 0x12fc4a443fd8986 0x11fe2ab86ce8823))))) (q (q (q (q (w 0x192a1edc14d07b5 0x57444a46418aaa 0x192e1cf89988c8f 0x1aca334c1531165) (w 0x154c45046778aae 0x1b0626088a28d67 0x97612e81f504bd 0x97e237839308e5)) (q (w 0x2292237c4c11261 0x155c25044738132 0x2aa367c497031e 0x20c2055c007015e) (w 0x220a057c0c10fb2 0x76a37bc1ad0c1a 0x6b4260822b0b62 0xf404b85b28457))) (q (q (w 0xa1425082a10042 0x178441a86530f92 0x413185570bc6 0x13040c784970536) (w 0xd32010c007035a 0x128424f801d074a 0x840ee86f70cb2 0x13042ab85f30c46)) (q (w 0x98c1158497035a 0x1c23784d9031e 0x15c41ff86328043 0x18c4310834c807b) (w 0xf44b34097874a 0xe941038021012e 0x1bdc32c84a1093e 0xeec14d80010aae)))) (q (q (q (w 0xec0ed846f09b2 0x6b426084ad03ba 0xa1201dc007092e 0x15c0ee403d832a) (w 0xadc2ae4097835e 0x8ae1d5858e835f 0x8ba1d5c42f0ee1 0xfd424943bb8b32)) (q (w 0x6be26981ae87ff 0x155c142870b0941 0x15c6161829c8abb 0x1baa2d8c89f0955) (w 0x21c2310c45508a2 0x66c247463184c6 0x18ce32986768337 0x1bde13189430649))) (q (q (w 0x209a044c0890901 0x128424f83a509da 0xd9442a46fb800e 0x35e06b82a28dff) (w 0x1c0e2b684570b21 0x1c22b845b104d 0x1a4430d83248e1b 0x104e2a684128e1f)) (q (w 0x2392085c0070215 0x1c4934713800e 0x16a600385a88e2f 0x16d2001c0070005) (w 0x1c2d745b5800e 0x16ce00385b28b5f 0x17d22f9c0070be5 0x1c2f745f5800e)))))))) (q (q (q (q (q (q (q (w 0x16b600385ac8bdf 0x7ca2f5c0070bd5 0x1c41341f3800e 0x1c8e003897a8e37) (w 0xbd212ac00704a9 0x1c06742f5800e 0x11e60038478819f 0x1cd2003c00703d5)) (q (w 0xd4c1bf41eb885e 0x22c40a9885c8e4f 0x1e3622a85950a66 0x8c42e7819303e5) (w 0x3cc0998135021a 0x54c22a80ad0162 0x16cc2f941f389b2 0x184c2ea81f28463))) (q (q (w 0x24ac2cb8153064e 0x1e3422a85950ade 0x14cc458815310b6 0x6fa0f9c4550b2a) (w 0xa9425d45cf899a 0x1cd22eaca0b06ca 0x17543fc478d831e 0x262434f45d58996)) (q (w 0x54e0a981f3100b 0x125c27f84bf0061 0x1742d485c28063 0x17bc2ef81b480bb) (w 0x2c008868a836b 0x12aa0f9c7ab002a 0x183442182a10a82 0x142c29a88828b87)))) (q (q (q (w 0x37421448278362 0x63c14244098812 0x21062a585869063 0xc3e0fa81fd061d) (w 0xd4c20a802706f9 0x98c069829e86fb 0x137c27285889097 0x12dc02884b48b13)) (q (w 0x164a42ac4e309c2 0x6b445648638e26 0x21c62b387ce90df 0x12ba43ac4ff0ff5) (w 0x13942c344af933e 0x13c438d489589be 0x17843e4849889e3 0xaa449e82aa9137))) (q (q (w 0x13a4228860e913f 0x168c2d287bb03e6 0xe3e1cc8395071e 0x1efa1cac89b03b5) (w 0x26c1a243998b1a 0x13843cc40338066 0xb941cc479989c6 0xe6616a84df09ca)) (q (w 0x10a226fc14d0655 0xb842fa48499092 0x200c19248a185ae 0x21d625f88749007) (w 0x13040d6818f0729 0x9941338716872b 0x20f641e87c49147 0x186c452c1630655))))) (q (q (q (q (w 0x1c5e38b81da9167 0x1c6a082c0510209 0x196c48148d98a06 0x21540e4465b9112) (w 0x211401041c9896e 0x72242ac18f1302 0x72627181ff09c2 0x1ccc17682dd10a9)) (q (w 0x1ecc0ffc55509d2 0xaf43a9873d0392 0x212a42ac7670572 0x10bc3d5485190a2) (w 0x1eec15a88549113 0x156c2ce87bf0b46 0x166c44448558ac2 0xb439e48898ab6))) (q (q (w 0x22242cd87ab0576 0x103a472c55b0ac2 0x7a2101c2030516 0x1cf4322883f06a6) (w 0x257c10182b70bf6 0x15440b185990f76 0x139444487a10802 0x54c378856109c6)) (q (w 0x1d4c42a87790732 0x156c2cd87ab11ca 0x159c172868883d3 0xe6643886970f9a) (w 0x12dc3b381a51105 0x138627184e10f32 0x158415d82c90e79 0x1cf40c7885a8c8b)))) (q (q (q (w 0x15441308203056e 0xb9421787a10802 0x13942a986450ea6 0x1de40b187bf0ac2) (w 0x80e42a81e909c6 0x1cf43d9824f10e9 0x1de415982bb0392 0x15840f487bf10aa)) (q (w 0x80c3d585a10f76 0xe643d941c98ab6 0x1cf4348860d09c2 0x1d4c17287330d12) (w 0x159c42a87790392 0x16843dd81e90f7e 0x7262ad82030f56 0x74425541e98996))) (q (q (w 0x1cf4329865f1302 0x1b6c26a86970d32 0x154c0e484bd071e 0x1eec27f84e9092e) (w 0x195448f42038b46 0x1a1c346868f1086 0x1f7c438438f892e 0x63c4c084e18ca2)) (q (w 0x135439e802d0ea6 0x168c3dd84e90406 0x7240f487b30abe 0x80e1dc87bf0aa6) (w 0x1eaa271c4d50e79 0x722101c20311ba 0x26bc43c44e591da 0x1f3a322c2dd0be6)))))) (q (q (q (q (q (w 0x1e662b386610d36 0x23fa271c4e30391 0x6940718849089a 0x1bc41ca865b0ece) (w 0x58c01686690ea6 0x93c25e84ff082e 0x1394101877909c6 0x1e840e484cb0f66)) (q (w 0x13ac38d46f1885e 0x132c3d947a189da 0x21563cc84108f77 0x1efc0f488750f65) (w 0x1de4272824f0c22 0x1bc43d584e30406 0x138e1d6847e8407 0x72410185591129))) (q (q (w 0x1eae15987668de3 0x216e0c785570501 0x16223ddc7bb0391 0xff43df866302fa) (w 0x98c0e4855903fe 0x1cf40c782b50ece 0xae43a98557057a 0x5f627287bb0406)) (q (w 0xaec3d983990ea5 0x139410181c9099a 0x1bc43df817d0ef2 0x162638786888393) (w 0x269c1fe87ab0ea5 0x1de427282030f32 0x1cf437887bf02fa 0x5f60f487b30392)))) (q (q (q (w 0x72643888110649 0x155424b818f02ed 0x12840cb849c82ef 0x7a61328280832f) (w 0x80e22985090b21 0x101413a80d9021d 0x15ac16e8580821f 0x142607188c489cb)) (q (w 0xc92378c56711b5 0x58c373470f8496 0x6dc2f585dc8dcf 0x177629c84aa836f) (w 0x7ba39ec1ab0b65 0x6342f947538346 0xed4293418d8c5a 0x13d42c043b5877e))) (q (q (w 0x78411381b8877f 0x16c0f041b983ba 0x16342b285908a4f 0x15ae2b585808c5b) (w 0x9fa3b3c24f03bd 0x9fa3bcc18f05c6 0xefa3d5c2e10326 0x74448143bf85d2)) (q (w 0x1ece1f3857483a3 0x15aa3ddc1c70d15 0x71c25c456b85b6 0xc540c182048f7f) (w 0x5f415582ad0626 0xc4e00d89708557 0xc5600d801f03c1 0x22260c582e104fd))))) (q (q (q (q (w 0x225612482430bdd 0x1c5e17082d70e2d 0x14a20f4c2dd03d1 0xe96496838b074a) (w 0x81206ac0d504d5 0x5f417c420582fa 0x83e0be820e84d7 0x16da17cc17d05f5)) (q (w 0x5f400542fb82fa 0x460be80108017 0x21200ac17d0029 0x5f44bc408582fa) (w 0x1ac60be86b08b6f 0xbf2165c17d0595 0x2c34a417d82fa 0x2316127852885fb))) (q (q (w 0x1a0a179c5ad05e5 0x19ea472c00b002a 0xb2c00588ed802a 0x1a12477c3e707ba) (w 0x23de00580150022 0xbf600a801105f9 0x240600580150ccd 0x1612483c497093d)) (q (w 0x14f4140458585ca 0x2c00888ec9227 0xb5c17085f291db 0x249617586c4923f) (w 0xa52493c15f0d41 0x1282494c1850302 0x13a4251492d892e 0x5a40b886e4926f)))) (q (q (q (w 0x25060b686e2927b 0x8124a1c9c70d51 0x5a4a4c31b0632 0x254600580150022) (w 0x255e17081930501 0x2392480c0111201 0x25043b048e58022 0x36406f868a9283)) (q (w 0x25c6283859292cf 0x253c04a82190345 0x11a417e497983de 0x14b40f7497b88c6) (w 0x19c1fa89788a5b 0x5e06c801692f3 0x9b445382ab05f5 0x6be2d081ae8557))) (q (q (w 0xbe614982f905fd 0x1a2217fc59b0b15 0x16842b147e98fd2 0x186c33a498989a6) (w 0x262e302829e8ceb 0xc3611f81890619 0x15bc13485bb12ed 0x16ee4d589028adf)) (q (w 0x263628181b10955 0x1bea277c4ef09e1 0x25d448144f18a72 0x36406f867a931f) (w 0x2666129832a9323 0x23e2090c1230241 0x210c01d4123933a 0x127c32c86510bd2))))))) (q (q (q (q (q (q (w 0x26761318497031e 0x6e40f085df1129 0x23ac4bd89b68373 0x1d0a2efc16d0b3a) (w 0x19da4cfc2b9056a 0x81217bc27f05ee 0x205c3aa42d385a6 0x141427846778e9a)) (q (w 0x21f42cb85950a0e 0x26a602684b889e3 0x252415781c305a5 0xb4e28789ca8387) (w 0x22c2287c4c1120d 0x21a419389079022 0x26f62b9858c936f 0x48a2c8c7df0b21))) (q (q (w 0x148a4dfc5470aca 0x23a44c049cb8cda 0xf74234848a91d3 0x222c301888293a3) (w 0x23ac4bd4603834e 0xea410f49d7891e 0x91448f43a98b0e 0x236628088d88b0f)) (q (w 0x1c5a0c5c18b0501 0x55441f427d84fa 0x241e483885c8e2f 0x276613188030505) (w 0x1b3a4d9c4c91365 0x5a446146cf8982 0xb4e26482d29187 0xb4201ec5570079)))) (q (q (q (w 0x12fc0bb42d18aaa 0x255e2ab895682ef 0x82a49bc553126d 0x15542c2420b8aaa) (w 0x22ee2a988ba8b0b 0x1e82277c4d709dd 0x136446c47a189ae 0xbee49482fa91b3)) (q (w 0xbe232dc4c10cb5 0x13044ce42f99252 0x23a625f88e8933b 0xe3a01dc18f0075) (w 0x5bc4bc438f8986 0xcee19d83a492f3 0x9f21d2c4db0df5 0x153c207427d862a))) (q (q (w 0xc2c0608293062b 0x26762ab899c8df7 0x278219dc9350675 0xf9448049358b36) (w 0x210c2f3803a87cb 0x278e15a861093bb 0xc9a4f2c4ff11d1 0x10842084907920e)) (q (w 0x1a64306865f0fba 0x26ac3ee44218d3e 0x213420e841f0952 0x125c27f84bf0842) (w 0x6b408f83fc8843 0x222c39e891e823f 0x141c47f473d8c06 0x26ae2cc89ea9117))))) (q (q (q (q (w 0x123a4f4c4fb02f9 0xf744e649ed88c6 0x540058348939b 0x194c17b49ef8022) (w 0x17ca17bc18f106a 0x222e16b82e11116 0x1eac13f8195000d 0x161c44540078aae)) (q (w 0x18ce41a86328f57 0xcac1c5861509d6 0x16d43d5845708b6 0x93c3d487830b66) (w 0x272a2dac83f098a 0x1eb23d5c4c50c66 0x25c4386488b84de 0x13ac29e82650b2a))) (q (q (w 0x18cc3ef8889050a 0x7842f185e1106a 0x272e127832a9113 0x272a4f8c573043d) (w 0x99c14288350c2a 0x155c02b80590b6a 0x15244b14057831e 0x139c2a0858d0942)) (q (w 0x20d43298633050a 0xb5402b81e10bc6 0x63c2ab824f107e 0x4044444057898a) (w 0x166c3d4878300ae 0x93c2ab818f098a 0x10bc4d5888b0ab6 0x24d439b40578996)))) (q (q (q (w 0x15c49a874c8b6b 0x282202bc42f0b6a 0xad42af45b58172 0x258e3f789e09113) (w 0x15e02b857b085e 0x161e19385870655 0x27d603580bf025d 0x264c4fbc0c5081d)) (q (w 0x28262b984030bf6 0x812506c21b0345 0x173c02b4235846a 0x283c2178760941f) (w 0x281c44e8906941f 0x1d4e0fa8752913b 0x1334137475b8eb6 0x210202bc057141e))) (q (q (w 0x152e2a5854f0f22 0xb6616c82e70be5 0x13ea173c0b90d29 0x8140be8111025a) (w 0x4aa088c25904ae 0x4440f7412b8172 0x7040f7825b099a 0x6244fa812b0d16)) (q (w 0x1c54141828505aa 0x1a7c2ca4111899a 0x155c088412d8c1a 0x1adc36980670223) (w 0x98c0a2815f02aa 0x13342ad87ef0b36 0x59c088417d8af6 0x15412986d30d6e)))))) (q (q (q (q (q (w 0x2144081832b05c6 0x26ac445826302fa 0x182c2e58605106a 0x166c3ee87c90c26) (w 0x15ec266855b0fde 0x171403e411181a6 0x259401c83c1010e 0x40c19585870b2e)) (q (w 0x1bb40a6845d026a 0x175c309869f0222 0x182c3e4860d0b96 0x166c3f787a90fba) (w 0x13344d5855b1116 0x10bc02b80d30af6 0x446217874c810f 0x21c266817d84de))) (q (q (w 0x95e2ab8830810f 0x15c14d82bf0ff1 0x16744f04057810e 0x1b2a02bc057010f) (w 0x2a43b74259927a 0x161e20181128783 0xd123c8c59b0edd 0xd3c20284030736)) (q (w 0x103c1b0836906a6 0x20c626583810706 0x12e40238183068d 0xac1ba854d080a) (w 0x132c418840f082a 0xd4c3dd84b89063 0x20c420a854d06e2 0x27842da840f0ab2)))) (q (q (q (w 0x1e443fc87610da6 0x2c405489ab085e 0x70434547bb80ae 0xafc1a983710972) (w 0x167420a88310a9a 0x27842ac85b5081e 0x10bc3c887f90da6 0x2c43dd829b1356)) (q (w 0x1e421b8c0570152 0x2a41b881111356 0x69c441405780ae 0x93c12986a886e3) (w 0x1564485873e8ab3 0x210603f808c8f77 0xe9e1d383c50021 0x9fa445c3430819))) (q (q (w 0x216a1d6c709075a 0x100c20748039006 0x283e273899c92cb 0x103205ac0b50079) (w 0xc4c12b4a118806 0x143c32c85e90b7e 0x155c260818f133a 0x2072189c1ad04c6)) (q (w 0x11fa4cec58b0662 0x1c2c13f4a158696 0x28660228380942f 0x11d250dc3df0701) (w 0x122a50ec48b02da 0x2640624a1f87ba 0x288e1f3848a9443 0x20023ffc7ff1095))))) (q (q (q (q (w 0xe6c1a34801857a 0x87c1bb8994944b 0x162a10fc8eb0926 0x270437e4377932a) (w 0x27060aa86d2932b 0x140628083590fe1 0x1c0a513c1c70975 0xf8419f470389fe)) (q (w 0x14fc21184a8867f 0x14fe00583468847 0x1bca055c0ab05b1 0x213216cc57513a2) (w 0x210c3ef8411083a 0x16ce05985b29453 0x4a2515c2510a4d 0xf0417b41298806))) (q (q (w 0x1534267871c8783 0x13c642384f08e3b 0x13ea2d5c7090b55 0x133c25c47098456) (w 0xb9444b44cf86ca 0x28b64c9864c908f 0x28be204840104e2 0x4400580150c99)) (q (w 0x1b3636684289463 0x2126424844d0b2d 0x1e7a519c2b511b9 0x28c2517c765145e) (w 0x5344234a318962 0x11942308a30908f 0x164a517c79f145e 0x1cea26ec4d909ba)))) (q (q (q (w 0x28c63d4802d123a 0x1376330869b09b9 0x136426e89e70fe1 0x13761b287b106ae) (w 0x63c3f8884509b5 0x1cec26c85570982 0x1ec41ab84dd056e 0x261451644dd86ca)) (q (w 0x1d4420084dd11ae 0x1d943cf8a2f1462 0x279e26584b489bb 0x28b63d785a10f81) (w 0x263a517c4630919 0x1314251498f8362 0x15cc1f983a88947 0x19d429243a98916))) (q (q (w 0x6140c385508a4b 0x57c0a686a28ceb 0x1b940a586ae9463 0x11841d4414b9462) (w 0x28de32984f6946b 0x9c420483d3068d 0x11941ee835f02fe 0x1026232850c84e3)) (q (w 0x165a286c34312d9 0xd0a51cc4530a0a 0x1e1a51dc0e501ba 0x20564358327102a) (w 0x28f617482db0e19 0x194c32f81d1093d 0x13fc30786970d32 0x13a42a984970de2)))))))))) (q (q (w 0x62e176818a83a3 0x1c6a51fc54f1335 0x14a40ed839f0412 0x112c12782f28413) (w 0x82610482490e36 0x24ba124c5670b11 0x265c30942f387aa 0x54a2c4c533073f)) (w 0xb940a9492f85c6 0x236646c8520932f 0xe4c24f0391 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(3,6247244621162717361810113422327814),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,55314223014629288371585052),(16,108202661146027513818218537),(18,7674638256168252850309),(22,99512312578089),(24,62129319952422),(25,7342691439533838475398),(29,886454532439260765690788126724),(30,1387137825643855877),(31,178126320082948),(35,1044962122310688903),(39,62871706577752443885592712),(43,139103724535895),(46,19948751844240868136501252),(66,6789217068525882196125),(67,16980435137),(68,871539107576435612249766371343),(69,52896666541324006669254792),(75,10920940922624901677063),(80,72845344589573134576918664),(82,2398346975799809409046),(83,963857187447693335),(85,262463238002875734110222065670),(87,140754468380829),(90,1387137825643929605),(103,1787965339640979460),(106,170430141227027),(107,1396163716931960863),(116,3121509),(117,117659959279767),(118,17181368501),(130,118211594215559),(132,846777897163571333),(133,2150128559605231334346751075393563),(135,100615985537171),(136,123157382619188),(137,9224371956382669463709),(139,17181843625),(140,981889732597473426),(141,287236245327382479207821606980),(143,508963386433019926),(144,86441664509200145917911062),(145,115460976102903054340989022),(146,1441187617638187025),(148,63776740654430338742894732),(149,846764701547470995),(150,20871856222),(157,11363757332347545362452),(165,105563720646689),(169,436884902009806879),(171,127008023093384),(173,106389051217826614903808017),(187,13134644792563941679145),(188,11474771087354705494054),(189,14429618309),(190,1139538261153865780),(191,123709488251087),(197,93091900318791571029205033),(198,2150158270771006118241827568295973),(200,1333122667527872517),(203,7221260810945623465987490567225348),(204,62870599741582824055120008),(205,140752589545632),(206,828761848849604741),(207,94569275629700),(208,1013428127752904902),(209,98967590576260),(215,132506252140713),(218,262460819745340580137078677510),(219,262474118076930293647676858374),(220,402913099930024543022337191212044221743110),(221,1616859344019447902),(222,4612077867333123833887),(223,15570755753),(225,41543060570417834259477853543242899606),(228,4612194981814492168233),(229,1035927981531660455),(230,1035923583082487942),(232,4612194982366798397481),(234,226503757791264),(236,127557308579911),(241,950360688592978068),(242,833265998501306502),(244,11363757363134139375652),(245,117659019255848),(249,1008926177124515936),(255,4612194981813821022249),(257,1720442134777831503),(258,102266259734690),(260,151401284216792688476297906895075069250098641091085941395106897958),(261,14020088513050138124341),(263,105015844151461),(267,103366375415941),(271,9445872508402048704672),(272,16108069005),(276,86441664311034065799340054),(277,1153060606586691772),(278,16175079593),(279,2097393),(280,262463237744553761983627837444),(282,860289795288826018),(284,15503908959),(288,14429888645),(292,563012080190849072),(298,277330607695589446404865884176),(299,1387137825644027924),(300,8301899612812734611484),(302,1080969475564830864),(303,123160269340830),(309,851279847053607069),(311,16980443361),(312,8560302678328783331490),(316,837769598330101906),(318,3300654586388159899676609725969095097753706514),(319,1387141674136010772),(324,3137905),(325,837771247731761301),(332,855785096552554646),(339,15503630505),(341,6789226077373598974100),(344,131957436063918),(356,12147499049),(357,123709689569415),(359,131957301747884),(360,14020088513050473570349),(361,132506655146191),(364,77380107905921424382885918),(371,6641535013599545688116),(377,13577312605488242499661),(378,307041168527758110209454997532),(379,126039962567258714640031764),(380,475426708082689692630238068884),(381,7084378487253365866644),(382,981897982156111924),(383,139104999973052),(388,11363716799950899028004),(390,8560118005444689322021),(391,864795044384989340),(393,486445388296265769),(394,1466516),(398,549703412597448901392638066830),(399,1974465),(412,80273342496835),(413,8276134276314787336632057165553712),(414,1482921),(415,1044962121035686024),(416,1441205211435073565),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(422,178125984538628),(430,1468220762757849127),(433,16980517096),(439,1035950524204638342),(440,1396146124611772457),(443,140754468503740),(446,13960265861),(450,127557107327109),(452,1445724208050872380),(453,15053020595190753755202),(455,115154464471885767787733033),(456,1049460773397897378),(458,463901001746087977),(459,986377388634980484),(460,563012082741026869),(461,119860593524899),(462,1715907196182986784),(463,21542944862),(464,1044949476047986823),(466,484581366593525059614816008997171622166564),(467,1076480171736342663),(468,1153060607929073883),(469,117660629868608),(470,126041880357581846699384868),(474,13577312602189103489072),(475,13208337187768711651407),(476,16980123832),(477,2072817),(479,14020088513050674995245),(480,126039962567333484853370921),(484,131957435981998),(489,127557309087877),(493,10551960984264655495182),(497,14899929286),(498,68010121075103512023670824),(502,8560050433308336906277),(504,122060489285782),(510,1612350795918270505),(511,140752589160593),(516,1153045214095073440),(520,196820165517382),(521,15235317908),(528,508963388580618293),(529,108202919607636519708975187),(542,14899929223),(547,99515802632220),(567,1612349146650828841),(569,118210788761747),(572,421967749342159459622661963987299036446724),(575,13134568226420125245481),(584,9445746397715132317841),(588,1396172513025105961),(589,138555311210687),(593,107598678099293233249329188),(599,886432171444096440866301599782),(600,1761485),(601,127006949040225),(615,1040455773166313638),(621,1603345246199808036),(622,7181353014),(623,175926222913567),(624,196271215091815),(625,13134568226419118514197),(626,14020088509751603191861),(631,309519165997544756919495245870),(632,7748761916965927503127224007540772),(635,13134604257418583793732),(636,138554573168844),(637,131957301805228),(640,13208377720715449393231),(644,123709488029855),(646,968362990125498500),(647,13134604257418516176932),(649,131957436039342),(651,2941237),(654,1153045213557817503),(655,871543943833138935718927015968),(658,11843318662559812943920),(659,10920940892388331913233),(662,636374026791905837972515487880),(664,8892402627796626415665),(666,20871856238),(669,25636356179),(671,65894242622850079749456006),(674,15643388477438490722354),(677,140754468864179),(684,756683909819277361),(686,31435687178092720689545236),(692,2535581006945450484346819956776992),(693,14020088509751603241019),(695,4280140074941199900727),(696,1396149423549374502),(698,1080983771162443888),(699,1017933926403367090),(700,138555311210682),(706,14020088505352482988085),(707,1126021967331451037),(708,21542903902),(712,227057339318366),(724,1751936540138848260),(725,257512082308639520575151480864),(726,1751958533056086060),(727,1787965337157812228),(728,108210298332288151586267174),(729,14942159966418610831366),(730,1286291),(731,8043748802220791185540),(732,126035128903311657187844116),(733,1400679964231917606),(734,188572552847382),(735,3547445),(736,114852565098911131373248581),(737,1072180899670766655730818007062),(738,3318031),(740,3449113),(741,3514649),(742,3547417),(743,15503646889),(744,3318043),(745,869298094323679380),(746,130857387614391),(747,3514655),(748,3547423),(750,13208422760010325221414),(751,9335065917328144457780),(754,3449129),(755,3481897),(756,3547433),(757,1769972931565568044),(758,15385147566807795335204),(759,1783483730447679532),(760,14499618272979467206722),(761,1819512527466643500),(762,1842030525603495980),(763,15503966423),(765,137454121574547),(766,9482590271490060886045),(768,14056905430104596054036),(769,4169256924874264666153),(771,227055459819542),(774,3547447),(775,37783101313563761341874224),(776,16980385976),(781,3547457),(782,9297978754048064987190),(784,117658348167263),(785,3318085),(788,3252551),(789,3318087),(790,14094452012774811615326),(791,15385134060406556999730),(792,4612122903329062166566),(793,15385071003411683811348),(794,3252569),(796,257522660409538627833044402184),(797,4612235519708696641565),(798,15503655081),(799,3514711),(800,1711436584387518493),(801,3318105),(802,11419342031400631422031278448701136958541334413350),(803,4612235521360111607837),(804,4612194981814492069920),(805,4612235514763109081165),(806,80273342496875),(807,194070110986262),(809,3416421),(810,3449189),(811,3481957),(813,4058747596118000214054),(815,3449191),(816,3481959),(818,626461136084909589234153734276),(819,756685010740740136),(820,495449289687171103),(823,563012082740887590),(824,3481969),(825,140753663484088),(826,16778936483),(827,828761294999650356),(828,864771401797632064),(829,1134987379439861884),(830,1080944183911415920),(831,963850593599782998),(832,27716960366),(833,819735405523927094),(834,1035908187637710950),(836,1711436586065731644),(837,1008886589873487968),(841,3137893),(842,810728206269186100),(846,1884387),(850,16980123831),(851,657604719426961424),(856,1040455773166420136),(857,114861087508179586826928188),(864,35062649104378444216827912),(870,8191322747112879743126),(871,1603338096756564009),(877,1720443784515035223),(878,711649014467035166),(883,1441220606745387061),(884,1153060609606942930),(888,1720443784716410974),(891,2398346975800010866710),(893,139100570427549),(895,127008694296791),(897,1720437186975457367),(899,16174817461),(900,77380587588831780133109932),(901,2924853),(902,262472003526792244406432153644),(903,1441214007528095789),(905,33551491928950896100589612),(907,34154552751087973879226388),(909,262470492037476332793191841836),(910,127007754363015),(911,1134992872366907445),(912,1859789),(913,14905446628855839596585),(915,127556637491333),(921,563012079855247401),(926,402913099929930448396898355850471312343044),(932,1761413),(937,574458586384341242666481156228),(941,39881687943909193486088225547260854404),(942,562997785868541983),(947,89464680084053315413131272),(950,100617461989533),(951,140754468864148),(956,11363487112520672714772),(960,37783101218961226366967837),(962,14429618245),(963,170432154492950),(964,1080990366486618164),(965,16175136961),(966,963862685005815845),(967,810733703222796349),(968,139104328884372),(970,13134969053386715758690),(972,197370726719591),(976,34156176199688194714189870),(981,34156213174227390322515988),(985,8855450585157538005104),(989,1080956279209861169),(991,8560329705973257527431),(993,1441187618913247261),(994,25636610142),(995,3023205),(996,3383607),(997,210015110307871),(998,3416445),(999,210014909112423),(1000,170432557146134),(1001,29319919527915764756774934),(1002,8302039248048467902494),(1003,14899929238),(1004,2056340),(1005,10957874945921974403120),(1006,170427993726998),(1007,3383679),(1008,3137917),(1009,123709488226454),(1010,14094073989),(1011,14094344325),(1012,1661896990164656188),(1013,2535603292889062664220725840937040),(1014,11363716799950764785693),(1015,141295566454848),(1016,1612349146718330950),(1017,3121473),(1018,140753059193001),(1019,140753663434974),(1020,1892536),(1021,563012083211108400),(1022,3121461),(1023,35062058772539289297633300),(1024,17181450409),(1025,2398346974700297912361),(1026,210560839286816),(1027,127008023134358),(1028,1013428127752511638),(1029,1720525),(1030,123709487833223),(1031,15570837673),(1032,3137857),(1033,16980517048),(1034,37782326356633689086230550),(1035,16175079608),(1036,1679508),(1037,846777897297813668),(1038,140753663434912),(1039,3023207),(1040,70126220951332925597876358),(1041,1507497),(1042,2398324455052759318560),(1043,549495783079452719),(1044,138555311251631),(1045,968383332164452484),(1046,1761428),(1047,34156139369260885760835601),(1048,15503851668),(1049,127557107761288),(1050,3416373),(1051,118211594076295),(1052,13758603411),(1053,9334881264245931221125),(1054,563001634830286880),(1055,34154552751087973879250964),(1056,62870046294216368882516103),(1057,3383655),(1058,2941285),(1059,37783433390988081605550111),(1060,115460348701911729183047790),(1061,170430141227061),(1062,210014305050718),(1063,210015110414430),(1064,3210026235790281318432),(1065,4612235510911798231069),(1066,68727060881478),(1067,11400650854583918886972),(1068,309521886338902304169849552916),(1069,1387141674136125481),(1070,35061247115798946364260372),(1071,35061247115800046077214740),(1072,13154689157),(1073,945823066051963421149261938732),(1074,3121463),(1075,28411786127989469291429910),(1076,2398346975799809458208),(1077,4612208486566060326944),(1078,2531625),(1079,1396172513025007647),(1080,210015110439015),(1081,11474437830878757224508),(1082,68727060881456),(1083,3137847),(1084,549490835277103142),(1085,1085495066833854599),(1086,25636356155),(1087,15385147574505182167100),(1088,100617461989524),(1089,170427993727014),(1090,1044949475913769093),(1091,25637642334),(1092,17181450423),(1093,945844991988646020),(1094,1139534965237235890),(1095,31132238179530654026563606),(1096,11363937507118831517716),(1097,1080963974516547638),(1098,14610330271413866733609),(1099,37783433390988081605607456),(1100,37783433354935644281241632),(1101,1337625717869289513),(1102,232759023920575084564675026964),(1103,69520245219352135872135336),(1104,15089914069593136472110),(1105,2150190453584401461496005454520324),(1106,175928370536496),(1107,828761849185280148),(1108,103366375415972),(1109,104465887043734),(1110,170427993604127),(1111,105563586043937),(1112,25636356147),(1113,238050777505840),(1114,963872030854742070),(1115,1720341),(1116,15570739369),(1117,1711436586065731676),(1118,11806208974137992675345),(1119,94569275629716),(1120,2398324453952576552982),(1121,1013428127618293917),(1122,111225344855152482161532969),(1123,1212485),(1124,1044940678881509544),(1125,14430011540),(1126,1441220604597764125),(1127,3137895),(1128,210014908899359),(1129,4360997870668457294045844934565920),(1130,6789217068525479428228),(1131,118210789040275),(1132,500914421643819640010504582637496452988972),(1133,1720442135448969310),(1134,15101075640),(1135,14430027926),(1136,563012082740985894),(1137,968383331761438748),(1138,981897982156128310),(1139,210015110225951),(1140,35063018228440243976405028),(1141,140752589529248),(1142,1135026966690889852),(1143,1135030815786934396),(1144,9445746393866908729503),(1145,1135024764445753439),(1146,132506655137976),(1147,1035947774888738918),(1148,1071984270166999137),(1149,9298023808193663434908),(1150,828762948898250902),(1151,495447640419729440),(1152,981897982156013608),(1153,1612349146718330918),(1154,1044962121102721159),(1155,35062317049477068147130388),(1156,13577312604388730921008),(1157,1080943079768596521),(1158,1724914395437727776),(1159,6936718953624775065733),(1160,6494006103054195196039),(1161,11363748355934951743524),(1162,9298194926832661831741),(1163,815243901531111464),(1164,4612077867332318527519),(1165,15101075637),(1166,1499305),(1167,14905446628856040955950),(1168,112713230590085),(1169,208915598811228),(1170,6198808639032118452264),(1171,702640711069343772),(1172,101167217795220),(1173,25636380763),(1174,13134604255219493142564),(1175,436884901539864605),(1176,13208364209916567019561),(1177,11806425149670160670752),(1178,16980435169),(1179,13134644792564008910884),(1180,108202698242201285109932073),(1181,210014103674911),(1182,1013398437381013534),(1183,20804198419),(1184,7121262956101197283358),(1185,8302034724656288956432),(1186,14094344349),(1187,118211594543263),(1188,860288145685758111),(1189,981897982156210240),(1190,170432557146150),(1191,7674638256169058181253),(1192,981897982155915292),(1193,170427993702431),(1194,13134644792564009197636),(1195,1387144422915194925),(1196,208915598811196),(1197,14429888669),(1198,1044962121573073092),(1199,118211594150023),(1200,14130714927699797540944),(1201,127001915293760),(1202,1794196),(1203,8264965591174996852832),(1204,1071984270166999255),(1205,36876406948852789460844624),(1206,1761476),(1207,1441220604597854240),(1208,210014909112367),(1209,968373987589931036),(1210,24093081710),(1211,25636487227),(1212,574472186947390363434000556177),(1213,8302039248048468779060),(1214,118210789040263),(1215,6789226075724130082855),(1216,13134604260167631298596),(1217,122060220809351),(1218,118211594346631),(1219,14094344339),(1220,132506252148905),(1221,228702109974550),(1222,108203030288100962167349295),(1223,4501501007125658656815),(1224,9297983259302731743356),(1225,1720453),(1226,103366442377268),(1227,563003284097769503),(1228,1441214007527866385),(1229,14094540948),(1230,77380587633869977309159609),(1231,106115287662644),(1232,1085494518219407496),(1233,170982447521823),(1234,563003283426557983),(1235,563012080190791721),(1236,8560329705973257265287),(1237,16980517095),(1238,197366028582950),(1239,14942340134597927993410),(1240,14610298741271156064322),(1241,132506654990502),(1242,1761301),(1243,3468280652822214918176),(1244,27716984926),(1245,8228216242957416915008),(1246,139104060399804),(1247,14094443003379419193438),(1248,1008892084880941089),(1249,16174817464),(1250,1286277),(1251,123709957603473),(1252,123709957578897),(1253,1441214007527940128),(1254,123708950970527),(1255,1153060608667033757),(1256,140752589545631),(1257,1153060609606557853),(1258,1044962121572974728),(1259,9445746374622234009652),(1260,35061247115800046077345812),(1261,118211594543254),(1262,1052373858783725450430630928388),(1263,170427993727007),(1264,2097383),(1265,139103321989303),(1266,4280153591239049347108),(1267,130857387704518),(1268,76473413446610668924190877),(1269,17181843687),(1270,1153045214363123871),(1271,124809201172684),(1272,1153060608935682252),(1273,140754468626620),(1274,846764701413154949),(1275,945854888264482948),(1276,17181450421),(1277,15571099841),(1278,1153045214564720799),(1279,16175136993),(1280,175926223011869),(1281,175930249584669),(1282,123709957972128),(1283,175926223011871),(1284,9335070435221624488092),(1285,15503909014),(1286,130304208838788),(1287,8744220591940073496580),(1288,1794244),(1289,140754468610253),(1290,13134969048988400394281),(1291,1607818055877165076),(1292,1044949476048167047),(1293,1085495067438268552),(1294,633893310235212324460085911713),(1295,140752589668559),(1296,810733704968315012),(1297,140752589668557),(1298,65894242622850078675615876),(1299,8781695141206178586759),(1300,227056735281239),(1301,10920981455571303825425),(1302,1157563651021733984),(1303,1013430326641557663),(1304,86871082803233),(1305,15101075639),(1306,1153060607929049303),(1307,15385107034411149090884),(1308,210014305001551),(1309,7932987261437885997188),(1310,2535563672459985595237813312790574),(1311,13758783636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2222520c4d3037d 0x57c45e4a438b46 0x1ffe13187fe948b 0x12e2523c02d0e69) (w 0xd94524c183030e 0x16844f547118e22 0x4c1af86649497 0xe6a332c00f0012)) (q (w 0x1902526c46b08da 0x13040e84a4f8ffa 0x1bf4181899494a3 0xa5406083108607) (w 0xbbc3994311932a 0x1674182822a932b 0x1bf42238296860b 0x10bc4b6867e888f))) (q (q (w 0x294e00780090026 0x12fc27b88450821 0x17dc213868506ae 0x2400985790872) (w 0x154c2008201001e 0x100433a872909d2 0x294c1a5842f0cfe 0x211600780090026)) (q (w 0x93c529c4ff0cd1 0x279c33c86670d0a 0x39c1e586a5123a 0x15cc526839b0dba) (w 0x199433a842b084e 0x10bc33f84b10802 0x61c00780090026 0xd742544665908a)))) (q (q (q (w 0x18941a6435d8956 0xc0a312c4450bea 0x2002181c27b0572 0x21b40ee46758b3a) (w 0x17e44ee85fe8dbb 0x273c361484584c6 0x21b613182850162 0x277626580570e21)) (q (w 0x155c0c7884510d9 0x1a1433a8667141e 0xc0c2ce869513ba 0xc0e00780090026) (w 0x94c0f780670d4d 0x3c0048013047e 0x1be233ac1830302 0x12f42628563057a))) (q (q (w 0x277633287150b4a 0x1c52507c5a51001 0x1b724fdc66513f6 0x139c181886d00b2) (w 0x7fc18981ad0e52 0x155c4fd84cb0d0a 0xad434a8683031e 0x199c4ee85a50572)) (q (w 0x283c009800f0012 0x5da181c6650e2a 0x1ca4507866709c2 0x158c26586850c22) (w 0x199438a85a50606 0xc0e00780090026 0x1c54181891b0df9 0x2b411843038cca))))) (q (q (q (q (w 0x5b447842318166 0x12dc1e484b88dbb 0x7ec0c381830a2a 0x8ac09384928307) (w 0x60e265818283f7 0x6040c281f70621 0x19ba100c6fd0402 0x199c341824f035a)) (q (w 0x1a1410082bb0566 0x4c18186790306 0x9ec394800f0012 0x159c3f485228403) (w 0xc4627484bf09fe 0x19e40c183990d09 0x3c00480130606 0x1fa626a855a8cdf))) (q (q (w 0x1ca4100866f0d29 0x80600780090026 0xb5417282eb088d 0x6060c0800f030a) (w 0x5bc2f18a2b0d4d 0x1a5406283c1031e 0x60c34284bf0ede 0x4c00780090cce)) (q (w 0x166c28a826f043e 0x60e33287150402 0x6162c7870906ed 0x1354341867513b1) (w 0x1a540c18557056e 0x2a40c282d5051a 0x19e40fb85150ede 0x3c00480130606)))) (q (q (q (w 0x1c54100859b0c22 0x57c19641838cca 0x60c286418584a6 0x98c17280a483ef) (w 0x60c1a3888a8403 0x12d411d8512843f 0x18a41ae423b8972 0xf0615e88228607)) (q (w 0x244a223c4cb1041 0x155c16882ed0326 0x7f4166889e8a1b 0x19962328982859b) (w 0x2462333c4611305 0xbc42c0466f829a 0x87a2fac5f509de 0x5433ac5750016))) (q (q (w 0x2102384c3e70596 0x132c1b7484180be 0x22f21c2c921070a 0x112c38d416582ca) (w 0xb7e16f82f10886 0xfc201ac03510c1 0x14f434442f188d6 0x195c2df868f0502)) (q (w 0x155427489810cb2 0x1c6e0fa85128503 0x2082430c8b704fd 0xdac0d0486d9352) (w 0x222e24b855c8343 0x22f605882ef04fd 0x23c617581590659 0xfc2445c18f1115)))))) (q (q (q (q (q (w 0xacc2b043f188c2 0x248620289869227 0x98c0aa80b110b9 0x26a61758555130f) (w 0x1d2a4ecc42f0e95 0x2a4eec36500ae 0x23fa1afc5b706be 0x12ec129815f09fa)) (q (w 0x1d1403381e70d56 0x16de1b28561057a 0xb542c087e110e1 0x13a443a823f066e) (w 0x35a19bc5670aa6 0x10cc10440d790ee 0x19c434f88bb0f8a 0x182430687cd0bce))) (q (q (w 0x13a42b382a30c0a 0x1414283824905b6 0x826262824f0ff6 0x22ea219c97508dd) (w 0x25d62b387c50fc2 0x1d0a4fdc4cb0e9d 0x184c25d8607054a 0x1154334832b09fa)) (q (w 0x47c3a74a4d818e 0x267c265872b0196 0x16741dc855b057a 0x29563ab83bb0eaa) (w 0x17c44d8856d11b5 0x17ba2f8c6270c52 0x253421943038606 0x11bc331860d035a)))) (q (q (q (w 0x148c0d487a08867 0x1f7c338890312ee 0x186422c845f1086 0x53419588ff0c26) (w 0x140e64459849e 0x4dc062830f055e 0x288c20283770272 0x282417e880b069e)) (q (w 0x1dbc4e8854b02d2 0x1a743ab859b13ae 0x4e607189d8826f 0x10aa187c9d90e99) (w 0x12c43eb846b06be 0x4e4187845f8802 0xafc37e81370e9a 0x4e6071845e826f))) (q (q (w 0x1bf409b80570e96 0x4de3ab82bf0776 0x1d2c3a68a4d1415 0x15c49a84cb13ba) (w 0x1162187c14d0eae 0xc3c3a787890986 0x1d5412781370dc2 0x1cac3ab87470776)) (q (w 0x264c0fb41378e8a 0x1b8422f895f01b6 0x10041dd8a550eaa 0x442237c7570dfa) (w 0x11bc3a587570bbe 0x15944ce4111826e 0x21342ca874d0eaa 0x1174306869f085e))))) (q (q (q (q (w 0x1d2c08886e1115a 0x27843a781ad08de 0x1d5c09b859d133e 0xee43ab41118e56) (w 0x22cc34f41378222 0x1d3c395824f109a 0x114409b87450ff2 0x1d5c08886110e9a)) (q (w 0x4e433486e08a97 0x177e395824f0dfa 0x1d2c2ef84330e85 0x204c3aa87890a96) (w 0x1d343a781370e8a 0x1cac08886110ff2 0x42c17a41118eae 0x4cc2088269077a))) (q (q (w 0xc9c179895307b6 0x19ac30685d90cbe 0x1a6412582450c26 0x19a422a86070d3e) (w 0x1d443a380cb1276 0x42e25f84ff02c6 0x257c06d89930d29 0x4de20086fd08be)) (q (w 0x70427d821b03dd 0x11c404c8397137a 0xdfc1e18353105a 0xc3c2db8381047e) (w 0x1d3c4ee85f71416 0x1d5425886fd0216 0x184c19382d50776 0x1b8406584550c0e)))) (q (q (q (w 0x158448e8743026e 0x1d5c137874d02c6 0x11bc3a2811109aa 0x44426a817c8217) (w 0x42e085874b0eae 0x16c2088c0050189 0xbf209bc60d0cbe 0x5f6200880b02fe)) (q (w 0x22243a142fd8dfe 0x1caa187c5a510de 0x1a7c306830f141e 0xbf43a7810b10e2) (w 0xef64fe86e0861f 0x16940e8844d061e 0x1cac3a7810b0986 0xc3c2688754861f))) (q (q (w 0x169446e855b057a 0x113422e83bc861f 0x1d5425e85a503a2 0x1d3c187874b09a2) (w 0x156c507872b0216 0xdb44be430f8b4a 0xf6e25f84f6877b 0x1d5422fc1d10e55)) (q (w 0x270c411874f097a 0x11be08587f90ac2 0x11c634885c30d0d 0xc7c3aa89750215) (w 0x26944af86e089ef 0x12822a5c401035a 0x40c2a081d703a6 0x18342e6865312a6))))))) (q (q (q (q (q (q (w 0x53c3e5869f0d2e 0x3842a986e1134a 0x1d3c1b6842b018e 0x2e41a586950a96) (w 0x20b420689930152 0x42c22486c70802 0x75c11c84f683af 0xaf4395842f0e96)) (q (w 0x15c44314239933e 0x15fc2c184f509e6 0x198430687cd0d36 0x154c2b386630cba) (w 0x12b41ab83e289eb 0x1d1c260849709ea 0x8e43a781ad0216 0x75c27b844d089e))) (q (q (w 0xaf4395842f0e96 0x4dc34c41d7933e 0x159c09bc5930d3e 0x1e2211cc1ad0216) (w 0x75c25282391386 0x13d60eb87f88473 0x1d3a27bc5a30ce5 0x1b3211cc23909ea)) (q (w 0x1154370831701c6 0x8e43a1846f089a 0x7443a7431783ae 0x158426584510216) (w 0x7460eb83170e96 0x1d0c0e88a430ea9 0x13143aa41d18472 0x74425e85630b46)))) (q (q (q (w 0x17c41ae41d183ae 0xc5e42187df0473 0x1cac26a81d70ac1 0x1440f241d183a2) (w 0x27820ebc4b5096e 0x1d3418781e58b4a 0x24343e241d183a2 0x10e621c8550861f)) (q (w 0x27604c809d0852 0x56a237c0a91195 0x1f442c9415b87ae 0x12de2bd810a87af) (w 0x20da27ac36d0855 0x22403e454b8802 0x4341c384350862 0x17cc2e285d10c86))) (q (q (w 0x4cc17582e90452 0xcac4b7893f026a 0x184c30685d9064e 0x1f14303864f0d3e) (w 0x1d440e88745029a 0xdc25b8757082e 0x1b8406389850e86 0x260c226854b01c2)) (q (w 0x28dc336407d8802 0x43640f85208113 0x1d3c3c487990fe1 0x1d5425e810b13c2) (w 0x8bc1f183570ab6 0x42c3f4845e8267 0x8bc3aa89fb097a 0x4ce2ad8133089a))))) (q (q (q (q (w 0x4cc0e882fd0b4d 0x1fc2114c10b0af6 0x109c1ab8799097e 0x1e2408587550802) (w 0x5f2114c2290e9e 0x7442d3822908c2 0x5f6099810b0af6 0x103c114c0bf05cd)) (q (w 0x100403e86470d8e 0x1d340e887450ace 0x154c099817d0b42 0x2641a2407d8216) (w 0x4ce1f1843d0fae 0x10fa088c00d0221 0x20b2019c40d0066 0x4ce20089930266))) (q (q (w 0x5f632987cd0d65 0x13fc25f80890a45 0xd4c51d8a0a8113 0x2134467841085cf) (w 0x159c34085f885fb 0xb1c1088234870f 0xb1e1f58840846b 0x10d63a580b10da1)) (q (w 0x10f64e6846311d9 0x1efa1ffc16f07fd 0x102c2bb445f86d2 0x152e10f867c8a43) (w 0x1c922bbc36d0f7d 0x101c44641838306 0x1dec52286ba8b07 0x1d9c3d145b18e7e)))) (q (q (q (w 0x117447f45b78e6a 0x17160a686be8b87 0x1a4013841311f1 0xdec1bf83f70a56) (w 0x93447844138992 0x152c264837e8ba3 0xe0a2efc3450686 0x8a22f8c34f07d2)) (q (w 0x155427242298182 0x18a6203866689cb 0xb320c5c5550315 0x98c01d427384e6) (w 0xaae49482aa8077 0x211a166c4c11115 0x136c27846678aaa 0x10f621e848c89b7))) (q (q (w 0x281a278c1f511f5 0x1fb2334c8e71022 0xa7a335c55505de 0x1c416342c38586) (w 0x7400d855c80e3 0x226c18481dd108a 0x63c24b8263035a 0x55440285928037)) (q (w 0x4960ac8124803b 0x22720acc59b07fd 0x1dd416a81510152 0x274c2c586ef081e) (w 0x11342b98463086e 0x1ae40cd848f11ee 0x166c057874f02b2 0xf7447b41598f3a)))))) (q (q (q (q (q (w 0x284c0ac84850752 0xbdc39c41598b36 0x23443f484bd0d2e 0x49c17f85650ab6) (w 0x1bbc057874f0152 0x166c0ac849302d2 0xeec3c841598f3a 0x284c0fd415982b2)) (q (w 0x4cc416846511ee 0x166c51a871912da 0x119c37a415982b2 0x7ee42589df0f4a) (w 0x18340fd833d0215 0x18f43db884d0d3e 0xb1e22689890f82 0x120c184c1e70701))) (q (q (w 0x13341ab87e90976 0x14ec3db84fd084a 0x183434f884d0b2e 0x10de305863f089a) (w 0x10dc3e08a2d022d 0x45e0698477058e 0x1cf43db88f50f81 0xb5c05680b30042)) (q (w 0xafc4ab885b04ae 0x1e5c3de81170e82 0x20d4131829b0642 0x182433085e70c0a) (w 0x23b2010c75703f6 0x45e23084650962 0x4ca0fdc4d113fd 0x202437a42c78e52)))) (q (q (q (w 0x183434d83d6886f 0x7b21ebc6630cc2 0xe942918189047e 0x208c3a041ed8f42) (w 0x148e51d842a890b 0x266208bc117058d 0x272438f42c782be 0x98c15e877d014a)) (q (w 0x1e9406982bb0eae 0x121415b876b022e 0x5144e3453b8e82 0x184c16386bd0a76) (w 0x843ab884b0f92 0x1dac08b87a50576 0x121415e877d056e 0x28b42ad40218e82))) (q (q (w 0x843e084d308ee 0x100c47740218e82 0xe9208bc831081e 0x40c24a826903a6) (w 0xa7c3c383b508ae 0x194c2e486710972 0x6940d387c90c0e 0x184c30a86170c32)) (q (w 0x55419588c1098a 0x30433d86d906d2 0x248408b80a90186 0xc8415f87970996) (w 0x8412781cf0536 0x47c3db41d381a6 0x74e01080d303a6 0xe9606380cb086d))))) (q (q (q (q (w 0x181c21bc44d0265 0x5541958613074a 0x1e94200895b0db2 0xafc394824f03a6) (w 0x840e7829b0642 0xe9627f843283a7 0x205c3fc87c10f6e 0x8ba0e9c1d30042)) (q (w 0x74c242c7c1145a 0x13fc09b41d388ee 0x2cc01d453b835a 0x179c302883504ae) (w 0x42a01dc6090cc2 0xec150463f93f2 0x1df431f82630ce7 0x6b423b81d30fde))) (q (q (w 0x23bc36e467d8042 0x32c3d286f507e2 0x1df433e80c701a6 0x19f623b81d30fde) (w 0x1edc23b81d312c5 0x1fbc44441d38cfa 0xacc17d467d8efa 0x121623b848485f7)) (q (w 0x27d421e80710cf5 0x9fc36c82d5021e 0x19f4010818f0ef2 0xfd423b81d30ed6) (w 0x272c33e46b382d6 0x121423b81d30ed6 0x178c0f081010042 0x93c0c784c50c2a)))) (q (q (q (w 0x11dc0e9876b0cfa 0x136a080c021090a 0x1bd447984df1022 0x8412784c50f2e) (w 0x11dc0e9876b0cfa 0x236c3db44db890a 0x1d42f081c30fbe 0x1af41d7844d1456)) (q (w 0x1acc21e8991091a 0x23bc2a484db02d2 0xd2c4e28a11081a 0x150436c82d50942) (w 0x1de413f84e70a7a 0x20d4329863304ae 0x121426287290202 0x19f42ab8021031e))) (q (q (w 0x1d623b81d30ed6 0x137c37a816b0879 0x74c3b5867d049e 0xfd4010848508ee) (w 0x179c30a8a2b0d7a 0xa1440585ff106a 0x155c03a82610a9e 0x121401084c5031e)) (q (w 0x406261890880eb 0x6940ed8a290bc1 0x206c4c88189055a 0x70e13682b3042e) (w 0xcb40edca290c25 0x1b640aa81c305aa 0x116437a824f0f4a 0x19f43fc87b709fe)))))))) (q (q (q (q (q (q (q (w 0x12f4242879708ee 0x1d408582b30ac2 0x85e01081d30ed6 0xc1c06088bf0ed9) (w 0x1bd412781cf0386 0x1fe43db84ff08b2 0x12143cb84770cfa 0x1dac1598561097a)) (q (w 0x42c10b802103a6 0x1bd203ac7a500ea 0x130c27f84590a12 0x12140e9876b0f2e) (w 0xdea0e1c0750042 0x23bc2a683d30a46 0xd9437f82710476 0x74c3b587290996))) (q (q (w 0x19f210bc4850a2a 0x74c3b584770386 0x1d603a82170f6e 0x1d5c05889c50db1) (w 0xd444041c380ea 0x2a40e9876b0386 0x9b446a41c380ea 0x186c26f42178566)) (q (w 0x93c1a586cf0cb2 0x85c3ab867d082a 0x11dc0e189910dea 0x2a40e9876b039e) (w 0x70e242802100ea 0x78413e80fb0651 0x1b3c32c861b0bd2 0x1054127834b031e)))) (q (q (q (w 0x1ef43ab80ad0cfa 0x74c3b584770f2e 0x8426180750152 0x246c17d4021890a) (w 0x74c3b581c30042 0x1fe2010c0750152 0x2a408b40fb8566 0x843db407580ea)) (q (w 0x24fc2d4402180ea 0x24b400f81970bb6 0x1d2a00fc653092e 0x13bc44b407580fa) (w 0x1414221853704d2 0x7440a80a50a0e 0x554175856701a6 0x1f344b885f4822f))) (q (q (w 0xc9c30986150fbe 0x112c17585670716 0xe2449941978886 0x45c3a1891d0e56) (w 0x159c3a382eb02aa 0x289a0e1c4b70eae 0x1fec27e878906d2 0x43c4e28695098a)) (q (w 0x93c33786e10d8e 0x1cac2ad85a10eaa 0x1d2c25b8757123a 0x70c0e8874500fa) (w 0x16843aa807d0e96 0xafc0e887450ab6 0x27820e1c7f90996 0x1f44ec41d38b4e))))) (q (q (q (q (w 0x1f40e1874c80fb 0x85e190874f039e 0x2572138c3690741 0x7443a2427d8996) (w 0x188c01f4217842e 0x6a4255403f8be6 0x21d410b42fb8a06 0x1d3210bc24f0216)) (q (w 0x85c3a2407d80fa 0xafc217867703a2 0x29210bc1d1039e 0x225a134c2db04d2) (w 0x1d14052853709d2 0xc1e085856703a2 0xa8c4b88871036d 0xca62b387c90fbe))) (q (q (w 0xfd41c0805112f1 0xcac163823f0d56 0xc1c17483290c26 0x27142a5803700c2) (w 0x135408b86c70b6a 0x14543a3875104d2 0x1d0c06981d10e8a 0x1d3408582170e56)) (q (w 0x1f542464117885e 0x85e37083f500e2 0x1f5410b83850d29 0x1aac36385b5138e) (w 0x5140af814d02aa 0x1d14217874d022e 0x105208bc41703a2 0x85c114869506aa)))) (q (q (q (w 0x4c62da813112f6 0x17c049823f0cdd 0xfd40e887450216 0x1a7c2ec813500f6) (w 0x334226810b0f8a 0x7443a286e1029a 0x1ac094407b8262 0x1ec1148695081e)) (q (w 0x20f203dc5b50262 0x1ec355825302be 0x113408581d10e8a 0x19240e1874e80f7) (w 0x1d1448e872b049e 0x33608b810b03a2 0x7443a286c702aa 0x57c4e386aa8217))) (q (q (w 0x1d14085807b019a 0x514066407b83a2 0x7ec3aa407b80f6 0x156a03ac07500f6) (w 0x1d403e407b8b4e 0x1f601388ca80eb 0xba4123839d077d 0xe6c1af40cd8aa6)) (q (w 0x45e1d185c08217 0x4a631486650021 0x252a098c4f50a95 0x30440c840f0806) (w 0x81c27986448387 0x6b4189801b104e 0x159c13183950982 0x10bc3d141d18aaa)))))) (q (q (q (q (q (w 0xcf4016873e842f 0x1eb2114c217082e 0x1c1c114824791ba 0xc1e03a82298572) (w 0xca613181ad0ce5 0x27843da435581a6 0x1da21aac355070b 0x169418383551112)) (q (w 0x1eca1aaca0f0e7e 0x1024247849308c2 0xd562d283550f46 0xdc402dc05b04a9) (w 0xec2b8820d03ba 0xc4c00d889b072a 0x22243b48263035a 0x155c3dc83210982))) (q (q (w 0x20041c2873f031e 0x264c095854a841b 0x8c2095c40112be 0x69c0c7825703d2) (w 0x15543c987b90356 0x1cfc3b482630316 0x4ae09586f28317 0x214c36b818b134a)) (q (w 0x10bc3d1856704c6 0x277c095418b8ed2 0x1e8c0c585f90f92 0x98c42986d7085e) (w 0x159c19982b50ed2 0x152a095c59d0f82 0x232c0c5c0bf0172 0x1b3c3b4834b130a)))) (q (q (q (w 0x1fe420087b503a2 0x190436b842f0f46 0x17fc2df86570d22 0x16743e087930f72) (w 0x1eb4106812b0e7e 0xe5a0d3c30706aa 0x9cc2bc89c50b6a 0x152c05f817a8357)) (q (w 0x5ee4c281ab0bf6 0x74445e87690dae 0x10043da869d031e 0x60c21787a30ff2) (w 0x1cfc3e087930f72 0x60c200817a8357 0x1f920bdc7f90d3a 0x69c0d541d1817e))) (q (q (w 0x8342ce87ad0256 0x4ae1e0830706aa 0x81c1b8857100b5 0xec00d81dd09ae) (w 0x130418983951136 0x6e0d68263031e 0x126202dc6010afd 0x26c20d3c2630076)) (q (w 0xc7c09541ab819e 0x7764d189de8257 0x91a103c42f1169 0x83615a831f085e) (w 0x1b5c118ca4f1179 0x63c51987ad02f6 0xad435287c10e7e 0xad410687a31046))))) (q (q (q (q (w 0x5ee1148075063e 0x132c2b0833513c1 0x83400d87b4841b 0x1da41e0873f0aae) (w 0xc7c114807502f6 0x15d200dc3210256 0x118c089412b939a 0x5ee0b8848e8227)) (q (w 0x8364ef88770f89 0x8a62be8a150829 0x4f2123c9210a95 0x152a0a0c141079a) (w 0xd7a072c0e501ba 0x95606e88d707e2 0x144a139c4c90e21 0x149419643078b46))) (q (q (w 0xcce29080148627 0x1e6a152c2a50855 0x1eba1aac0570b36 0x133440743718042) (w 0x1b8c27e893a870b 0x7dc0e0895f0976 0x1f7c416899308e6 0xe261b284010b8e)) (q (w 0x26f425d871b059d 0x54c0fb82d50382 0x11ac41686e308e6 0xe041a983c311ca) (w 0xe24081805513aa 0x12c42fb80c7116e 0x1d7c50583650802 0x13340b1876900ae)))) (q (q (q (w 0x1d41c287590ec2 0x169c2e7863d0576 0x7de1c284cd0ab6 0x25401784050689) (w 0x19c1fa83810706 0xf240eb402f8e3a 0xfd401781990702 0x614356816b00ce)) (q (w 0x199c34886e30c36 0x159c27482e50416 0xaec2cd80750ed6 0x60c2a6863d0ab6) (w 0xe143ac8769099a 0x2392017c1f70b9e 0xe041b0880b145e 0x1ab40b5806707ea))) (q (q (w 0x1a44371861b030a 0x13342b389590cce 0xb943b484e9005e 0xe143ac82bb00ea) (w 0x173c0fb89350ed6 0x1fcc466402f8ff2 0x66630e86c90d12 0x75e12887db1455)) (q (w 0x17b431980a90451 0x87a0fbc18f0ca6 0x95a114c9c50b6a 0x16bc2df8267015a) (w 0x14a423f88950cb2 0xdfc1e880590696 0xda402f82710372 0x178c3368229006e))))))) (q (q (q (q (q (q (w 0xb740fb86ad0d92 0x63c399882f05de 0x13143b28001094a 0x16626584e90e5a) (w 0xd2c46287c70945 0x17c138837f07a2 0xda4262882f0d5a 0xc5414b81890452)) (q (w 0x15a416a861d0182 0x1d44cf875902c6 0x1cb43b2800100b2 0x1da4274857b005e) (w 0xafa02cc4cb0aa6 0x100c16540ad8592 0x304114840f1062 0xafc12785670332))) (q (q (w 0x1643b085a50eb2 0x1cb43b4857b13c2 0x16740564059805e 0x1cb449a89e10ec2) (w 0x16602c876b005e 0x21b2056c3ef0925 0x11940d0842d0a9a 0x38427a419986d6)) (q (w 0x16602c87f88343 0x8a40dcc3f504e1 0x186c0c286a90996 0xb944d389590d22) (w 0x87c26581b8830b 0x178c51586af13ea 0x13a439982d503ee 0x6142da818f098a)))) (q (q (q (w 0x138c31941b9805e 0x1abc51585e30ca6 0x13a40c281b902de 0x28cc017818f098a) (w 0x28cc39741b980b2 0x16401781850372 0x30401a88d4830b 0x1d413682b30eda)) (q (w 0x6160178059030a 0x24020dcc0fb00b1 0xe041c18361069e 0x28bc068810300aa) (w 0x16fc1fa80070e6a 0x914284816b0b9a 0x226436f86910ab2 0x132c2b3866712b2))) (q (q (w 0x1fe415a872f02aa 0x1b1427480b105de 0x1d2003c73b0e62 0x28cc36540d1932a) (w 0x1c03a80d1134e 0x1d40c2802f00b2 0x24d401040078372 0xb9c4b64007800e)) (q (w 0x5ac517812a81a3 0x20d430a85b107ea 0x202c20780a904fe 0x18541fa85b08257) (w 0x22f401388350706 0x27141a986d7082a 0x1534202845f0a96 0x1e8c33486f30256))))) (q (q (q (q (w 0xb940c184cb01a2 0xeb2068ca330ef6 0x82095c18f106a 0x1d40c7893501a2) (w 0xbc00380fb0e7e 0x394098400780b2 0x201a068c5b51326 0x4c6200874901ca)) (q (w 0x85a0b5c54d08bd 0x1c02c87ad0262 0x6e621787a4830b 0x103a18ac02f03d5) (w 0x10bc21a822902d6 0x5ae15980a90996 0x13f42c684e70f55 0xda422f84bb0a8e))) (q (q (w 0xb8c3688229038e 0x269c41f87a505aa 0x93c0b1816b085e 0x1641598075030a) (w 0x5ae10383150996 0x392068c40101a1 0x4c40b540e59326 0x1d2098c7f900b2)) (q (w 0xb5c401416b805a 0x2c438b420784ca 0x1314469426585c6 0x201a18ac24f00ea) (w 0x344369436b8a9a 0xad43b9815501a3 0xe2615980570f36 0x1ebc02b83150f35)))) (q (q (q (w 0x34218ac075134e 0x1e6c1c4831505c6 0x1dcc4d387af00ae 0x1fe415982b500ea) (w 0x1c0c281310e6e 0x9f2003c02f00b2 0x156c17385d50a56 0x1d8438a8007098e)) (q (w 0x185441a8860805f 0x28b40af82e5065a 0x145411783bb0806 0xfa435b81f3049a) (w 0x14c202cc3df07ee 0xe1c466820b09fa 0x20d42df86150d22 0x3462b380b10ef2))) (q (q (w 0x9c434583531109 0x9fc05488308263 0x1adc5228615106a 0x344369810f0262) (w 0x28b417286690dda 0x145402c822f0776 0x63c3b08007098e 0x13da017c02f0f36)) (q (w 0x1c0178773056a 0x173c3b0402f8ec2 0x244a017c02f0e6e 0x1d840178075098e) (w 0x534483402f800e 0x131c4ff802e80b3 0xfa4472402f800e 0xb415f40d187be)))))) (q (q (q (q (q (w 0x23944d981e70e5a 0x34413e89a1069e 0x158428a801b005e 0xb63af8007098e) (w 0x265c323897300e9 0x17dc016846b0dc6 0x6c3ac8553005e 0x1c3af85670a2a)) (q (w 0x12ea016c02f085e 0x1840e083810a56 0xb44d5876a81a3 0x12cc152402d800e) (w 0x1a0c2c02d005e 0xd4413e420b93d6 0xb4c4a5852b0cf2 0x153420388f90aee))) (q (q (w 0x82c2d1802f098e 0xb41b288d7000e 0x15840c284ba845f 0x261433c83d30a56) (w 0x131c1b288d7045e 0x1c10585a3005a 0x82c2d1802f0756 0x244c03a4185800e)) (q (w 0x3ee07d802c845f 0xef413982e70825 0x82c017841706ca 0x1c2638561056e) (w 0x1a043094273805a 0x12ec35a84fd148a 0x19fc0e3836910f6 0x8c4368810f138a)))) (q (q (q (w 0x159c4cb82e50dd6 0xbc3d287350f1a 0x1d40c2820b0b32 0x131c2b082b701f6) (w 0x1e139802d000e 0x1e003842f005d 0xafa016c473081d 0x1e2a017c4150186)) (q (w 0x1c2c49b40fb898e 0x4ea0c2c18f04ae 0xe9c1c041c785ca 0x9ce1bf820b8976) (w 0x8a41b480610382 0x27841c285a684fb 0x16d405f821e854b 0x14cc2ca421f905a))) (q (q (w 0x21dc3ee42b5889a 0x10ac22680c70b2e 0x12ec27e8315884e 0x18521a8c00706ca) (w 0x48a0bec93302fa 0x17e429c84950fbe 0xd2c05482570aba 0x1c131840d081e)) (q (w 0x13f447c854d031e 0x1ccc0fb86970db6 0x114426584c509d2 0xe2602389048247) (w 0x1c14d836b0d61 0x127c1ea818c86d7 0x1e8429985390a52 0x19c4495859510fa))))) (q (q (q (q (w 0x141c28287df0ca6 0x184c30a861909b2 0xa6c000832b11fe 0x68410f418d849e) (w 0xe561f583828717 0xe5e1f383dd1295 0x119c094801501cd 0x17dc37f81990e42)) (q (w 0xa6c358840106d6 0x29a0ccc4cb000e 0x173408180a781a6 0x12ec27e884f0d3e) (w 0x28bc02a80450296 0xda413880110702 0x2484207854b0152 0x202c2268483090e))) (q (q (w 0x8243d1439b8fce 0x43b887350f3e 0x1eec46042098536 0x1b943c086ca873b) (w 0x29c104839d0ef6 0x1141c083f50296 0x7f428984bb034a 0x29e1b4800d022a)) (q (w 0x1241c084890639 0xda40268045038a 0x13142a9811a822b 0x52e397877b09d2) (w 0x156416388cd0d41 0x1b5c17585b0838b 0x164c34f861b038a 0x159c1e883f50296)))) (q (q (q (w 0x159c34085c68297 0x242c26287fa838b 0x34c3b887350f46 0x51402a81c50206) (w 0x52c24682710702 0x29c08a84bb09fa 0xd2c21f80a90182 0x28442a38495081e)) (q (w 0xa6c1b480110476 0xa9c0cc839b1016 0xae452589350042 0x1d426589e10ac2) (w 0x1f9c5258247000e 0x1f3449140a780ea 0xbac00e41158d2e 0x159c2c981150dae))) (q (q (w 0x52e5258246803b 0xb0400e8553032d 0x1dc43cf87a30da2 0x40c11180d3040a) (w 0xa34060814500ee 0x103c24680a9051e 0x13f428883cb038a 0x9c4022825d0976)) (q (w 0xd841c080550296 0x13e405383b107ba 0xa6c000880b0fce 0x24d401085610572) (w 0x1c2658a4b0306 0x7603a82a70332 0xe2441880c3068d 0x1de202854d0996))))))))) (q (q (q (q (q (q (q (q (w 0xf9c1ee82cb0a7d 0x100c2028077014f 0x1d45258183003a 0x1de0dc8370803b) (w 0xdfa0a5c2170f59 0x2892023c369008e 0x10bc33f41978016 0x10bc52341998d16)) (q (w 0xdac3cd41c5854e 0x1d02102c0c701a6 0x34c0814209924a 0xdac30b879b0b92) (w 0x1adc02a80430ba2 0x132c00382710702 0x1e6a10bc3690e6e 0x41418788c1083e))) (q (q (w 0x14ac12684bb034a 0x88e00383fb0d6e 0x1eb426284e902f9 0xbac10b822310f6) (w 0x5f61b487370996 0x12740d285371049 0x185428986530976 0x139c27d832b03ea)) (q (w 0x163412784c5092a 0xeec2b987ad0476 0xda4369817d06e2 0xd0c054828d0182) (w 0x28443f3840f0696 0x1c1c9838d0806 0x1dcc38a892113c2 0x1cdc26585610572)))) (q (q (q (w 0x814003417d854e 0x25b4021820a840b 0x132c200836b020a 0x10c02682728417) (w 0xc742e186ec842f 0x14441e781751216 0x4413883cb1366 0x103c1a783a70182)) (q (w 0x12ec2a684fd081a 0x1dcc003829b0972 0x1e6c39b85610572 0x5f410b82a70416) (w 0xcfc1ce41758996 0xe04419801107be 0x1c0ba81a5008a 0x132c2b082b90ee6))) (q (q (w 0x5d60be82a7040a 0x111c345854d0fcd 0xa9c003829b02ea 0xd4c01741759242) (w 0xf844b28010805f 0x1adc06088190262 0x5d40aa815f0da6 0x24843b9868b06d2)) (q (w 0x132c2b082b9005e 0x4c6003829b054e 0x70c35783e11061 0x58c45781610182) (w 0x58626585610572 0xae415382c90e5d 0x12d20bac4cb0ac2 0x10542a68403074e))))) (q (q (q (q (w 0x1764090417d881e 0x165c24087c30d3e 0x181c27e864f0c26 0x31c22686df0976) (w 0xdac2fb895f020a 0x1b1421787350802 0x5d40be80c10592 0x584153800707a2)) (q (w 0xdac0e241618996 0xa9c0b083810086 0x111a098c1310996 0xbc49081310692) (w 0xa9c26585610572 0x662098c0070536 0xbc098836506d2 0x158415c801d1242))) (q (q (w 0xa9c003829b0996 0xd40f1401d80ea 0x1b12017c7e70186 0xd6397873f0c76) (w 0x1b42098c2090e5d 0xd20b0c77105d6 0x84c03c40358262 0x19d203cc093011a)) (q (w 0x2b2046c0150022 0x112c38640ad82de 0x1a2416f892282eb 0x30403a417d8ace) (w 0x65e00881968183 0x1dc42b385530c8d 0x261a0e1c7a50da2 0x132c25d41c585c6)))) (q (q (q (w 0x165c082836d09fa 0x25b44c9844d0686 0x26ac0c184010266 0x7bc50689bc840b) (w 0x8a4033827d0382 0x1cd435a84cd138a 0x8143d1824f04a6 0xb54306823f0d3e)) (q (w 0x98c434829d104a 0x7413d8057000e 0xafa104c5b51356 0xa6c2ad855f099a) (w 0x82e00e827b000e 0x277c306869f0409 0x100410f81a10dca 0x1c10487710ef6))) (q (q (w 0x26ac00e827b00ae 0x8dc3a942098b6a 0xda41c084bb0562 0x271415f854b00c2) (w 0x8240d284cb0ff2 0x7413d80070536 0x82604385b51356 0x1dec37284010715)) (q (w 0x8240b1814f0ee2 0x7413d8057010e 0x21c45742099356 0x1dc40e286d08427) (w 0x146428d87948447 0x1944412837f092a 0x181c0d281e712d2 0xd4415f844d09fa)))))) (q (q (q (q (q (w 0x1fe42fb8315018e 0x1b5c4718a0b0996 0x98c14d84a5038a 0x21c11184010426) (w 0x15c4d585570412 0x8de003801d04f6 0x48401c815b00b9 0xa0c05a8103026a)) (q (w 0x20d42e585d7020e 0x1b94302860b10ce 0x26ec0e787dd0c9e 0x17dc15f80c7089a) (w 0x43fc84b11416 0x155c131827b0536 0x2c44d5877b000e 0x88c11b86cb003a))) (q (q (w 0x15c0038213010e 0x82400e855704f6 0x1a7c30689de8073 0x68410286ed00af) (w 0x714369821f0b6a 0x1fbc1aa87ad0802 0xe4043820b0b36 0x7413d80070aae)) (q (w 0xcca01cc9ab0af6 0x10bc0e1405d84ee 0x1dcc4d486d2810f 0x2e40438371016b) (w 0x1c00e8365081e 0x41e07d840b0072 0x12e40f3852b0701 0x3ec15f810713ce)))) (q (q (q (w 0x7413d80070536 0x41e265856113c2 0x4d608384cb0475 0x25920adc0390b4d) (w 0x1cdc26281850152 0x1c00e826306e2 0x2e44b241a18072 0x81621786ea8387)) (q (w 0x26fc34f860d13be 0x26c09e85510c42 0x7414d80990516 0xf2411e840f000e) (w 0xcd400d81a111f2 0xd940ad8385065e 0x15841a58107026a 0x102c02e89e10996))) (q (q (w 0x102c206405d802a 0x264a02ec01500ba 0xda41a281078806 0x3ec0c1808d0476) (w 0x2a09ac05d0996 0xd941b48199020e 0x1c9c2ef410780ba 0x292425c81c103ce)) (q (w 0x17409a82bf020e 0x7413d80070536 0x208202ec4cb0ac2 0x279c1c283c50712) (w 0x17416983610b4e 0xe4003829b13c2 0xb4073405d8996 0xa6c1c98947042e))))) (q (q (q (q (w 0xd9440384cb000e 0x41e2628184805b 0x2641a1810506a1 0x201c416896d1326) (w 0x15340c384cb003a 0x139439d81b6826b 0x13a4150850d04ae 0x1a5c30685bf0f9a)) (q (w 0x213c112801b0d3e 0x13f415885a7054a 0x1341c084bb0a56 0x98c25280c70086) (w 0x27842658039000e 0x2a42268369006e 0x7402e854d081e 0xc1c11e813c806f))) (q (q (w 0x14b2026c32f066a 0x13415f85a700c2 0x1a7c2df82850312 0xa6c25d84fd109e) (w 0x132c01c826304f6 0x1c1b4801d0aaa 0x1340d28878809b 0x74131856704be)) (q (w 0x2a401b844d000e 0x27842a6843b081e 0x27bc09a84cb0ac2 0x3442d3403780ba) (w 0x812026c369057e 0x8f40a18621041a 0x3461b484bb0a26 0x4f637581230dbd)))) (q (q (q (w 0x69402489a50286 0xcbc19a81a101a2 0x13407d83850036 0x158401c80070536) (w 0xd2c09a89e10996 0x7413d89ef1422 0x27da024c03700ba 0xdc02480eb0b0e)) (q (w 0x9ec14d800d000a 0x15342a38007003a 0xde02e89ef026a 0xd0c0e180870169) (w 0x1c00e840d1326 0x48c36840498072 0x7413188530d8a 0x1b4a026c567000e))) (q (q (w 0x13439b80b5932a 0x12400d8385003a 0x153409a89ef006e 0x6c114805d030e) (w 0x61c4f780370092 0xde02e81350a9a 0x1263cd875d0dd9 0x124310820d0279)) (q (w 0x17409a801d000e 0xf0c50c84ba8093 0x12404181430796 0x169c1c2832f066a) (w 0xe428a8229042e 0xe4c265856113c2 0xc22041c03706c2 0x52c1b089b307be))))))) (q (q (q (q (q (q (w 0x1c14d801b057e 0x132c2b0801d04f6 0x34601b805d026a 0xe4068851503a5) (w 0xcd40a0804881f7 0x26c07d8385065e 0x103c4c980c50132 0x9ec01b80d10106)) (q (w 0x15844f0854d003a 0x4d403b84cb00ba 0x6e201bc03900ba 0xdc01c83710962) (w 0x133c0f381568093 0x266c05c808680bb 0xe40328199080a 0x1fe402e834f008e))) (q (q (w 0x1de2658037070a 0xb9412984e90625 0x1dc435a87a302c6 0xf441f483eb085e) (w 0x1741a780770706 0x132c00e88f909fa 0x1fe40248385006e 0x1534405803680ef)) (q (w 0x14d43ee407780ee 0x19c1ca40838ace 0x1adc0af80a4810f 0x1dcc1a782e5010e) (w 0xdc265801d04c6 0x1dc3cd80d30092 0x18f203bc385000e 0x1c8401b807700ba)))) (q (q (q (w 0xa6c464405d806e 0x132c00e827b000e 0x1534023407780ba 0x11e1a7840d0452) (w 0xdc265801d016a 0x6c02e87370092 0x11c026407780ee 0x6c02e80370996)) (q (w 0xdc258804900ee 0x9ec14d805d1192 0xde2658007003a 0xe4c25d875b0a25) (w 0x9f41b481c100c2 0x1a22023c9c50452 0x19ac17785bf0d22 0x98c3bd80470d96))) (q (q (w 0xa6c3fc82bf1496 0x159c00e827b000e 0xe401b80210996 0x18143e689588093) (w 0x9ec02386d11096 0x132c0e282e51496 0xe401b80210aaa 0x152a023c007003a)) (q (w 0x16d4054840f0e3a 0x1e8c36b87ff138a 0x12417281c5008e 0xa6c3fc8a4b057e) (w 0x842aa827b000e 0x1e00e8039006e 0x10040168a4b0119 0x1c01b86ff0962))))) (q (q (q (q (w 0x4ea003c03703ca 0x762aa85810ffa 0x212c041851910e5 0x155406982e50dee) (w 0xbbc00e402d8ace 0xaec03a401d8162 0x1d641758958806f 0x1d8a01cc4d5037e)) (q (w 0x1a1c3ef86f1037e 0x8450784d50072 0x1da201cc007089a 0xe626a8039037e) (w 0x1bc4023c7e112b1 0x1b54489878f0093 0xe436486d70d96 0x283c26a844d000e))) (q (q (w 0x261c36a40398042 0x155400383990f1e 0xbbc023404d80ea 0x1343ba86cb0de2) (w 0x84507800700ea 0x197c1db817c809b 0x1a644c7896b0f9a 0x12fc24b84e90d2e)) (q (w 0x1ddc36584ff0de2 0x159c14d80010eea 0x113419e804c80bb 0x186c50040398072) (w 0x1b5c3e282eb0d3e 0x113450780390ef6 0x19c02740398042 0x118c35d857507ea)))) (q (q (q (w 0x8fc0a2815f08d2 0x281c19283270de6 0x13e19e8074809b 0x186c026807785ca) (w 0x1dec22687c50d3e 0xe601c80210036 0x13602082270369 0x208c15b80490ec5)) (q (w 0x8401c844d000e 0x183a03bc02100ee 0x13942088903009a 0x1d427484bf05a2) (w 0x1a6448987cd0cbe 0x159c27f86f10d2e 0x283c3ba87770eb2 0x73c003807709aa))) (q (q (w 0x13601c8021089a 0xf6c2728195007d 0x13a44c0898f12d6 0xb442aa865309fe) (w 0x1bc434b87cd0ace 0x84226803f897e 0x1c3ba804d0072 0x1d2026ca0f0eee)) (q (w 0x13626a804d1172 0xc44c0830d10e9 0x1a5c329855309d2 0x11c3e240778de2) (w 0x1134026804f05ca 0x1fa201cc0390042 0xe611680390b36 0x7b2026c34b0235)))))) (q (q (q (q (q (w 0x1dc21184570ade 0x240c0d28553092e 0x1e6425f8501131e 0x1a6c33886970ca6) (w 0xaec2b384ff0b26 0x20e2d087f680ef 0x21c2043c59b0751 0x7204dca071022)) (q (w 0x1a7c438401d89d2 0x4ca05ac9df0c1a 0x1b2a068c9ff0306 0x763ac877b003a) (w 0x225a07dc155124d 0x5542b388930aa6 0x48e2bd86c90c3a 0xefc13481751029))) (q (q (w 0x1e8c36b80d30aa6 0x18543e687cf0a16 0x1f7c2c984d90f8a 0x4d62b383270c26) (w 0x1f3409a86890f69 0x4d62b383270c2a 0x4f60a289c701f5 0x1e3c0b080770dad)) (q (w 0x4f409a891505d6 0x426a80070246 0x7b203bca0f0af6 0x195433881a512ee) (w 0x1a3434784710fbe 0x263c15d817d0d0e 0x12fc22d845700ea 0x34c27f8553092e)))) (q (q (q (w 0x1dec365805d003a 0x1dd43bb87710eb2 0x2474000800700ee 0x283c2b384d501a2) (w 0x46c1a58a10803b 0x96424683d1072e 0x13a424b84bf016a 0x1d643bd84ff0aa6)) (q (w 0x17608e80070eea 0x214403bc0fd0ffd 0x46e17285550f46 0x46c1cc802d0f39) (w 0xc441f68280805b 0xb43b4876311c2 0xcf403a805d05ca 0x27142da854b00c2))) (q (q (w 0x24745078007003a 0x27fc01c84d501a2 0x1fdc046401d89aa 0x166c0438a23143e) (w 0x11dc00e8371005b 0x38433c401d8072 0xf5418b403981b6 0x12fc45d87eb0d0e)) (q (w 0x159c24b84ff09d2 0x11ec086823880bb 0x1bc4101805d088a 0x13a42b384bf092e) (w 0x64c474405d89fe 0x8e2068c24b09da 0x1f7c3388a3905e6 0x13fc2fc85ff1086))))) (q (q (q (q (w 0x220a06dc4bf092e 0x28e41ae410d8b76 0x46e27f86630d3e 0xce2b98033081d) (w 0x1d208ec30100e9 0x197420841238572 0x27b44758900826b 0x4f62d2816d0a3a)) (q (w 0x202c511840108e9 0x50609e85a51202 0x27e403a80571099 0x1cfc0038739089a) (w 0x4f436f85a5063e 0x16942458a330e5a 0xe344f8413d87ba 0x154c27083da8287))) (q (q (w 0xd2c0a1874109d2 0x1ce409e81411422 0x169418f873f000e 0x50625f8954827b) (w 0x1c39c896d0696 0x1720abc6970ca6 0x17208ac553022a 0x10bc39a855302ae)) (q (w 0x1c39c873b0e62 0xc7c39f813d0e6e 0x15e02b893a80bb 0x13fc02b89470dbd) (w 0x100425881431202 0xc7c39f80070e72 0x1a94396813d0e6e 0x1d042ce89f900ea)))) (q (q (q (w 0x10bc39b405d80ba 0x17602e8735027a 0xf92084c10900e9 0x1004072413d92ca) (w 0x147a072c51511be 0x1cdc24e88ff0242 0x1e1c50081550dbe 0x257c0948497097e)) (q (w 0xd3c30685d90d8a 0x1a7c4ad89170696 0x194403a882d081a 0x181c18a884d0c26) (w 0x13fc072872d0c9e 0x1ce446f844d018e 0x1cbc1ab800707c6 0x302072c40100ba))) (q (q (w 0x1cbc2bd813105ca 0x13fc00387388243 0x15542dc41578e7e 0x58625881ea82b7) (w 0x281c0bac9b90c25 0x1134480846b0dbe 0x17439787d713b6 0x11540ba41858802)) (q (w 0x80403a4187940e 0x38407189170e5a 0x61406381870dbe 0x174090872f02c6) (w 0x1d2070c1610e82 0x3840f541619156 0x616236890081c3 0x7ac070c0e11059)))))))) (q (q (q (q (q (q (w 0x66613d8278830f 0x1d20d0c29100e9 0x67403a41b7852a 0x6e614c8074833b) (w 0x1d20e0c29300e9 0xa5c03a41c38566 0x31613d80c483a7 0x1d205ec0bd00e9)) (q (w 0x2ec03a40b7816e 0x79614680748177 0x1d2061c0c300e9 0x9ec15f41e784da) (w 0x68e13d81a283db 0x1d2101c30b00e9 0x22a403a42059036 0x82e41d80748413))) (q (q (w 0x1d2106c26b00e9 0x23f403a4213914e 0x88e4a28074842f 0x1d2042c08500e9) (w 0x174c03a42258722 0x8b61208074844f 0x1d2057c0af00e9 0xbe403a42378556)) (q (w 0x8ee37d80748473 0x2882076c0ed00e9 0x248403a423d84f6 0x44613d81108483) (w 0x1d20f1c1e300e9 0x98c01d402f805e 0x1cd419088b50246 0x220c003879d057a)))) (q (q (q (w 0xc8445a81ad0246 0x1c3ce82bd0e6a 0x1d62b388528077 0x2092123c03b0abd) (w 0x15fa12cc1b1048a 0x1c2c45e425d871e 0x9a61ee870884bf 0x64e17681930501)) (q (w 0x952021c04311bd 0x152a12ac0130962 0x26143a4826b83f6 0x10aa12ac2550802) (w 0x4a407383f10216 0x95420080e782fe 0xfc400a410b8962 0x26625880990fc6))) (q (q (w 0x5fe406822d04d5 0x42c0bf89930189 0x230a04cc4010132 0x4a4073854b07e6) (w 0x100404c89c50172 0x100420784b104aa 0x39e00d877a8133 0xbd2085c0990ee5)) (q (w 0x183419387dd0586 0xb8c05241298c36 0x16643d1417f84c6 0xf410d80db0b1e) (w 0xb9405987a50346 0x7c40f782bd0ee2 0x6411f877f0f3e 0x743cd80070f3a))))) (q (q (q (q (w 0x13540df875f04c6 0x17f43fa8770807b 0x16d436840db85c6 0xf4030867f01b6) (w 0x11e200cc4d50032 0x14cc42f80b312ae 0x1e7c27f87cf12ee 0x32443481b10efe)) (q (w 0x1c3ce8263014a 0x20d430987df0f92 0x1e8a01ec3270c2a 0x1e6c0b1803d0776) (w 0x1d7c1e08771003a 0x23fa064c4d5037e 0x6a427585f3135e 0x13fc32d80d111d2))) (q (q (w 0x1dfc3cf824f040e 0x6c60d6863081b7 0xb54172858f0f49 0x11e0238870837f) (w 0x4dc29e89ad0bb9 0x4dc33085dc83e3 0x6b409b421b8c12 0x6b410d8498826f)) (q (w 0x101420181968437 0x6162358184832f 0x6140468033084d 0xeec405894712be) (w 0xbf2019c4010df2 0x1cfc39b80e508aa 0x1c39c83bb0132 0x1cda019c0330dbe)))) (q (q (q (w 0xce01980e10132 0x38600380470e71 0x384072c1fb0e7d 0x88c053848c81c3) (w 0xb944b285b502d2 0x1be407081210262 0x29e2bd805d0e5e 0x82070c2690915)) (q (w 0x382016c0a7005a 0x26a043c59b010e 0x1c39c89c90262 0x26e3a0805d0e5e) (w 0x1d0404d85591231 0x174397873f010e 0xb436f80330e6a 0x4f2041c083028a))) (q (q (w 0xc9c2ac812107de 0x239c34f861b0b86 0x1cbc3a080330e6a 0x5444a1408780ba) (w 0x16840ab873f010e 0x20c246848f0b36 0xb436f805d0e5e 0x20e01981ea805b)) (q (w 0xb601680878e6e 0x91401882d70369 0x15641bc808e8137 0x13fc47f826f079a) (w 0xb3c11082151202 0x7942c783770456 0x9a4249814503da 0x18442cd87910286)))))) (w 0x17439780070e72 0x21c28a802d089a 0x10f 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(3,231),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,55314223014629288371585052),(12,4340901171719469358801734664069125),(13,1581168),(14,1843369),(15,4650127343304532453221154042129421279120498694),(16,16913277052),(18,7674638256168252850309),(22,14899544104),(23,12349120564),(24,62129319952422),(25,14429782056),(26,623994322433314951111803617320),(27,12416524340),(28,7932964730244871258176),(29,117660697698390),(30,529872492141679618573872832544),(31,37783101304556011727020085),(33,118210788663431),(35,68727060881468),(36,563012082741264444),(38,487783438496668268554298867792),(39,1384500),(43,495449289016123423),(44,35062317049477068147122196),(45,2535603292888878169749591465164820),(46,12953387048),(56,7563885733583007129735),(58,563003283292438557),(59,4280036471257237463073),(60,515044717463179285298995593348),(61,1135039063063789760),(62,118210654445701),(65,11275083816),(66,6789203555527171481652),(67,1139510772558077992),(68,4280153591239049510960),(69,52896666541324006669254792),(70,131956026753228),(75,10920940922624901677063),(76,1843415),(77,1260136400556271838589454892230186951210500102),(78,8338914727846705537171),(80,72845344589573134576918664),(82,2398346975799809409046),(85,262463238002875734110222065670),(86,1153045213423575185),(87,140754468184116),(90,4612194981813821022239),(91,86321663205428),(93,10000425012),(94,86321663090740),(96,10537312308),(97,10000310324),(98,702643465285042229),(100,9335016364531794804789),(102,4612235493319075242016),(103,1787965339640979460),(104,35063018228437492647239725),(106,170430141227027),(107,1724926489730007071),(109,291300982182429536185161573805187387392032),(114,123706333331496),(115,16107044928),(116,3121509),(117,117659959279767),(118,17181368372),(125,85771571175457),(128,13577312604388663361577),(130,118211594215559),(131,37783101133391735143342100),(132,846777896961876020),(133,118210385674304),(134,4058752127205888139302),(135,100615985537171),(136,85771907293237),(137,9224385467181551575197),(138,309519165886922849719499276354),(139,14020088513050675093573),(140,981889732597473426),(141,1069678725566299741441613373526),(142,106115556941876),(143,508963386433019926),(144,7084306410963871440936),(145,12953526324),(146,1441187617638162449),(148,71946980553112359830469520481849671702),(149,1878058223245107241),(150,20871856222),(153,14899929250),(154,228706002722886),(155,4501501007125658656809),(156,118209782235295),(157,11363757332347545362452),(160,1603350194404778052),(161,140754468864219),(165,131956429471856),(169,436884902009806879),(171,131952670531624),(172,1139537164662710374),(173,15385147558008749203476),(176,104465886789684),(178,11806353092076122742801),(181,53332085735465),(186,21542969438),(187,13134644792563941679145),(188,11474771087354705494054),(189,1153045214564720797),(190,940872212958193551189286961181),(191,2398324456700952944662),(192,89618586804285),(193,1966243),(195,138549740183592),(197,131951932645510),(198,279805884528897646888189501472),(200,1333122667527872517),(201,563012082740928557),(203,14161658060),(204,837769598262722613),(205,140752589545632),(206,828757449729155124),(207,94569275629700),(208,846777896962129972),(209,94569074032693),(211,56628540252201),(213,262472608284849956900170817540),(215,132506252140713),(216,37782732329121247551463465),(218,262460819745340580137078677510),(219,828760198978109492),(220,855785096552300596),(221,1616859344019447902),(222,4612077867333123833887),(223,77379960282356661709414453),(224,846777896961998900),(225,12416639028),(226,522453294594301981),(227,11363757335096324431892),(228,4612194981814492168233),(229,1035927981531660455),(230,1035923583082487942),(232,14094147717),(233,846774597487591476),(234,226503757791264),(235,34156139369251539911999505),(236,127557308579911),(237,176479200403543),(238,563003283426680863),(241,950360687451996212),(242,103916265185332),(243,12282388532),(244,11363757363134139375652),(246,864792845495894069),(248,495453140528062502),(249,1008926177124515936),(251,126035128867289457305755689),(253,1974497),(255,4612194981813821022249),(256,4611978782643293782038),(257,139100905775156),(258,846777897297674292),(259,292766414929264681),(260,103366375276596),(261,9334881264244320411700),(262,851275997957562420),(263,105015844151461),(265,828760199582089268),(267,828762948495392820),(269,4058752127205888139305),(271,118208037175409),(272,16108069005),(273,14094147636),(274,1049460773397741620),(275,869298094122106932),(276,10537189489),(277,1153060606586691772),(279,15570755636),(280,563003283292323869),(282,105016045478050),(283,828762946817654836),(284,475426708082676179631124676660),(285,139100570230836),(286,702644564997996597),(288,1204276),(291,140751851233366),(292,563012080190849072),(299,1387137825644027924),(300,34155954726156674057756704),(302,2535603292889062664220725773828137),(303,1607853790005067805),(306,508942495577874461),(308,131956496613585),(309,123704857116804),(311,16980443361),(319,1387141674136010772),(320,4612194981814156566564),(324,3137905),(346,25637412981),(358,3800335553099242741780),(359,131957301747884),(364,77380107905921424382885918),(371,1040449724644516002),(376,120410952949910),(379,126039962567258714640031764),(381,108203030288100962167283753),(382,62129319952454),(383,139104999973052),(385,487302628465918862921509093492559708536876),(386,1139523418888609949),(392,563012082740985904),(394,7933045816475888574517),(399,1974465),(404,463901001746030614),(411,77378373727299019824046183),(412,80273342496835),(413,8276134276314787336632057165553712),(416,1441205211435073565),(417,887298196832829572),(419,950348591616016516),(422,178125984538628),(430,886463599641382996314285588558),(431,981902929958592674),(433,16980517096),(439,1035950524204638342),(440,16912449632),(443,140754468503740),(446,13960265861),(451,20737663086),(455,115154464471885767787733033),(460,563012082741026869),(463,21542944862),(466,62129319632937),(474,13577312602189103489072),(476,16980123832),(477,2072817),(479,14020088513050674995245),(491,197369719611414),(497,14899929286),(510,1612350795918270505),(511,140752589136017),(520,196820165517382),(528,508963388580618293),(537,60480052191273),(539,14429732959),(540,1017936126030790834),(556,279807698175922018810958520351),(567,14430011413),(584,9445746397715132317841),(589,138555311210687),(593,107598678099293233249329188),(599,886432171444096440866301599782),(600,1761485),(622,7181353014),(624,196271215091815),(631,309519165997544756919495245870),(632,1135012671898640540),(647,13134604257418516176932),(651,2941237),(659,10920940892388331913233),(669,4501514517924540768297),(674,15643388477438490722354),(677,131951194325124),(684,756683909819277361),(693,14020088509751603241019),(705,1139534965237276850),(706,14020088505352482988085),(708,21542903902),(712,227057339318366),(725,257512082308639520575151480864),(726,1751958533056086060),(729,14942159966418610831366),(730,1286291),(731,6004187518583481351833409825325064),(734,188572552847382),(735,3547445),(737,4058675545121031979039),(738,711654507393851420),(741,3514649),(750,13208422760010325221414),(754,3449129),(756,3547433),(757,1769972931565568044),(759,1783483730447679532),(760,132506722082952),(765,137454121574547),(769,4169256924874264666153),(771,227055459819542),(774,3547447),(776,16980385976),(781,3547457),(782,9297978754048064987190),(786,2535563673064669834444415701450756),(789,3318087),(790,14094452012774811615326),(791,15385134060406556999730),(793,15385071003411683811348),(794,3252569),(796,257522660409538627833044402184),(799,140750441381940),(801,3318105),(804,4612194981814492069920),(805,4612235514763109081165),(806,80273342496875),(809,3416421),(810,3449189),(811,3481957),(813,4058747596118000214054),(816,3481959),(820,562997786539687967),(823,562997786539589663),(824,3481969),(829,1134987379439861884),(831,963850593599782998),(833,819735405523927094),(834,1035908187637710950),(837,1008886589873487968),(841,3137893),(846,1884387),(850,16980123831),(851,657604719426961424),(864,35062649104378444216827912),(871,1603338096756564009),(883,1441220606745387061),(884,1153060609606942930),(888,1720443784716410974),(897,1720437186975457367),(902,262472003526792244406432153644),(903,1441214007528095789),(905,33551491928950896100589612),(913,14905446628855839596585),(921,563012079855247401),(951,140754468864148),(956,11363487112520672714772),(960,37783101218961226366967837),(962,14429618245),(966,963862685005815845),(968,139104328884372),(972,197370726719591),(976,34156176199688194714189870),(981,34156213174227390322515988),(994,25636610142),(996,3383607),(999,210014909112423),(1001,29319919527915764756774934),(1003,14899929238),(1004,2056340),(1006,170427993726998),(1007,3383679),(1015,141295566454848),(1025,2398346974700297912361),(1029,1720525),(1035,16175079608),(1036,1679508),(1038,140753663434912),(1043,549495783079452719),(1044,138555311251631),(1045,968383332164452484),(1046,1761428),(1050,3416373),(1052,13758603411),(1055,34154552751087973879250964),(1057,3383655),(1060,115460348701911729183047790),(1062,210014305050718),(1063,210015110414430),(1066,68727060881478),(1067,11400650854583918886972),(1068,309521886338902304169849552916),(1069,1387141674136125481),(1070,35061247115798946364260372),(1071,35061247115800046077214740),(1074,3121463),(1075,28411786127989469291429910),(1077,4612208486566060326944),(1079,1396172513025007647),(1082,68727060881456),(1085,1085495066833854599),(1087,15385147574505182167100),(1091,25637642334),(1092,17181450423),(1095,31132238179530654026563606),(1096,11363937507118831517716),(1097,1080963974516547638),(1098,14610330271413866733609),(1099,37783433390988081605607456),(1103,69520245219352135872135336),(1104,15089914069593136472110),(1105,2150190453584401461496005454520324),(1106,175928370536496),(1112,25636356147),(1115,1720341),(1123,1212485),(1128,210014908899359),(1132,500914421643819640010504582637496452988972),(1133,1720442135448969310),(1135,14430027926),(1136,563012082740985894),(1139,210015110225951),(1140,35063018228440243976405028),(1141,140752589529248),(1152,981897982156013608),(1157,1080943079768596521),(1159,6936718953624775065733),(1160,6494006103054195196039),(1162,9298194926832661831741),(1166,1499305),(1167,14905446628856040955950),(1169,208915598811228),(1175,436884901539864605),(1176,13208364209916567019561),(1179,13134644792564008910884),(1180,108202698242201285109932073),(1182,1013398437381013534),(1184,7121262956101197283358),(1187,118211594543263),(1188,860288145685758111),(1191,7674638256169058181253),(1192,981897982155915292),(1196,208915598811196),(1199,118211594150023),(1200,14130714927699797540944),(1202,1794196),(1203,8264965591174996852832),(1205,36876406948852789460844624),(1206,1761476),(1207,1441220604597854240),(1211,25636487227),(1215,6789226075724130082855),(1218,118211594346631),(1221,228702109974550),(1222,108203030288100962167349295),(1225,1720453),(1226,563012079385387037),(1227,563003284097769503),(1235,563012080190791721),(1236,562985691240636445),(1242,1761301),(1243,3468280652822214918176),(1245,8228216242957416915008),(1248,1008892084880941089),(1250,1286277),(1252,123709957578897),(1254,123708950970527),(1255,1153060608667033757),(1256,140752589545631),(1257,1153060609606557853),(1261,118211594543254),(1263,170427993727007),(1265,139103321989303),(1266,4280153591239049347108),(1268,76473413446610668924190877),(1270,1153045214363123871),(1273,140754468626620),(1279,16175136993),(1280,175926223011869),(1281,175930249584669),(1282,123709957972128),(1291,1607818055877165076),(1293,1085495067438268552),(1294,633893310235212324460085911713),(1295,140752589668559),(1301,10920981455571303825425),(1303,1013430326641557663),(1304,86871082803233),(1305,15101075639),(1309,7932987261437885997188),(1310,2535563672459985595237813312790574),(1311,13758783636),(1312,16174735529),(1313,16174817463),(1314,1441187618913329169),(1320,563012082741264425),(1321,4169428084750654242847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdbc202837d068d 0x5a448081111016 0xcc00386f913a2 0x29e2cd8493005a) (w 0x170c02c835b0135 0x155c27f80d105fa 0x124c0a280a70dbe 0x70c0a180a904d2)) (q (w 0x1cdc308859b0f22 0x1cec043829b0106 0x17439780070e72 0xb422680330e6a) (w 0xeec39f40598a2a 0x1dc100405980b2 0x17439782e500ef 0x1cb406980590e82))) (q (q (w 0x1562041c0330e6a 0x1cfc01a887507fe 0x61c39b80070e72 0x1cbc02c87410ace) (w 0x51440e403580ba 0xd2c02a801f0206 0x13441f9837b0702 0x10941ab84a7006a)) (q (w 0xa8c14f81b30a86 0x1a7c34b85c70c1a 0x1cc43e286070b7a 0xb422680070e72) (w 0x1cb406981870e6e 0x154c04180330e6a 0x39200fc0590e82 0x7c07682e50092)))) (q (q (q (w 0x17439780070e72 0x1cdc3a0802d089a 0x231a00fc059030e 0x1cfc02481410242) (w 0x55c42786970ca6 0x1cdc00f85a100ba 0x1d04016844d030e 0x7e003873900b2)) (q (w 0xd72016c0410369 0x164c2f585390c4e 0x13fc10d403392ee 0x18fa020c4c3006b) (w 0x124a024c59f0af6 0x167c0a18269143a 0x277c51586a280b3 0x63c17b86050bc6))) (q (q (w 0x1a41c084bd00bb 0x5c40b9837d0222 0x66c4e880a9078e 0x1643b78a1f07ba) (w 0x167c190831f01ce 0x7400f80490132 0x16623484908093 0x1f3a034c1bb0821)) (q (w 0x13fc42187df0bba 0xb6122802c8107 0x1782043c4ab0952 0x3d41eb409b8106) (w 0x17842ee832b0b6e 0x13fc04181370c26 0x1e743d184c3049e 0xd8a041c1cf000e))))) (q (q (q (q (w 0x1dc2053c01f09a6 0x167412340e1863e 0x155c0b180da81cb 0x1c3ce816b0f1a) (w 0x1dc41dd87a3003e 0x13fc3d540db81ca 0x1e8c12780070f3a 0x2a400f80e50ee2)) (q (w 0x36c3cd83bb0f22 0x139c0df883e81eb 0x1e8c3c880a901ea 0x7c07287710776) (w 0x3d606d879b0b36 0x36c3cd81c30c21 0x2b404640f581ea 0x1b4437580590286))) (q (q (w 0x57c0aa814d0d6a 0x1e6c2cd80f5028a 0xeec072877101b6 0x1e740d6808280b3) (w 0x1dc400f83bb000e 0x16602c875f01ca 0x162041c9610b25 0x32402c404f809e)) (q (w 0x33a056c2d5009e 0x186c094832b0032 0x17bc315811b034a 0x247c24b84bf021a) (w 0xf417182d705c2 0x1e7c2bd826304b2 0x1c3ce84ff0efe 0x743cd8163015a)))) (q (q (q (w 0x16402780e50ee2 0x1d7a00cc3bb0f46 0x6602c8019123a 0x185429b853d10fd) (w 0xa1a01ec327014a 0x4ea027c555116e 0x7ca02cc835116e 0x1f72056c46d08d6)) (q (w 0x1c3ce40c9825a 0x424278889e819f 0x5542e240db83ce 0x58c0a686ec81cb) (w 0x4360b189c081eb 0x244208dc1630d6d 0x1bc3458209041e 0xc6405e80b7041a))) (q (q (w 0x8dc15682171292 0x58c0f3871502c2 0x57c08d80f5028a 0xa404582a880df) (w 0x6dc0358949041a 0x259c05e82130382 0x46c03781630e2a 0x5140f380f502be)) (q (w 0x2041fa80248053 0x9440b854a804b 0xaa406c80df0466 0x212012c1e70636) (w 0x205c0c1406b83ce 0x702012c02500d6 0x1bca035c1e70182 0x1c37781af008e)))))) (q (q (q (q (q (w 0x72440b86f280df 0x1c377806f003e 0x1ac16a82030042 0x5140148025029a) (w 0x238440b86ba804b 0x252416a82a9034a 0x82c0ce81090042 0x1c35386b90012)) (q (w 0x57c51880df01b2 0x9601481e7004a 0x9601280c1046d 0x1cc048820f0409) (w 0x46409f846912a2 0x3c4a480df001a 0xab2006c07f0632 0x341c68079008a))) (q (q (w 0x1fc06f800503ce 0x84410e8090801b 0x3ec03f83f5001a 0x2524086814502aa) (w 0x6e401280e5001e 0x3601280e501be 0x9c04a83f90dad 0x8e411a81c900da)) (q (w 0x36c16a84f11292 0x1b0c19081e70212 0x732014c01f0daa 0x1160f382ad042e) (w 0x5c00380290041 0x184400e8007008a 0x434006815501f6 0x70c0a2802501ca)))) (q (q (q (w 0x5e48e801e801b 0xca416680f10d81 0x5ac2a9818f04c6 0x58c054885e803b) (w 0xdc38282e5081e 0x1a0c2ad85610b46 0x1a2c2a58a4109a6 0x961a1840104d6)) (q (w 0x9fc13385b30e45 0x58c0c0804f0b56 0x16fc382809703d2 0x1c0432c8a430bd2) (w 0x5ac00e86cf031e 0x152c2a98025003e 0x1a2c1a583390c9a 0x1004003868504d6))) (q (q (w 0x1ca200ec3430cfe 0xd0c2a5801d0776 0x19ec2a98024803b 0x12f42608363003e) (w 0x152c0038685003a 0x9ac345842f0cfe 0x96217868a803b 0x2b2014c3f304d1)) (q (w 0x57c08d404588ce 0x1ae0b38070809f 0xbea036c553077d 0x27c04e406f8986) (w 0x1ce2ab80d080e3 0x4aa03cc4ff08b1 0x154c02d408183ee 0x216269801e80b7))))) (q (q (q (q (w 0x7a045c4d5003d 0xaf400f4091856e 0x25e12d801e812b 0x7a033c067003d) (w 0x19400f406180c2 0xde01b801e80cb 0x72a00fc1ef003d 0x73c0e6409d839e)) (q (w 0x2de0e7819e815b 0x25b2068c1cf03d9 0x9ac012401d803a 0x1582012c01d0cfe) (w 0xeec3be40d9806e 0x274a06dc0e70036 0x2e401240df8ae6 0x13a404040bf817e))) (q (q (w 0x396170870e8103 0x1a7413a843906bd 0xb9c214868b11be 0x1c541a9834f1476) (w 0x7ca078c401130a 0x3ee060881912ca 0x10a084c08b0ac1 0x22c06c404386ce)) (q (w 0x23a4121817c8233 0x3040c4845b0da6 0x4cc11381a10f36 0xe3c226895905aa) (w 0x1ea438a878314a2 0x14dc13084ff0246 0x46e091810909d2 0x22c090c44d14a1)))) (q (q (q (w 0x18ba094c561044a 0x1bc403486970836 0x4b624b85530ace 0x10742a286610821) (w 0x1e6c09681318832 0x1c542a984970252 0x46e091811b0ace 0x48c08d83b90f5d)) (q (w 0x46e3b9801b0ee6 0x1e9a022c4b10089 0x1dca08dc11b000e 0x1fbc0a14129863e) (w 0x2542b0412d8f5e 0xb7444a41378116 0x13a40c7873311d2 0x4b409b813d8aaa))) (q (q (w 0x1c31a87a709fe 0x46c3b987a90862 0x4b609487ad082e 0x4dc27f86350279) (w 0x1ea400387a70862 0xca209ec7ad082e 0x1e9c4ed8761018e 0x1dcc00386a5026e)) (q (w 0x4f425881f30f5e 0x1dcc2008129025a 0x4c401f41298236 0x2542b187ef0ace) (w 0x155c24b83290116 0x4b606982630036 0x2944040841d0269 0x4b43b086a50f5e))))))) (q (q (q (q (q (q (w 0x6c3d381370986 0x1ea4094879b000e 0x12ba08dc11b0ee6 0x2134424844d034a) (w 0x4a627f88430fbe 0x1c540f9835f1435 0xd5c22682fc825b 0x752098c8df0fae)) (q (w 0x70c00680e30252 0xcaa094c22f097a 0x1bb4094879b03b6 0x13443d68079049e) (w 0x3411784bd0116 0x1c3d3811b0f06 0x4d6127888e8253 0x1c3d387ad0232))) (q (q (w 0x4a43b080d30236 0x8ec2d38562827b 0x24c209fc0370116 0x4f4086813f0986) (w 0xc843d684ff07ae 0x34c08d80070f4e 0x1b4a09ec1290ec2 0xfdc07d86b7024a)) (q (w 0x24e41ab838107be 0x18243e486610c26 0x46c0d684c10546 0x1344094876101a6) (w 0x1e9c3cd813d092e 0x4f426880d9000e 0x76449c40fb8f36 0x182435b866107ee)))) (q (q (q (w 0x130444782a3049a 0x13442b08037035a 0x125c08d81290ec2 0x157a092c0070f4e) (w 0x1eb42d38135006e 0x1c3d38321024a 0x49608d81290ec2 0x22c268811f0f59)) (q (w 0xe0208fc0070f4e 0x13041fb82a302f2 0x156c01b85a7035a 0x494027811f0ac2) (w 0x1c3d38321092e 0x49608d81290ec2 0x1eb408f83a501b1 0x1c3d381250776))) (q (q (w 0x28206cc1290ec2 0x134435b812d02ce 0x18e43d6823f049a 0x1e9c08d83a50982) (w 0x32c37682f1000e 0x36406380f901ee 0x3ec08c81290ec2 0xbac21b89b68143)) (q (w 0x1c3d381ad0e2a 0x36608d810d0da6 0x93c26180f90c71 0x1ebc1dd87ad026a) (w 0x464050810d01b2 0x1e9c094876101f6 0x2172050c11b000e 0x3cc3ef87d7056a))))) (q (q (q (q (w 0xc9c0528613018e 0x29605082630236 0x96448f86430861 0xb943d783bb0f5a) (w 0x46c20b87a9014a 0x1c3d380a104c6 0xed44c68032814b 0x14e41418323097e)) (q (w 0x3943e7884d0a66 0x1ebc1dd87ad09fe 0x19c4309869f038e 0x1f2430688350cc2) (w 0x3f43ee86050c12 0x1c3d380a501ee 0x98c08d84170f52 0x3c420640338142))) (q (q (w 0xce01987610802 0x216c03680b31145 0x195c2df868f04fe 0xd5c36784ad0cb2) (w 0xfdc1c183810696 0x185432e8a450d6e 0x125c0c784c10256 0xeec3d7856705ca)) (q (w 0x2843d4878309a2 0x5c00387a70236 0x1f7c16a862c80db 0x2962f185e10256) (w 0x228c1a680ff0599 0x187c052819103c2 0x139c27585ad0e1a 0x81c3d788e90352)))) (q (q (q (w 0x269c0c780730cb6 0x2843d487830aae 0x130c08d824f09fe 0x1e9c00b806d0f5a) (w 0x1b6019879b000e 0x7c04782190345 0x21ec04b804b00a2 0x1eba002c00507ee)) (q (w 0x1eb406982010776 0x46c03687610842 0xcc3cd80070f4e 0x16d4345404b8142) (w 0xfdc04b8005129e 0x12c0a2804f021a 0x10840d3811f0f5a 0x1e9c036876101a6))) (q (q (w 0x284019879b000e 0x2fc41640058236 0x1c5402281328067 0xae015807c808b) (w 0x1b4a025c37511bd 0x3d4063817f0066 0x12c06e87610236 0x10c345804512da)) (q (w 0x221a028c0050056 0x18342a8844d0d3e 0xdd4437869d07c6 0x28c3b080510232) (w 0x1bb44b6804b01ba 0xac021868b008a 0x100400280070f4e 0x130c04d81de8057)))))) (q (q (q (q (q (w 0x9943694045849e 0x782028c11b0097 0x93c30b85e5031e 0x17c027832b0986) (w 0x15402885b5004a 0x1eb408d824f000a 0x1c3d387af0776 0x1444e2804a80a3)) (q (w 0x1ebc08d83bb0f5a 0x40c1ad80aa8097 0x43449c850b1402 0x125c26084330da6) (w 0x172c3098599015e 0x182c3e487ad0cc2 0x6b415180450c12 0x12c094876101a6))) (q (q (w 0x1543d487830f5e 0x1c3d3811b000a 0x12b2022c02b0f36 0x1f1420e84970982) (w 0x182430686610d3e 0x1e9c06981ad0546 0x114015879b000e 0x43c08683268097)) (q (w 0x1adc02f80630d16 0x13040958615148a 0x1bb400387a7000a 0x1d8409482e50cd2) (w 0x114015879b0096 0x19c00240458236 0x5fc120404b808a 0x19434585b50da6)))) (q (q (q (w 0x46c02780d300c2 0x114015879b000a 0x11400b40058096 0x92002c0050ec2) (w 0x11603f802b938a 0x54008800b0049 0x9d40628a3e8017 0x27b4234800a8023)) (q (w 0x5bc0b486a2802b 0x11142be88d88097 0x243c0e9404f8882 0x17c0124051817a) (w 0x24007802480ab 0x7f44f440098026 0x2342c1819903f2 0xd9c34e83810786))) (q (q (w 0x10c25880170116 0x1c09980330b6a 0x1c2007c009014e 0x276c258800b0d3a) (w 0x4e200823d018a 0x17e3b4855710bd 0xb8c1a0858910bd 0x20b44c9801280c7)) (q (w 0x3c009c0070802 0x1960ba86e6801f 0x80403280b30355 0x58c2aa82e510be) (w 0x11dc045807a80cb 0x186c37340678642 0x19e007806680db 0x1c62ca80590d2d))))) (q (q (q (q (w 0x1b8c05c895f0039 0x113403884010d92 0x4cc4168993002e 0x242b382e50802) (w 0x7a038c449132e 0x181c29785f91122 0x10c08280c70702 0x2e4415801d11be)) (q (w 0x155c13180630db2 0x5c22680a90ed6 0x4cc41689930ab6 0x240b180850802) (w 0x3c0338071003f 0x63c50b86ce801f 0x19e4c2802480c7 0x159c36786930b29))) (q (q (w 0x11ac00540718dde 0xd3c4cb8071128e 0x4cc4b6844d0696 0x3c00480070802) (w 0x58c0c6876280e3 0x1004003821f130a 0x5742d5407b898a 0x131403d86d505c6)) (q (w 0x4cc4b6844d0696 0x2400387b5049e 0x1edc1dd800f00f7 0xb32038c00700e2) (w 0x1f7c458407d84c6 0xd2c16686cf0ca2 0x24099896d089a 0x3e038800f136a)))) (q (q (q (w 0x12038c1590f4d 0x236a007c00f0132 0xc9a03fc1010512 0x16d40334097873e) (w 0x19e20089930026 0x1d640ee895f0dc9 0x6c20087730efa 0x4c2da801d00ce)) (q (w 0x3c28a84011326 0x2542b1401d8776 0x1d6402b86e480cf 0x1dd427f898512be) (w 0x100400387730ef6 0x28623e896a8137 0x23c050805d0ec5 0xf34002821501b6))) (q (q (w 0x884167846d0786 0x139c2b284bd0016 0xc1404a855b01be 0x1a942ce89cf13a6) (w 0x2a4021809b0772 0x20b40098033089a 0x1c007813312da 0x10e004857b003a)) (q (w 0x50202ec4ff0105 0xd2c46d86970ca6 0x159c099896d089a 0x3c3be877b0eea) (w 0x1daa007c009000e 0x26140c5408394a2 0x1da2047c401105a 0x20a04dc7b5034e)))))))) (q (q (q (q (q (q (q (w 0x98c083407d80fa 0x26c03e87b70ec6 0x4cc2268007011e 0x20b4054896d0696) (w 0x7402180090026 0x74021800f026e 0xf440eb400f8132 0x10e0048132803b)) (q (w 0x4ea03ec98d0605 0x21aa041c55510ae 0xaa047c2e50aaa 0xae200810f130a) (w 0x20aa04dc0090271 0x145c12b40098012 0x11543e940a187fa 0x29604a83b88147))) (q (q (w 0xd5c06383d70821 0x13fc20083150262 0x164077898a8157 0x98c2b3808f0106) (w 0x124068405985ca 0x24bc37940838536 0x26ec02140af8dae 0x15c37284011016)) (q (w 0x2943ba877309fe 0x4dc2d34043800e 0x10c059c08b0ab6 0x29400b87588087) (w 0x10e04c80430166 0x28e06383d10145 0x257c46f83810dde 0xcc2da800900c2)))) (q (q (q (w 0x22c003840103a2 0x58c2ab81c50daa 0x260078043000e 0x257c009c21f0025) (w 0x2ac00440a58802 0x2405587a68013 0xb5c0164009800e 0x54c52982fd0062)) (q (w 0x294371807308aa 0x1d8c27f841709ba 0x5c3b08007002e 0x2604c80430012) (w 0x237c1c080a30de5 0xcc1b3806112be 0x26d402f82e30dae 0x58c14d808b0802))) (q (q (w 0x243d6800f01ce 0xb400b8768805b 0x18ca004c0990012 0x12f4162856d0f42) (w 0x32428285070c0a 0x277c065855b10ce 0x167422a814f00ae 0x98c00387750dde)) (q (w 0x282016c29b0002 0x1674068403184c6 0xb2021c5610ab6 0x39c05289b50062) (w 0x1c01887b6805b 0x24073802d136a 0x20c01a87a6805b 0x1fbc021855f097a))))) (q (q (q (q (w 0x39c003802d06e2 0x8a2016c0090536 0x77436a86ef12be 0x7fc200826300ea) (w 0xb400480e7000e 0x2640ff87a68063 0xb401880e7000e 0x1e1449b402d8012)) (q (w 0x1a3402d86550152 0x63c262892309d2 0x1d8c35287b70ace 0x1942018c0070eea) (w 0xb34367853d0b22 0x1b8c22a896d0696 0xd44c28012806b 0x100407384ff014a))) (q (q (w 0x4e0738031136a 0x130c0c784e900b5 0x2643b040318ace 0xd4444810a806b) (w 0x1e9a01ac0130fde 0x972021c0070132 0x11ba02bc5551126 0x15c04c803101e2)) (q (w 0x159c073804309fe 0x3c0168013006a 0xcec25140138012 0x228432986710f42) (w 0x185430c8453089e 0x180c0c682071006 0x22940c78557098a 0x93c02087b102c6)))) (q (q (q (w 0xb614d800104c6 0xb4018c1a70f69 0x18444d38020805b 0xc400380410f4e) (w 0x1c14d80d1005a 0x294371402d8642 0x1da43b1824f14a6 0x87c35f4031800e)) (q (w 0x9942008985014a 0xc403d824f14a6 0xcc0574035805a 0xd420089850136) (w 0x4c004802d0062 0x131403c86ec805b 0x26405287a70f06 0x24009802d000e))) (q (q (w 0x2404c87ac8013 0x7743724009805a 0x1643b04013812a 0x29c4ff809106e2) (w 0xb604284010ac2 0x943eb88391375 0x257c36589c50072 0x1d64131801300ea)) (q (w 0x36c00b84010212 0x4e00485150036 0xc60e885b50049 0x63c4c282310d96) (w 0x1344200856101a2 0x4c28a80db0036 0x145400d810b0012 0xeec00f40138012)))))) (q (q (q (q (q (w 0x56c30a86e6803f 0xb44da801f05ca 0x20a405682ae803f 0x31400885fb0936) (w 0x2c20785f1004e 0x251c01587d705e2 0x1c34e83bb01c6 0x13442b080d1130a)) (q (w 0x4620085150036 0x1bd449780310db1 0x21aa013c401130a 0x9c172855502c6) (w 0xeec2b080d10022 0x7c28a801b09a2 0x4407a886a8037 0xdc417285550132))) (q (q (w 0x4c00f801b0776 0x1a2004c009001e 0x3e2b3835908b6 0x464ac8865053d) (w 0x1e8a009c1490379 0x1e743cf877f022a 0x643d28449000e 0x19a00dc42f0012)) (q (w 0x10bc368401f8116 0x6e002801b0012 0xcda013ca330ebd 0x13ba015c45d1282) (w 0x1c0c4bb858108b6 0x16fc3ef86910de2 0x155441382830bf2 0xb62b384ff04c6)))) (q (q (q (w 0x13fc27382510f55 0x5cc3b1858f0d5a 0x1c06880490662 0x236a018c6110b36) (w 0x278c3ba82f70d2e 0x27c37485650062 0x4441b7837d018a 0xa4249848b089a)) (q (w 0x2a425e808b0286 0x1c07387910ab6 0x11dc1b8859b0012 0x22c2ad40318036) (w 0x34430840338b36 0x6c23b83710066 0x20fa01ac0310642 0x2a40148493028a))) (q (q (w 0x5c2cd87910286 0xdc401a80398036 0xc4171801b08ee 0x10141be80c4806b) (w 0x122c088840d06de 0x50c03180290696 0x1e442ad80a90116 0xc417180350f6a)) (q (w 0x1c00483710b36 0x7a018c01b08ee 0x2c4016401f8b4a 0x1c3ba800105de) (w 0x2400f87710eb2 0x97c0bb402d81ce 0x26540164035831e 0xd43ba402d81ce))))) (q (q (q (q (w 0xb400b8a33000e 0xb6018801b01ce 0x1c1cc89a90ec5 0x1da201ac02d0062) (w 0xb401880351352 0x269c0164035802e 0x1c4a020c0350062 0x110c225861512de)) (q (w 0x33442c812b070e 0x159c0c784c10ef2 0x1c3da82ef0aaa 0x1040aa80b10f26) (w 0xb6018802d006a 0xc602489e30d91 0x28cc36481ff003d 0xc436c80070daa))) (q (q (w 0x11dc01983708063 0x63c27389e4806b 0xe416a858f0aae 0x184401a824f01a2) (w 0x1b5423b83710b36 0x1b5c01886cb000e 0x1b5201ac02d0036 0xc436580070732)) (q (w 0xb436b801b006a 0x6600c87a48037 0x10bc002402d885e 0x14004802c8063) (w 0x28ac0b886ae805b 0xbdc01485e30926 0x130c1ff8143031e 0x1c23b80710066)))) (q (q (q (w 0x1e44054859b0036 0x1fa01ac02d0042 0xbfc2c7856509ce 0x122c249844d024e) (w 0xd412781430052 0x166c003847700e2 0xb401080330f22 0x242c29340358036)) (q (w 0xbdc1ff85e30d76 0x9bc3bd84bd031e 0x20c01a876913c6 0x18443c880a90066) (w 0xb4010859b0036 0x1dc401d8108805b 0xe601880358012 0x6540a0898d0c49))) (q (q (w 0x198c348856b0b0a 0x13a414081930cb2 0x1d7c0368497097e 0x1c004879f0f3a) (w 0x5c21782e50aaa 0x52c002802d0072 0x11ec02740398012 0x4540c982dd0cda)) (q (w 0x1dfc01687330102 0x1c3ce84c30f3e 0x1e740168a510012 0xe42178009000e) (w 0xe6004814b000a 0x1c00483990f39 0x28cc3b1403b805a 0x1032020c0070eea))))))) (q (q (q (q (q (q (w 0x27340cb83d1009a 0x24f43728a05091a 0x13fc01f80b5089a 0x1ddc24b84bf09d2) (w 0x155400387590eea 0xec0698010807f 0x7c01f82e504c6 0xb400d8039002e)) (q (w 0xee02387628023 0x7c01f82e50022 0xb400d8007002e 0x7435c40118072) (w 0x63c26283ff0926 0x1dd40b885a509d2 0x4401681ff000e 0x5ea00ec01b0072))) (q (q (w 0x272201fc5a50242 0x17a451586af0242 0xfc0c781770cb2 0xb400e80410986) (w 0x269c00d80390022 0x1da008c02d0022 0x155400b876901a6 0x2a00ec0e705ca)) (q (w 0x27341fa806b145e 0x291437986bb0096 0x271401280e70cd2 0x130409586150b6a) (w 0x1e8c07382e5003a 0x2401c80110f6a 0x46016801b000e 0x58c0328445011d)))) (q (q (q (w 0x6c00b875e8037 0xd400c879f0efe 0x27fc3cd40178012 0x240088085002e) (w 0x240708010802f 0x253c02a80928037 0x8fc1fb804502ce 0x18540b2832d0d6a)) (q (w 0x8c4368810f0256 0x1d7c375818f0982 0x1e7400881b1132e 0x58c1728017000e) (w 0x5e00d80090032 0x4400b81fb0f35 0x18441b840098012 0xc200dc761002f))) (q (q (w 0x26008800903f6 0x5b424788eb0029 0x65c089800a8023 0x5a440c89cd0fb2) (w 0x5604c87a28017 0x1e7200ec0090445 0x2400680070c92 0xd600481c0805b)) (q (w 0x74a01cc0090245 0x24060403f8012 0x10e00480ba8083 0x30a022c00903c9) (w 0x240f340498012 0x13600482088097 0x3b2027c00902d5 0x2412040558012))))) (q (q (q (q (w 0x16600481e280af 0x70a02dc009045d 0x24017405f8012 0x186004811c805f) (w 0x3201bc009006d 0x2408c400d8012 0x26004805080c7 0x92028c0d711cd)) (q (w 0x7c2021c0430092 0x13c0314049835a 0x13842874005800a 0x160188004809f) (w 0x10400540318132 0x5600a80048017 0x54032c1fb0009 0x4e1758012802b))) (q (q (w 0x2401f8219016d 0x153c004c041025e 0x183434f88d0807f 0x159406982a305b2) (w 0x10343b481ad0456 0xdc02289f30b16 0x18443c8814300aa 0x1c3da80150b36)) (q (w 0x1b5a02ac065000a 0x1f2400586131406 0x6b402882a30de6 0x15401080070f6a) (w 0x5403280d3000a 0x10401a405180c6 0x19a400982d50dae 0x1402a8021002a)))) (q (q (q (w 0x1443b4805f0096 0x25fc012401380ca 0x210c0178057095a 0xc9c04b8613083a) (w 0x159c00387b5092e 0x12f4006805f0096 0x2c36b82eb00b6 0x1da400a80130de6)) (q (w 0x154010806500a2 0x2e03280e7000a 0x4e00584ff0091 0x93c00989150491) (w 0xc400c40138016 0xb6c1d9807c802b 0x21d4023805d0496 0x12fc24b88550f32))) (q (q (w 0x13a4003879d09fe 0x1e7c00580150ace 0x66018875f0062 0x21d416d82e9010d) (w 0x12fc24b8799112e 0x154c27480cf09fe 0x1e7c00580150ace 0x64006829b0062)) (q (w 0x93c01680148043 0x2c01880190042 0x13142b3853a8033 0x153c00e40218016) (w 0x8401340098012 0xc43b880cf003e 0x5600c8005002a 0xa00cc0330009)))))) (q (q (q (q (q (w 0x50424f86370046 0x183432983d901aa 0x1a7c34b82530c96 0x11dc2c9887500ba) (w 0x13a42a98567000a 0xd6c24b84ff001e 0xe00a800b10aa 0xb5449b80e912b1)) (q (w 0x158401a8189097a 0x10542a780590696 0x3e0058041003a 0x1b5448a81550079) (w 0x7c25f8002803f 0xdc4274801501a6 0xe005800508ee 0x3c001861d0075))) (q (q (w 0x641b88037000e 0x4005800508ee 0x27407580528007 0xde40fa83cd13a2) (w 0xb3c245808d06e6 0xddc014834f0ab6 0x11402181430b1e 0x145400387910b36)) (q (w 0x1400a84170016 0xc00280198c22 0xb540b4803e803f 0x4c12486ef003a) (w 0x2c12784c5074a 0x14003847706e2 0x1bc08b8a3c8027 0x2245288311071e)))) (q (q (q (w 0x1d8c27f84970f32 0x400380130eca 0x19bc27485530ace 0x93c23b801f06e2) (w 0x1400180150016 0x2c0a387808003 0x641b84003802a 0x4e031800508ee)) (q (w 0x2603081710011 0x18c00080210ee9 0x1b5200cc0070026 0x1400c80090042) (w 0x260318013000e 0x2400180210ddd 0x1c00980630022 0xe00280190b4a))) (q (q (w 0x1d8c00d802b14a1 0x1d6400380390b4a 0x11dc00080630006 0x600a800b000a) (w 0x17c0028477002d 0x93c32440038002 0x3400180630016 0x245444b40098002)) (q (w 0x159c2bd805f001e 0x13a42a98001001a 0xc00580070012 0x451980048013) (w 0x1340c4804e800b 0x13fc1c7895905aa 0x13a42a980630002 0x143ba80030016))))) (w 0x70012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1069 85),(R u121 (R u106 Z2093 106) 121),Z3570⟩,⟨Z334,(R Z1310 u28 28),(R Z2459 u64 64),Z3861⟩,⟨(R u44 (R u12 Z583 12) 44),Z1538,Z2812,Z3986⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1869 100) u108 108),(R Z3180 u64 64),Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R u44 Z2179 44),Z3635⟩,⟨(R u65 Z443 65),(R (R Z1365 u28 28) u59 59),(R u50 Z2565 50),Z3896⟩,⟨Z681,Z1606,(R Z2880 u64 64),Z4008⟩,⟨(R Z933 u114 114),(R u37 Z1908 37),(R u124 Z3307 124),Z4128⟩⟩,⟨⟨(R u1 Z104 1),Z1187,Z2332,Z3724⟩,⟨(R u106 Z504 106),Z1447,(R u50 Z2651 50),Z3941⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z4032⟩,⟨Z972,(R u37 Z1974 37),Z3341,Z4163⟩⟩,⟨⟨(R u100 Z177 100),Z1235,Z2409,Z3789⟩,⟨Z556,Z1511,(R u101 (R u85 Z2742 85) 101),Z3964⟩,⟨(R u12 Z795 12),(R u100 Z1797 100),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4056⟩,⟨(R Z1015 u28 28),(R u100 Z2044 100),Z3508,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1081 21),(R u121 Z2106 121),Z3577⟩,⟨Z363,(R Z1314 u28 28),Z2481,Z3874⟩,⟨Z621,Z1544,(R u63 Z2823 63),Z3990⟩,⟨Z883,(R u37 Z1882 37),(R Z3206 u122 122),Z4090⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1132 21),(R (R Z2219 u108 108) u123 123),Z3645⟩,⟨Z459,(R Z1389 u123 123),(R Z2615 u59 59),Z3900⟩,⟨(R Z719 u110 110),(R (R Z1630 u31 31) u64 64),(R Z2885 u64 64),Z4014⟩,⟨Z943,(R u101 Z1934 101),Z3317,Z4135⟩⟩,⟨⟨(R u65 Z126 65),Z1195,Z2345,Z3758⟩,⟨(R u12 Z515 12),(R u85 Z1481 85),(R u100 Z2679 100),Z3945⟩,⟨Z780,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4037⟩,⟨Z983,(R u101 Z1996 101),Z3434,Z983⟩⟩,⟨⟨(R Z188 u76 76),(R u57 Z1248 57),Z2417,Z3825⟩,⟨(R Z560 u76 76),Z1515,(R u50 Z2764 50),Z3968⟩,⟨Z807,(R u100 Z1801 100),(R u57 Z3111 57),Z4061⟩,⟨Z1028,(R u100 Z2049 100),Z3515,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3602⟩,⟨Z403,(R Z1336 u122 122),(R Z2486 u108 108),Z3879⟩,⟨Z647,Z1550,Z2851,Z3998⟩,⟨(R u50 Z899 50),(R u101 Z1894 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1145 21),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u60 60),Z3665⟩,⟨(R u12 Z471 12),Z1421,(R Z2620 u59 59),Z3904⟩,⟨Z724,Z1644,Z2908,Z4020⟩,⟨Z954,Z1958,Z3322,Z4148⟩⟩,⟨⟨(R u65 Z130 65),Z1201,(R u63 Z2388 63),Z3775⟩,⟨(R u12 Z521 12),(R u85 Z1493 85),(R u124 (R u100 Z2690 100) 124),Z3951⟩,⟨Z785,(R u100 Z1751 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4044⟩,⟨Z990,Z2011,Z3447,Z990⟩⟩,⟨⟨Z288,(R u121 Z1271 121),(R Z2432 u127 127),Z3829⟩,⟨(R u12 Z567 12),Z1520,Z2768,Z3976⟩,⟨Z819,(R u100 Z1845 100),(R u57 Z3124 57),Z4069⟩,⟨Z1040,Z2053,Z3522,Z1040⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),(R u44 Z2171 44),Z3617⟩,⟨(R u65 Z434 65),(R Z1340 u122 122),(R Z2537 u114 114),Z3883⟩,⟨(R Z669 u69 69),Z1591,Z2863,Z4004⟩,⟨Z920,(R u101 Z1901 101),(R u124 Z3301 124),Z4100⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1166 85),(R u101 Z2316 101),Z3694⟩,⟨(R u106 Z492 106),(R u124 Z1433 124),(R Z2644 u123 123),Z3911⟩,⟨Z760,Z1659,(R u57 Z2923 57),Z4027⟩,⟨Z962,(R u37 Z1962 37),Z3331,Z4154⟩⟩,⟨⟨(R u12 Z155 12),Z1220,(R u63 Z2398 63),Z3783⟩,⟨Z550,Z1503,(R u37 (R u21 Z2716 21) 37),Z3959⟩,⟨Z791,Z1782,(R u124 Z3096 124),Z4050⟩,⟨(R Z1010 u28 28),(R Z2033 u36 36),Z3467,(R Z1010 u28 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1282,(R u44 Z2436 44),Z3835⟩,⟨(R u44 (R u12 Z574 12) 44),Z1532,(R Z2800 u114 114),Z3982⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1860 100),(R Z3155 u127 127),Z4074⟩,⟨(R u85 Z1062 85),Z2057,Z3563,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1073 85),(R u121 (R u106 Z2096 106) 121),Z3572⟩,⟨Z344,(R Z1311 u28 28),Z2469,Z3866⟩,⟨(R (R u12 Z586 12) u28 28),Z1539,Z2813,Z3987⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1870 100) u108 108),(R Z3181 u64 64),Z4085⟩⟩,⟨⟨(R u1 Z45 1),Z1128,Z2181,Z3639⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u50 Z2567 50),Z3897⟩,⟨Z687,Z1620,(R Z2881 u64 64),Z4009⟩,⟨(R Z934 u114 114),(R u37 Z1910 37),(R u124 Z3308 124),Z4129⟩⟩,⟨⟨(R u65 Z116 65),Z1189,Z2339,Z3727⟩,⟨(R u106 Z505 106),(R u21 Z1452 21),Z2654,Z3942⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4034⟩,⟨Z980,(R u101 Z1986 101),Z3351,Z980⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1239 57),Z2412,Z3792⟩,⟨Z557,Z1512,(R u101 (R u85 Z2745 85) 101),Z3965⟩,⟨(R u12 Z796 12),(R u100 Z1798 100),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z4058⟩,⟨Z1019,Z2045,Z3509,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u121 Z2109 121),Z3578⟩,⟨Z400,Z1317,(R (R Z2482 u108 108) u110 110),Z3875⟩,⟨Z622,Z1545,(R u63 Z2824 63),Z3991⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R (R Z3207 u110 110) u122 122),Z4091⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),(R (R Z2220 u108 108) u123 123),Z3649⟩,⟨(R u12 Z460 12),(R Z1390 u123 123),(R Z2616 u59 59),Z3901⟩,⟨(R Z720 u110 110),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2893,Z4017⟩,⟨Z944,(R u101 Z1937 101),Z3318,Z4136⟩⟩,⟨⟨(R u65 Z127 65),Z1197,Z2349,Z3762⟩,⟨(R u12 Z518 12),(R u85 Z1487 85),(R u124 (R u100 Z2681 100) 124),Z3946⟩,⟨(R u12 Z782 12),Z1712,(R u121 Z2941 121),Z4040⟩,⟨Z984,(R u101 Z1998 101),Z3437,Z984⟩⟩,⟨⟨Z284,(R u57 Z1251 57),Z2421,Z3826⟩,⟨(R Z561 u76 76),Z1516,(R u50 Z2765 50),Z3971⟩,⟨Z812,Z1808,(R u57 Z3112 57),Z4063⟩,⟨Z1036,(R u100 Z2050 100),Z3517,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1105 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3614⟩,⟨Z404,(R Z1337 u122 122),(R (R Z2487 u108 108) u110 110),Z3880⟩,⟨Z648,Z1580,(R Z2856 u127 127),Z3999⟩,⟨(R u50 Z901 50),(R u101 Z1895 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4095⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),(R u37 Z2278 37),Z3668⟩,⟨(R u12 Z473 12),(R u124 Z1424 124),Z2630,Z3905⟩,⟨(R Z747 u31 31),Z1645,(R u57 Z2915 57),Z4021⟩,⟨Z956,(R u37 Z1959 37),Z3325,Z4149⟩⟩,⟨⟨Z139,Z1202,(R u63 Z2390 63),Z3776⟩,⟨(R u12 Z522 12),Z1496,(R u124 Z2691 124),Z3952⟩,⟨Z787,(R u106 (R u100 Z1753 100) 106),(R u57 (R u50 Z2951 50) 57),Z4045⟩,⟨Z992,Z2019,Z3454,Z992⟩⟩,⟨⟨Z289,(R u121 Z1274 121),(R Z2433 u127 127),Z3830⟩,⟨(R u44 (R u12 Z569 12) 44),Z1521,(R u50 Z2770 50),Z3977⟩,⟨Z823,(R u100 Z1847 100),(R u121 Z3137 121),Z4070⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2054 100),Z3524,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R u44 Z2172 44),Z3619⟩,⟨(R u65 Z437 65),Z1341,(R u50 Z2554 50),Z3884⟩,⟨(R Z670 u69 69),Z1596,Z2866,Z4005⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u124 Z3302 124),Z4124⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u101 Z2317 101),Z3719⟩,⟨(R u106 Z495 106),(R u124 Z1435 124),(R Z2645 u123 123),Z3914⟩,⟨Z763,(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z4028⟩,⟨Z967,(R u37 Z1970 37),Z3333,Z4155⟩⟩,⟨⟨(R u12 Z158 12),Z1227,(R u63 Z2399 63),Z3784⟩,⟨Z551,Z1504,(R u37 (R u21 Z2719 21) 37),Z3961⟩,⟨Z792,Z1785,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4051⟩,⟨(R Z1011 u28 28),(R Z2034 u36 36),Z3488,(R Z1011 u28 28)⟩⟩,⟨⟨Z300,Z1288,Z2437,Z3839⟩,⟨(R u12 Z576 12),Z1533,(R Z2802 u114 114),Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1865 100) u108 108),Z3158,Z4075⟩,⟨(R u85 Z1065 85),Z2061,Z3564,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2100 106) 121),Z3574⟩,⟨Z353,(R Z1312 u28 28),Z2470,Z3868⟩,⟨Z618,Z1542,(R u63 Z2814 63),Z3988⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1875 37),(R Z3184 u64 64),Z4086⟩⟩,⟨⟨(R u65 Z62 65),Z1129,(R Z2196 u59 59),Z3641⟩,⟨(R u65 Z450 65),Z1375,Z2594,Z3898⟩,⟨Z694,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2883 u64 64),Z4010⟩,⟨Z936,(R u37 Z1911 37),(R u124 Z3309 124),Z4131⟩⟩,⟨⟨(R u65 Z117 65),Z1191,Z2343,Z3730⟩,⟨(R Z506 u76 76),(R u21 Z1467 21),(R u50 Z2660 50),Z3943⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R (R u57 Z2929 57) u59 59),Z4035⟩,⟨Z981,(R u101 Z1987 101),Z3388,Z981⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1242 57),Z2413,Z3817⟩,⟨Z558,Z1513,(R u101 (R u85 Z2746 85) 101),Z3966⟩,⟨Z797,(R u100 Z1799 100),Z3105,Z4059⟩,⟨Z1020,Z2046,Z3510,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3579⟩,⟨Z401,Z1326,(R (R Z2483 u108 108) u110 110),Z3876⟩,⟨(R Z643 u5 5),Z1546,Z2829,Z3992⟩,⟨(R u50 Z896 50),(R u101 Z1891 101),(R (R Z3209 u110 110) u122 122),Z4092⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1141 21),(R (R Z2221 u108 108) u123 123),Z3661⟩,⟨(R u12 Z462 12),(R Z1391 u123 123),(R Z2618 u59 59),Z3902⟩,⟨(R Z721 u110 110),(R (R Z1632 u28 28) u64 64),Z2894,Z4018⟩,⟨Z945,(R u101 Z1941 101),Z3319,Z4137⟩⟩,⟨⟨(R u65 Z128 65),Z1199,Z2382,Z3763⟩,⟨(R u12 Z519 12),(R u85 Z1488 85),(R u124 Z2682 124),Z3947⟩,⟨(R u12 Z783 12),(R (R Z1734 u36 36) u42 42),(R u121 Z2942 121),Z4041⟩,⟨Z985,(R u101 Z1999 101),Z3439,Z985⟩⟩,⟨⟨Z285,(R u121 Z1265 121),Z2426,Z3827⟩,⟨(R Z563 u76 76),Z1518,(R u50 Z2766 50),Z3972⟩,⟨Z813,Z1811,(R u63 (R u57 Z3117 57) 63),Z4065⟩,⟨Z1037,Z2051,Z3519,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3615⟩,⟨Z405,(R Z1338 u122 122),Z2488,Z3881⟩,⟨(R Z665 u69 69),Z1584,Z2859,Z4000⟩,⟨(R u50 Z903 50),(R u101 Z1896 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4096⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R u37 Z2285 37),Z3670⟩,⟨Z476,(R u124 Z1427 124),(R Z2641 u123 123),Z3908⟩,⟨(R Z749 u31 31),Z1651,(R u57 Z2917 57),Z4024⟩,⟨Z957,(R u37 Z1960 37),Z3327,Z4150⟩⟩,⟨⟨Z141,Z1206,(R u63 Z2392 63),Z3778⟩,⟨Z528,Z1500,(R u124 (R u100 Z2693 100) 124),Z3954⟩,⟨(R u12 Z789 12),(R u106 Z1756 106),(R u57 Z2953 57),Z4046⟩,⟨Z995,Z2025,Z3460,Z995⟩⟩,⟨⟨Z293,(R u121 Z1277 121),(R Z2434 u127 127),Z3832⟩,⟨(R u12 Z570 12),Z1525,(R u50 Z2771 50),Z3979⟩,⟨(R Z829 u76 76),(R u100 Z1848 100),(R u121 Z3138 121),Z4072⟩,⟨(R u85 Z1060 85),(R u100 Z2055 100),Z3525,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1110 85),(R u44 Z2175 44),Z3620⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u50 Z2562 50),Z3885⟩,⟨Z671,(R Z1601 u127 127),Z2869,Z4006⟩,⟨Z926,(R u37 Z1906 37),(R u124 Z3303 124),Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u101 Z2320 101),Z3721⟩,⟨Z502,(R u124 Z1438 124),Z2647,Z3916⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z4029⟩,⟨Z970,(R u37 Z1971 37),Z3337,Z4158⟩⟩,⟨⟨(R Z164 u36 36),Z1233,(R u63 Z2401 63),Z3786⟩,⟨Z554,Z1507,(R u37 (R u21 Z2720 21) 37),Z3962⟩,⟨Z793,(R Z1787 u36 36),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4052⟩,⟨(R Z1013 u28 28),(R u100 Z2042 100),Z3500,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z323 u5 5),Z1305,(R u44 Z2446 44),Z3841⟩,⟨(R u44 (R u12 Z578 12) 44),Z1536,Z2806,Z3984⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1866 100) u108 108),Z3178,Z4077⟩,⟨(R u85 Z1066 85),Z2064,Z3566,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1080 21),(R u121 Z2102 121),Z3575⟩,⟨Z359,Z1313,Z2471,Z3873⟩,⟨Z619,Z1543,(R u63 Z2815 63),Z3989⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),(R (R Z3205 u110 110) u122 122),Z4089⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),Z3644⟩,⟨Z455,Z1384,Z2604,Z3899⟩,⟨Z709,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2884 u64 64),Z4013⟩,⟨Z941,(R u101 Z1932 101),(R Z3314 u127 127),Z4134⟩⟩,⟨⟨(R u65 Z118 65),Z1193,Z2344,Z3756⟩,⟨Z512,(R u85 Z1475 85),(R u124 Z2678 124),Z3944⟩,⟨(R u12 Z778 12),(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4036⟩,⟨Z982,(R u101 Z1995 101),Z3432,Z982⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1245 57),Z2415,Z3823⟩,⟨(R Z559 u76 76),Z1514,Z2753,Z3967⟩,⟨Z805,(R u100 Z1800 100),(R u63 (R u57 Z3106 57) 63),Z4060⟩,⟨Z1023,(R u100 Z2048 100),Z3512,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3598⟩,⟨Z402,Z1328,(R (R Z2484 u108 108) u110 110),Z3877⟩,⟨Z645,Z1547,Z2838,Z3997⟩,⟨(R u50 Z898 50),(R u101 Z1892 101),(R (R Z3210 u110 110) u122 122),Z4093⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),(R u44 (R u12 Z2230 12) 44),Z3663⟩,⟨(R u12 Z470 12),(R Z1393 u123 123),(R Z2619 u59 59),Z3903⟩,⟨(R Z723 u110 110),Z1639,Z2905,Z4019⟩,⟨Z946,(R Z1957 u110 110),Z3321,Z4139⟩⟩,⟨⟨(R u65 Z129 65),Z1200,(R u63 Z2385 63),Z3764⟩,⟨(R u12 Z520 12),(R u85 Z1490 85),(R u100 Z2683 100),Z3948⟩,⟨(R u12 Z784 12),(R u106 (R u100 Z1749 100) 106),(R u121 Z2944 121),Z4043⟩,⟨Z989,(R u101 Z2000 101),Z3446,Z989⟩⟩,⟨⟨Z287,(R u121 Z1268 121),(R Z2431 u127 127),Z3828⟩,⟨(R u12 Z566 12),Z1519,Z2767,Z3974⟩,⟨Z818,Z1817,(R u63 (R u57 Z3118 57) 63),Z4066⟩,⟨Z1038,Z2052,Z3521,Z1038⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1107 85),Z2170,Z3616⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),(R u57 (R u50 Z2490 50) 57),Z3882⟩,⟨(R Z666 u69 69),Z1585,Z2860,Z4003⟩,⟨Z904,(R u101 Z1898 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4099⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R u101 Z2313 101),Z3690⟩,⟨Z491,(R u124 Z1429 124),(R Z2642 u123 123),Z3909⟩,⟨Z757,Z1658,(R u57 Z2918 57),Z4025⟩,⟨Z959,(R u37 Z1961 37),Z3328,Z4152⟩⟩,⟨⟨(R u12 Z149 12),Z1214,(R u63 Z2394 63),Z3780⟩,⟨Z531,Z1501,(R u37 (R u21 Z2710 21) 37),Z3957⟩,⟨(R u12 Z790 12),Z1765,(R u57 (R u50 Z2955 50) 57),Z4048⟩,⟨Z999,Z2031,Z3465,Z999⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1280 121),Z2435,Z3833⟩,⟨(R u44 (R u12 Z572 12) 44),Z1527,Z2777,Z3981⟩,⟨Z830,(R u100 Z1856 100),(R u121 Z3150 121),Z4073⟩,⟨(R u85 Z1061 85),(R u100 Z2056 100),Z3545,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R u44 Z2177 44),Z3632⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u50 Z2563 50),Z3886⟩,⟨Z677,(R Z1603 u127 127),Z2875,Z4007⟩,⟨(R Z932 u114 114),(R u37 Z1907 37),Z3306,Z4127⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R Z2325 u110 110),Z3722⟩,⟨(R u106 Z503 106),(R Z1441 u76 76),(R u50 Z2648 50),Z3940⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z4030⟩,⟨Z971,(R u37 Z1972 37),Z3339,Z4159⟩⟩,⟨⟨(R u100 Z174 100),Z1234,(R u63 Z2402 63),Z3787⟩,⟨Z555,Z1510,(R u101 (R u85 Z2736 85) 101),Z3963⟩,⟨(R u12 Z794 12),(R u100 Z1796 100),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4055⟩,⟨(R Z1014 u28 28),(R u100 Z2043 100),Z3501,(R Z1014 u28 28)⟩⟩,⟨⟨Z331,(R Z1309 u28 28),(R u44 Z2448 44),Z3854⟩,⟨(R u44 (R u12 Z580 12) 44),Z1537,(R u63 Z2811 63),Z3985⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1868 100) u108 108),(R Z3179 u64 64),Z4083⟩,⟨(R u85 Z1068 85),(R u57 Z2083 57),Z3568,(R u85 Z1068 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
