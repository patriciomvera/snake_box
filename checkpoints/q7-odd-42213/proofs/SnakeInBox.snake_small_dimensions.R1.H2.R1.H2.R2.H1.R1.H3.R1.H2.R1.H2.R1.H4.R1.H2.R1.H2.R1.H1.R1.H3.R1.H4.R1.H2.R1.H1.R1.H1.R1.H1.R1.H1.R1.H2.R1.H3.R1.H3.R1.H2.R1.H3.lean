import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2695281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033368672) (lf 57349) (lf 57349)) (lf 12819226767) (lf 1540278906820018198) (lf 3309875)) (node (lf 112161729912964) (lf 4094124083) (lf 123710025179345) (lf 3318163)) (node (lf 3959676955) (lf 9445602264933595545760) (lf 62129856897071) (lf 98965710602256)) (node (lf 783718705347707014) (lf 14832738501) (lf 210014103650366) (lf 116560312827956))) (node (node (node (lf 2483101701) (lf 1925240) (lf 2483101701) (lf 2483101701)) (lf 62126769446929) (lf 6241869909) (lf 3506497)) (node (lf 7674638256168252833928) (lf 68723839311925) (lf 1603340847750594596) (lf 3359079)) (node (lf 10551960982613777367054) (lf 6778560517) (lf 1657386792527724592) (lf 13087522846)) (node (lf 8560118009301034123428) (lf 100949364644900102929432590) (lf 3350935) (lf 12885737536))) (node (node (lf 2617319431) (lf 132504104607913) (lf 123709890928845) (lf 3162443)) (node (lf 696341) (lf 1135012671898730668) (lf 16108036264) (lf 3441009)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 1666398938913718322) (lf 1597603)) (node (lf 1532067) (lf 62128917192721) (lf 3244315) (lf 876611))) (node (node (lf 1140924421) (lf 103916265447573) (lf 6376087583) (lf 3391829)) (node (lf 5838659591) (lf 12819325087) (lf 68726792429613) (lf 3391869)) (node (lf 125905424130181) (lf 1925327) (lf 1711436586065559612) (lf 105564391079976)) (node (lf 12684992653) (lf 51132995510293) (lf 3408169) (lf 131955623329876)))) (node (node (node (node (lf 1106053) (lf 15772450916) (lf 1106053) (lf 1106053)) (lf 35737416622121) (lf 1794139) (lf 3473717)) (node (lf 96217938927759) (lf 12819341499) (lf 8302034753247350751392) (lf 3473761)) (node (lf 120407194820755) (lf 1597507) (lf 7449927727) (lf 9664380944)) (node (lf 26940786647049) (lf 14832738445) (lf 141303419248833) (lf 12080431156))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 106114751783081) (lf 6510321749) (lf 3227973)) (node (lf 5570224147) (lf 4094074925) (lf 129757943210148) (lf 3506535)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 9445818464107210014928) (lf 125354929586206)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 3547567) (lf 12885884992))) (node (node (lf 4764917767) (lf 8855301943827497320616) (lf 1826911) (lf 3293515)) (node (lf 3556941829) (lf 4362592315) (lf 876643) (lf 3391859)) (node (lf 55528357437477) (lf 180325276237892) (lf 3080313) (lf 15033720928)) (node (lf 4094042157) (lf 132505178595473) (lf 3490077) (lf 16107044931))) (node (node (lf 139273) (lf 103366442524820) (lf 105784551419033653416149022) (lf 3539285)) (node (lf 10671546515) (lf 1441187619047702576) (lf 139104396091621) (lf 3506557)) (node (lf 8412490009117514285188) (lf 1679437) (lf 140754468831452) (lf 11274993704)) (node (lf 3288719399) (lf 12544200348022960848916) (lf 3162411) (lf 15301640278)))) (node (node (node (node (lf 1335431) (lf 876646) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 6376087635) (lf 3277119)) (node (lf 927837191354310790) (lf 35738222026805) (lf 9445746396616225063072) (lf 3162467)) (node (lf 6241624085) (lf 811075) (lf 1974385) (lf 15771762704)) (node (lf 1333091880732491784) (lf 5436465223) (lf 3162371) (lf 12080578612))) (node (node (lf 11074084997) (lf 132504104607919) (lf 68725718556749) (lf 3211591)) (node (lf 84672462880915) (lf 106115557187765) (lf 61029808365639) (lf 3342701)) (node (lf 123705863954577) (lf 1026937276495052932) (lf 9445818464106941382832) (lf 131951999451166)) (node (lf 876603) (lf 62128917192783) (lf 3227927) (lf 704579))) (node (node (lf 11208302727) (lf 11289668610479358230546) (lf 53332690001999) (lf 3359055)) (node (lf 117110136283269) (lf 4228341791) (lf 1941613) (lf 3424633)) (node (lf 55528894341157) (lf 647245) (lf 8389615707) (lf 1335403)) (node (lf 7315234853) (lf 1080978823360118928) (lf 3227941) (lf 16912449603))) (node (node (lf 92918464454789) (lf 104465954029718) (lf 1843297) (lf 3473751)) (node (lf 153933104447496) (lf 175926223028272) (lf 139104127590605) (lf 3408255)) (node (lf 56627600613383) (lf 5436448781) (lf 1153060608667254972) (lf 11275165736)) (node (lf 3154436111) (lf 118761551593620) (lf 3309867) (lf 16107044950)))) (node (node (node (node (lf 873787397950718084) (lf 16912449638) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 53332555817045) (lf 3375425)) (node (lf 10035389090457605750792) (lf 68723570860085) (lf 59930162520133) (lf 3391845)) (node (lf 1279072875734794252) (lf 6778626117) (lf 62129722499121) (lf 92369580261406)) (node (lf 128105521160357) (lf 7449731143) (lf 3252619) (lf 116561118134336))) (node (node (lf 13221798021) (lf 106114751766673) (lf 105181121531399715726983244) (lf 3424585)) (node (lf 5704425491) (lf 139101174472885) (lf 1612345298024710182) (lf 3309935)) (node (lf 303139) (lf 5839052807) (lf 1007667) (lf 12080930868)) (node (lf 1532077) (lf 62128917192781) (lf 3424537) (lf 15301640259))) (node (node (lf 1140924423) (lf 1387141674136125476) (lf 53332689936415) (lf 3244369)) (node (lf 2080563219) (lf 106115691405471) (lf 68727060930637) (lf 3539321)) (node (lf 99517413531813) (lf 1794253) (lf 2072701) (lf 983075)) (node (lf 15906250925) (lf 6107619411) (lf 3227943) (lf 125358553464916))) (node (node (lf 5167521805) (lf 106115288703145) (lf 193520556818524) (lf 3178845)) (node (lf 18790662152) (lf 106115557171377) (lf 9298240007368015970476) (lf 3539327)) (node (lf 11745435815) (lf 100344827939109294114897932) (lf 7449862207) (lf 138549740404776)) (node (lf 91277957943850287122137102) (lf 47834326425623) (lf 3211569) (lf 15033221216))))) (node (node (node (node (node (lf 548871) (lf 138553498501216) (lf 548871) (lf 548871)) (lf 16040452239) (lf 1540282755446259734) (lf 3375413)) (node (lf 1171471) (lf 8254890043) (lf 141302345490649) (lf 3375457)) (node (lf 6107160603) (lf 9445602264933595480224) (lf 7584211023) (lf 105562780467216)) (node (lf 1384489) (lf 15906480325) (lf 141304224686305) (lf 12080300084))) (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 91880723694654925561987088) (lf 8389369947) (lf 3522881)) (node (lf 1204243) (lf 4362575917) (lf 1603336999258325028) (lf 3408231)) (node (lf 88521357615255) (lf 55531042086981) (lf 132507192107241) (lf 116558836432926)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 3416479) (lf 12885778496))) (node (node (lf 4764803079) (lf 132503030800529) (lf 139103322218709) (lf 3195211)) (node (lf 3556941829) (lf 1135011022429913260) (lf 1925227) (lf 3457393)) (node (lf 1368227) (lf 5436399685) (lf 3080313) (lf 14228414548)) (node (lf 1925307) (lf 101553901350691461298487312) (lf 3293467) (lf 1925187))) (node (node (lf 2751537157) (lf 101716973625493) (lf 6376054863) (lf 3424597)) (node (lf 47830836371475) (lf 12819226783) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 125906229502117) (lf 1794243) (lf 14020088513050138345532) (lf 11274838056)) (node (lf 15906349229) (lf 1531274456545771588) (lf 3424553) (lf 14228062292)))) (node (node (node (node (lf 1204357) (lf 131956697071716) (lf 1204357) (lf 1204357)) (lf 62125695688745) (lf 6376104027) (lf 3506485)) (node (lf 113810124972175) (lf 12685107355) (lf 9445746397716005191840) (lf 3490145)) (node (lf 120409073901723) (lf 565315) (lf 110620845065368920025317422) (lf 123154966773776)) (node (lf 1333091880732508196) (lf 15906480269) (lf 141304157569216) (lf 12080472116))) (node (node (node (lf 4630814725) (lf 16912449656) (lf 4630814725) (lf 4630814725)) (lf 97318524493969) (lf 68725987057741) (lf 3293509)) (node (lf 10134659219) (lf 68723570810925) (lf 127558718357668) (lf 3539303)) (node (lf 8191210140627843104910) (lf 117111747289221) (lf 9445818464107210014896) (lf 10604036126)) (node (lf 385069) (lf 1712209) (lf 3383707) (lf 138551351017536))) (node (node (lf 4765048839) (lf 8855301943827497320592) (lf 53332690034775) (lf 3342667)) (node (lf 5704425477) (lf 35738356146207) (lf 1007723) (lf 3252619)) (node (lf 29139809902597) (lf 180324605132808) (lf 3080313) (lf 15302156388)) (node (lf 7315267629) (lf 132506252353741) (lf 3522845) (lf 16107724912))) (node (node (lf 2751602697) (lf 101167217803412) (lf 123710025195679) (lf 3359063)) (node (lf 10671546503) (lf 1441187619047702576) (lf 132507057823949) (lf 3539325)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 140754468831420) (lf 123156577386536)) (node (lf 4228259887) (lf 1531274456545656852) (lf 3195179) (lf 835670)))) (node (node (node (node (lf 1597575) (lf 1925222) (lf 1597575) (lf 1597575)) (lf 26941055115281) (lf 104576584825608357357961242) (lf 3309887)) (node (lf 1187857) (lf 4362575931) (lf 6913040483) (lf 3309923)) (node (lf 1279055281267048460) (lf 1614019) (lf 62129856946257) (lf 9664659472)) (node (lf 97318121824421) (lf 6376005711) (lf 3187075) (lf 138550545711156))) (node (node (lf 11074117765) (lf 132503030849681) (lf 6241820749) (lf 3293511)) (node (lf 1220629) (lf 139101174472891) (lf 61029808136231) (lf 3211631)) (node (lf 123708011454623) (lf 5839118407) (lf 9445818463007429755056) (lf 10604183582)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 3277079) (lf 1597526))) (node (node (lf 10134610055) (lf 1482805) (lf 6510338135) (lf 3457359)) (node (lf 98966046916740) (lf 4228243487) (lf 68727060930661) (lf 3449251)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 8389615675) (lf 1925283)) (node (lf 7315365933) (lf 5839167571) (lf 3309861) (lf 16913031292))) (node (node (lf 79174032212100) (lf 12953526453) (lf 53332690051153) (lf 3490135)) (node (lf 153933104447496) (lf 175926223011888) (lf 139104127590573) (lf 3441023)) (node (lf 10846892702916925472774) (lf 6241755205) (lf 8255299679) (lf 15771959336)) (node (lf 7449468967) (lf 120960574849172) (lf 3326251) (lf 983126)))) (node (node (node (node (lf 1089541) (lf 16107044971) (lf 1089541) (lf 1089541)) (lf 35737416572945) (lf 68725987057755) (lf 3408193)) (node (lf 10035389090457605734408) (lf 8389107771) (lf 55531981545509) (lf 3424613)) (node (lf 1302559) (lf 5167947781) (lf 1657386792662171728) (lf 98966650126366)) (node (lf 128104447385737) (lf 5302181903) (lf 3260675) (lf 12885606464))) (node (node (lf 1105927) (lf 132504104607917) (lf 123709890978005) (lf 3457353)) (node (lf 3556941843) (lf 139101174472877) (lf 1612349146650951718) (lf 3342703)) (node (lf 319523) (lf 6912794631) (lf 811091) (lf 12886237248)) (node (lf 1925293) (lf 7584096337) (lf 3473689) (lf 15302418532))) (node (node (lf 2751537159) (lf 1387141674136125460) (lf 6510338079) (lf 3293521)) (node (lf 5838659603) (lf 12953575599) (lf 68727060930605) (lf 3187075)) (node (lf 125905692598437) (lf 1925325) (lf 68727732019293) (lf 1335416)) (node (lf 12684992677) (lf 5839151123) (lf 3260711) (lf 14227914836))) (node (node (lf 112709673787525) (lf 105565532881064) (lf 1585320401457348688) (lf 3277149)) (node (lf 18790645768) (lf 106115557105825) (lf 1957999) (lf 86871082516496)) (node (lf 96218610196615) (lf 14027432133) (lf 210014909087838) (lf 105565196386356)) (node (lf 12819243183) (lf 52232641372183) (lf 3326257) (lf 15033262176))))) (node (node (node (node (node (lf 548883) (lf 15301656676) (lf 548883) (lf 548883)) (lf 8781505959783715618958) (lf 1777876) (lf 3391797)) (node (lf 9961593105864873598982) (lf 4228341811) (lf 123709622460577) (lf 3408225)) (node (lf 10404369013426501148690) (lf 9445602264933327044768) (lf 7584210991) (lf 13087408144)) (node (lf 26940786663461) (lf 13758931085) (lf 141304224686273) (lf 123157382692916))) (node (node (node (lf 2483134469) (lf 16913358972) (lf 2483134469) (lf 2483134469)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3547567)) (node (lf 1543675923) (lf 68723839311917) (lf 1603340847750348836) (lf 3424615)) (node (lf 88521357582479) (lf 55531042021381) (lf 132507057856689) (lf 10603905054)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 3449251) (lf 15772155968))) (node (node (lf 1543626759) (lf 132504104607889) (lf 139103322218701) (lf 3244363)) (node (lf 5704425477) (lf 1564735) (lf 893035) (lf 3482023)) (node (lf 1351717) (lf 4765294601) (lf 3080313) (lf 704547)) (node (lf 1053944579064430754) (lf 132506252353743) (lf 3391773) (lf 1597547))) (node (node (lf 73733) (lf 103915996881045) (lf 6376054815) (lf 3473749)) (node (lf 47830836371463) (lf 1581121) (lf 110016824881924623630434348) (lf 3441021)) (node (lf 125906229436549) (lf 1925339) (lf 1711436585126035516) (lf 13087604776)) (node (lf 15906218125) (lf 1531274456545771540) (lf 3457321) (lf 138552693194836)))) (node (node (node (node (lf 1335429) (lf 15301804132) (lf 1335429) (lf 1335429)) (lf 35737416622097) (lf 6241869907) (lf 3522869)) (node (lf 113811198828687) (lf 104466222637210) (lf 9445746397716005126304) (lf 3514795)) (node (lf 102265185853586) (lf 581699) (lf 132507191861423) (lf 125353990062096)) (node (lf 1333088032240467976) (lf 8707854109071898083468) (lf 141304157438144) (lf 15772057652))) (node (node (lf 9463472261) (lf 132503030849705) (lf 6510321741) (lf 3342661)) (node (lf 10403094675) (lf 8389107765) (lf 129757741613220) (lf 3178861)) (node (lf 8191210140627843072142) (lf 125908377182341) (lf 8892402629997261095088) (lf 10604077086)) (node (lf 483373) (lf 6510223439) (lf 3293455) (lf 14227767363))) (node (node (lf 9597689991) (lf 3959857203) (lf 6510338139) (lf 3391821)) (node (lf 5704687637) (lf 4362592303) (lf 1941739) (lf 3375481)) (node (lf 55528894308389) (lf 180325276237832) (lf 3080313) (lf 835619)) (node (lf 4094009381) (lf 123709085556881) (lf 3522847) (lf 983107))) (node (node (lf 335881) (lf 103366241058964) (lf 123710025097375) (lf 3408215)) (node (lf 86871553228934) (lf 175926223028284) (lf 139104396091597) (lf 3359103)) (node (lf 1368103) (lf 6241787981) (lf 140754468700348) (lf 125355600674856)) (node (lf 7449485359) (lf 120960776315076) (lf 3244331) (lf 876630)))) (node (node (node (node (lf 1335443) (lf 16107044966) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 122060556427418) (lf 3326271)) (node (lf 44531361882121) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1279072873453092876) (lf 1613893) (lf 62129856946225) (lf 138548129792016)) (node (lf 101716705222823) (lf 7449747535) (lf 3195139) (lf 12885450816))) (node (node (lf 13221601413) (lf 106114751766697) (lf 8389369941) (lf 3375433)) (node (lf 172051) (lf 139100906021045) (lf 1612349146651181126) (lf 3244399)) (node (lf 123708011454609) (lf 6912860231) (lf 1007715) (lf 138549069316126)) (node (lf 1433773) (lf 7583965261) (lf 3375385) (lf 15033172035))) (node (node (lf 11208351879) (lf 33538661834789) (lf 53332690001951) (lf 3178833)) (node (lf 116558232961156) (lf 11732417495893935505438) (lf 62129722662989) (lf 3473785)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 1007707) (lf 16107044899)) (node (lf 11879686309) (lf 6107603027) (lf 3326245) (lf 14227783764))) (node (node (lf 92368171745412) (lf 12416622761) (lf 1585320401457348688) (lf 3539287)) (node (lf 18790662164) (lf 106115691421881) (lf 130307497500845) (lf 3473791)) (node (lf 10847144904496058220550) (lf 7315497029) (lf 8255299647) (lf 131952670539816)) (node (lf 4228243471) (lf 990910679573102740) (lf 3522863) (lf 16912449622)))) (node (node (node (node (lf 872488965) (lf 16108052592) (lf 872488965) (lf 872488965)) (lf 62126769446953) (lf 6510321755) (lf 3440961)) (node (lf 7674638256168252850316) (lf 35738221977645) (lf 59930162274341) (lf 3457381)) (node (lf 52231030431767) (lf 6778691653) (lf 1657386792662171696) (lf 105563719991326)) (node (lf 128105521225897) (lf 7449862223) (lf 3293443) (lf 123158187999296))) (node (node (lf 1006706695) (lf 132503030833297) (lf 139103322218715) (lf 3490121)) (node (lf 172037) (lf 139100905971885) (lf 132506789388457) (lf 3375473)) (node (lf 417827) (lf 56630687948871) (lf 811059) (lf 548899)) (node (lf 1532079) (lf 6510223377) (lf 3490073) (lf 835651))) (node (node (lf 73735) (lf 1387137825643986964) (lf 6376087639) (lf 3162451)) (node (lf 2080563207) (lf 12953575583) (lf 62129722466349) (lf 3219847)) (node (lf 99517145063557) (lf 1695939) (lf 1711436586065690716) (lf 16912769148)) (node (lf 11611185293) (lf 102157552558725185994768402) (lf 3309863) (lf 14227955796))) (node (node (lf 112711552868493) (lf 1531963) (lf 193520556818512) (lf 3211615)) (node (lf 1269787) (lf 7121298999747529801888) (lf 7584211047) (lf 10939924496)) (node (lf 11342766215) (lf 15906513101) (lf 210014909087806) (lf 12080144436)) (node (lf 11879702671) (lf 1540282755446358086) (lf 3227955) (lf 15772418144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 1835225) (lf 3424565)) (node (lf 87420906365063) (lf 4228341787) (lf 141302345441441) (lf 3440993)) (node (lf 102815008776339) (lf 9445602263833815416992) (lf 7449927759) (lf 116557896908816)) (node (lf 22542605918217) (lf 15906611405) (lf 141304224555201) (lf 125356405981236))) (node (node (node (lf 2483200005) (lf 16107110512) (lf 2483200005) (lf 2483200005)) (lf 91882494649641645491191824) (lf 68725987057749) (lf 3178821)) (node (lf 1812127763) (lf 8389140541) (lf 129757943210180) (lf 3457383)) (node (lf 8191075032088930599054) (lf 97926681115943859833552900) (lf 141303419314353) (lf 123155906297886)) (node (lf 8560118009301034123400) (lf 14027448463) (lf 3514795) (lf 131954281152576))) (node (node (lf 2617434119) (lf 7084346957107568115856) (lf 139103053717709) (lf 3260747)) (node (lf 5704687637) (lf 35738356244511) (lf 909419) (lf 3359091)) (node (lf 29140078370853) (lf 5436399625) (lf 3080313) (lf 1335382)) (node (lf 3288703013) (lf 123709085573265) (lf 3440925) (lf 1925315))) (node (node (lf 2751602697) (lf 103366442524836) (lf 6375989279) (lf 3490133)) (node (lf 10256777031044682629126) (lf 35738356260913) (lf 110016824868412175078228012) (lf 3473789)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 139104127525053) (lf 116559507521576)) (node (lf 1433647) (lf 1531270608053633044) (lf 3522857) (lf 15033172054)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 8255152219) (lf 3211583)) (node (lf 927837190414786694) (lf 1548349) (lf 9445746397715736690848) (lf 3539297)) (node (lf 4093812749) (lf 680003) (lf 131407344681134) (lf 9664512016)) (node (lf 1333091880732508168) (lf 1695823) (lf 141303352131776) (lf 131953475846196))) (node (node (lf 10000343173) (lf 106114751783057) (lf 8389402717) (lf 3162439)) (node (lf 10403111059) (lf 8389107757) (lf 1062977070777794724) (lf 3309933)) (node (lf 106113677910161) (lf 1026932878448541828) (lf 9445818464107209818288) (lf 15771877406)) (node (lf 876591) (lf 7583965263) (lf 3522833) (lf 14228676692))) (node (node (lf 10134560903) (lf 3557187603) (lf 53332690034719) (lf 3490125)) (node (lf 117110136283283) (lf 4362592287) (lf 1958123) (lf 3408249)) (node (lf 55528088969221) (lf 180325276221448) (lf 1024123) (lf 1335398)) (node (lf 3020201997) (lf 132506252353681) (lf 3178789) (lf 1597560))) (node (node (lf 92918464454791) (lf 846777897163456660) (lf 122610177917086) (lf 3424599)) (node (lf 1543675913) (lf 1441187619047702576) (lf 139104396091565) (lf 3383707)) (node (lf 56628003282983) (lf 7315529805) (lf 139104060407996) (lf 11275124776)) (node (lf 4228243495) (lf 120960776315028) (lf 3260715) (lf 1925206)))) (node (node (node (node (lf 1597587) (lf 983142) (lf 1597587) (lf 1597587)) (lf 35737416605713) (lf 1810525) (lf 3350935)) (node (lf 10035389090457605750796) (lf 4094124085) (lf 1876069) (lf 3375461)) (node (lf 1279072875734843412) (lf 5704884293) (lf 62129856716849) (lf 10940039198)) (node (lf 128104984289445) (lf 6375989319) (lf 3227907) (lf 13087801408))) (node (node (lf 11074183301) (lf 132503030833321) (lf 8389369933) (lf 3408201)) (node (lf 3556941843) (lf 106115557138605) (lf 1612349146651181094) (lf 3285391)) (node (lf 123158188531870) (lf 6912925767) (lf 1007699) (lf 11275624488)) (node (lf 1417379) (lf 5436448785) (lf 3408153) (lf 15033983072))) (node (node (lf 1122313) (lf 29140480991253) (lf 6510338127) (lf 3211601)) (node (lf 1237015) (lf 12953575611) (lf 62129722662957) (lf 3506553)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 1007675) (lf 16107462768)) (node (lf 12685025453) (lf 5704933395) (lf 3211559) (lf 123159530176596))) (node (node (lf 1155085) (lf 12953526441) (lf 1585320401457348688) (lf 3391835)) (node (lf 153933104447496) (lf 106115691421857) (lf 8855504637150434525356) (lf 3506559)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 8255168575) (lf 11275272232)) (node (lf 7449600047) (lf 52232641470535) (lf 3178801) (lf 125359358771296)))) (node (node (node (node (lf 1409359877) (lf 983147) (lf 1409359877) (lf 1409359877)) (lf 62125695639569) (lf 68725718605909) (lf 3473729)) (node (lf 7674638256168252850312) (lf 4362575925) (lf 1603340847750594628) (lf 3506533)) (node (lf 10551960982613777399830) (lf 5704818693) (lf 1657386792661942320) (lf 10603749406)) (node (lf 6789194545579406164104) (lf 7449731087) (lf 3326211) (lf 125357211287616))) (node (node (lf 1543577607) (lf 106114751733905) (lf 139103053766869) (lf 3539273)) (node (lf 434197) (lf 864795044787683500) (lf 15638233256) (lf 3408241)) (node (lf 811043) (lf 56630687883271) (lf 679987) (lf 1335363)) (node (lf 1925295) (lf 7583965201) (lf 3522841) (lf 1597542))) (node (node (lf 2751537159) (lf 1387141674136010772) (lf 52232909938719) (lf 3375445)) (node (lf 5838725143) (lf 106115691307167) (lf 68726792429645) (lf 3375485)) (node (lf 125906229469349) (lf 1794255) (lf 1711436586065690684) (lf 98967321215016)) (node (lf 15906218149) (lf 1744981) (lf 3375401) (lf 15772319828))) (node (node (lf 94567664820356) (lf 4228358203) (lf 193520556802128) (lf 3293535)) (node (lf 2080595987) (lf 9445602264933595545776) (lf 62129856897103) (lf 92368640737296)) (node (lf 11745419399) (lf 14027432077) (lf 210014908956734) (lf 13087703092)) (node (lf 11745419407) (lf 1540282755446358038) (lf 3277107) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xff2416c33707f9 0x1a1a417c33d08a2 0x20c623c85b90da6 0xffa419c54f0afd) (w 0x14dc2bf483587a6 0x1a663718698906f 0x19ac20148398d7e 0x3e441dc5b50b56)) (q (w 0x96a41fc455107b 0x1bbc3354841818e 0x211637186e09087 0x11e42ae88478d0a) (w 0x212e26f842b1093 0x16d2426c4fd0af9 0x21461ff884f9086 0x214e236846b06cd))) (q (q (w 0xf9242ac53f07fd 0x1bbc376485787a6 0x15fc42dc6df10b3 0x21762a784650ac2) (w 0x157442fc8450d7d 0x2fc12d48618a36 0x219629f829f10c7 0x16022edc6b70bb5)) (q (w 0x1cd2433c5ab0dda 0x21a640187ab0266 0xb7e16c82df0389 0x1712435c4930969) (w 0x1bbc36645c58dc6 0x1862436c5470dda 0x1522433c2e910ce 0x1a1c437c5a50da2)))) (q (q (q (w 0x19ac377865e90e3 0x1ccc09987a890e7 0x1b8c30d48759002 0x21e636e864290ef) (w 0x1bb443dc6ef0d05 0x150243fc47d10fb 0x15fa363c5ab0d8e 0x220630c85ab0dda)) (q (w 0x220e35386c50ce1 0x1982442c53b0945 0x222634288878dc6 0x1a2a43dc87b0cd5) (w 0x21dc302488b8d1a 0x223e2a7857a911b 0x171c448c6d30cc5 0x9721f4c11907d2))) (q (q (w 0x171e33385a70c16 0xff4449c5370af5 0x225e43f857e912b 0x168c44cc6cf0a91) (w 0x226e1e983e70cc2 0x186244ec54f0af9 0x21bc30e489f8dde 0xbc2451c2f11143)) (q (w 0x229637685ab0c32 0x71223dc45308f5 0x9041834235846a 0x22a629c857a914f) (w 0x1a84455c6ef0d79 0x17262d385c8915b 0x1922457c87108f9 0x6cc1a985f10d02))))) (q (q (q (q (w 0x22ce06782689163 0x22561cd839f1129 0x17ca45ac2b90ad9 0x1b3a2f9c1b30b42) (w 0x9c245bc6050dc6 0x128a45cc2dd02fa 0x1b2c2d848bb8a7a 0x22f627e85808b63)) (q (w 0x6245fc6e30c09 0x15c23e7c75b0f9e 0x1a3430548c189da 0x171c1f348c38cce) (w 0x1a7436286648b8f 0x9c2462c4a307ce 0x227c37648c782f2 0x22964528580913f))) (q (q (w 0x15c2464c68d0ccd 0x1b4c36848cb89a2 0x221c36748cd8c3a 0x234637786a0919f) (w 0x15fa469c5550afd 0x14fc1f348d58a72 0x17c62f881b291af 0x147c455c8ab0dd9)) (q (w 0x1bb441b83fe91b3 0x62376c5ab0cd6 0x1b92390c7170e42 0x10bc2b048db8da6) (w 0x237e446825a91bb 0xbca470c54f0ac1 0x153c2af48e3840e 0x1b82473c4d111cb)))) (q (q (q (w 0x23a6176887790ee 0x178630286e30bc1 0x23ae2f186d30c39 0x19ac476c45307f9) (w 0x14fc12d48ef8b56 0xd4c43c86b291e3 0x19ba47ac50b11e7 0xff4379866f8da6)) (q (w 0x23e6369863891ef 0x23ee23e834d0d0e 0x17b447ec6cb0b2d 0xaf40e248ff800e) (w 0x178e36985e29203 0x1912480c2b51201 0x23f61a9800711fa 0x1282423c8470ac1))) (q (q (w 0xa3c2af49038a6a 0x241e477865e920b 0x242633086e30c6d 0x15fa485c14d0945) (w 0x116c44b490d90fa 0x16842cf4897859e 0x168629d849e8b3f 0x11e2339c68d0ce5)) (q (w 0x5340c5490f88a6 0x16ac34184789223 0x24561fe89138cd6 0xf9248bc54f0ab9) (w 0x246e2148919819a 0x11e248ec3bb08f9 0x2234176491f9112 0xeec23f492184b6)))))) (q (q (q (q (q (w 0x249642384789247 0x157a493c8770abd 0x37c41f492989b6 0x24ae2178478907f) (w 0x16fa496c68d0c79 0x1b41a645bf8b52 0x224644886e4925f 0x199c2b0853707c9)) (q (w 0x182c2d285a70dca 0x165c00346078c0e 0x198c1f245978b32 0x96c372853f0b4a) (w 0x3ea2ccc6070ac2 0x241c1f246078b6e 0x5b40c6466387a6 0x20c641880fa8ccf))) (q (q (w 0x2452483c3ab0a61 0x19c07c493188a6 0x114c22d87249267 0x24de036834a926b) (w 0x3d249cc5f30d75 0xdd42ae493b81ae 0x24fe10382f0927b 0x179a4a0c2a705d9)) (q (w 0xb142be45e78b52 0x250e103851505fa 0x18e42d2868708fd 0xeec1a645a5869a) (w 0x16a4306468780da 0x183647f81b28b53 0xd2247fc0c101f5 0x17b40d949458776)))) (q (q (q (w 0x157444883e48bdb 0x252629a849e928f 0x712322c64506a5 0x14dc2b0494b8562) (w 0x198437083e3129b 0x1b14361494f8b46 0x3ea344c6890d87 0x1b8c2db495180ae)) (q (w 0x235c12e49538c0a 0x18dc2d186050cc2 0x25560ed82688cc3 0x18ea4abc0c704b9) (w 0x25662dd863b8d8a 0x256e03680690dfd 0x1a2c4aec42908f1 0x221c2db45a78b4e))) (q (q (w 0x164c2c880068d17 0x164e036818c8b23 0xf92331c4290cc5 0x1b142f2495f8852) (w 0x23b24b0c5bb0bcb 0x1a2c07a496387a6 0x4bc17e468b87ca 0x16e636985b892cb)) (q (w 0x25a607a89678c3a 0x7dc28582c91271 0x3ea49cc57b0afe 0x254c12e496b817e) (w 0x19407d496d81f6 0xff24b8c0c312df 0x168c335860510ca 0x259c07c45ab8b56))))) (q (q (q (q (w 0x1b407c466b85e6 0x168c370855c92e7 0x10bc2ae497589a6 0x25e606180fa92ef) (w 0x15824bdc14d0319 0x1b844bec25b0a72 0x11f22d1c5a30c0a 0x1b86201860590f6)) (q (w 0x1c6243dc95901f1 0x1b407d497f80da 0x4b24c1c0bf1303 0x1b44bd498581ae) (w 0x261e229876892f7 0x24c620d83d91261 0x25f22b1c54f0ac5 0x198a4bec6e90c16))) (q (q (w 0x1bbc2ef4663819a 0x10bc15689249313 0x134c2ae498b8a9e 0x136c155855e931b) (w 0xd4c43c867c931f 0x264610d82f290f3 0xb024a5c2b71295 0x22ac28e41db83b6)) (q (w 0x141410588ab8af6 0x265629d88ec9327 0xbca4b4c96905e5 0xb3c2bf4997854e) (w 0x10d42cc499988ca 0x14f42504599855a 0x15824cec25d1337 0x10d442b88919122)))) (q (q (q (w 0x14aa4cfc2ad019a 0x63a4d0c53106fa 0x119420149a380da 0x14ec25a49a5866e) (w 0x8bc4a549a78802 0x215a4d4c3050602 0x15aa4d5c0c1086a 0x213c07941d983b2)) (q (w 0xd324d7c9a5135b 0x22441f249b1877e 0x153c4d9c4351123 0x26de044809e936b) (w 0xf924dcc4fd0af5 0x23642bd49bb886a 0x26f636986f291b3 0x26fe005800901d9))) (q (q (w 0xf9a484c909069d 0x1572442c31d110a 0x21d24e0c49f0a6a 0x3044da49c388ca) (w 0x20d443983e4938b 0xae4412894a90e7 0x27262df80f2938f 0x12ea4e5c3150959)) (q (w 0x99a4e6c33709fa 0x9ba0dcc1b902d2 0x142445849cf828a 0x14ec25c49d18a0e) (w 0x147445684b493a7 0x275636986c0915b 0x14724ebc6bd0a3d 0x13f425a49d99072))))))) (q (q (q (q (q (q (w 0x277627e851c93b7 0x1a6a4efc5350969 0x1a3434f469b8da6 0x26f64de86a48d3f) (w 0x1c6a46cc54f11b1 0x214e3bf878d10a6 0xc04183823b05bd 0x1a9e36286a693c3)) (q (w 0x157a350c9890d41 0x119439a498989a6 0x1b1434e49e38fea 0x9a414481da8d3b) (w 0x275431c41db84d6 0x279604482048c73 0xb5c16d823b0389 0x1b424f3c301060e))) (q (q (w 0x236e2a1856111b6 0x210c36649e98a9e 0xcdc2a1840313d7 0x27be21a89e893db) (w 0x27c62a189eb07fd 0xb5c0e249f387a6 0x27de436883293eb 0x273a4fcc3150945)) (q (w 0x233c1f249cf8166 0x15aa467c3d30a86 0x13f43ed49fb89d2 0x1b5c2a149fd8fc2) (w 0xd3431ec63d0d1a 0x28064f5854293ff 0xd3a501c46513e5 0x167c0034a05862a)))) (q (q (q (w 0x281e035834e8b3f 0x252a504c2311295 0x282e183830505b6 0x2172506c3370975) (w 0x594135485d859e 0x219e27e8866941f 0x13f428f86390699 0x13442974a11877e)) (q (w 0x285624984b69427 0x9aa50bc6cd0a85 0x2754368495592aa 0x119416788668da3) (w 0x5b4162827090cf 0xa9c21a885c93ab 0x188e312862290bb 0x4b250cc6f905de))) (q (q (w 0x7fe171827103fe 0xcdc50dc4930971 0x287e14789ee943b 0x26d234fc69f0b79) (w 0xc124dac0c107a6 0x352510c13305be 0x26f42c040098012 0x1a9636986a49447)) (q (w 0x1b4e15d82b30389 0xb0a512c0cd1375 0x21ca0dec1b5037a 0xb74138487387a6) (w 0x267e2a7899e944f 0x26622e6c6250b99 0xa9c40c4a298a9e 0x282c50489e69457))))) (q (q (q (q (w 0xadc11d83069413 0x28b615c82689417 0x143a517c4651065 0xc4c197450f899e) (w 0xcc61898330865f 0x13da0c0c1430301 0x133427c44f7899a 0x5a60a0816889f3)) (q (w 0x5aa0b3c14102cd 0x1314273416b8282 0x139626284e489cf 0x5d2271c4c509c5) (w 0x4ec0b941758276 0x5de09d817682e7 0xf7209ec13d04a1 0xc2c1934251861e))) (q (q (w 0xd061868340864f 0x12521eec4c70a15 0x4e40aa44958992 0x55e09c815682ab) (w 0x2692285c0eb1171 0xaf40ec48b981be 0x1666066859883b3 0x22520dcc1c10371)) (q (w 0x131c4e8489588c6 0x16762ce8006934b 0x1a2cac595000d 0x17a40d940078b36) (w 0x17a62f581b28b37 0x7e20d9c5ef0365 0x17f409e41f98bea 0x17be2ff813c8bd7)))) (q (q (q (w 0xd4a09ec6010279 0x190c1a945f58c82 0x17fe32383528bfb 0xd4a300c64906a5) (w 0x19341bc43538c96 0xde632783788c83 0xe82321c6510741 0x197412843a18ca6)) (q (w 0x104e33b841284a3 0x1252323c6950929 0x1a4424a46498d26 0x15063648540892b) (w 0x1902321c6ef0c85 0x1b8c20946418dc6 0x150637185408827 0x16f21d0c6c50741))) (q (q (w 0x1a341bc45bd8d1a 0x172e31285ca86f3 0x7e22d7c6250b5d 0x1b6c31741f98c4a) (w 0x166e36d859a8c4b 0x9422fac6db0be9 0x1b6c24a42518db6 0x165636e8594892b)) (q (w 0x17f22f4c6dd0bd1 0x1b2c2e845fd8dba 0x176636585d88ba3 0x17aa314c6cb0c51) (w 0x1adc00345eb8d96 0x6ce35b81b2800f 0x16b22ffc6b70bfd 0x1a042e145ad8d02)))))) (q (q (q (q (q (w 0x18ae340862a8b87 0x196a317c6810c65 0x1a0433f46338d02 0x1676340859c8c97) (w 0x1852300c6810c01 0x185c2ea46158c2e 0x17ee30b85fa8bab 0x6230bc7c70031)) (q (w 0xc4c00c435d86ba 0x19363e280188627 0x62184c3090031 0xd8c00c435786ae) (w 0x193e3b2801886c7 0x62328c7bb0031 0x1e5c00c46538f5e 0x19763e980188cb7))) (q (q (w 0x6233bc7cb0031 0x1efc00c467f8f66 0x1a363db80188d03 0x62348c77f0031) (w 0x5c1b340198e0a 0x1a4e3a08366802f 0xd9a007c00f06cd 0x1d4c34940138026)) (q (w 0x185e3a9861686cf 0xc22326c7510c99 0x9dc28543098e7e 0x191e09f86468a17) (w 0x1252324c13f0c91 0x1cdc3274495827e 0x19463a586508c9f 0x196a329c7430ca5)))) (q (q (q (w 0x1d7432e465b8e76 0x19de3ab86768cbb 0x1a0233fc7470cfd 0x1d2434646818e9e) (w 0x1a4639c86908d1b 0x267200cc6fd0031 0x22841794693829a 0x53445d82588d2b)) (q (w 0x93c126860c8d6f 0x97c12d814b0d8b 0x22fc34c86b68d93 0x4c00b87ce8d6f) (w 0x962365c821001e 0x16a434d86db9336 0x134c2af86eb0dca 0x22dc12d46dd829a))) (q (q (w 0x233417646e38a8a 0x1bf616786ef8a8e 0x22c2382c29f0d29 0x128c26281cb06ea) (w 0xcdc3c447418942 0xf6c19c85968ea7 0x19023b2c3ff0806 0x10dc18c8079076e)) (q (w 0x13f43c4464189be 0x574135477f8f1e 0x182434e84a08f2f 0x1b7412c85350c13) (w 0x27d23d7c4d3029a 0xc1c180822f0472 0x1ede16d83048f67 0x1eee3d986d3045e))))) (q (q (q (q (w 0xfca3dfc41708f1 0x14e43d747c5862a 0xdc13346dd8dba 0x7140dcc1b90f5f) (w 0xc1c18081d903f6 0xf5447e47c7945a 0xeec1a743d787ae 0x9bc0a284a28f97)) (q (w 0xfac1f180b30a76 0x96a3e9c8870d32 0x228645f888711ae 0x18360b781710c19) (w 0x9a23e3c2b90f8d 0x8bc0e241b98372 0xb442f9422f8472 0xec428b83530b02))) (q (q (w 0x11e423e842d083a 0x1134469423988b6 0xec41dc8352916f 0x233626a851a8763) (w 0x11e2469c0bd01f5 0x874179444f889e 0x1314263851c91af 0x4ec09c818a9337)) (q (w 0x1ca4097870c8273 0x39c00385b2933b 0x139a4e8c0470b67 0x3d24fac6010d5e) (w 0x21f423c4a2d8172 0x28ce2f286d49463 0x24ec138454d8a9a 0x113423c493b82da)))) (q (q (q (w 0x113a51bc419146b 0x36407a444f8832 0x9cc1334a398172 0x126624c86c69477) (w 0x28d251ec14504d9 0x28fe1d88a35883a 0x2742520c3850101 0x3e40c780b5017a)) (q (w 0x27462f385bf01f6 0x2742521c11b00da 0x290c0c1845b12fe 0x1b6436b888b08fa) (w 0x1b642f381390776 0xc34343497f8a96 0x152c36b892d12fe 0x25fe03681908d0f))) (q (q (w 0x1a1c3f94a43828a 0x291605a859c8d0f 0x196a523c49313b5 0x29260078013002e) (w 0xd3c0c8849d0a41 0x292e496806d0776 0x2936036831d069d 0xbf2527c4d10a35)) (q (w 0x294e16e8a5184e6 0x145c2c082c514a1 0x15fa28bc20708fa 0x37407c4a5185a2) (w 0x116c28b4a5580b6 0x21641038a530e4a 0x152c36b888b0d9a 0x25ca28bc21d0f36)))))))) (q (q (q (q (q (q (q (w 0x145c3434a5781ae 0x4bc11c87248a2f 0x1ec43f6879b0e12 0x87410f85170e8a) (w 0x216434382150416 0x152c36b888b0d9a 0x8e415c879a8473 0x8e63f98687043a)) (q (w 0x1ee43e884d3093d 0x208a28bc30b0622 0x1a1e26284cb0abe 0xec252cc54f1311) (w 0x11fc2a882830be6 0x1572141c5650aba 0xa0e1418a5b8996 0x10bc141851908fd))) (q (q (w 0x179c52586d68507 0x152c36a86c30db2 0x29762a985609497 0x136c48b4a5f8536) (w 0x82c10a828294c3 0x1fa43fa8a4b0e8a 0x1a64422888b0a2e 0x8e42a586cf0dae)) (q (w 0x134c48b42398fe6 0x7ac0f6857c8507 0xc3c18583e29497 0x7ac0f6858094c7) (w 0x17d435684e494cb 0x13140e5836f14cf 0x299e2628a6694d3 0x89c2fbc59b0bed)))) (q (q (q (w 0x29b601484a494d7 0x139232ac5f50ca9 0x9cc13444e58396 0x279617189e494df) (w 0x29c6186830b126d 0x17b2539c4c90941 0x29d614285eb8bd6 0x89c2fdc5fb06a5)) (q (w 0x292c0e484c509be 0x27a422684570aba 0xa042a042278a9e 0x1cf43e0831114d6) (w 0x89c52581c9061e 0x89e422854f13d2 0x22c252dc4c514b5 0x13ec29787c90eaa))) (q (q (w 0xb9c14a858d0afa 0x292c2ac820705ca 0x89a3aac1c90a9e 0x134426f8755077a) (w 0x153c4f4844d0aba 0x1b3442c823908e2 0xeac367884514b6 0x1b5c445847f0726)) (q (w 0x7242b242278a96 0x297614a8a5c8eab 0x270626f836b1381 0x285253bc0490971) (w 0x3ea53cc1ed03d2 0x1b5253dc063018a 0x1524250869d8d3a 0xc8c1eb4a7d8926))))) (q (q (q (q (w 0xf5e53183e507d6 0x298e1cb839d0969 0x29da53fc2b914dd 0x16fc36c4a77808e) (w 0x2a0e2a480f91503 0x29b2542c493093d 0xeb43224a6d829e 0x9cc15c8266950f)) (q (w 0x191405a85969513 0x1f242c287949517 0x17cc3584a8d8fa2 0x15ea272c4c509ca) (w 0x15fa547c4cb098e 0x127a548c2c90aae 0x2a042a54a9386ee 0x2a5e2498a76952b))) (q (q (w 0x115c23e83950af5 0x29ce2628a729533 0x157a54dc2c905d9 0xe418949499292) (w 0x2a7e1de834e953b 0xbb2550c0cf0ca1 0x2a41f24aa38526 0x116c23c40a98172)) (q (w 0x1d560e58754954b 0x2a9e0a780630321 0x3d2554c0b31301 0x34432e4aab8b7a) (w 0x2a5654a80f4955b 0x15340c74aaf8166 0x152c51981908a9b 0x3ec4b081909563)))) (q (q (q (w 0x2ace49686d692c3 0x271a55ac54b069e 0x2a724e3c2b90eba 0x4744e84a9d8282) (w 0x3e409c8a7108f2 0x179c496888b05e2 0x1b6436b86230b7e 0x152a08ec06d0a96)) (q (w 0x1e945244ab78db2 0x2ae614789e89493 0x15f255dc6b507b9 0x29c44e84abd8aae) (w 0x1b436b8139125a 0x4e62a586d90bce 0x15244e8c6a70da9 0x295451c88fc94e3))) (q (q (w 0x138a227ca7b089e 0xf7251cc6010d5e 0x1242d94a558d76 0xeb41d9834b089e) (w 0x24b453d8a4d063a 0x3ec05286d71116 0x1b642df806d01f2 0x28d41a9444f8a96)) (q (w 0x29a2526c0a50b3e 0x24e42398227089a 0x128c10885350926 0x29340a78aa714da) (w 0xd3c02483910766 0x1f541fa83150696 0x3e407d80b3089e 0x8e4238840700da)))))) (q (q (q (q (q (w 0x16fc3f687b10e8a 0x1b3c34c86d90bce 0x222c49686cd10b2 0x1fa43cd854b0dae) (w 0x113e14a8a9a844f 0x11ce10482110be1 0xb2455e8a9707b9 0x29405e85970d72)) (q (w 0x3ec32286011162 0x16fc03683b301f2 0x1b3442c88d10db2 0x1d1410882090a96) (w 0x11fc1c987ed0f62 0x222c20b8479089a 0x4743cd854b0dae 0x8e4113879b082e))) (q (q (w 0x4c33f411d8fd2 0x89e3f78017001e 0xa3c2df8aa914dd 0x152c36c842f13d2) (w 0x105c2b646b9823a 0x29a62c282b9149b 0x29b613982dd05fd 0x1c942c282b9040e)) (q (w 0x1fd4534847908b6 0x152c36b888b0fe2 0x29a423c845b0272 0x1b5c44586b90fea) (w 0x8e43f8811d0a96 0x4e614788e0823b 0xbb211cc2a71249 0x2a4445846b99102)))) (q (q (q (w 0xf561ea83e29103 0xbb208ec11d0fe5 0x23fa534c5b90c3a 0x259c07d48ff8b7e) (w 0x2a6e190834a92cf 0x914554c12f0605 0xfc41c0832e957f 0x2e00580cf07de)) (q (w 0x20ca1c0c8e911c1 0x1a7c07d43ef9462 0x23a64b382f08d3f 0xbb2518c54f1249) (w 0x11343004927924e 0x11343224ac188ae 0x1b1c32f4ac388ae 0x986130856c958b))) (q (q (w 0x2b1e11d82310389 0x253a564c14104cd 0xbca3e9c7d3051e 0x22241f2487790ee) (w 0x9a24a7c4791113 0x61428e47af8f5e 0x1b0c565c4a1142a 0x11e443e857a959b)) (q (w 0x2b2a567c4fd10fb 0x2a7a565c49309fa 0x9d43b64a9f80d2 0x2b4e02e80f895a3) (w 0x127a53cca7905e1 0xcba56ac31909be 0x1741a043838706 0x11f21a0c34f0692))))) (q (q (q (q (w 0x18ac3574a6394c6 0x17de2fb82248d5f 0x2b5e1ca83910969 0x85c1794a6394c6) (w 0x116622c847c842f 0xfaa2c6c4710b19 0x11e256cc325018a 0xa842af487190e2)) (q (w 0x2b7644586d695b7 0x11f2424c42f1091 0xb40404adf877a 0x9c2016c09d013e) (w 0x153c430408181ae 0x153c455486189fa 0x160c2b448ab89fa 0x2b8e274856895c3))) (q (q (w 0xacc3698ac70f6d 0x1f4c44c49e793ce 0xcdc50847d3863a 0x2b9626884ae9423) (w 0x1a0c573c84307fd 0x2bae29b83fe95d3 0x21c2574cae908f1 0x16144f34aed885e)) (q (w 0x22be1dd88ae93cf 0x2bbe492853715d1 0x5b44e9c9d31059 0x1b34138884311a2) (w 0x27b42a182c501ae 0x193a578c33713ee 0x2b9a579c0e901d6 0x11f444b86830a6e)))) (q (q (q (w 0x2b9e1d5852e912f 0x9c257ac3370805 0x243423c4af782da 0x2be6281857a921b) (w 0x1d9406d80e10b3d 0x190a57dc64506a6 0x140c1998643912a 0x12d244ac8591086)) (q (w 0xc541f648839106 0x124c18e88c495fb 0x4bc11782fc95ff 0x2c0e07e81169603) (w 0x269a582c0691421 0x280a4d3c84311a2 0x18d41a64a0381be 0x1eee09a87ba960f))) (q (q (w 0x12822d0c5a107cd 0xf645744b098926 0xa943aa82f29617 0x2c36436857c8eab) (w 0x10441f24b0f8a9e 0x1a742a14b118816 0x229e13c88a69627 0x1502555caab0c15)) (q (w 0x2fc07a4b158a9e 0xc2c186834a962f 0x2c6e229895c9633 0x1b3258ec8c304b5) (w 0x1b3a477c54711de 0xc441878547162a 0x2c7e066889a962b 0x24b4185830d1289))))))) (q (q (q (q (q (q (w 0x127a4a2c54b0dae 0xc2c34ec5450d3a 0xf3c2464b218622 0xc344774b238b06) (w 0xc3420048ef861e 0x2acc1a54b25861e 0xe9c0964ab38a8e 0xc2c4854b27891e)) (q (w 0x16242464b298622 0x18f631e8b189657 0xcb41f94b1980da 0x2cbe05f86e2965b) (w 0xbc2598ca710969 0x221c4d54b338436 0xfd622083f4966b 0x146a59bc4e90951))) (q (q (w 0x276a41cc49f1072 0x3e24edc311061a 0xc344764b3980d2 0x20c0964b3b861e) (w 0x12e43de4083858a 0x1b643118940967b 0x27ac5924b3f8a8e 0x13f458749eb8a8e)) (q (w 0x2d061208532964b 0x22d20f2c1e509f1 0x2c741f344f98b0e 0x24a615289289687) (w 0x2d16188830d0969 0x27125a3c3bf0a3d 0x153c2cc4b49854e 0x2d2e47c861c8b33)))) (q (q (q (w 0x16025a6c21d0a3d 0xe942954b4f90fe 0x17da5a8c533074b 0x12fa2fbc7c10e7a) (w 0x115423c4b538306 0x2d5e15689e896ab 0x1ec25acc3ab0919 0xc3c186857907fa)) (q (w 0x2d762ec817696b7 0xc44186816d1679 0x93414e85f6967b 0x1a42a082f105da) (w 0x276c2b9850916b6 0xc343de8b450696 0x1b3c188830b061e 0x24b442186d90c46))) (q (q (w 0x1b344688b190dae 0x18cc2ee45f78a8e 0x210c2fb83fc8c67 0xc3418785470d9a) (w 0xa042f545f78f62 0x1f0439e8a7505da 0x2d6c1784281800a 0x17bc2ed81730422)) (q (w 0x140018281035a 0x12e42b9854103e6 0xc44187830d096a 0x188c42188d107fa) (w 0x151c36c86cf0d9a 0x17dc3d8830f061a 0x41c14642818f7a 0x17ae13a82688ae7))))) (q (q (q (q (w 0x17de13a815f04d5 0x1c7a39ec9db0f91 0x35c06f827105ba 0x210c4688401167a) (w 0x1ec413b830f061a 0x2c643b185470d9a 0x194a140c2810f2a 0x1f7c009800f002e)) (q (w 0x2cf60af826693b7 0x246a11ac2290469 0xd2a48fc429123e 0x61e50e8337030e) (w 0x2d161bb840b06a5 0x5ca01cc03902cd 0x2d6e25a84b903e6 0x67a058c0cf0161))) (q (q (w 0x96a5afc037005e 0xab446e46c58d8a 0xaac2b048dd8a9e 0xf4c06f89f096c3) (w 0xffc436883693e3 0x280623282cf1402 0x3d211cc42f0471 0xcdc41f4a6994d2)) (q (w 0x86c474483f80da 0xcdc25c48e980ce 0x27a209dc13f0276 0x3443cb413f882e) (w 0x2abe06b8aae96c7 0x3ea5b2c0c11529 0x4ea540c5471502 0x1d642a186cd11a2)))) (q (q (q (w 0x280209dc74d0e8a 0x27e41f9474581be 0x1d6644983fe8e9b 0x15aa449c06701f5) (w 0xd2227bc44509ee 0x288c25b49f986ea 0x153c229857a9403 0x151c519818c9447)) (q (w 0x2d9e1de88fa9467 0x2cf613c82b11679 0x26da465c28f1195 0xe8c2484b698456) (w 0x2dae16782ec8747 0x23b25b6c5550a81 0x2dbe54c83910a6e 0x14ca5b8c8c307c9))) (q (q (w 0x26e25b9c4ed0796 0xc443244b75937a 0x191e18886468c93 0x79224ac3110929) (w 0x9d43cb41e58716 0x2d162628b4496ef 0x27d2504c2731411 0x161c3dd49f5898a)) (q (w 0x225623188948f77 0x270244bc453112d 0xebc44a49c186da 0x2de60ac8a88912b) (w 0x2912485c4931215 0x242a522c13b017a 0x54c12e4b7b9626 0x242648483e296fb)))))) (q (q (q (q (q (w 0x2dfe0b8805b0319 0xa3c1f288c304bd 0x230e2b4856b082e 0x1002483c4fb120d) (w 0x2e0619b83db01b6 0x20d25c1c4050915 0x22425c2c0f5109e 0x12d2448c5390a7e)) (q (w 0x2e262498b87866e 0x2e2e27782bd0ae1 0x11fa5c6c0db07fd 0x23f25c7c54315ba) (w 0x20d41fe80db067a 0xcdc20048fd8276 0xc6426a849e9723 0x24f41f14b938a76))) (q (q (w 0x2e5642288870862 0x2e3a5cbc1c702ad 0x26225ccc42f077a 0x62481c4d31206) (w 0x1c44009800f002e 0xe8e1d1848a9737 0x2e7616e827704e1 0x1046206841108e9)) (q (w 0x2e7e0f481f30a3d 0x1a4a57cc53715f1 0x1b6436785a90d32 0x21fc4dc4ba18a92) (w 0xdd426b88b09747 0x2e9609d84a30942 0x2e9e2aa845d0af5 0x1d62093c131024d)))) (q (q (q (w 0xffa5d4c0df08ca 0x22c25d5c0df08be 0x2eb609d845d08c6 0x3e25d7c24d1081) (w 0xdb423c4bb181be 0x4ec49c4bb388fa 0x269609d89a49273 0x1832364c13b0d91)) (q (w 0x4ec3a0460d8276 0x164609d85908e83 0x1652003c13b000d 0x4ec2cf45958276) (w 0x165e09d85968b3f 0x17c22cec13b0b39 0x4ec2f945f18276 0x17b609d85ec8be7))) (q (q (w 0x17a22cdc13b0b35 0x4ec0d945e98276 0x1d9609d87648367 0x16ca1ebc13b07ad) (w 0x4ec44045b38276 0x22c609d88b09103 0x11ca53ac13b14e9 0x4ec53544738276)) (q (w 0x2a2e09d8a8a94d7 0x2bea272c13b09c9 0x4ec3624afb8276 0x22c418c849e8277) (w 0x19ee2ff867a8d8b 0x5ca5dac59d0be1 0x29453b859d0bba 0x124c27e8a00976f))))) (q (q (q (q (w 0x5542ce85d29403 0x17b42ec81729773 0x2ef623185809777 0x10662258419129d) (w 0x5c00780130d19 0x167c1a94bbf8ffa 0xeb419983489783 0x2f160a6825c9787)) (q (w 0x2f1e0d380310341 0x96412d80271771 0x15ec1c9851a9793 0x1b0c36688590a06) (w 0xccc1fe4bcb8daa 0x37c5c24bcd88c6 0x840e3813a979f 0x3d407d825f01c2))) (q (q (w 0x2f4e13a826697a3 0x2f56228844b0c89 0x12225ebc1ed07b9 0x21021c3c38706fa) (w 0xc5c5e04841853e 0x2d8e13a8b6297b3 0xffa5edc0d107e5 0x15aa5eec46501be)) (q (w 0x91440e4bdf899a 0x11bc2464be18e22 0x2ac60358ab088df 0x24625f1cbdf1049) (w 0x15241e986cf110e 0x2f9603480fa9233 0x21325f0c06717c1 0x2fa642c8be78a9e)))) (q (q (q (w 0x6441a781451395 0x1b6436b85e7125a 0x2ac24e5c4cd0a92 0x133410384ad028a) (w 0xd941b082451736 0x89a558c82106b6 0x1b5c496834b066e 0xd941b0835b0a92)) (q (w 0x1dcc558831500d6 0xd941b082451736 0x3da558c82106b6 0x1b43b94beb818e) (w 0x51426084a897db 0x13341038bed0322 0x2ac63b988091562 0x179436a854b1041))) (q (q (w 0x136c4584ab19562 0x2fc60a6897e97df 0xd6c1b08365044d 0x2fd6139878c97e7) (w 0x6fc41289c717bd 0x6442698be097ef 0x1b642f3820714fa 0x2f863b98ab10a92)) (q (w 0xa3c2af849d030d 0x61e0a2854f04ce 0x5140c38a891049 0x2fe63d78168830f) (w 0x2f8441289c71512 0x125c0df81bb030e 0x2344367884517e6 0x152436b892d0d9a))))))))) (q (q (q (q (q (q (q (q (w 0x61e41087731562 0x1b642f38bed0321 0x2f860a682070a92 0x61c3c687731562) (w 0x2f843b941879042 0x61c5fa8ab11042 0x1b543618b46830f 0x81c41084fd0a8a)) (q (w 0xd941b0823f1736 0x61c120881d06b6 0xd8619b8348830f 0x97a1b2c1350921) (w 0x2d1e0a68ab1817e 0x272a5cdc06d0a99 0x5b44d149cb80da 0x61c4094be18ee6))) (q (q (w 0x2fb62668568830f 0xe62548039094d 0x2f8a5f9c3e50fbd 0x81c179828f054e) (w 0x19125f1c1870f4a 0x2fd62cb84210866 0x2e1a5fdc4530fdd 0x13f45fec84d0a6a)) (q (w 0x204c3888243103a 0x1e925ffc85911a2 0x1b643118187127e 0x13f419b89a6927f) (w 0x238c3d24c019026 0x2abc13848e3830e 0xa7c3c6827504d2 0x24fc16288e3051e)))) (q (q (q (w 0x61c3d286d90c46 0x24fe0a2874c91c7 0x1e92471c8e30a8d 0x2132557c187053e) (w 0x2abc1794c03859a 0x151c36c8623040e 0x1282557c1870f4a 0x22c2602c1cd03a6)) (q (w 0x20dc4164c0783ee 0x2082604c84310b2 0x224456248e391c6 0x224615389bb086a) (w 0x2b16126824f0c19 0x20241e1849315ad 0xdac2cb84af0cb2 0x5c40a2802b062a))) (q (q (w 0x24bc0c781910696 0x1f0c266806d1702 0x179c4098337040e 0x1b3446888430db2) (w 0x1fbc2a286d7125a 0x24c12485111042 0x6fc0dd8187048e 0x2cfa123c8e30ee6)) (q (w 0x52c0c84659858a 0x6440138afa9817 0x141c0368bb301f6 0x20b429b83d90af6) (w 0x216444587ef08a6 0x1b5c2df85e71086 0x91c2a586d90d9a 0x81c3e184c31042))))) (q (q (q (q (w 0x91e47187731026 0x17b2471c33713a5 0x37c41e49d38ba2 0x1b643118be2981b) (w 0x91c29388210a96 0x20616280808a4f 0x24c0ce8bff1802 0x149c40e824b0492)) (q (w 0x6fc0dd85450d9a 0x1fbc0c38821048e 0x210c46888e2833b 0x92606388a0848f) (w 0x2abc14782670f19 0x64c0ca82070d2a 0x61e0c387a5033a 0x1b642f3820717c1))) (q (q (w 0x61e0ce81870a96 0x20820c9c5011161 0x23743c64187830e 0x14d44688b86832b) (w 0xeec23e8ba30d06 0x2e420cec45309fa 0x16742ee424b9086 0x12da293cb5b0a03)) (q (w 0x1a9458488e3830a 0x1a6c5664aaf8d32 0x1b7c37286e711a2 0xb145f34acd8926) (w 0x2f8e19b8a4697c3 0x2ffe416853b170d 0x22c223dc3bb08f5 0x16d2600c4d709aa)))) (q (q (q (w 0x259c1794c0f934e 0x23de47b89b89823 0x1bcc29d86a5170d 0xcdc27e89b911ee) (w 0x23de0a682588d4b 0x2cba50cca1917cd 0xf9a597c821051e 0x2cbc5ef4c13863a)) (q (w 0x1ff42178b8e982b 0x2e3e5fb88210756 0x116c54b81530b65 0x11f454a825f08a6) (w 0x3054147824f017e 0x1b642d487c317be 0x1b5c44586cd11a2 0x305641087fd0a86))) (q (q (w 0x1e3460a88dd1049 0xeac25e8b8f1012 0x14ac2a186cf108a 0x133c29787fd1042) (w 0x1fba5c7c187099a 0x1dcc4978c15866e 0x150c36b892d171e 0x14bc1d587a51042)) (q (w 0x61c266881d099e 0x30541a64b8f9026 0x150c36b892d182b 0x2e3c1e7871100d2) (w 0x133c29783ab1026 0x208440e8187099a 0x305e21387d2971f 0x652578c45315e1)))))) (q (q (q (q (q (w 0x20842a186cf108a 0x16243fe8585104a 0x23720cac81d0f4a 0x23762a186cf108a) (w 0x96260ccaf10fdd 0x9cc60c4c1b849a 0x65440987a51042 0x16243fe8585104a)) (q (w 0x15ea0cac81d0f4a 0x11e260cc4570a0e 0x6545c74c1d8836 0x167c3168326832b) (w 0x1564172858c971f 0x3054409458d832a 0xeac1e7871100d2 0x61c26684cf0a5a))) (q (q (w 0x19402e8526983f 0x1fbc19b8b81069a 0x1b3446888430f86 0x20842a386d7125a) (w 0x2d6a610c4930306 0x1741a383c30c66 0x1b3c34c8ad500d2 0x1b34468849315ae)) (q (w 0x2eda319c8210a8e 0x2e241a585090642 0x3ec3f78337143a 0x16fc3e1863301f2) (w 0x24b436688d10db2 0x124c41085470dae 0x107c1ea46339012 0xf6422e83fc87ab)))) (q (q (q (w 0x18cc6104c23866e 0x307c25e88131012 0x151c36b892d0306 0x18ce410881d0ffa) (w 0xb3401380a51769 0x3e407d82a50096 0x268c4518191089e 0x24bc388821b05e6)) (q (w 0x1f0c26183ab079e 0x1b642f385bf0c46 0x20842a386d7125a 0x166c3564bb580da) (w 0x72c2718a4b0d5b 0x27a42af82f306ee 0x1b3c422854f0986 0x188c22786cd10b2))) (q (q (w 0x307e41085470db2 0xa458784b30695 0x6340c8860d05ce 0xa943c6826d028a) (w 0x2cc60f828f0542 0x113c07c80fb014a 0x16fc31187c30986 0x1b5c49686d90bce)) (q (w 0x1b441081950a8e 0x16ca60fc4970ee6 0x183425c4c25849e 0x14b460f84be984f) (w 0x6543fe8773176a 0x1334267881d030e 0x5241088190983f 0x195632a83c29853))))) (q (q (q (q (w 0x16343198c1f1025 0x5c419f8a1a8b1b 0x307e23186448c67 0x14ba615c46306a5) (w 0x61c26684cf176a 0x10ac1cb8644976b 0x1ff423f847d0836 0x2940148597176a)) (q (w 0xd3c07c80fb0092 0x24b4445892f00da 0x152c36c86d70b7e 0xeac41087c30986) (w 0x61c26684cf0a5e 0x204c1d58c20976b 0x2ed43b984bd1012 0x133c0c3852b0a5e))) (q (q (w 0x6542c6881d099a 0x105c3e287de8b1b 0xcdc48789630696 0x152c47f86d892c7) (w 0xb2455148ff80da 0xd3c1b9847e9547 0x258c3f74bb58766 0x3ec05986cd1086)) (q (w 0x24b444586d90b7e 0x1dcc036854b0dae 0x20942c187fd1042 0x258e409881d0b1a) (w 0xbcc07d810f0135 0x1b6431185bf0b5e 0x1b410d88210a96 0xeac3b983cf0e22)))) (q (q (q (w 0x133c4b1852f032a 0x65640e8187099a 0x222c23f841717d9 0x6543fe854b0dae) (w 0x133c4b1852f0756 0x208440e8187099a 0x128a0cac58d104a 0x2942cb8321004e)) (q (w 0x1f0c07c80fb152e 0x2a4c23f49638926 0x1fba549c3b30632 0x11e4421840d105a) (w 0x1741a38b5a9843 0x180432285dd12c6 0x2a4c5fd847d1842 0x1f0c261849314c6))) (q (q (w 0x1b3c34c86d90b7e 0x1b5c44586cd11a2 0x11f24b1c8210a96 0x12f429683ab17f6) (w 0x61c26684cf1012 0x1742ca85f89527 0x204a610c22500ca 0x1b5c4458a9312c6)) (q (w 0x160c3fe81830a96 0x2a4e410881d104a 0xf3c38880691829 0x258c3fe47118756) (w 0x152436b892d0e22 0x14bc25e88131012 0x6540c18a930a56 0x1334267881d0b1a))))))) (q (q (q (q (q (q (w 0x2af20cac821030e 0x2be41fe44cf8592 0x2a42d9452b8722 0x2d9407d88cf007e) (w 0x110c3ef8a7b0182 0x1f0c266856f082e 0x1b3c44386d90b7e 0xa3c16788210a96)) (q (w 0x188c3fe82f305e2 0x874410854b0db2 0x2092054c1950ee6 0x188c10e80a9132e) (w 0x6543b9854b0db2 0x110c5f940a99042 0x14fc05f8569082e 0x2fdc3c68bdf165e))) (q (q (w 0x163626685590b0e 0x24ba388c9cb1041 0xcdc497481d872e 0x272e0f789a292c7) (w 0x2a4e1c985030a3d 0x134c28987111011 0x108c4584711832a 0xdb415787c30986)) (q (w 0x15742af852104fe 0x15ec28285030e22 0x1b3442c884513ee 0x20942a786d50d86) (w 0x1b3c44387a50b1a 0x1dcc0ca88210a96 0x9c05f815696cb 0x175403680fb0322)))) (q (q (q (w 0xb525efc7c3168a 0x17a42308bf38c1e 0x1f0c2618c159162 0x2f7c4f4827f1396) (w 0x136c26c8711161e 0x20942f385bf09a6 0x1b3c44387a50b1a 0x2a45b28a930db2)) (q (w 0x152c36a86c30ffa 0x272e0ca88210ee6 0xdb414d82af1161 0x1474290840b0a0a) (w 0x2a4c4e5855d0abe 0x21143e184c316ca 0x20942a786d50d86 0x221c05487a50b1a))) (q (q (w 0x20843fe854b0d9e 0xfdc49749cb832a 0x11a44b186490d8e 0x22c433e828505a2) (w 0x27a420586010bfa 0x1b5c49687c30986 0x136428c82150416 0x14542bd8b0f09a6)) (q (w 0x1634412854f1396 0x1b3c44380a90f4a 0x152c36688590ffa 0x19f641081950ee6) (w 0x258e07d80630b39 0x130c33e827f1829 0x136410a820b0f86 0x1b3442c854f0af6))))) (q (q (q (q (w 0x20944e58515161e 0x221c05487a50b1a 0x6543fe854b0d9e 0x15ec40e88210ee6) (w 0x1b3442c85150a32 0x20942a786d7125a 0x1b3c44387a50b1a 0x65441087fd0a96)) (q (w 0x19f63b980a91396 0x153c42284230ab9 0x221c3d2858d104a 0x2076410854b0d9e) (w 0x1802549c06d069d 0x9fc2f8881d086e 0x82c3e184c313ee 0x157c2ae8bcb042a))) (q (q (w 0x1634412854f108a 0x152c36788870f4a 0x20763b981951042 0x130c5b2c29b1161) (w 0xdb45494bdf8f86 0x20742058bdf06e6 0x19f45e5855d0abe 0x153c4e5820b042a)) (q (w 0x2a43d2858d104a 0x1b5c4438845125a 0x6543b9854b0d9e 0x63a054c7fd1042) (w 0x2cbc3c6458d83de 0x15ec2c789c70a72 0x105c2898bed0ade 0x13340df847908fa)))) (q (q (q (w 0x209423881950a22 0x216436b888b17f6 0x2a4410854b0d9a 0x264c0a385f28cfb) (w 0x14e412683b104be 0x1e345978a35017e 0x15bc2c7828f138e 0x11e423e841717da)) (q (w 0x1f0c26684c3037e 0x1b642d484710a22 0x6542a586d71116 0x19f45fd88251042) (w 0x1c420dfc7730152 0x1b3442c857b0a2a 0x153c41081950a96 0x6fc2a7897717f6))) (q (q (w 0x2a42a586cf108a 0x1572054c8210ee6 0x167a0dfc5510816 0x157a33ec0db01c2) (w 0xa642af471184fe 0x26e440947738aa6 0x207642c81950aaa 0x147c4bbc4fd1025)) (q (w 0xed44584993832a 0xbcc4c9852b0546 0x210c42c86c3103a 0x1b6436686d50c46) (w 0x6543e184c30a96 0x207616482cd1042 0x1b3442c89770b01 0x207441081950a8e)))))) (q (q (q (q (q (w 0x25de2218bec903b 0x31c1f284170ad1 0x221c4bb87df07a6 0x2fdc3c685470d9e) (w 0x20744c9c7a50b0e 0x20943fe8821099a 0x272e28285ec903b 0x12da40ec81d0fdd)) (q (w 0x1d6429a80e11776 0x2a4440984fd1372 0x210c0c181950986 0x151c366885911a2) (w 0x86410788210152 0x20842668993032a 0x7244584993904a 0x20744c987ee965f))) (q (q (w 0x153c4dc481d8ffa 0x1b3442c88131327 0x20840ca881d0a86 0x204e0ca8821115e) (w 0x207628f81cb0a35 0x167a5efc2770609 0x3ec06d80e10046 0x118c22e835301ea)) (q (w 0xdcc40987c30986 0x30444d88cf0182 0x226e2a586d90b7e 0xddc28d4bed9042) (w 0xbcc10c8bad06da 0x130c2bc82cd0592 0x1b6431181950f86 0x20842a586d50d86)))) (q (q (q (w 0x188c1768bf79026 0xa3c410854b0db2 0x1e9422184cd0ade 0x2fb43ef89770b0e) (w 0x2b4a60ac7fd104a 0x30c05b859701c2 0xa3c3e184c317a2 0x1f0e22184cd0ade)) (q (w 0x110c2fb832f07e5 0x29c0824ad396c6 0x2b4c059811701ea 0x17b42e187c30f1a) (w 0xb2417982190be2 0x654261835b059a 0x16a42df86230152 0x20842a586d90b96))) (q (q (w 0xa3c409846508ba 0x1e9422184cd0ade 0xd22053c9770b0e 0x29c176435b8632) (w 0x161c14787a5182a 0x1f7c22189770ade 0x1ff441284cd17da 0x20842a586d90c46)) (q (w 0x2fec40940a78fde 0x1096212847e8987 0x1b3a053c4c3014d 0x1fba261c54b166a) (w 0x307a266c8211136 0x36c07080230b2e 0x20240a289028f87 0x17ac2fb826b051e))))) (q (q (q (q (w 0x65405380a904ea 0xbb2404c8450d32 0xa9c0be8271058a 0x33c07a861701ae) (w 0x9d44048b630166 0x16fc31186cf0152 0x2084053854b0db2 0x1cba412c78d0fbe)) (q (w 0x3d430b80df0a16 0x20245b180b3019e 0x1b642df86cf0152 0x20943d288210a96) (w 0x1fbc3c684cd0fbe 0xb7416182fc899b 0x15741b6851a8c2f 0x1b0c367884509b2))) (q (q (w 0x2fdc4f4478d8daa 0xa841768821014e 0x1fbc2a586d90c46 0x1f7e2668821014e) (w 0x119439781330c2d 0x6ec3ef87a504ee 0x204c05481870386 0x29c3f787fd0ab2)) (q (w 0x248a054c4cd04a6 0x1b5c4458187885e 0x65405380a90a96 0xb242f840a79042) (w 0xb745ef40a9859a 0x6ee1e98b94832b 0x70e12f81470d91 0x12da266c3cf0a5d)))) (q (q (q (w 0x13f44dc86178a6a 0x1e961ca88b08e5f 0x12da3efca3f08f9 0x9623f7c1ef03ee) (w 0x74c29047fd830a 0x16c07080f69013 0x1a5415180a89027 0x209606f8a949043)) (q (w 0x100244dc59d0151 0x240e33e859f067e 0x132c0d885ef0d8d 0xd4c22e8a908363) (w 0x25de20786c68bdf 0xff451fc399111d 0x20844514ad388c6 0x28fe1cb8a3e9043))) (q (q (w 0x221c59ac3d31825 0x6c25cac5490d9e 0x3045ca41b18992 0x2f46270855e972b) (w 0x2f7e36788871825 0x6340c881e902ed 0x2a2401b80d497db 0x19c0c8403794fe)) (q (w 0x1004025818c97ef 0x15b25fdc0e100b6 0x6b409e4c158b0e 0x103c5f686c702ae) (w 0xccc57d85d70ba6 0x16542ce864700da 0xc3407080db0cfa 0x6c41b9884307fa)))))))) (q (q (q (q (q (q (q (w 0xc3407080db000e 0x157a0d6c84307fa 0x29ec0d6440f8aa6 0x94c1f283e7066e) (w 0x221c36c85e70b7e 0x210c1e983fd0d9e 0x3044f985490d9a 0x161c39341ad972a)) (q (w 0xae41398a53060e 0x1cd41398a268aa7 0x24bc1c98352944f 0xc2c33e80070362) (w 0x94c53d83fb01b6 0x2c4436b892d0d9a 0x1b642df8813035a 0xf4c1f283e706e6))) (q (q (w 0x1e2a486cf110e 0x2a520d6c51b1035 0x63a003c0c1000e 0x203a5cac18d172e) (w 0xd1407d4b9794fe 0x16fc616c3fd183f 0xf9c36688430db2 0x1524367888707a6)) (q (w 0x10041a280f6985f 0x30ce01180fa9863 0x2c4461887c301f5 0x16fc3b88763185e) (w 0xdcc36688430db2 0x221c1e983e507ce 0x1e00385490d9e 0x1f0e1e98c3107cd)))) (q (q (q (w 0x1482003c0c1000d 0x2b6c3d14c2f8442 0x208261ac4c50996 0x16fc60f482188e6) (w 0x16fc4c04c378db2 0x4f261cc5490db2 0x54412f413d8b3a 0x30dc1f34c3b853a)) (q (w 0x1b3c443875f018e 0x1b3442183d307fa 0x30de47f80070a92 0x25e261ec67d1529) (w 0x30ac3b1867d0046 0x16fc61b8b110f86 0x1d8c36688430db2 0xf941f383730ee2))) (q (q (w 0xf4c47f875f018e 0x1c2a486cf110e 0x2c461e9891a800f 0x2f42615cc290151) (w 0xccc5e04bd1854a 0x161c1834c37863e 0x2d742f64c3f8572 0x1cbc4ea88bc96bb)) (q (w 0x32e0658bf49883 0x2fd600f80270321 0x310e26289171045 0x31160a3829d04bd) (w 0x311e0a381c904bd 0xd4a528c55714a1 0x9fc2bf4c498aaa 0x82c2f64c4b8aae))))) (q (q (q (q (w 0xa6460d4c4d842a 0xb1c16585ec9837 0x2160fa8084858f 0x7d618b8339186d) (w 0xb2e2c185850f39 0x1b1a18bc37513e9 0xaa412f4c3784aa 0x93c2cf4c4f828e)) (q (w 0xce402f834a98a3 0x1e74544878498a7 0x7440c84c559006 0x13ce279816698af) (w 0xb7a0e2c0a70389 0x29c4a542df814e 0x278605389e09297 0x2882504c0a71411))) (q (q (w 0x29c3694a21814e 0x240605389008da7 0x3a4d4c0a71351 0x29c3e3400f814e) (w 0x1ece05387b28f8f 0x4a117c0a7045d 0x29c00b4013814e 0x2b1e0538ac6802f)) (q (w 0x2c024f3c0a713cd 0x29c3dd4b01814e 0x29e05382348f77 0x282211ac1d102ad) (w 0x2bdc0c64c598b12 0x316e10382fc95ef 0x62a62ec0eb04e1 0x8742904c5f82de)))) (q (q (q (w 0x7cc0f78b0e98c3 0x12662ad849898c7 0x3c00b80130d01 0x319612081948ab7) (w 0x16241208a0b1441 0x31a601f834c98cf 0x29a635cb910f41 0xdd428d4c6d8566)) (q (w 0x15b459e84f698df 0x30fc45381d9014e 0xb5c05344f78572 0x1eda183c3070602) (w 0xc1c15986d3014e 0x229e53b8b5a8f6f 0x1a53bc0430801 0xdac1a94c3f84ea))) (q (q (w 0xa4414e85f098e3 0x31d6074865098e7 0x129263bc4930945 0x8dc0e24c7989a6) (w 0x8640aa4c7b845a 0x31fe06f8b1698fb 0x1cd43d5850b0cb9 0x57c5e94c818ef2)) (q (w 0xb8c17081c49907 0x32162498b5a85c3 0x1dea0cacc6d0329 0x104a61fcc3f04ee) (w 0x54412c44138aa2 0xa745dc4c6d853a 0xb5c0e24c878056 0x32261928bc085af)))))) (q (q (q (q (q (w 0x2ecc33e839106a5 0x114c062847d146e 0x222c22989f3061a 0x1b3442188ed0dae) (w 0x221c4af83d30a86 0x257e1e985430d9e 0x200a27bc58709ed 0x1e5c6404c8b94fe)) (q (w 0x1cd40bc8a2701d2 0x23fc13482b9138e 0xa340bc81c48f2f 0x1caa646c2df173a) (w 0x2b4646872915fe 0xdc64181450156 0xf4c1ef8a8916f2 0x2bfe43482b91592))) (q (q (w 0x1a3405380ad0519 0xb742a982b902ba 0x1c9c4018c550a16 0x2f7c2a1450b8e92) (w 0x320c1e984f7101e 0x504544875c8aa7 0x2d7c0558c8097bf 0x271c0538179144e)) (q (w 0x2f7c27b85530562 0x1e5c57f88ff0a16 0x257c23284c30182 0x3a432d4553800e) (w 0x5e4171827101d6 0x1cec5bb85eb1202 0x19d402c89c89903 0xd4c33e89030b3e)))) (q (q (q (w 0x124c4628323064a 0x51406a80a30f42 0x320c5e987af0f3e 0x118c22e83d307be) (w 0x210c63540a38f2a 0x9c406b85430d9a 0x28c480817905c6 0x1cec1e981310e06)) (q (w 0x28e232871d1902 0x4a24e4c17d18b9 0x272432d80ab015a 0x2f4c3d7815905c2) (w 0x25428f4c6b8e76 0x172c36180f30226 0x150c36c86d50b7e 0x1c0c09584fd01fa))) (q (q (w 0x8b411581fd0f4e 0x2ac06a8b5f040e 0x5e413887a101ae 0xa3c15e890105c2) (w 0x1c7464080a318d6 0x154c3ce873b0f56 0x257c00383df0182 0x25626184650892)) (q (w 0x161c0998195060d 0x1dec3c9871b0147 0x1c04a87390f0a 0x30fc261846512be) (w 0x12c43244095800e 0x103c14284990d8e 0x153c42c857b1896 0xb5407181f4832b))))) (q (q (q (q (w 0xc2c300861303ee 0xff442c857b0732 0x18040ca83d31086 0xff42bd830b0732) (w 0x2114421885907ce 0x1b34218841f110e 0x150c46789f30d9e 0x6561e9854f13ee)) (q (w 0x20645ce816d0e5d 0x1b3406b88d110b2 0x20a439a854313e6 0x142c5ef8c5909ee) (w 0x9e44af879715fe 0x2540608195000e 0x7120fec09513e2 0x5e40568307851a))) (q (q (w 0xb844e482710cb6 0x1cec5e987af02b2 0xb8446344999902 0x130e15e84b19202) (w 0x1cec4f980d70932 0x12644f8871c8933 0x30fc06081950f56 0x7f604a800703fa)) (q (w 0x1e4c0518a030e35 0x1dec61f80c1032a 0x2540fe87390f0a 0xb5a003c00712be) (w 0x12f40b5409585b6 0x167a0b5c19f034e 0xc7c5ec41958036 0x3a4075868c834f)))) (q (q (q (w 0xd4c6198c3c83fb 0x233c1f3830b06e6 0x1b642df83d30182 0x11742a186cf110e) (w 0x14142be42d788c6 0x100401f834a8933 0x24b436688430672 0x56417044f78dae)) (q (w 0xb8c463450b97a6 0x142e480850a8aa7 0xf9c1f180a50195 0x27cc36788870092) (w 0xf4c5e683fd061a 0x32e2a186cd1086 0x19f409e864716d9 0x36c18f831d03ea))) (q (q (w 0x2a4436783370196 0xff4024830d10b2 0x150c366884307a6 0x1e00382d713e6) (w 0x145417540cb963e 0x157c4c780a90afa 0xbaa09ec54f0542 0x12321f1c57d17ae)) (q (w 0x1eaa323c583078a 0xbaa324c5890b06 0x141428e47979496 0x16fc1f08c1e919f) (w 0x1b3442183fd0db2 0xb5e16b83d30a86 0x1cd4434864918c9 0xb521f0c4711052))))))) (q (q (q (q (q (q (w 0xb5c065464981be 0x316a003c0071232 0xdb41a440cb858a 0x5cc25b881085af) (w 0x131c0d781b10bb6 0x28b20d7c8d10992 0xcfc40841b181b6 0x210c0d780e10802)) (q (w 0x1b6436685bf0362 0x1c47f83d30a86 0xfec25a8810835f 0x1b3446884c7152a) (w 0x6bc2a184c9018e 0x1b3442c857b000e 0x1c26384cb0a86 0x3ac07487ce800f))) (q (q (w 0x6c6344851e835f 0x132e0a286991611 0xf4c58d84291111 0x21a62a788908bb7) (w 0x20ac13489550961 0x6bc40b849310d2 0x2ddc2fb880d0eb6 0xe7c29a87408963)) (q (w 0x4844cc8a510b02 0x173434c86f705de 0xa3c0a281e70c46 0x108433a866d0ce6) (w 0x20d4134826b1202 0x217406f882b10e6 0x12c43998465059e 0x1f341e985f7101a)))) (q (q (q (w 0x26ca177c0070eb6 0xfa2258c54f054e 0xfa6219832300f2 0x8ac4138b050e25) (w 0x2d7c40b820718f6 0x1ebc48082b502f2 0x12c4415875b035e 0xc1a115c00707a6)) (q (w 0x56405682e1118e 0x130c3d78bd301aa 0x20ac3ad83df0456 0x8ae00383d30962) (w 0x3fc1cf803d1781 0x4841f385810046 0x221c37b80f3023e 0x19b433985bf0b9a))) (q (q (w 0x20d421984210cea 0x119416780df10e6 0xf4c177822b0e66 0xf600387cd0182) (w 0x22115c3d30961 0x4e42f540098156 0x10d44dd88c90dd2 0x2032177ca7f1056)) (q (w 0x319c6418827131a 0x1ba440088750272 0x26ec43988c908a6 0x46c415854f086a) (w 0x243e789bf006e 0x1d6c1ef80d70156 0xf4c00387a905de 0x252c04a88c68013))))) (q (q (q (q (w 0x2b43e74037856e 0x9c40e2817d051a 0x2f4c0ac8095118e 0xbbc00480370f5e) (w 0x1c1e9875b0f52 0x1c3c880c1007a 0xde21488728013 0x1c00482750f21)) (q (w 0xf61e98b488013 0x4e621a80c1128d 0xa361e383cd0d95 0x191a177c46d0d95) (w 0x1434297430788da 0x24042b3822d073f 0x12c6060868a8843 0x130e44a8333160d))) (q (q (w 0x277a345c58315c5 0x292c46746e989fa 0x21a626c8bee90bb 0x69a444c4350961) (w 0x18ec1a6489188c6 0x10861e284209233 0x224afc0690699 0xb343cb498d933e)) (q (w 0x30ec0a9813b0f2f 0x1bc433485a904be 0x267e1f388a10c36 0x2636003898d1055) (w 0x3da4d9c20f119d 0x197a4ddc0e100ba 0x277e1f388c5186e 0x2b924f8c67d06a5)))) (q (q (q (w 0xce45e049f3862a 0x16f446487c29407 0x1f0e301860b1086 0x8445085b701ed) (w 0x2102450cbc10056 0xb345dd4a2d917e 0x2bfe06685da95cb 0x3ac32e4b1b8012)) (q (w 0x269c5834b1f81d2 0x22c2583c4fd066e 0x9c220fc431083e 0x1ab4271443197c2) (w 0x288c28989468d5b 0x11d421383d30a9e 0x197c44388590d0a 0x251e21383d307ca))) (q (q (w 0xcdc41685351105 0x114c4a348838d4a 0xf061e0847e928f 0x3042163c597058d) (w 0x1c4c5a4c0690442 0x1b2c1e583cd104e 0x124424583a308d6 0x259c17643a3880a)) (q (w 0x2db657f880096bf 0x32225bbc6390a35 0x114c4004bcd8646 0x3d25ebc7a90b0e) (w 0x2f660638a2d0b6e 0x14f429c89df133d 0x277e1278bcd133f 0xd4c2f684d51365)))))) (q (q (q (q (q (w 0x16a45be859f0b2e 0x2d0c334829d0522 0x36c4d9cbcd07ce 0x277c5168bd90d7e) (w 0x2d0e00480c707a6 0x16dc3368a7701ed 0x2a45344a7781c2 0xf9c1918601053e)) (q (w 0x29dc45f88871876 0x1f341e98b4301c2 0x209c0048bd7018e 0x200422e84630b06) (w 0x205a191c007131a 0x10cc4504a699722 0x2104258825f049e 0x1f0c06387cd053e))) (q (q (w 0x245eb80c707a6 0x1c4c6845d08c6 0x96c64389568867 0x1944f848a1818e) (w 0x18ec1a4834b076a 0xf4c0d383e70cca 0x10cc1fd895781b6 0x209c00480c70f9a)) (q (w 0x200422e84630b06 0x25a2219c007131a 0xa7c2ea825f18fa 0xf9c1f2837306a6) (w 0x38453b87c3110e 0x117419184330002 0x20042c1882708c6 0x31c3e6818307a6)))) (q (q (q (w 0x24003898d17ae 0x31c5c2400188a6 0x26ca219c0090647 0x1afe4ef8a2d0d7e) (w 0x2a430d821905e5 0xa7c4208921117e 0xf4c1f383250b3a 0x1f0e07080db018e)) (q (w 0x14ac5de82e70a3d 0x210c42c86c304b6 0x19a432f86650b52 0x38435f85030f86) (w 0x24063843301b6 0x83c0fc42e787a6 0x17c4054839b02ea 0x175c61d83fd11fa))) (q (q (w 0x16542ce85a90cde 0x15ec19286f90de6 0xb9c29c824d133e 0xf4c35f83510a06) (w 0x36c00480c70306 0x2cd20bac43301c2 0x226c2bf41f9818e 0x16a442c8c3b16fa)) (q (w 0x31c0fc86690cbe 0x7e62aa80e101b6 0x83c173c5051149 0x18221a8c5f10152) (w 0xd4461d815109ae 0x9344cf83250b3a 0x3840ba81f90a7a 0x31c1e9843301b6))))) (q (q (q (q (w 0x2b9439741758012 0x234442c8817117a 0xf9c14e82910cbe 0x60c1e988a104b6) (w 0x209c0ba8009018e 0x20042c387a90b06 0x36c3e68001131a 0xf9a0fcc00701c2)) (q (w 0x210c46483fd03ea 0x1f341e986030c16 0x1a9440b4325818e 0x36c19281f90a72) (w 0x160c41380090646 0x1c000898d1002 0x15544dc881683f3 0x19bc61683e6864b))) (q (q (w 0x1bc437985bf110e 0x209c0fc83250df2 0x26341e988010b06 0x400480c7000e) (w 0x221c342891c83f3 0xff41d88604864b 0xd4601183450cfa 0x16d442181f507f9)) (q (w 0x1f341e9835101f6 0x247c0fc435181b6 0x600483d30002 0x1b2a0fcc4650e65) (w 0x22f21cdc43d088a 0x2dc442043b1859e 0x2f3a219c417019a 0x1816399852b88ca)))) (q (q (q (w 0x2a42f9820d05d1 0x22fc3108c3b175e 0xa7c06385b70b7a 0x3ec030867c841b) (w 0xd4c300820d01ea 0xa7c06383d307d2 0x49a106c45d08c6 0x19a404585cb1606)) (q (w 0x12c41f286cb01ae 0x2e0c20b843d088a 0x112410687130262 0x31c3e683d307be) (w 0x10142484127853e 0xc1c23586cb0796 0x1014247420d9706 0x1114365846d078a))) (q (q (w 0x8361ef820d087a 0xc7412480690c0d 0x4c4389829f018e 0x49c0ba8827041a) (w 0x200400087cd131a 0x1c30280070012 0x49e58d8009018e 0x3d42da884314d1)) (q (w 0x209a0bac0c707a6 0x31c3e6868b12ae 0x5d41fd80e1101a 0x20044c6846308ba) (w 0x8360038009024e 0x7408285970b81 0x172c07d8119022e 0xf9412686690b7e)))))))))) (w 0x38410684170866 0xf4c22e817501b6 0x2414f80c70f9a 0xec0070236))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1157518020081016917),(3,8120885333),(4,761166616981053492),(5,1026939476591943827),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,418471791990930355848892555329),(22,62871669684270893737582734),(27,3579091736499086082068),(28,8707908163810620702888),(30,68725315903553),(64,101166210342935),(65,8191075032088661450767),(66,9961593115210722435078),(74,106115691282594),(81,76472859994754359093379231),(83,869296994543542434),(84,1819512527936544812),(88,959366236768223379),(101,7121289990347640266801),(142,1026920227353051177),(147,6235476934005506089025),(156,563017030879060050),(157,51177427936563469212387987540404125700),(158,8195039380925048224413741102932021),(159,121504424468540),(170,10773348923201055662084),(171,10773348927599370608644),(179,810742502202318980),(180,1026915284316102788),(181,4888516330822665503396764843049092),(185,1324083581899038726),(187,1324114368627269638),(192,95668787273862),(195,193522436022369),(201,18777597050402363529304283675741339692),(202,1842045369547112454),(206,62129319977047),(211,262470492295739758674184388614),(214,13577884562641187070032),(215,87421308928120),(216,1589832798251384880),(217,1806001728584532012),(220,8412562077158187901096),(221,15385147574503235821645),(222,138551150149807),(223,1711436585126060123),(225,6247244621162532862840330308976646),(226,102266259734690),(236,1153060604975915181),(237,9298023809293779116180),(242,138554573168781),(250,262470492369558261266127536146),(252,86869472436311),(254,1008893737839919200),(255,8191183127276483240086),(267,1441187618913361937),(275,119860593524822),(277,562997787881906196),(279,869296994543485073),(282,10773389486384832880644),(284,563017030140936257),(291,1860043277261791270),(293,1860043276791988246),(296,14351972260597132320786),(304,9445872497403710840981),(320,991299),(321,1711436585461653596),(326,1013429776952729720),(355,2150098845719631791801134055735300),(357,1157564208629153856),(363,1477231810236170308),(367,869299742987010207),(368,105014904504479),(371,4169387534761620537391),(375,8302039255746660786296),(388,80273342496835),(393,887298196832829572),(395,307042076661112988413951754284),(401,423386199433322518),(402,187474316632158),(403,11953940565911115702276),(407,125358017388676),(408,125358554259588),(416,99143944944950097314693188),(424,163354313617666531166900573290669048782868),(425,15053020595190753755202),(427,923326993851793540),(429,1477236208484065350),(430,932334193106534532),(432,1477237308465479748),(433,986377388634980484),(434,77379554481080115716956305),(435,119860593524899),(444,129661279064764051601522700),(448,563000535318773820),(449,130307430326404),(451,8744770122914773704864),(461,1139534415615606904),(463,77380144848943670346776751),(464,128452427041132916653998094),(465,42539859952035825816448352265253126164),(466,77380144848956864620781744),(472,14093821435703147896863),(480,1585329197751697425),(490,1531292598890307652),(491,6896281739058667973788143892611076),(494,13503521126143398363182),(496,623989788998389370406386008094),(497,63478060952963170955203656505872597052),(503,563003286044246078),(506,8302007727800557535380),(519,1711436585125773371),(520,1585320401255948368),(521,126035128804232467466305562),(524,3579078225700204462100),(527,2535563671855448907461402672087084),(528,42540427911502140972838929594485907618),(530,1585320400853270605),(536,115459204922696221204553831),(537,8153843731632287555634),(551,175930249584699),(556,1585320400517718047),(567,633893310309017315153433329822),(569,14905446628855839596585),(573,1585329197751697495),(586,213861857525859),(588,1720442135448633391),(609,508954592018030600),(613,1878091761571389541),(614,77380144857966263972266129),(615,210014103412795),(625,13429734148748914294828),(626,307042983687456031321362907180),(627,13429788191944442740780),(633,76473302878739515617616004),(635,1697904893777969159),(636,1139534415548391605),(640,1328598175166021636),(645,76471605562108653757284511),(647,16040706222),(651,1603420021110743107),(659,7261357683376656222098046144528388),(661,47834460315668),(672,1878068121400131634),(678,544961945942671368),(681,828758550046302358),(685,119860593524838),(689,1711436585126035516),(697,855787295844065427),(710,10920756244804012417032),(712,1751936540138848260),(713,162730472685604),(714,1769950938648330244),(715,1787965337157812228),(716,8389304373),(717,1751958533056086060),(718,1823994134176776196),(719,1842008532686258180),(720,107606942218116409841975316),(721,15385147558008749203476),(722,436899746759098376),(723,235851754487893),(724,3547445),(725,126045754128816173979541557),(726,3318031),(727,3547409),(728,3252503),(729,25994340227052891329839108),(732,3449113),(734,3514649),(735,3547417),(737,3318043),(738,3416349),(739,25692699239112873404039188),(740,3514653),(741,3547421),(742,3547423),(744,3252517),(746,3350821),(748,3252519),(749,53332153114644),(752,2531625),(753,3449129),(754,3481897),(755,3547433),(756,1769972931565568044),(757,103366241099924),(758,1783483730447679532),(759,8276168936519639868079556853768251),(760,1819512527466643500),(761,1842030525603495980),(762,14352044320389790793794),(763,125906229469332),(765,11252991316006586122306),(766,14499618272979467206722),(767,14794766178158820032578),(768,14942340130748496445506),(770,711634717661372436),(774,2150190453584585897409895756611588),(778,3350847),(779,1612356293946564646),(785,3547457),(786,3187015),(788,3252549),(789,3318085),(791,3318087),(793,13208332683068834127879),(796,3023177),(797,3481929),(798,8120721416),(800,1878069770868858897),(801,8377581055865370199753447348756550),(802,14610298737421724516418),(803,76473450434700800018735264),(804,96112812681096859511799831),(805,3318111),(806,80273342496875),(807,756685010740740136),(808,1026900988382969956),(809,954843394345042004),(810,2271892347914856037619194541916176),(812,105011750051905),(813,864771401797632064),(814,1134987379439861884),(816,12138340443856163864596),(817,436896998315573301),(819,1333157301674344456),(821,292766964349321224),(823,3449175),(825,3514711),(827,1080944183911415920),(829,12876304794493026664514),(830,1842020080779714564),(831,80273342496854),(832,80273342496870),(835,208924121587772),(836,3023201),(837,1139543212245655772),(838,1008886589873487968),(840,810728206269186100),(841,107605761626495690282967060),(842,66524816048176),(844,3416421),(845,3449189),(846,544994935318528068),(847,23958028296),(848,2941225),(850,549501283859152983),(851,3481959),(854,277331515939669825596911108140),(855,2990405),(859,15385039458423552778281),(860,549490835948290108),(865,3481969),(866,484580037223544979833145699940831188074540),(867,1860053722890649650),(868,51177427936563469212387987541813526534),(869,119860593524856),(872,3088753),(873,1139516821281816738),(877,107605761626495690752827428),(878,4612194980714644938793),(880,3579091736498750930966),(881,544968543817842708),(884,1612356294147891270),(886,1860038328989499414),(887,66524816064572),(894,66524816048159),(898,66524815990832),(904,14020088513050138107963),(912,711649014467035166),(919,14094924823110016024614),(926,196828688343107),(928,59152694578462176571797440854736879652),(930,66526292484127),(934,107602515472442520020729892),(937,98961885552692),(938,14020966716625669070893),(940,14094852763866106617878),(946,119998505593084561080893444),(953,1711436585125765173),(959,131953475838004),(966,13909408048608216727629),(971,14094753691269427855407),(978,2251609936497483573855380341899308),(983,103366442524805),(985,77378373745326614956474513),(987,77380587377133458709299360),(989,9335065917328412917905),(991,193528878342238),(994,120960574455877),(995,5192923325110599020957758645354656),(997,1477242806694608904),(999,80273342496888),(1001,55617265986644105547710549),(1007,123323420617485105863835714),(1015,1612345298024652847),(1022,93089501958333562928570407),(1028,13577312588992682000429),(1033,1261055727171174407),(1038,1657386792661942317),(1040,14905514205390708359209),(1042,66526292205588),(1046,1540287703718486098),(1047,12618036870511105556559),(1048,436900847075622920),(1049,210015110283326),(1050,1540282755446382614),(1051,210013029818430),(1052,34156213174253781957345348),(1053,1265563178176659478),(1054,423386198426435592),(1055,463924093771915295),(1056,1387155418836803634),(1057,3383639),(1058,3416445),(1059,1589839396126556220),(1060,563017030879158366),(1061,4612235513113774637133),(1062,1720442135448969278),(1063,2810137),(1064,1265563178176757782),(1065,8302039248048467902494),(1066,1540282755446104086),(1067,1531274456680013844),(1068,3383679),(1069,3137917),(1070,14094969864054763257903),(1071,3121521),(1072,4612194984565821636688),(1073,169328817643570),(1074,169330361245749),(1075,34155954825241364089143327),(1076,2535581007852476998544656895000622),(1077,1612349146651205702),(1078,3137657),(1079,3448953),(1080,66526963810396),(1081,3468402264857574031380),(1082,725145517147291678),(1083,209461327659056),(1084,12950091770787864870978),(1085,22078996488),(1086,549499634189058140),(1087,210562987049040),(1088,63472786966907651102848931733105393708),(1089,4169459613248527196242),(1090,13135613059885548470292),(1091,3416405),(1092,68725181661206),(1093,3514721),(1094,2629941),(1095,210015110414430),(1096,2150170653798582344832527269773318),(1097,153934379515921),(1098,227056735150159),(1099,3579060207452061687830),(1100,3407993),(1101,262463238002884740209226858500),(1102,210015110414398),(1103,3137857),(1105,66524816064560),(1107,108209708004949294739423255),(1108,210014103650355),(1109,4612194984565821653040),(1110,34156213174254881468891184),(1111,66528037576798),(1112,262470492037476332793191841836),(1113,959370087072440467),(1114,1153060607593291957),(1115,210013231210558),(1116,188023401275423),(1117,1603336997244919844),(1119,3416373),(1120,9445872508950931939516),(1121,633901773379451379886420426772),(1122,30528992889958886600376340),(1123,855785096015585430),(1125,1153060607592603709),(1126,13577312605488041033805),(1127,1657386792527462447),(1128,3383655),(1129,18790547461),(1130,210013029646387),(1131,1441214007528095785),(1132,4612194985664729186352),(1133,563017031751532604),(1134,68727597703221),(1135,1445688469291941908),(1136,208915598639164),(1137,108202919603130168215150629),(1138,208915598770236),(1139,208923115102268),(1140,292768063391170577),(1141,2629929),(1142,1540284404713799750),(1143,66526963753027),(1144,1387154318989631508),(1145,13540387581146570522690),(1146,2271904730338006202848682145497134),(1147,11363649245956354228265),(1148,3449161),(1149,436900846270726152),(1151,8120868905),(1152,1139514621721690274),(1153,1012738319093439253098075930628),(1154,1711471770639220844),(1155,9445818460804647608401),(1156,3394583760616229994504),(1157,13134545706772720951337),(1158,549492487162134590),(1159,193520556802135),(1160,10920927384338698674214),(1161,188572754493532),(1162,3579091739247999860806),(1163,208915598770268),(1164,233651590184968),(1165,1531277205324841013),(1167,436900846606368821),(1168,2398355985748044693524),(1169,193521630584924),(1170,4612235510914550038588),(1171,4612235516959917588540),(1172,14020088513050473668653),(1173,193522435891294),(1174,3514697),(1175,180325276237865),(1176,563003285842878534),(1177,153934379532305),(1178,10603995231),(1179,180324605132841),(1180,7748182559818357853107012967604268),(1181,1261112361616728084),(1182,14020088513049064480837),(1183,107602515472451869023707234),(1184,175930249584702),(1185,7748358370276404903083675552161841),(1186,66528037576771),(1187,4612194978517433884692),(1188,114861087508179586625601596),(1189,869298644079460514),(1190,1711436584052219964),(1191,3579091739247865643028),(1192,18791604244),(1193,2531609),(1194,101167217877140),(1196,2695449),(1197,11275468809),(1198,193520556818517),(1199,180325276237841),(1200,216195324518236168),(1201,122414069709922598025052166),(1202,58337681405931764137058449),(1203,21542109192),(1205,18790916104),(1206,238718270457413640),(1207,18790645765),(1208,18790916101),(1209,18790817814),(1210,15385147574504980783196),(1211,15237452008780970213426),(1212,153935184723973),(1213,1333121018595975206),(1214,15790975927630359339028),(1215,162730942472228),(1216,18790817812),(1217,18790916137),(1218,8191210140627843006487),(1219,92365487071272),(1220,14020088513050473963580),(1221,68725987065909),(1222,1135000021944164437),(1223,14020088513050473570349),(1224,1441187618913329169),(1225,1720443784716410974),(1226,1540285504896557126),(1227,175930249584688),(1228,1720442133703827487),(1229,202317723689008),(1230,8412584580857035210768),(1232,9445818464106941358256),(1233,162730942472230),(1234,33551491928950896100589612),(1235,15237506057473788264470),(1236,633883637795502616463772221585),(1237,186925366042709),(1238,188567720722440),(1239,3800421109395655655432),(1240,1477242804882251784),(1242,68725315903548),(1243,62870636662092569238446216),(1244,1720442135448969310),(1245,153937466523655),(1246,3137895),(1247,10604437637),(1248,14021128846212858519629),(1249,5940392076472694267968),(1250,68725181661244),(1251,869298644079460476),(1252,855785095612850311),(1253,14610330274165867102252),(1254,1612350795918532646),(1255,846777897162416149),(1256,3088743),(1257,1319612968828518444),(1258,101165136601127),(1259,1855545176266244144),(1260,1607847196761096240),(1261,981901280825409620),(1262,1657386792527913008),(1264,633898145016036472503902929055),(1265,138549069316191),(1266,8781442908838572581009),(1267,9335137974922450845856),(1268,68727597662268),(1269,66526292500502),(1270,544992186069606422),(1271,68727597604924),(1273,1044961018638082117),(1274,307042076661112988414421516332),(1275,68727597678654),(1276,1477240606530576454),(1277,1153060609002873020),(1278,131955623321684),(1279,66525822763016),(1280,4169428086951623770150),(1281,2150158273491163044394182490865668),(1282,180333128056840),(1283,1477224662806372369),(1284,9445818439364506828960),(1285,77380144655275690485457056),(1286,1612349146651090982),(1287,1031425481885515909),(1288,4169428079251954999304),(1289,9445818464105330507885),(1290,1612349146651205670),(1291,3375225),(1292,37783101291024319976538160),(1293,1612345298226036774),(1294,1612345298226176038),(1295,103912238424149),(1296,633893309312739995191319216287),(1297,1720443784515035223),(1298,1531292598487629877),(1299,76169447894176891979923486),(1300,1720443782971269151),(1301,138545310736445),(1303,1720443782971244575),(1304,563003286044246076),(1305,544958097450631176),(1306,23623114843),(1307,193520556793941),(1308,2271899778577775274351287710793772),(1309,106115490029732),(1310,103366240927781),(1311,210015110160455),(1312,108313439215748),(1313,162738794266665),(1314,222655533981702),(1315,1612350795918647366),(1316,981897982156210240),(1317,210014908588079),(1318,140754468438109),(1319,1657454962584436816),(1320,210013029621791),(1321,7121289988699447361695),(1322,15053047628335000698926),(1323,18791718953),(1324,1711436585461653564),(1325,208915598762076),(1326,1711436584052072507),(1327,208915598639163),(1328,1711436585461579821),(1329,13209454080476299665487),(1330,210013029539887),(1331,307042983687519092713074475052),(1333,277330607695589446404865884176),(1334,9445602263833614090399),(1335,106115490029716),(1336,2941049),(1337,195720251220004),(1338,32038858743756181790359570),(1340,108210667235642776568184879),(1341,153937332477957),(1342,544994935452770340),(1343,139101174407316),(1344,8120336392),(1345,8120352776),(1346,1603340847884836932),(1347,119687567288490562035482690),(1348,139101174407332),(1349,262470492037476332790708486148),(1350,1157493281471881280),(1351,25636462686),(1352,210013029670971),(1353,180325276221481),(1354,8120352788),(1355,1612345298225651719),(1356,1720568579890094159),(1357,1477236207812411397),(1358,108312969494662),(1359,180326417072145),(1360,68916630846242718391238756),(1361,21475369019),(1362,193520556802079),(1363,1333121018260430853),(1364,77378373754336014173986961),(1365,20736819220),(1366,76170185763930494244798588),(1367,8539926918379562255679575762018345),(1368,169328817643556),(1369,66525151657992),(1370,66525822746632),(1371,3539065),(1372,103912238424156),(1373,14610325770565971460142),(1374,210014103388219),(1375,77380144655278989489987729),(1376,14942340134597927993410),(1377,14610298741271156064322),(1378,2150190453584401461496005454520324),(1379,1085473625552068770),(1380,103366442524835),(1381,911232080909486138256526188585),(1382,115154353777909426801123369),(1383,4501514517374382620764),(1384,1026922432013565992),(1385,14094852772111974023247),(1386,1603350193599430733),(1387,1612345298024800335),(1388,1531279404817883141),(1389,14020088513050138124341),(1390,3088737),(1391,193520556818449),(1392,1139543212715417820),(1393,1153060609002873052),(1395,9445818464107209556049),(1396,3579091739247999860758),(1397,1540298698834763798),(1398,68727597703262),(1399,37782510954696409709248534),(1400,6788964835605902794839),(1401,756692158707171368),(1402,1540287703718486038),(1403,89467521242975366117883912),(1404,1720437186371412047),(1405,6936846556150277352341345514569732),(1406,120960776314949),(1407,53332153114677),(1408,477902286077402023408285507729),(1410,508963388580560913),(1411,4169428079254102523912),(1412,1603340847884836900),(1413,3579091739248268337174),(1414,67078330368062),(1415,68727597809726),(1416,1531277205459083317),(1417,2924665),(1418,68727597457458),(1419,18790916118),(1420,8120721449),(1422,1535760461839351828),(1423,1134994527406293116),(1424,66527702065219),(1425,76473450434700800018350225),(1426,563016481458937918),(1427,5192853998655858964055549866664086),(1428,1603336997177827369),(1429,72846082666534654589804704),(1430,1031445275242299525),(1431,2150158270771006118243477641109550),(1432,544996034964373574),(1433,1441187619047546897),(1435,1139543212447015076),(1436,18790662161),(1437,188022998622275),(1438,1031430430090764457),(1439,68727597441086),(1440,77380144848956864553558185),(1442,15053034108739421585474),(1443,1387164214594281513),(1444,508942496047464465),(1445,2695489),(1446,13577312605486631624745),(1447,495449291633590334),(1448,9445818463007429746864),(1449,15638233129),(1450,1585320401323089951),(1451,68727597662261),(1452,9445746397716004733009),(1453,108209708004949294739423238),(1454,32040297616812779986280454),(1455,292768064666238984),(1456,14020088513049064284205),(1457,117110136447109),(1458,2535563670948496279326199803920428),(1459,436900845599203336),(1460,62870599741582824055120008),(1461,175926223011871),(1462,1008872293067825205),(1463,115465403821309382422569039),(1465,77380587593332632860598448),(1466,1616859344019447902),(1467,1481746407194722384),(1468,1139516820744937641),(1469,4464575992129231691817),(1470,11363649242107861958661),(1471,1333122117302255623),(1472,188023401275411),(1473,9445746397716005159072),(1474,423386199433068564),(1475,1612349146651181143),(1476,1612349146651205719),(1477,9445872508950931742893),(1478,1540282755446358035),(1479,247613398103503846055725809668),(1480,1540287703248683030),(1481,1603343596529541197),(1482,732948758531360015135107252228),(1483,8412584591855373484132),(1484,68727597703185),(1485,66523675041830),(1486,869287647956426902),(1487,1657386790648406055),(1488,4464598510126361813012),(1489,4501514517374382620752),(1490,484580867991042345405566264820243863289892),(1491,210014103625815),(1492,1720563081526566943),(1493,1540281106178916383),(1494,262472003526792244406432153644),(1495,1387155418501308469),(1496,153937466613768),(1497,193520556818509),(1498,1585447395251560456),(1499,59485042142220358107737827984432865284),(1500,247607956756593339174915981316),(1501,32038674249289998237229062),(1503,1008926177124515936),(1504,262470492037476332790507159556),(1505,1477234009930588228),(1506,11363649242107862130708),(1507,8560118009301034123397),(1508,51177306242105847302383458256748167174),(1509,1697924137312157775),(1512,14020088513049668362285),(1513,103366241099940),(1514,119687567288493311217205314),(1515,9482765930569507987520),(1517,990909029164687493),(1518,188022327492639),(1521,1612350795918647383),(1522,18790645777),(1523,1720443784716410942),(1524,1860055373164896318),(1525,1261054628464869384),(1526,89471357796387604540751878),(1528,1333121018596032553),(1529,14462535618802949144606),(1530,1333091880732368901),(1531,1333091880732491793),(1532,68915708522567426532245669),(1533,103374078441400680801665031),(1534,115465624150921100168716350),(1535,13209409048328652177495),(1536,2292182188181463838263381710028846),(1537,14093861973597956349999),(1538,1603336999258267693),(1539,2251609936497372893390938420232236),(1540,1860043277261791294),(1541,10920711208807335788549),(1542,423386198426509320),(1543,10367565622014466637846),(1544,292766964349304840),(1545,1531279404348096532),(1546,1139534415548391612),(1547,55617265986644105547751509),(1548,1720442134777831503),(1549,1387177408666705956),(1550,1585335794821480539),(1552,2271793298505211346592742542278665),(1553,188023401308247),(1554,212945635988693620552458354692),(1555,487301963791058876397327476192998517260292),(1556,10920927390935567114248),(1557,1000345016164403387604566089736),(1559,13577312604387119996945),(1560,103373488145590323974946836),(1562,1711473419906539573),(1564,8120508436),(1565,11363649248705133256724),(1568,115465624470698664615796830),(1569,208924121587804),(1570,11363487112520941248532),(1571,11363433067126389547028),(1572,15053097165180512075842),(1573,210013029638203),(1574,14610330271413866733609),(1575,1387137825308483604),(1576,15089733919010300411908),(1577,1477228511097069575),(1578,8264880003536931782708),(1579,10920963410386737242120),(1580,8892344059559182352544),(1582,855785095411523719),(1583,10920936388789107236900),(1584,13577312604387119996969),(1585,68727597293607),(1586,9445818439363701506207),(1588,1477224662940442631),(1590,11363649248705133297709),(1591,13577312605486631723077),(1592,123314344715804304164298818),(1593,14905446628856040955950),(1594,8412431452974429012068),(1595,1603338098971279396),(1596,13134644792563807584292),(1599,153937466794015),(1601,125906699329705),(1602,108209708004950944006864902),(1605,8265010639265697071200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695281,get4 s2695281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c5a481310e25 0x836010825e82eb 0xf7c3458175104d 0x31c400829f101a) (w 0x840e78bb882eb 0x172c07d825f0232 0xf9433485bf0b52 0x36c0708175082e)) (q (w 0x60c1e9801d170a 0x31c00087cd131a 0x1c004829f024e 0x1c00480c70c0a) (w 0xc941a883e6803b 0xf4c20c8ae3104e 0x5d64068323018e 0x114c0ba8417129d))) (q (q (w 0x49c00e80c707a6 0x24000898d000e 0x16fc03480f2803b 0x2406388350cea) (w 0x119406f87bb0e26 0x1d6c13b80a30e66 0x1c4c6801d0f52 0x11da093c0071002)) (q (w 0x221c3428175877a 0x4bc389891b0852 0x1d6c13b87b707a6 0x25417f41cf88a6) (w 0x1ccc06f80368493 0x49c0638453039e 0x1c000801d0f52 0x2842000c98d0012)))) (q (q (q (w 0x13f444140098442 0x49e06f80f4806f 0x73e28d868908f9 0xba60a6831d0b8d) (w 0x21641ff80d71881 0x281a183c84311a2 0x14f44624323877a 0x26b441a42e985d2)) (q (w 0x53418e82e8864b 0xc14159822e85d3 0xd4616e812f0f66 0xe8e06f84650649) (w 0x97a0d3c30b034d 0x232c349430b8b52 0x179c2c943e784be 0x10664a980f687d3))) (q (q (w 0x15ac17f84ef05bd 0x12c609987188923 0x12aa174c0cd05d1 0xc0a279c4a709e6) (w 0x8a417f45938da6 0x234442c872e8b83 0x181600087768b8f 0x224a303c06712c1)) (q (w 0x246c38986690b7e 0x14ac3998875025e 0x2295c0c707a6 0x270a000c777103e) (w 0x37c399460988a6 0x105c0ec887314da 0x1996544856d02d2 0x2f5c1e9891f0f21))))) (q (q (q (q (w 0x1e42342c5871002 0x2934439468995fe 0x1c4a349c791018e 0x16fc096808b1126) (w 0xf94365866908da 0x305420b843d088a 0x35c06f873305ba 0xf4c34488010d26)) (q (w 0x1a263c8852b018e 0x252349c2770145 0x13c03946bf96f2 0x1fdc349872880e7) (w 0x1f0e214894e8e5f 0x2b8a41ac95304bd 0x79c0e14873882e 0x2c9a450c5a91107))) (q (q (w 0x35c61848a588da 0x197c45285bf1086 0x215c36589090cd2 0x105c21e84450756) (w 0x114c400848b091e 0xf7c20283d30892 0x19d2245c3a30e66 0xff414786d31142)) (q (w 0x205c07083370d12 0x1ccc16e848b064a 0xf4c036852b0746 0x31c3ad87cd103e) (w 0x1a1400380010f22 0x81c4b04001800e 0xae40b1809505fe 0x514139806d0eb6)))) (q (q (q (w 0x182433243259512 0x3043d783250f8e 0x415c818304e6 0x640f86050eb6) (w 0xc961e98037102d 0x42c28bd7104e 0x1c3d44001800e 0x8cc4db40018002)) (q (w 0x122e5b687908747 0xe601c81d50951 0x123e127824d184d 0x15fc2bd82c91349) (w 0xba61e982e88a57 0x10041fe80e11121 0x309a0fac1f507a6 0x52c4688817066e))) (q (q (w 0x934461865f028e 0x10cc1f2853d049e 0x1f3440f83d3082e 0xba440684e90002) (w 0xba44068ae30b06 0x122c3c880cd0b06 0x276458442e98eee 0x122e2db88928867)) (q (w 0x27d2302c29f0001 0x16c07c460986de 0x1a161e987c28ccb 0x1a262db88bf0385) (w 0x30423e1c6091699 0x224610e885780da 0x275a450cba71161 0x22961d788950a06)))))) (q (q (q (q (q (w 0x64a45ec20f18e5 0x18143c8419389fe 0x17e02f818e8c0b 0x43028891104d) (w 0x2902174c2e90eee 0x160c5b94035806a 0x13960e584e48c0b 0x1eda448c3d91755)) (q (w 0xb941f047b784ee 0x21a6262886887c3 0x1cba461c4c51801 0x131c0c9472f8e96) (w 0x231605f88248327 0x1082261c3af0985 0x2a3c49c44218b06 0x232e5398ba49193))) (q (q (w 0x147a47ec16d048d 0x11941d846098c12 0xbbe23582ee9213 0x207c000801d05d1) (w 0x440f801c85d3 0x24762ed88009237 0x246c48fc9810eed 0xf4c60986690b7e)) (q (w 0x24e641688169237 0x7d41a5494f87a6 0x205c03683371702 0x210c31d894f08ba) (w 0x1ddc48f85b50b76 0xe6a0fac7cd103e 0x1d6c641868b0842 0xba448d880d03ea)))) (q (q (q (w 0x2a417841f5923a 0xe6e0e9851c85d3 0x7345a683b51759 0xbcc16482cd0af2) (w 0x2584361862105e2 0x87403685bb0b7a 0x1f3440f8777123e 0x440f8325003a)) (q (w 0x606081f5104e 0x213200ec3c70919 0x83c2f941f58c2e 0x240413443258432) (w 0x60038000878f 0x2142210c9010ad9 0x25b2093c12701be 0xf9a48dc06d029a))) (q (q (w 0xf9e0a688bf0d32 0x972428c85101e9 0x247e12780db1556 0xb9e05482e70be1) (w 0x21461ed80db10a1 0x4ea41dc83b01e9 0x253e61d825f02a6 0x1efa0d8c1b108f9)) (q (w 0x2a445149578d1e 0x62412f496988e6 0x151c36c85a90d2a 0x2bec1ec88ec8313) (w 0x25b603283ad068e 0x220e14788830da5 0x1dd24c0cb6f08f9 0x301a4c6c987115e))))) (q (q (q (q (w 0xa7c4a7499f8732 0xbb445e82f0935b 0x22c09648bd8152 0x11144ed49b388da) (w 0x71c29049b7887a 0x119457549c383a2 0x111c36549d79332 0x7ec0e249d9887e)) (q (w 0x277e1da851a83f7 0x259e176805712cd 0x21c248cc9190b75 0x86405449f1882e) (w 0x28b622988ae940f 0x128c25083751759 0x14f412a88d50932 0x97c12e824d0a72))) (q (q (w 0x68e4a881a284ab 0x254614982a30be1 0x281e1768a0705e5 0x135418c83b506f1) (w 0xd4c26a89de86f3 0xc8445d49df974e 0x191245dc15316fa 0xffc3b283d91726)) (q (w 0xdee1bd832e9483 0x3ec06f80690df5 0x9dc05187bb01ea 0x1bee457878e8147) (w 0x31ca534c0230945 0x22f645e8a070356 0x117430083b506b5 0x93412d435b87f6)))) (q (q (q (w 0x97c0e382f294ef 0x88434a4aab853a 0x2bae0988b2295cb 0xc4a36dc14d0db5) (w 0xca41b38013002e 0xc64501432d865a 0x27aa1b3c34f069a 0xff231ec63d01de)) (q (w 0x2aea4f5c30d061e 0x100c3ac87650732 0x17419c883c9407 0x210c42c89d69577) (w 0x2c0e313832695ff 0x19924eac0d713a9 0x38455d466581c2 0xffc0fb88369577))) (q (q (w 0x2a2a3acca030eb2 0x1d62501c0e1075a 0xb9a3acc84310b2 0x281c10e82a30526) (w 0x2c6e164847285cf 0x248a591c41716a9 0xafa491c54315ba 0xf641ff4add8516)) (q (w 0x147c26e89ca964f 0x191462683b50a42 0x165c07287649397 0x11f451a8a8681cb) (w 0x2cc3e24a879766 0x29523e2c3e70d6e 0xbec1cf4a558be6 0x219217dc6d30ace))))))) (q (q (q (q (q (q (w 0x31fc09385b7117e 0x23143954127817e 0x159c5738476966b 0x53453e4567882e) (w 0x210c42a825a95cf 0x2c5c2db85b5117e 0x2d2606f80bf1687 0xe9c34188fd0409)) (q (w 0x276428682fb0ace 0x1d6c1598ac70da6 0x2f1c291856885f7 0xbec09281af040a) (w 0x1edc13b8179118e 0xacc56386d305ba 0x1a2407d41258eb6 0x2d0c07080bf00da))) (q (q (w 0xa3c40f87cd017e 0x1ddc3ad86d303ce 0x1a3c0ba4125824a 0x105c3bb88930b7e) (w 0xf9c2454175817e 0xccc20e836685f7 0xc8c1a684770642 0xff2191c06b077a)) (q (w 0x3840e1448b8a76 0x16a405f8a95017e 0x1d32291c5490db2 0x5d417d45678a76) (w 0x1ddc16e8abf0e26 0xbfa0bac0bf08a6 0x99a17dc24104f2 0x1242344c27902b2)))) (q (q (q (w 0x124615c824104f2 0x1d360ec89fb02d1 0x1d32449c0690e25 0x9cc5448a6d0f5e) (w 0xfca248c2b90922 0x34c1f943838706 0xcb400b800f0e9b 0x246407d48fd89e2)) (q (w 0x9340f48a6a9233 0x2f14623818d0646 0x22fc2f2863b0d1e 0x6362db85bb0b7e) (w 0x2fc191c83501f5 0x247c0c64835853e 0x53405f80fb12c2 0x21ec1a6418d80da))) (q (q (w 0x1fdc57387f890f7 0x247e3c288010ed6 0x1b3a535c8130385 0xa3c2b64ae78f8a) (w 0x4ea573cae71687 0x79c0a88b559376 0x15b414786d304be 0x1cdc3b180bf1176)) (q (w 0x110c3e24b6d8ee2 0x29aa3e2c4431686 0xa3c36981e7017e 0x29ae3dc874b100e) (w 0x152436c85bf1305 0x2e24483892e9307 0x12fc3c48753120f 0x2d225a1c7870ebe))))) (q (q (q (q (w 0x1f143674b7188ca 0x1ae03589fe96e7 0x1e1440089830ed5 0x1b4c563839e96f3) (w 0x1b45d8439f8566 0x2a241398bf896fb 0xae44fd4b858572 0x14bc1e4870a9727)) (q (w 0x1e821e4c2070436 0xfcc18a8937066e 0x9841384ba58886 0x53c19084a284c3) (w 0xb840d782609757 0x1b4c2b642618eb6 0x10fc2238bbe9773 0x2d52223cae3087f))) (q (q (w 0x22ee12f81511176 0x231c4df807302d5 0x1a4c3dd809502f2 0x1ce0da824104ee) (w 0xe0a0b5c4431772 0x542218ae101a6 0x9e413340d3801a 0x22e21c1c1410572)) (q (w 0x2dc438e49bf9086 0x2d562b6828f08d6 0x13bc5aa8add0829 0x1dec2218ae10ada) (w 0x29242768ae095bb 0x1e8256ec44315ba 0x9940cf8057135e 0x5e419783f30166)))) (q (q (q (w 0x26be06f8b6304ea 0x9d417089c90cb5 0x11ac20a810916c6 0xd642b689af0e3a) (w 0x2e2c39d8421045a 0x29c45c449af8886 0xf2c29784fb0f42 0x1e7c4d78a4909da)) (q (w 0x2b7439d8421045a 0x22e43d049af8886 0x1b34421846d0e3a 0x2f943814a718a92) (w 0x231438e8131017e 0x1b642df8a710c8e 0x191e221877b0a92 0x202c1f3c0bf07cd))) (q (q (w 0x2b860f3852294e3 0x13e414786d30f1e 0x1f243ba84430ada 0x15a25aac7571036) (w 0x1a4c3984bbd89e2 0x2f160a68834977f 0x30145334bc780da 0x242c47b8a7d0632)) (q (w 0x30325e6c493029a 0xf141cf4bcf88ca 0x11cc5fd859c97b3 0x14fc126824f0052) (w 0x29cc47b86b704be 0x2f325efc699029a 0x2e2429f83d90a0e 0xecc2fe4be1905a)))))) (q (q (q (q (q (w 0xf6428385d708fa 0x27b44168b89114e 0x1d8c3b88987066e 0x222c36688d11086) (w 0x2fbe24985470dae 0x14442ac845317c1 0x234442186d90b52 0x1b3c34c8b290d9a)) (q (w 0x6325f7cbef0a8e 0x5345398b290a22 0x151c36786990ede 0x2f320c6cbef08a6) (w 0xc8422e835318a2 0x2dec3198be106ea 0x10fc1c787f9123e 0x1ed43fd876b15ce))) (q (q (w 0x94c2888559031a 0x1b3c34c86d90b52 0x151c36688d11086 0x1ca455f870c831b) (w 0xb1463f8a6b15be 0x16a42df882d106e 0x1b3442c88430db2 0x114c2a386d71116)) (q (w 0x1fdc3b6879f100a 0x31b45dd418d831a 0x247e54b853f106f 0x2e244f6882d0a12) (w 0x210c36c85a9143a 0x21645488a8f11a2 0x1c1256fc5470d9a 0x179c367829f17be)))) (q (q (q (w 0x1b3442186d90b52 0x114c59d8adf0a8e 0x2b7e2a386cd1086 0x1acc63683dd1151) (w 0x29941d685fd1162 0x1c1423e8bb3146a 0x1b5c44586d90b52 0x1b3442c8a91151e)) (q (w 0x2cec22985110a8e 0x1ace2a386cd1086 0x22a61d6860108e5 0x1ace0c68adf0d65) (w 0xa7c2bc8bdf05d5 0x1dac3fc8be11712 0x14442ac86b30f6a 0x1b642d485e70c46))) (q (q (w 0x234442186cf0d32 0x1ace0c685470d9a 0x11f45d98a351151 0x1db42298a910e0a) (w 0x1acc3fb88070f72 0x1b5c42c888b031a 0x3d20c6c5470d9a 0x8cc01646b3817a)) (q (w 0x222c59141b5836a 0x124436b8b8b0e32 0x1d7c3b08547170a 0x2f450144918e6e) (w 0x3e423e8bb3146a 0x1b642df806d01f6 0x210c59d86d71116 0x150c3668859151e))))) (q (q (q (q (w 0x12460c684530922 0x322c382c0b31871 0x12443b587850f3a 0x11fa248c18d0ab2) (w 0xbc2216c3b3085a 0x180441048a98412 0x2ecc1d68821946a 0x2a443c58a0388fa)) (q (w 0x1b5c445877d08a6 0x1d7c2a386cd10b2 0x12841a1899495bf 0x1a5427281c7094a) (w 0x10840f388b112a2 0x11e41d684170c02 0x2a4451a842d08fa 0x1d8c39b8771130e))) (q (q (w 0x1b3c34c85110ab2 0x222c36688591086 0x280a252c5470dae 0x2a3c54884531632) (w 0x216456f84a508a6 0x151c36b888b0d9a 0x25a2252c18d0922 0x3e40708c29148a)) (q (w 0x179c2df806d1872 0x1fec3da85470db2 0x188c2528aa30ed6 0x124624885470db2) (w 0x1db42ac8705172d 0x254434a44a58f0e 0x108423981e712d3 0x28d41d684170c02)))) (q (q (q (w 0x2a445d9847d08f2 0x1b3436b88591116 0x114c252879f0a96 0x1d2c3dc876d0f0e) (w 0x63424887f7100e 0x139412b8a7c831b 0x1b642d48695129e 0x18c61442578a8e)) (q (w 0x291442889628923 0x13962398968894b 0x13944b1c6650949 0x216436c85bf1522) (w 0x22a2272c5470d9a 0x78401648a9859a 0x1efc571402d813a 0x114c2a586d71116))) (q (q (w 0x2e4c5bc47bf831a 0x24da4b4c7bf031a 0x280e18a8995866e 0x1b6431183c905e5) (w 0x6321e4c50d0a96 0x22a42914aa395c6 0x188c14787fb0f6a 0x1dac3c285450db2)) (q (w 0xf2448045238f3a 0xa3c551843f0a46 0x1dac3a4818d09d2 0xf263df89690f3a) (w 0x2e1c25d853d0ff9 0xf244fd4523866e 0x1a64565418d831a 0x1b0c36688d10d9e)))))))) (q (q (q (q (q (q (q (w 0x28b43d343c98daa 0xb9c51a86008f7f 0x2b8436942e79766 0x2cec1478a8f0eae) (w 0x1b34421885908a6 0x1bec22988af0a8e 0x63415c898d08a6 0x26e429b83068df7)) (q (w 0x63437d87be860f 0x1a9429b80368df7 0x222c5268478806f 0x1bec22985470dae) (w 0x1bee26884a68d4b 0x1a523dfcac90e71 0x1f2441047fd843a 0x2dbc5d98a911036))) (q (q (w 0x210c36b888b08fa 0x114c2a586cd10b2 0x28b4352818d0eea 0x277426885688d4b) (w 0x23443fc84fd0a46 0x16a436686d50d86 0xae43c285450db2 0x1dac0c687ff051e)) (q (w 0x5c42cf49698d4a 0x313c0c580bb0192 0xdbc1a989f5028e 0x13f44ee8ba70a3e) (w 0x216436c85a90bce 0x151436a86c30d9a 0x1fe427e85230177 0x2d1c4b4843f071e)))) (q (q (q (w 0x1b6436685a911a2 0x156415c87850a8a 0x1ffc3b587fb0f6a 0x148e147818d0d4a) (w 0x148c3ce87fd0ed5 0x1a940c687ff051e 0x1fe24b4c56d0a47 0x93412780290c1a)) (q (w 0x23dc35b825f09ae 0x16a43fd87b50db6 0x179c48886cf0d32 0x1ade0a685450db2) (w 0x124c0b78ba71195 0x1adc14b87f909fa 0x1b642f387b51222 0x1b3442c86cf0d32))) (q (q (w 0x1ade0a6838f0a8a 0x135428a824d1141 0x85410586db11ee 0x2fc16a825489ab) (w 0xa5c2f4860f118a 0x1adc105821509aa 0x16a43fd87b5029a 0x216436786990db2)) (q (w 0x8561c785450d9a 0x7644128a6d0e4d 0x15646458b850166 0x25a421f82150f0a) (w 0x6343ff876b0fee 0x766352879d0a46 0x231439382dd1551 0x2ec103821f0e16))))) (q (q (q (q (w 0x25a421f838f0ff2 0x1dac3fd87b50ab2 0x148c0c686a50ffe 0x25449d4215892e) (w 0x5140b180b30316 0x156462a8c8b04e6 0x1b642f385bf0e92 0x9563ce87850a96)) (q (w 0x315413981630491 0x8543c28255040e 0x1dac3a4855903b2 0x766352879d0a46) (w 0x14744a8857912c5 0x1b0c17888a905e6 0x1b6436a86230b7e 0x1fec3da84d10a96))) (q (q (w 0x764291856b043a 0x1a943b5818d0ffe 0x25b44698afa831b 0x2ecc23e8b6f03b3) (w 0x1d8c4c38215946a 0x210c36c85bf0ee2 0x1b5c44586cd10b2 0x38c07242498a8e)) (q (w 0x114c10a40e38eca 0x210c42c888b01cb 0x1b6436686d70b7e 0x161454687a30a8e) (w 0x11c40c685590a22 0x856031867c831b 0x27ac516881b01c9 0x16fc366884310b2)))) (q (q (q (w 0x152c36b888b0db2 0x3e402d8a8a81cb 0x234a12ac67d152a 0x95612a806380c6) (w 0x21aa072c45301c9 0x260221fc4ff067a 0x1b3426ac8591086 0x392291c6d71116)) (q (w 0x148c41040e5831a 0x1b3442c8a8f1522 0x151c36b888b1766 0x151c366884313d6) (w 0x6d604481b4831b 0x39412484530319 0x114c291854681cb 0xa8c10882f2831b))) (q (q (w 0x15ec0fb83dc8547 0x95612a835287bb 0x38e52880e31395 0xd2a291c5910c4d) (w 0x100a313c33715fa 0x20b419b853b114e 0x112c20e84788d4b 0x1b6e27e8ba68d6f)) (q (w 0x19123b2c2d30b01 0x14dc1ec85d91832 0x2344421882d0d4a 0x2d02410c859151e) (w 0x2e2440848a18b0a 0x131c0d648cb898e 0x8c19341ad898a 0x1bba011c34d0692)))))) (q (q (q (q (q (w 0xfdc25a48d3853e 0x30c54548f78a76 0x222c5d988209277 0x60c2a186cd0dae) (w 0x216418340e581ca 0x20b2410ca17060f 0x29a24b1c84310ca 0xbea4b4c97902a6)) (q (w 0x25b615c86bf0b0a 0x15bc2688a3d14f9 0x260617089c892f3 0x396477845301c9) (w 0x16fc0c686b703b1 0x11f436688430db2 0x152c36b888b1766 0x152c3668859151e))) (q (q (w 0x39607287bd08a6 0x231c0c6c9c918e9 0x9d45c5842105c2 0x5f455083c683b3) (w 0x23be5b1827502f2 0x173c2c887c10b35 0x93412780e102aa 0x3d4555825f03d6)) (q (w 0x2fc34a82ed04b6 0x16a42df8623053e 0x3ea2cdc5470db2 0xa7c05f859b041a) (w 0x151c36c85a90b7e 0x1e7c5b9877a841b 0x119429b882c8b37 0x1f0642c88431332)))) (q (q (q (w 0xf0c193821b1815 0x17f432286570c52 0xf0e1a5834d06d6 0xfc232bc46308ba) (w 0x1b41a583150e0a 0xcdc36b892d080e 0xfc6072876b0a96 0x1bbc1798a451635)) (q (w 0x1b642df862301f6 0x36c07a49878a96 0xb242398a450b3a 0x16fc31186ef05e6) (w 0x1fe24c6c54b0db2 0x1db21f8c0e507e2 0x1d843af8ae316da 0x2d0a4ccc5830886))) (q (q (w 0x29aa4e5c739158e 0x160c15989cb0f8a 0x166e2c1859a9397 0x110c2cd89cb0ad9) (w 0x24b436688d10b06 0x1b3c34c89990dae 0x152c36c85bf0b52 0x110c345459b87e2)) (q (w 0x110c345859a9333 0x1c145d2459b87e2 0x160c5c58b850ec2 0x152c36b892d0886) (w 0x110c34583f10b36 0x2fc45d459b87e2 0x1b642d485bf051e 0x1dc43b186cf0d32))))) (q (q (q (q (w 0x2e2450e81f30ebe 0x152c36688d10eda 0x160c221876f0ada 0x2b5c1e149cb87e2) (w 0x195c416853b07b2 0x201c19b806d125e 0x39400087c50f72 0x179c36785830a22)) (q (w 0x1b3446888430db2 0xf0e2a586d7125a 0xc8417582c90c19 0x286c6148937040e) (w 0x1e1c5a1806d1702 0xf0c3be878b0ea6 0x1b642f386230b06 0x24b436688d11086))) (q (q (w 0x166c2a589cb0dae 0x20121e1c28f07e2 0x195e2c187890f8a 0x272c32b83c30ad9) (w 0x152c36785830886 0xfc4221868b07e2 0xeac4af86fe8787 0x25e232bc53113ca)) (q (w 0x1bfc1478be50166 0x195c10382330d2a 0x287438c84fb02da 0x10843e083371712) (w 0x110c39b876f0eda 0x1b642df85830b36 0x1b5c49686cd11a2 0x12fc1f883c30a96)))) (q (q (q (w 0x18342cf85ee8caf 0x232c614832115ae 0xdac2498633143a 0xc9c07085228bdf) (w 0xdac2f7806301f2 0x1b45c08995125e 0x179c2df8b19066e 0x216446888430db2)) (q (w 0x152c36b892d0d9a 0x31c449b47c18002 0x11741fd867d06ce 0x139407c80a508c6) (w 0x1b403181e71872 0x20443a788050842 0x110c32b87c10f7a 0x1b642df85830b36))) (q (q (w 0xf0c2a586d7125a 0xfc4221868b07e2 0xf0e258876086cf 0x12c62a589d117c5) (w 0x15a22cdc449006d 0xf0c24683ab149e 0xdc27e88b90892 0x1b3436a88430d86)) (q (w 0x1d843ba85430b0e 0xfc422183670ede 0x1e9c5f1879e8caf 0x232e538878e8f83) (w 0x22e4224899d0919 0x232c1df803717c6 0xcdc3e0892f0756 0x234442186cf0886))))))) (q (q (q (q (q (q (w 0x151436b892d0d9a 0x1e241f388048f83 0xd9c2a286cf0f82 0x1f0632b83f10886) (w 0x5c41a9819509e5 0x22545c384bb0992 0x2e04497831506d6 0x210c58c8337132a)) (q (w 0x2e9c36b892d11a2 0x152c366885909fa 0x1e9a279cb55032b 0x38a279c4f3032a) (w 0x37c44880f70186 0x2ef42ad40e380da 0x156e221846d08d6 0x1b4c0f380bf0385))) (q (q (w 0x24bc19c856d051e 0x20443de848d0756 0x110c2ad81330e9e 0x1194071455b8f12) (w 0x24b4361855b0e56 0x16fc2d4884310b2 0x1b3436b86d5112a 0x1e843c4854b0db2)) (q (w 0x13cc3de8811102a 0xfc41b384c10f82 0x6543cf40e38cae 0x152c36688d117c6) (w 0x38c2c387a10f4e 0xfc41b384c10cae 0xfc422184f881c7 0x4c4246419581c6)))) (q (q (q (w 0x22e4224871d09e7 0xeac1df8703006e 0x1b5c421892d125e 0x1e9c19b854b0d9a) (w 0xd9c0ca87610f42 0xfca0cac3f10886 0x265418a84ab04c6 0x5b42be82c504e2)) (q (w 0x12ec06b879f0a6a 0x269c4968be3170e 0x1b3436b88d110b2 0x1e9c27e83370a96) (w 0x6542c387610f42 0x110c1b384c101c6 0x19f431640e387e2 0x18c07c8327032b))) (q (q (w 0x2654497836b04c7 0x291c3b643f180da 0x17bc497455b8eea 0x202c5c0806d132a) (w 0x216442186d90bce 0x156c58c86d7125a 0xcdc2a586cd11a2 0x27d40e8897e8bdf)) (q (w 0x27745a68ba706de 0x87427e8be3112a 0x1b0c2ad8b190bde 0x1b542f388d110b2) (w 0xcdc2a586d90d9a 0x156e07183670ab2 0x277428f836f0bf9 0x2eec0b982190bae))))) (q (q (q (q (w 0x11c42682c9059a 0x269c25d8ba70a6a 0x1dd444a84fd170e 0x234419b87630ee2) (w 0xac5c745ef90b2 0x268c0c883b502e2 0x2e040368995125e 0x41f84657866e)) (q (w 0x1b642df8337092e 0x17bc58c86d7125a 0x152c36686d50d86 0xfc607183670ab6) (w 0x3e4272835b12a1 0x16fc31186951152 0x152c36b892d0db2 0x2014036821d114a))) (q (q (w 0x38c40a88110f7a 0xd6e1b383f10ede 0x139663089f31525 0x314c2adca4512a1) (w 0x98c61c82f31152 0x6440a284e5076a 0x1b0c1ad849700da 0x188c2df85e7125a)) (q (w 0x152c36c86d70daa 0x1ef44088815043a 0x130407183f10ede 0x972071c3670002) (w 0x15f429c853511c6 0xa5c2f4860f05aa 0x98e05f88130386 0x3943ff84b10fed)))) (q (q (q (w 0xb2c3238adc86b7 0x1744b5436781ca 0x22ec14b82a91776 0x1fec3da8183017e) (w 0x1a6436c85a90b7e 0x25b21f8c5430d9e 0x7cc1f844e58e92 0x23442498b87143a)) (q (w 0x13943c285430d9a 0x39407187f70f3a 0x34c129816a87e3 0xe0c39c40d384a6) (w 0x2ee44b6807282d7 0x110c07180d302d6 0x1ce07282cb07e2 0x812069c57913d9))) (q (q (w 0x26bc38e808d05c6 0xd9c210822d1172 0x2e2450e84fb02da 0x110c07282cb01c6) (w 0x2344421873b07e2 0x1cc3cf85430d9a 0x2360698b8880e7 0x1b642df80bf0145)) (q (w 0x2f8c3ab40a38a86 0x150c36688d10146 0x13e45f1878e8147 0x150c36688d10146) (w 0x1cba051c35b0886 0x28c405803708ca 0x16fc58b40a381ca 0x1652069c5430db2)))))) (q (q (q (q (q (w 0x5cc2a085d7049e 0x38a0b5c7ef0aee 0x1e7a051c0730146 0x1cc05187a70962) (w 0xcdc453808c80e7 0x8644ee40a38926 0x2e9c19f8bbb1186 0x1b0c523843f142a)) (q (w 0x1b3436a88d110b2 0xd6e16682c909fa 0x15ec19f8539106d 0xb341648a1510d6) (w 0x100c48f83fc86cf 0x210c36c85a90966 0x30ea1c1c6cd11a2 0xcfc0b58bbb0186))) (q (q (w 0x15e450a886b11ee 0xfc616682c90926 0x1a3446380cf078d 0x9d45b189c903fa) (w 0x2fc4d641fd8e92 0xd9c1c184b9067e 0xb340fe878507e2 0x1b3c0c182c50592)) (q (w 0x216446886d90b52 0x124c3fd87b50d9a 0x3942a587450e4e 0x1396171850a8963) (w 0x1e120fec74903fa 0x1c9c25881fd11a6 0x12c607287f70e8a 0x21541ed8c6d1135)))) (q (q (q (w 0xdd412b450b87fe 0x31cc0a884a314fa 0xfe42ce86c70152 0x12e419f850b01b6) (w 0x2a3c1b385750706 0x1b3c34c86d90b52 0x1b3442c88d11086 0xb3416484930a96)) (q (w 0xd9e2bc8b8884af 0xd9c12bc96904ad 0x1b3c34c86d90b7e 0x124c2a586cd11a2) (w 0x3e21c1c5110502 0xfe60348be5176e 0xe0e2ac838311a5 0x2340518a970a01))) (q (q (w 0x19454d408d9702 0x60c19b808d0147 0x24b414088d1011b 0x152c36688430dae) (w 0xfe4014834a8947 0x2bac380806917ca 0x302450e85090892 0x234438d87531712)) (q (w 0x5143a043f98926 0x1bbc147829317a6 0x1a6436c862305e2 0x141c22e854b0d9e) (w 0xfe45c48c090a12 0xa0446886d90b7e 0x1b3436b892d0886 0x60c1c184a30926))))) (q (q (q (q (w 0x1cc25887450a96 0x30c12d429381c6 0x175c2f48595053a 0x20b435280e10a7e) (w 0x234436c85a913da 0x152c36688431702 0x2eec14e82168707 0x269c25d870d01c2)) (q (w 0xe0c224857915d6 0x234436c8623066e 0x201c2a586cd0502 0xb3416487450e52) (w 0x1d2c5b181d8842f 0x1e1c10b88d283b3 0x1d14149872903b2 0x60c25884430b06))) (q (q (w 0x100a0ecc07301c6 0x2e3210bc0e1067e 0x2e04293428187b6 0xfc412b4293866e) (w 0x1b642d485bf1036 0x1b3446886cf0d32 0x5aa12bc4930a96 0x2a3c19f815307ee)) (q (w 0xd6c5238a1514e6 0x1b3c34c825709fa 0x152c366885911a2 0x15640c188d30926) (w 0x152c36688d10e7a 0x24b4421808c82a7 0x1b34468873d0dae 0x260433b408d8a96)))) (q (q (q (w 0x17ac5e980cf02b2 0x9d45b186ef051e 0x5ae3ab878f0e62 0x1d140a9808d17c6) (w 0x2362a586cd11a2 0x54e070833f134d 0x23412bc1830419 0xd6e0ec807301c6)) (q (w 0x23bc272818d04e1 0xd6c3c38ad116c6 0x1d14046874b0e52 0x38c0c1807303b2) (w 0x23610c851c80e7 0x8642fe84dd13b9 0x11c0b98bbb0bae 0xcdc44a89a70976))) (q (q (w 0x216427e8ba711a2 0x150c36882cd0592 0x13f44688b870992 0x234442c8bfc831b) (w 0xe9422341d989fa 0x13a416582411142 0x2e72165c79d097a 0x12ec06b835b82da)) (q (w 0x23dc39383371722 0x9dc27e83071752 0x1b3442188d110b2 0xb2c3ff879d0a92) (w 0x6340ec42cb81ca 0xe0e24b8256831b 0x7f439343a58596 0xb2c1d287850e8a))))))))) (q (q (q (q (q (q (q (q (w 0x2efc3d341fd81ca 0x1941a642cb8eae 0x175c2fe8595076a 0x13242be81ef02e6) (w 0x2e9c5c384bb0a6a 0xb2c27e889502a6 0xcdc5c0873d1172 0x210c0fe89990306)) (q (w 0x24b4366885911a2 0x38c03985490dae 0x38c1c180728597 0x29144b743838596) (w 0xe962eb85dd0b2a 0x17dc06789c90ced 0x1e3c1628b6304ea 0x1cf40c6816b0e62))) (q (q (w 0x1b3446883830e8a 0x7f44cc81830a96 0x1ce16580e300e6 0x5ae3a786931669) (w 0x38c0b584f90f11 0x1cc07287f90886 0xb34070894e82d7 0x234c05f829f01a6)) (q (w 0x7f62a186d90b52 0x1e8440288110f7a 0x2da2165c07302d6 0x1c3c02b83cf0262) (w 0x160c2108b3901f2 0xde21c1c4430e9e 0x281c3228111021e 0x29042ce859708ba)))) (q (q (q (w 0x3e400f80b500ba 0xe0c40a889501ea 0x210c40288110f7a 0x5644c08680803f) (w 0x24041e38bd3019e 0x35c5b182750aa6 0x1e2400f810f8e9e 0x1e843a2872b0596)) (q (w 0x188c2df869902d6 0x1b6436786cd0dae 0x1cc3fc80e30a86 0x95c071401f81ca) (w 0x5ac3d0801f092e 0x2cc2fb40e580e6 0x3943c4810f01ea 0x1b642df87450e56))) (q (q (w 0x7c0b587a10a96 0x2fda00fc07301c6 0x8fc4b24073843e 0x261c07080f881c7) (w 0x29144b7859c81cb 0x1b642df80e4821f 0x43c2f840e58a96 0x5ae2c287a88223)) (q (w 0x205c4138bd7006d 0x7c3bb421f82d6 0x209c092817484af 0x114c41f80370e66) (w 0x87c00f880d0f52 0x7c4008257003e 0x7c3c8801f102e 0x210c4688292824b))))) (q (q (q (q (w 0xc9c31a834a82eb 0x1674054862d1812 0xcdc0a581470cfa 0x20d406d80e100da) (w 0x114c47d883d0766 0x1b45e387b9100e 0x2012149c001066e 0xa4e12b8293178e)) (q (w 0xb2e5f186a10321 0xa4c3fb8bc70ed5 0xcfc41e4293824a 0x245219fc0e100b6) (w 0x19f41a983d9083a 0x28d44d24379817a 0x1a3c5c482c91852 0x16fc4688c090bca))) (q (q (w 0xde407d85b50b76 0x23ec41e83ad0766 0x1b43be878b08a6 0x1e1c3c287530ebe) (w 0x49609282930f12 0x18dc3518231120d 0x12fc3d487c51772 0x110c00f875b101a)) (q (w 0x20345e28583066e 0x49400f825700da 0x2f8c1f386a284af 0x7c40688270886) (w 0xb2a149c01f0eee 0x209c10e814d00da 0xa4c10f880d0eee 0x205c092801f04ae)))) (q (q (q (w 0x49600f8791003e 0x255c2dd863b0c4d 0xecc1bc80fb0b7e 0x1b441e88fb075a) (w 0x207c3bb8453080e 0x7c19b88010f9a 0x30aa10fc01f102e 0x16fc2f38c09094a)) (q (w 0x20f4070863f0c6a 0x1f3a12bc06d066e 0x2f6c13080cf02fe 0x95c4ca831507e6) (w 0x10845c5881f0f9a 0x1b45e787330eb6 0xbc212bc01f066e 0x18d431188d106ce))) (q (q (w 0x19f433542618c7e 0xc84300835312a2 0x86c13089950632 0x118c22e8aeb0e26) (w 0x2f3c39982570892 0x79c0368b850f52 0x87c2218b8b0842 0x4943ad881f0f9a)) (q (w 0x205c19b8777101a 0x4c45ac4257803e 0x9843998713125e 0xdc5e78b050892) (w 0x1b427c87a9043a 0x205c19b8257104e 0x110c00f880d0eee 0x15ba092c125043e)))))) (q (q (q (q (q (w 0x180405482eb051e 0xed41d784d109ae 0x1bd45a6851d174e 0x234435386230d7a) (w 0x87427e8be30d56 0x1ddc40b87a9104e 0x160c3e6881f101a 0x87c22181250b0e)) (q (w 0x25441764125803e 0x206c1dd81ac843f 0x95e0688a0e835b 0x12d2130c86d111d) (w 0xf92149c4c9098e 0x87445642cb91e2 0xd9e229898a85d7 0x122a1bcc37509c5))) (q (q (w 0x31921c1cad70726 0xac456343c78b12 0xac650589e11442 0xf9e0668b1d1449) (w 0x1fc21f8c0010fe5 0x1a454043f795ca 0x1e6a223c0c107f3 0x231a245c799003e)) (q (w 0x1b43b484a384ee 0x4340578a8105b6 0x1d1c2b481e3038a 0x3092057c56d0516) (w 0x2a04371803f00ca 0x2bc08d810d952a 0xa3c14581e3057e 0x2fc2b68569082a)))) (q (q (q (w 0x2be21e87b10f06 0x2bc00f843d1705 0xa7c0c4820c857f 0xafc099879903fa) (w 0x2fc46287231502 0x7c3ee87ad0f02 0x48c20a40af815e 0x48e13a82e1118e)) (q (w 0x240415e80670ece 0x1c1c21e856d0e86 0x1d9a0c4c01f0262 0xa3c0c4812301ca) (w 0x24043d687dd057a 0x10f42b6801f0e86 0x7c3a287231706 0x10f405784f90916))) (q (q (w 0x24b450283f281cb 0x151c54086d70166 0xeac21e870900d2 0x1da40bc82048313) (w 0x146c630820709f6 0xb1431186c305e6 0x150c37786d90daa 0x62457580890fe2)) (q (w 0x15b4147848d0756 0x62621e856909a2 0xbcc10d81230ed1 0x1d1c2a586d90c46) (w 0xa3c0c481310e12 0x15b43a38901057a 0x1bf43924123887a 0xa3c07287d50246))))) (q (q (q (q (w 0x2bc27c848b0ada 0x35c06940af887a 0x1c240338a8081cb 0x4c45c141238ed2) (w 0x13bc15d85708313 0x224117859283fb 0x1e0400087828113 0x8144628722840b)) (q (w 0x1fca117c001003e 0x2fc03482bf9502 0x10f445a87830e12 0x1e4220ac1350b0e) (w 0xa3c39984651692 0x161c21e88b50ada 0x105411784150266 0x4cc2c3843d116a))) (q (q (w 0x7c0008652882b 0x340088747094b 0x30409144b1802a 0x16a4441856c8247) (w 0x152454086d900b6 0x1e0c05f87b10e8e 0x1fb421e87f3116a 0x161c3a387b70ed2)) (q (w 0x81c508405b882a 0x279c1828713104e 0x205c03680950f76 0x2c1a25fc5870eb6) (w 0xf4404484c9930a 0x119424687330756 0x1b441380370892 0x1f8c40b812515c6)))) (q (q (q (w 0xd7c25f82f50eb6 0xaec159841506b2 0x161c21e80010ada 0x1dda044c18300b6) (w 0xbd62c3875b0f6e 0x8ba044c4150112 0x404480af08d6 0x161c21e88b500b6)) (q (w 0x2a9c562891080b7 0xb741478303040e 0x97c12e8c4f0fb6 0x94c0a680bf045e) (w 0x179c3b387dd0f5a 0x7c2a386d90b52 0x1edc13987c68113 0x1e0400f8790815f))) (q (q (w 0x1f6404487e286bf 0x1edc057835f024a 0x13a45ec40898b0e 0x98a057c58713f6) (w 0x216462780bb0416 0x1b342df85a911a2 0x2fc2a288c50db2 0x1f8405dc9fd0fc6)) (q (w 0x15644db838f015e 0x1f743d68089092e 0xd7c2c387b70ece 0x2ea057c7db05ca) (w 0x1f8427889db071e 0x1f6c0578ae30ad2 0x16c172855906be 0x1f743d68089092e))))))) (q (q (q (q (q (q (w 0x2be2c387b70ece 0xae40b180950601 0x132205dca8904e6 0x123439983ab074e) (w 0xdc036844908ca 0x23f404a8817104e 0x2b8c2b685690576 0x2bc00f844305ea)) (q (w 0x161c02d80890176 0x22600f875a80b7 0xcdc40b40af8e86 0x4d43898069107a) (w 0xb9443a846501be 0x2bc02d801f08e2 0x2cc41287e28177 0x16c099872314fe))) (q (q (w 0x1f8a092c0bb015e 0x16c0928133045e 0x1f5202dc0bb015e 0x2be02d84f90886) (w 0xafa05dc16d1465 0x1da40368783017e 0x231a057c05b015e 0x39617b86d301ca)) (q (w 0x161c092c4430ad9 0x1edc13b878301ca 0x1fcc05787470b0e 0x170421040e580b6) (w 0x1d1c07282b90d7e 0x2bc13b805b0b0e 0x16e02d87d50886 0x9dc3dd83f90e11)))) (q (q (q (w 0x43a387f30182 0x29fc3c140af80b6 0x39600080b3018e 0x1da40728c390fe5) (w 0x16e02d8001015e 0x276a057c2d30931 0x1602072c2270002 0x2f22117c4570a06)) (q (w 0x2eb2131c4db09a6 0xf5a15dc2a5052a 0x2b6407a80fb007e 0x27e09a809e857f) (w 0x22ac3788aaf0de5 0x134c249899309fa 0xace159857285eb 0x216462287970d91))) (q (q (w 0x1b6436686230b52 0x41e08382c085ef 0x12e21afc4371161 0x2a5c07c80410086) (w 0x1b9458989488083 0x1c3cd438f90de 0x17cc35884e687a3 0xfe61dc88cc87af)) (q (w 0xf1a20ac21d1431 0x21945c843c78266 0x1aa449680a288d7 0x22fc421846a897f) (w 0x2fc07a85b70b6a 0x400f87d688d7 0x9e44a582688993 0x1e0c00f820489bb))))) (q (q (q (q (w 0x2c240e5818a840b 0x1a6436c85e70292 0xdcc16b41498d9e 0x134c28c80228317) (w 0x139643c846885af 0x2392254c1410951 0x139e2a186cf108a 0x269a1cbc3971161)) (q (w 0x216427e8be70102 0x1ce415c87be89f3 0x142e5f486188a03 0x22ba28cc3370e9d) (w 0x10c4340452788b6 0x44006801504ea 0x129433f44318286 0x4400a800d0f9e))) (q (q (w 0x154c13982c08aa7 0x13e20dbc1b70382 0x1b340a18681066e 0x1d743a38543036e) (w 0x4400687cf0aa6 0x10c439b41b7802a 0x3d417980d7043a 0x50413680b3054e)) (q (w 0x216436c85bf0c46 0x1d740db85450d9a 0x5400687cf0aa6 0x28ec39d41c18022) (w 0x6de0a081b70382 0x1d3a0e0c22105e5 0x6343a74431932a 0x12b418a84f705ee)))) (q (q (q (w 0x13444c4874b0282 0x157c05f825b0a7e 0x1b3c42287510a9e 0x196c150873f0d9a) (w 0x1d742a386d90b52 0x1f3c0db8691094a 0x5060088015001a 0x130419b827709f1)) (q (w 0x1d2c26884a90d02 0x1b3442289890abe 0x50c28885450d9e 0x12943ae854f0282) (w 0x4400a800d0f9e 0x1d740db8691055a 0x5400687cf094a 0x54006867f0022))) (q (q (w 0xd0c24f41418022 0x2e4062859c831b 0x153c4ba86ce836f 0xd0e0368bea85ef) (w 0x236a24fc4d31741 0x2d5a27bc6e30a72 0x13f45c34569882e 0x94c2b4874c8adb)) (q (w 0x197400386530626 0xd5c1ae8227094a 0x15be3e7814106c6 0x5b4162827504e1) (w 0x2e4425d8be701ae 0xcdc27e89b911ee 0x1b3442c88d11086 0x129432e854f0a86)))))) (q (q (q (q (q (w 0xd5c1ae82270f9e 0x22c22b8c14106c6 0x108c14d82af10ba 0x1a022b9c989086e) (w 0x193c2b786910ae2 0xa9c5378a488adf 0x15a44f48691051e 0xc4c38283f3082e)) (q (w 0x19742b780070ca6 0xd7411387cf094a 0x5060a0836306ae 0x15a61ec81bf07f9) (w 0x157a2b7c5370801 0x15c62f98869055e 0xd962c483cf06c9 0xabc1098c570abd))) (q (q (w 0xabc42e85f28427 0x2f2c2b945758536 0x2114269854f122e 0x1b0c36688590d9e) (w 0x1fbc53c45738daa 0xab41f345778926 0x19402e817487cf 0x11441d686e082eb)) (q (w 0x17402380f888a3 0x74c0e58694808f 0x2fc156825e8af3 0x170606f89328b27) (w 0xc9a2ebc5f31689 0x21cc1f245eb86d6 0x7240e3825e8bdf 0x183e2a387908bef)))) (q (q (q (w 0xfd2313c4531461 0x80c04843f58652 0x191e1108b048407 0x15a2035c06b0e01) (w 0x165c294864509a2 0x2eac27d85070756 0x2e0456a8b89125e 0x124c3c5877d0ea6)) (q (w 0x170438d45298f12 0x170609a81330e02 0x1b3c42286990a51 0x18cc36b892d1086) (w 0x151436688d10f0e 0x8143c987890ebe 0x193e26983c88a53 0x15143c385290f1e))) (q (q (w 0x8143c987890ebe 0x146c20b8b588a53 0xb5c32b466b922e 0x19ac3c4877d0ea6) (w 0x112423186450c52 0x1dfc3c68993174e 0x153c3c5877d0f1e 0x211436c85e7000e)) (q (w 0x1b3442c88430d9e 0x1b5436186d7125a 0x8143c987890a8a 0xf3c3a9806a8cd7) (w 0xe4299406b8756 0x123445c88528073 0x13442758917082e 0x125c335806b0072))))) (q (q (q (q (w 0x211442185c10a52 0x1b6436786cd0b7e 0x1e4c3c4875f0a8a 0xc0a01cc791040a) (w 0x1b3c1628845120a 0x134427d8547161e 0x1e4c2a785330a62 0xe41208791040a)) (q (w 0x1c0403489fe8a53 0x14a41d583cf0ea6 0x2c3c3c945298f22 0xe9c0474531840a) (w 0x1c6c095812900a6 0xa2c46c844908ca 0x81c114823f014e 0xeac39c83050602))) (q (q (w 0x23e09f848c80a7 0x23c22483bf11b1 0x81c11f828f0e02 0x9dc182830100a6) (w 0x1e3c3bf8531058a 0x1e4410287930a52 0x37c4f640398072 0x4cc38d805388ca)) (q (w 0xe63c887890072 0x4ae25d816d09f1 0x150c36688d10ea6 0x1e4c3bf878f0f12) (w 0xe42c48277040a 0x1c4416a413f8f22 0x1d4c32b820b05ae 0x179c5878007092e)))) (q (q (q (w 0x210c36788450db2 0x18a423286d7125a 0x118c1a986150c8a 0x1b3442c8ba71326) (w 0x1e242a4878d0f16 0x1df410287930a9e 0x1d7c2a4864f0f0e 0x16243c7877f027e)) (q (w 0xb9410287930072 0x15c201cc7910f12 0xd4c27282d305a2 0xcec1a5413f8a9e) (w 0x27740e38b088603 0x63443543a789ae 0x1b7c37288d10d36 0x1941a7418d8926))) (q (q (w 0x13e605583f2869f 0x146a294c84708e9 0x13ec44745318776 0x8c436989fa8c9f) (w 0x80e1d482028463 0xea6032805d0b2d 0xafa32bc6290045 0xafe214895d08ae)) (q (w 0x160622d82cf0b01 0x281a118c5850461 0x51462f466b92a2 0x1a4e28285f08d23) (w 0x167a1eec3dd0afd 0x1624266469b817a 0xa9416a44cd848a 0x223c0fb8c4b1162)))))))) (q (q (q (q (q (q (w 0x1804309854f0afe 0x184e2b985448aff 0x191222cc3ad08b1 0xe2424446a18752) (w 0x21144a4438986fe 0x134c2d046a58d32 0x168634c8887063a 0xec61d889bd148d)) (q (w 0x118c05483770c01 0x223c2be855f0ac2 0x16a442c86eb174e 0x194a35fc54f0c06) (w 0xbe055802f009e 0x13521c1c3910705 0x75c0fd439188a6 0x15a45b241d78512))) (q (q (w 0x210c367884511ca 0x1abc2f541fb8d9a 0xac0e8849d06f2 0xff429d88a68513) (w 0xde646888430806 0x1ee195807b0719 0x84406c80dd058d 0x188c2df82f301f2)) (q (w 0xb1e2a486ef0db2 0xcae06c80dd0b2d 0x13563e8801f0f59 0x1b622b4c0070fad) (w 0x19da1f4c54507d2 0x1b455946778282 0x252c0b18a3a8d5f 0x16fc52b46c7812a)))) (q (q (q (w 0x129a364c5430db2 0xfc43f1432d865a 0x1b4610d899687e3 0x15940f5836f1161) (w 0x1d5452e82f305da 0x18c33285968acb 0xf8c1bb88f28dc3 0x102c2a789e90abe)) (q (w 0x1b64311854f0ac2 0x1b3442c86cf108a 0x2c3c4fb839d0a8a 0x138c190834887c7) (w 0x131c3008895072a 0x245c1b789f88693 0x24b436788450316 0x165a372c5430dae))) (q (q (w 0x22c41a4839518d2 0x100c1fe83d907b6 0x17b45d686b1111e 0x216442185f10be6) (w 0x20cc0fb888e8693 0x10ec22086ca8dfb 0x128e16d84a28877 0x26ca15bc2b70d11)) (q (w 0xb6415946898262 0xb6616d86c68567 0xf5a1f0c05b07c1 0x131c52a43d7898a) (w 0xe7e2c2839e8d8f 0x1142158c5890561 0x86c30344518666 0x5d603681748c0f))))) (q (q (q (q (w 0x15fa163c06d058d 0x296c2b2457f951e 0x90413b81a08acb 0x245c5b084e28e03) (w 0xd4c22e83dc89c7 0x15c235dcc490d76 0x1582381c3530a9e 0x2daa382c5510816)) (q (w 0x2b3a383ca29113e 0xecc212471188a6 0x71e0e384a0884b 0xf463d483d10f31) (w 0x7dc28983950d8d 0x27dc4478475134a 0x144e15688628943 0x1c76000801f0fb5))) (q (q (w 0xe561ca8393111d 0x1d9a397c2a10d29 0x12ea39cc779003e 0xd2a39fc1ef03ee) (w 0x15b22f5c34d0bd6 0x213c1a147418a7a 0x22121a1c3d31722 0x17aa3a1c8870d32)) (q (w 0x29c0d045238a46 0x12f413c815f167a 0x16fc3478390814f 0xeb423e47458b6a) (w 0x1d36003882a8e97 0x28ea3a7c14b0b3d 0x27542014751938e 0x114c4218c09048e)))) (q (q (q (w 0x124c34e4247866e 0x1d5603688308d3b 0x85607a821501f5 0x1a642708c0511c9) (w 0x222c60e44e1908a 0x1bf23abc4530dae 0x84c51c478188a6 0xd3405188e50caa)) (q (w 0x211442c857f06f2 0x17641d485970bce 0x1b3c36680df01c2 0x150c4f686450db2) (w 0x1df43c586e50a0e 0xf6429b82050f26 0x14ec19b84b507b6 0x15c4054849886f3))) (q (q (w 0x186c42c88451252 0x18041a98a070c32 0x108c21b82a70a9e 0x15fe10287928ae3) (w 0x2ad217bc2f70a91 0x2f423c7c3191382 0x1ede152821110ee 0x1eee2a784530471)) (q (w 0x1dea3dfc57911c9 0xde441647c19282 0x72c5d6852a86f3 0x1f044cb82c9059a) (w 0x153c172877d0f16 0x23844728423086e 0x188c4228859054e 0x183c36c86cf0d9a)))))) (q (q (q (q (w 0x8143c987830f12 0x159423f42058f22 0x11d41b7855c8a57 0x10bc2bf44758856) (w 0x114c3c145658f22 0x1b5c445856508f2 0x7ea2b2c7910a8e 0x138428382d10692)) (q (w 0x1b5c4968859145e 0x7cc367869915aa 0x234450e8493170e 0x1d4c3c385430d9a) (w 0x1e243be878b097a 0x1c6c3c8805b0f26 0x1dec2b28785078e 0x8143bd8039040a))) (q (q (w 0x25fa0fdc5650f0a 0x15741818289040e 0x12340478417051e 0x11241bc457f8a9e) (w 0xcdc4ca892f0afe 0x179c03580070a22 0x234442186cf108a 0xb7436b892d0d9a)) (q (w 0x151436c85bf0b82 0x1d7c02d87930f12 0x15943c2858903f6 0x1ae3c882050ef6) (w 0x210c03588b90e35 0x1e443c485450d9a 0xd6c260406b8f06 0xe438d84bb01ae)))) (q (q (w 0x1e0c5d48753134e 0x216446888430efe 0x1e2403585430d9a 0x8143bd85650f0a) (w 0x37c20140398f22 0x12b40b084c080d7 0x72428e4161894e 0x169c3f341fb8abe)) (q (w 0x8c40dc8ac6840b 0x1e921adc2410572 0x29445d9847d0392 0x2dac2c08a65116e) (w 0x1b5c31188591116 0xb3c45186d90d9a 0x15964a5803886f3 0x89e21e8445044d)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(3,8120885333),(4,4169428079253095849992),(5,1026939476591943827),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,77379554490089513927573649),(15,139102516093015),(17,99143871148965503710101574),(22,62871669742819887916654734),(23,954846144130785364),(26,13221855373),(27,62129319952471),(28,1474612),(30,68725315903553),(32,13209129821303330324487),(35,18790801415),(41,66527366406175),(45,16980385985),(47,1333091880732508167),(49,18790817797),(53,1540282755446259743),(57,1333127614860394513),(61,71334740884036637108084869),(64,101166210342935),(65,8191075032088661450767),(66,9961593115210722435078),(68,139102516437079),(70,13577312605488510672941),(71,633893310382759229058282627132),(74,106115691282594),(79,68009752068149049088393352),(81,180326685523973),(83,72846230109861411978264738),(84,1819512527936544812),(87,1720442135448510495),(88,959366236768223379),(93,752167660976111624),(101,7121289990347640266801),(105,8120606742),(113,58337681405931763667296401),(114,1139530566720929996),(131,76169411036720840718901395),(134,36573179180593774890041364),(135,1824111785142272006),(136,693278460969264193416407957510),(142,1026920227353051177),(145,756683910356320341),(146,1153060607929000124),(147,423386198091145247),(149,8377521586991468114625649923776582),(156,563017030879060050),(157,51177427936563469212387987540404125700),(158,8195039380925048224413741102932021),(159,4237311747681774479716644792748263650596765759),(160,80273342496881),(164,13909308957866978517030),(169,1860047126156468231),(170,10773348923201055662084),(171,10773348927599370608644),(176,1080993668310532229),(179,810742502202318980),(180,1026915284316102788),(181,1157564208629350464),(185,1324083581899038726),(186,15237474529527617568777),(187,1324114368627269638),(192,95668787273862),(195,193522436022369),(196,77379554490089514263109777),(197,180326148710470),(198,14056914439506230026321),(201,279808000370424893023302664236),(202,1463717712080592900),(206,62129319977047),(209,84633367455000697752551444),(211,32039855016569794759639046),(214,202326246514785),(215,87421308928120),(216,4169459609949992255536),(217,1806001728584532012),(218,72845455396146612939251857),(219,1824004582758588422),(220,8412562077158187901096),(221,15385147574503235821645),(222,138551150149807),(223,1711436585126060123),(224,1441214007528095761),(225,6247244621162532862840330308976646),(226,102266259734690),(227,13134568224772871036973),(231,4169459615997507649616),(235,105016045478050),(236,1860048775423909950),(237,9298023809293779116180),(242,138554573168781),(250,115465624150921100168511526),(252,86869472436311),(253,940945655644529074519124312109),(254,9445872508950931841197),(255,8191183127276483240086),(257,131402243891334),(258,1932167391753191509),(262,4464562473633566859304),(265,940923894979775973805952999432),(266,15090697708023262289940),(267,1540287703718486023),(271,14906410421716555120686),(275,1139534415615606870),(277,562997787881906196),(279,1720437186572705854),(280,9335137994714264248482),(282,10773389486384832880644),(284,563017030140936257),(291,1860087808086777943),(292,756671264361996328),(293,1860043276791988246),(296,14351972260597132320786),(298,5679374302551829806308750432682025),(299,1031441425005715589),(304,68727597809758),(305,419248647526212502388084480795719975976966),(320,188022797295635),(321,1711436585461653596),(324,4132561611055247695909),(326,1013429776952729720),(329,196819762864198),(337,175926222889001),(344,596755108134178589692453453983),(345,1139516821147476115),(347,106115020202153),(349,2535563672459985595237813312790574),(351,871612556682229075378531115028),(355,299613528476544798892258222084),(357,102770058275970783923052564),(363,6653432572926306143529197095141425),(364,1031430430359199906),(367,869299742987010207),(368,105014904504479),(371,58492522465415955934110635123087515689),(372,14906410421716555005996),(373,279807698323495988993156718633),(375,1013432525396369528),(378,4612194981816908365865),(379,563016481458921564),(381,77380144655278989490167977),(384,1477237307189821447),(387,15237839329344845758551),(388,80273342496835),(389,1950091627557322772),(393,887298196832829572),(395,307042076661112988413951754284),(401,270245117116448776),(402,15089945617330784911409),(403,11953940565911115702276),(405,1787965338030366724),(406,8707908163813171175630),(407,125358017388676),(408,125358554259588),(415,463922444504473607),(416,99143944944950097314693188),(417,3800421139084550152214),(420,4605550354733372429246883586282656626857328684),(423,180325276221445),(424,77380587377133458239512721),(425,15053020595190753755202),(427,923326993851793540),(429,76473450290564718604460194),(430,932334193106534532),(431,2535563671855633374902139767603244),(432,1477237308465479748),(433,986377388634980484),(434,8892344074404938391697),(435,68725987008565),(444,933443363538366714278230630431),(445,125358352932996),(448,563000535318773820),(449,13209409044479287631951),(451,8744770122914773704864),(452,8302034751047588905101),(455,4612231013362706186300),(456,1860180166660776015),(458,210015110176847),(459,2150170653798176453410861072367660),(461,13577312605485356417069),(463,626470506366834265832541364386),(464,128452427041132916653998094),(465,72845455265533977341075592),(466,1328715826131517446),(467,13578406981846893895725),(468,218257487446025),(472,34155954888307702462160927),(480,1585329197751697425),(481,8301791526421677801502),(483,1085491218207809695),(484,13909353997715435724841),(488,14228652096),(490,1531292598890307652),(491,37480722248663321169739820),(494,115465919339359775612452942),(496,8301904120814435696670),(497,2535600815799799983376625553621052),(499,562996688168853554),(500,66523205255204),(503,563003286044246078),(504,16980279416),(506,8449622214436684669076),(507,8854982138218859167761),(508,13577312605488041173069),(519,1711436585125773371),(520,1585320401255948368),(521,126035128804232467466305562),(522,37783101291024319976538153),(524,169876023050248),(527,2535563671855448907461402672087084),(528,9445872497403442348194),(530,193520556744781),(534,23623114829),(536,1477270293814214697),(537,34156213174254881670037540),(541,1013431426489106552),(543,13208377720165559361615),(547,8120868881),(551,175930249584699),(552,53332153065494),(556,193520556695583),(565,463918594737479702),(567,633893310309017315153433329822),(569,14905446628855839596585),(570,114860939934234693262360653),(573,1585329197751697495),(581,1139516266961862720),(583,487301963791058876397327453678848872620036),(584,10920927390935567114245),(586,213861857525859),(588,1720442135448633391),(591,37783396483985286208233492),(592,34897276692591538806714199830587024206262606184492),(593,106114617516182),(594,9334710100518767632471),(596,129757943210147),(600,16979878009),(607,197369115754501),(609,62128246087688),(612,1139533859148005463),(613,1878091761571389541),(614,8892402629996791210129),(615,210014103412795),(618,558512880086581315),(622,7121258459653295325332),(624,1878069770869030957),(625,7708216907519667890909368912805941),(626,2150173131189928875084353894891550),(627,68727597793340),(633,77379554490089513994674321),(635,4612231004563861577748),(636,990909029164441747),(640,1139516820946182196),(645,1445724207446810686),(647,16040706222),(649,169333179719730),(651,1603420021110743107),(652,10939457607),(657,6652877963395630028434681800736772),(659,66528037576735),(660,37783433305411993916276796),(661,517287690242321588260938783469957099823164),(664,1657386792662171745),(672,1878068121400131634),(678,544961945942671368),(681,2072739),(685,32038969482772916761436166),(689,1711436585126035516),(690,869298643609600052),(691,107602515472442520020607012),(692,1008922872884494423),(694,1612350795918622807),(695,1540298698364862486),(696,309519165886877803276120105018),(697,13909408043659944566850),(698,8296451425309334873990044362555453),(699,13209309965288424874031),(700,66527768879149),(710,10920756244804012417032),(712,1751936540138848260),(713,169333179719716),(714,1769950938648330244),(715,1787965337157812228),(716,8389304373),(717,122603130642519),(718,1823994134176776196),(719,1842008532686258180),(720,15385147569556373020692),(721,15385147558008749203476),(722,436899746759098376),(724,3547445),(725,126045754128816173979541557),(726,3318031),(727,3547409),(728,3252503),(729,25994340227052891329839108),(732,3449113),(734,3514649),(735,3547417),(737,3318043),(738,3416349),(739,1860048775423967270),(740,3514653),(741,3547421),(742,3547423),(744,3252517),(746,3350821),(747,2211045118801780238390740591689772),(748,3252519),(749,53332153114644),(752,2531625),(753,3449129),(754,3481897),(755,3547433),(756,1769972931565568044),(757,99143871148965503038455812),(758,1783483730447679532),(759,841876607301651917905601380372),(760,1819512527466643500),(761,1842030525603495980),(762,14352044320389790793794),(763,1387137825576951828),(765,11252991316006586122306),(766,14499618272979467206722),(767,14794766178158820032578),(768,14942340130748496445506),(770,9335137996365679403184),(771,292756518183534609),(772,500916249433740749382317311395753122725932),(774,2150190453584585897409895756611588),(777,4612231016111821070402),(778,3350847),(779,1612356293946564646),(785,3547457),(786,3187015),(787,563003285909987388),(788,3252549),(789,3318085),(791,3318087),(793,13208332683068834127879),(796,3023177),(797,3481929),(798,66526292500501),(800,1878069770868858897),(801,8377581055865370199753447348756550),(802,14610298737421724516418),(803,508963388580700177),(804,96112812681096859511799831),(805,3318111),(806,80273342496875),(807,210022760947806),(808,1026900988382969956),(809,954843394345042004),(810,2271892347914856037619194541916176),(811,119997989111270446650196038),(812,105011750051905),(813,864771401797632064),(814,1134987379439861884),(816,12138340443856163864596),(817,436896998315573301),(818,153937466695687),(819,1333157301674344456),(821,14906410425567597305902),(823,3449175),(825,3514711),(827,131951194325124),(829,12876304794493026664514),(830,1842020080779714564),(831,80273342496854),(832,80273342496870),(834,436900846740611092),(835,208924121587772),(836,8301967182756440096913),(837,1139543212245655772),(838,1008886589873487968),(840,10921215642202641129513),(841,14905478179345219928108),(842,66524816048176),(844,3416421),(845,1842008532887683078),(846,544994935452770372),(847,23958028296),(848,32039854985043497655091209),(850,15385147566807593812028),(851,3481959),(854,277331515939669825596911108140),(855,66525151658025),(857,18790662149),(859,193520556793943),(860,549490835948290108),(861,8276168938333729681868740755030082),(863,6267574085787558647063809985314860),(865,3481969),(866,484580037223544979833145699940831188074540),(867,33854018585804027250196524),(868,10134429737),(869,119860593524856),(872,1441220604597706769),(873,1139516821281816738),(877,1720437186975457367),(878,4612194980714644938793),(880,14647975850254233051154),(881,544968543817842708),(882,68727597539398),(884,1612356294147891270),(886,1860038328989499414),(887,66524816064572),(893,127558718357613),(894,210015110283311),(896,8892375584755768672420),(897,63140865380790449155214814394584612910),(898,1711436584253612092),(899,562997786539687967),(904,4501514517374382604375),(910,139096341921879),(912,711649014467035166),(919,563016478237302832),(924,6198664521646495924264),(926,196828688343107),(927,1612345296145604655),(928,1612350795918532659),(929,1878056575655247892),(930,154487893975119),(933,193520556818511),(934,138546787311701),(935,123615100264526885496700934),(936,869294245563105404),(938,436900847075794964),(939,1697925785505718359),(940,1022572326136232493918474911748),(946,1720435537103675423),(953,1711436585125765173),(960,1720443783642538031),(966,13909408048608216727629),(967,114861087508186733451255816),(971,14094753691269427855407),(983,103366442524805),(985,77378373745326614956474513),(987,4612235513111626752041),(989,68725987008577),(991,14020088512497496588333),(993,4103505915361204218939943414954009582511685673),(997,1477242806694608904),(999,80273342496888),(1001,55617265986644105547710549),(1007,123323420617485105863835714),(1015,1612345298024652847),(1022,544997681681367081),(1028,13577312588992682000429),(1038,1657386792661942317),(1040,6788946816809346777175),(1042,66526292205588),(1047,12618036870511105556559),(1049,210015110283326),(1052,34156213174253781957345348),(1053,423386198426435604),(1054,423386198426435592),(1055,463924093771915295),(1056,1387155418836803634),(1057,3383639),(1058,3416445),(1060,563017030879158366),(1061,4612235513113774637133),(1062,1720442135448969278),(1064,51682885140499),(1067,292766964349476884),(1068,3383679),(1069,3137917),(1070,14094969864054763257903),(1071,3121521),(1072,4612194984565821636688),(1073,169328817643570),(1074,169330361245749),(1075,34155954825241364089143327),(1076,309519165997544756919495245870),(1077,1612349146651205702),(1080,66526963810396),(1082,725145517147291678),(1085,43985162911752),(1086,549499634189058140),(1087,210562987049040),(1088,63472786966907651102848931733105393708),(1091,3416405),(1092,68725181661206),(1093,3514721),(1094,2629941),(1095,210015110414430),(1096,188022595969055),(1097,9664659465),(1098,227056735150159),(1099,3579060207452061687830),(1100,3407993),(1102,210015110414398),(1106,62128246087728),(1108,175926222905385),(1111,66528037576798),(1112,262470492037476332793191841836),(1113,959370087072440467),(1114,1153060607593291957),(1115,210013231210558),(1116,188023401275423),(1118,14906410425567597305909),(1119,3416373),(1120,9445872508950931939516),(1121,279807395833728110513388732462),(1122,66526292385823),(1124,945823066384058867567972327468),(1127,1657386792527462447),(1128,3383655),(1130,210013029646387),(1131,1441214007528095785),(1133,563017031751532604),(1134,68727597703221),(1135,1445688469291941908),(1136,208915598639164),(1138,208915598770236),(1139,208923115102268),(1140,292768063391170577),(1141,2629929),(1142,1540284404713799750),(1146,2271904730338006202848682145497134),(1148,3449161),(1151,8120868905),(1152,1139514621721690274),(1153,1012738319093439253098075930628),(1156,14093821435702678134815),(1157,13134545706772720951337),(1158,549492487162134590),(1159,193520556802135),(1161,188572754493532),(1163,208915598770268),(1164,43985162895368),(1165,454892702778335252),(1166,1008872293067825172),(1168,2398355985748044693524),(1169,66528037576796),(1170,4612235510914550038588),(1171,4612235516959917588540),(1172,14020088513050473668653),(1173,193522435891294),(1174,3514697),(1175,180325276237865),(1176,563003285842878534),(1177,153934379532305),(1178,10603995231),(1180,1540297049567322194),(1181,262470492037476332792856092678),(1182,14020088513049064480837),(1183,107602515472451869023707234),(1185,7748358370276404903083675552161841),(1186,66528037576771),(1187,4612194978517433884692),(1189,869298644079460514),(1190,1711436584052219964),(1191,51177428023221085793878941840464576518),(1192,1819512527936528430),(1193,2531609),(1194,101167217877140),(1196,2695449),(1197,11275468809),(1200,216195324518236168),(1201,124832954533482311876878389),(1203,617028887238901780),(1205,18790916104),(1208,18790916101),(1209,18790817814),(1211,15237452008780970213426),(1213,1333121018595975206),(1214,15790975927630359339028),(1215,162730942472228),(1217,8120606761),(1220,14020088513050473963580),(1222,2454434031626752461518774110044164),(1223,14020088513050473570349),(1224,1441187618913329169),(1225,1720443784716410974),(1226,1477237308465381417),(1227,175930249584688),(1228,1139543212245655765),(1229,202317723689008),(1231,2251609936497299083896645445173292),(1232,9445818464106941358256),(1233,162730942472230),(1234,33551491928950896100589612),(1235,15237506057473788264470),(1236,633883637795502616463772221585),(1237,186925366042709),(1240,1477242804882251784),(1242,68725315903548),(1244,1720442135448969310),(1245,153937466523655),(1247,227056064061471),(1249,1657386790648389669),(1250,68725181661244),(1254,1612350795918532646),(1255,846777897162416149),(1257,1319612968828518444),(1259,14094852751219776282646),(1260,1139532216055480440),(1262,1657386792527913008),(1263,67798376576657329583401236832008650818),(1265,138549069316191),(1268,68727597662268),(1270,544992186069606422),(1271,68727597604924),(1272,121504155836510),(1274,307042076661112988414421516332),(1275,68727597678654),(1277,1153060609002873020),(1280,4169428086951623770150),(1281,1477288986585784361),(1283,14906410425567597305916),(1284,9445818439364506828960),(1286,1612349146651090982),(1289,9445818464105330507885),(1290,1612349146651205670),(1295,103912238424149),(1296,633893309312739995191319216287),(1297,1720443784515035223),(1299,76169447894176891979923486),(1301,138545310736445),(1303,1720443782971244575),(1306,23623114843),(1307,193520556793941),(1308,2271899778577775274351287710793772),(1309,106115490029732),(1311,210015110160455),(1313,162738794266665),(1314,222655533981702),(1315,1612350795918647366),(1317,210014908588079),(1320,210013029621791),(1321,7121289988699447361695),(1324,1711436585461653564),(1327,208915598639163),(1328,1711436585461579821),(1329,13209454080476299665487),(1330,210013029539887),(1331,307042983687519092713074475052),(1334,9445602263833614090399),(1335,106115490029716),(1337,195720251220004),(1338,32038858743756181790359570),(1339,1387141674538803220),(1341,153937332477957),(1343,139101174407316),(1344,8120336392),(1345,8120352776),(1346,1603340847884836932),(1347,14611406631727425896514),(1348,139101174407332),(1352,210013029670971),(1353,180325276221481),(1354,8120352788),(1356,1720568579890094159),(1358,108312969494662),(1359,180326417072145),(1362,193520556802079),(1365,11807303351597028188180),(1366,76170185763930494244798588),(1368,169328817643556),(1371,3539065),(1372,103912238424156),(1373,6308945927),(1374,210014103388219),(1375,77380144655278989489987729),(1376,14942340134597927993410),(1377,14610298741271156064322),(1378,2150190453584401461496005454520324),(1382,115154353777909426801123369),(1385,14094852772111974023247),(1386,1603350193599430733),(1387,1612345298024800335),(1389,14020088513050138124341),(1393,1153060609002873052),(1396,3579091739247999860758),(1397,76473450434700800018342033),(1398,68727597703262),(1399,37782510954696409709248534),(1400,6788964835605902794839),(1401,756692158707171368),(1402,1540287703718486038),(1403,89467521242975366117883912),(1404,1720437186371412047),(1405,6936846556150277352341345514569732),(1407,1860034479222153238),(1408,477902286077402023408285507729),(1409,14315123807345938309124),(1411,4169428079254102523912),(1413,3579091739248268337174),(1414,67078330368062),(1415,68727597809726),(1416,1531277205459083317),(1418,68727597457458),(1420,8120721449),(1423,1134994527406293116),(1424,66527702065219),(1426,563016481458937918),(1427,1540282755714834454),(1429,72846082666534654589804704),(1430,1031445275242299525),(1431,2150158270771006118243477641109550),(1432,544996034964373574),(1433,1441187619047546897),(1435,1139543212447015076),(1436,18790662161),(1439,68727597441086),(1442,15053034108739421585474),(1445,2695489),(1446,13577312605486631624745),(1447,495449291633590334),(1448,9445818463007429746864),(1449,15638233129),(1451,68727597662261),(1453,108209708004949294739423238),(1454,32040297616812779986280454),(1455,292768064666238984),(1457,117110136447109),(1459,436900845599203336),(1461,175926223011871),(1464,47832782774303),(1466,1616859344019447902),(1467,1481746407194722384),(1470,153937466695711),(1471,1333122117302255623),(1472,188023401275411),(1475,1612349146651181143),(1476,1612349146651205719),(1482,732948758531360015135107252228),(1484,68727597703185),(1485,66523675041830),(1487,1657386790648406055),(1489,4501514517374382620752),(1491,210014103625815),(1492,1720563081526566943),(1493,1603336999258103813),(1494,262472003526792244406432153644),(1495,1387155418501308469),(1496,153937466613768),(1497,193520556818509),(1498,1585447395251560456),(1501,32038674249289998237229062),(1504,262470492037476332790507159556),(1505,1477234009930588228),(1508,51177306242105847302383458256748167174),(1509,1697924137312157775),(1511,47833453682696),(1512,14020088513049668362285),(1514,119687567288493311217205314),(1518,188022327492639),(1521,1612350795918647383),(1523,1720443784716410942),(1526,89471357796387604540751878),(1528,1333121018596032553),(1529,14462535618802949144606),(1530,1333091880732368901),(1535,13209409048328652177495),(1537,14093861973597956349999),(1538,1603336999258267693),(1540,1860043277261791294),(1543,10367565622014466637846),(1544,292766964349304840),(1547,55617265986644105547751509),(1548,1720442134777831503),(1549,1387177408666705956),(1550,1585335794821480539),(1552,2271793298505211346592742542278665),(1553,188023401308247),(1556,10920927390935567114248),(1559,13577312604387119996945),(1562,1711473419906539573),(1564,8120508436),(1568,115465624470698664615796830),(1569,208924121587804),(1577,1477228511097069575),(1580,8892344059559182352544),(1582,855785095411523719),(1585,68727597293607),(1591,13577312605486631723077),(1593,14905446628856040955950),(1595,1603338098971279396),(1596,13134644792563807584292),(1601,125906699329705),(1602,108209708004950944006864902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f215cc2b90071 0x22cc556443d86e6 0x9e43ae894b09ba 0x2c7c4f189ec89bb) (w 0xadc04a827101ae 0x206413c875d16c6 0x5f426e457f803e 0x137600f857f02f2)) (q (w 0x1d440a283e90ef1 0x2c7c51343e982da 0x2cc1f488250e6a 0x1d744a58a6f0f5e) (w 0x1b2413843e984e6 0x1b43bc457f84e6 0x2ee3bc81450176 0x9aa2c0c0cf1559))) (q (q (w 0x9cc0bf85810176 0x1de41f482db0afe 0x1f6205dc7f51056 0xb6e00f817f800e) (w 0xfa6458820f1471 0x26e22bfc5af0c7d 0x1d343f245a78dd2 0x109c1f245c18fea)) (q (w 0x144c4a9896a87cb 0x2fc20c85128c1f 0x2ba429b890c8d93 0x43f046e988a6) (w 0x114c495471b803e 0x1d462a386d71116 0xe23a9c71b1051 0x14fc289475f84e6)))) (q (q (q (w 0x1df615684e68ef7 0xe2091c1230fa9 0x13c138477f9412 0x1c3ed404f80a2) (w 0x134427347838fd6 0x1e1e1568b708f0b 0x97a3c4c5851169 0xaae15588e503a2)) (q (w 0x1fd42e084dd0175 0x245c23a84a08177 0x1d5c42288591116 0xa6c36786cd0dae) (w 0x153c4f48543055e 0x13ec5864475885e 0x1c743f544a18a5e 0x1d5e26487e689bb))) (q (q (w 0x2fca16dc2db0fd1 0x2dc5e4478b8bd2 0x14e456d479184b6 0x1e9600087e68f27) (w 0x22f23e0c9130805 0x26ec4a747c59582 0x201614086e08f8f 0xe23c9c79304b5)) (q (w 0xb7462e411d823a 0x232419983489027 0xe661cc86c6905b 0x14a620d85510a51) (w 0x1f5a418c12f0259 0xc7435247a58f4a 0x301436247d789a6 0x1de615387788d8b))))) (q (q (q (q (w 0x1d8241ac21d132d 0xa9c3cd48378ef2 0x1e64000879a908f 0x31e414789ce909f) (w 0xc7434c87d70b42 0x401e874c863b 0x112c20e8b0a8b43 0x112e2fa8b02883b)) (q (w 0x1f5e4c9885b14b1 0x142e167850b16d5 0x1c462a784270e21 0x86426b81510865) (w 0x10ce3d7803882a3 0x1ebe03280c301ed 0x147a429c0070ed1 0xde242ac50514ca))) (q (q (w 0x1efc054437988b6 0xde61bc854a8f7f 0x139a42dc0070e71 0xa64349486d854e) (w 0x153c4c7898913be 0x11743c683528d27 0x306c2f886fd0a0a 0x16742e9869302aa)) (q (w 0x216436c85a90cfa 0x36c36a86c30d9a 0x1b3c422898f01c2 0xac2c946938a9e) (w 0x16a437e83fb0696 0x1b5c49688590db2 0x2eb2437c0650d9a 0xb544fb83fb0dca)))) (q (q (q (w 0x98a0d9c1b30c22 0x6cc14c840f049a 0x16a44c7869310de 0x225436788450db2) (w 0x37c2a785430d9a 0x1dba0d9c0e101b6 0x9cc138816d139a 0x98c0d9803884c7)) (q (w 0x35c06f871905ba 0x234417287710ec6 0x6ce3bb85430d9a 0x9ce2828a4b0a3d) (w 0xa641268a590f21 0x1f72349c54f131e 0x7f2437c823003e 0x7444ee41fd8b0a))) (q (q (w 0x21de05f8aaa90e7 0xe20acc1590071 0x9ac01c426784ce 0x9a6134803884d7) (w 0xe2136c26d0071 0x33c01c426f84de 0x3460688038819f 0xe213cc2790071)) (q (w 0x9d401c415d82ba 0xb0e12982c284eb 0xe215ac2b50071 0x58c01c415f82be) (w 0x5960b2803882c7 0x59a13dc25304f5 0x99401c416784a6 0xaf615e803884cb)))))) (q (q (q (q (q (w 0xe243cc9550071 0x240401c41db83b6 0x22164d480389107 0xe20dec2530379) (w 0x29fc01c41b98372 0x226e544803884a7 0xe244fca3b0071 0x2c01c48a194da)) (q (w 0x228e52980388017 0xe2058c0b10071 0x305c01c47d38fa6 0x22ae6418038914f) (w 0xe2456cc590071 0xbec01c44218842 0xade15b803885f7 0xe2158c2b10071))) (q (q (w 0xb6401c48b39166 0x95e12b803885b3 0xe205dc0bb0071 0xd6c01c45818b02) (w 0x1e263c4803886b7 0xe2053c0a70071 0x98c01c431d863a 0x170450f87d48073)) (q (w 0x1f4c3f4426380b6 0x10d409a81231156 0x17043ea85990ebe 0x22aa091c26300b6) (w 0xbdc3f442639572 0x1702131c7f104c6 0xbde3ea805b0b32 0x1f4e1ca8a3f0699)))) (q (q (q (w 0x27bc1478a4304cd 0x1d7c02d85c10faa 0x81c50f82fc916b 0xc743f482d9116a) (w 0x1f543a382f70ebe 0x1b3c091805b0b82 0xbde2a186d90bce 0x17043ea843504c5)) (q (w 0xbdc3b4851100b6 0x16c2e087d50b32 0x3ac074867e84c7 0x1fc42cc88ac85ef) (w 0x16c2e0812304c6 0x2392091c7470faa 0x98e14782f91426 0x1c2417cc06912d5))) (q (q (w 0xf3c2a186d90b7e 0x112432784cc863b 0x157c09a848d09a2 0x168c29c8709082e) (w 0xc7405f851305f2 0x16c3fa82ad0b12 0x211436c85a90b7e 0x152c36688590d9e)) (q (w 0x35c57b431d8fe2 0x9ac59c8095028a 0x2cc2df85e710f2 0x1d7c2a48c390db2) (w 0x24fc135459980d2 0x3cc3f480b30926 0x5e420b80d7014e 0xa3c2b289e90946))))) (q (q (q (q (w 0x1b3c17d85bf0d32 0x150c3f580950db2 0x1a42cc8769056e 0x22b43af81350e12) (w 0x1d1c02d87f5063a 0x29e3f885890246 0x6fc13f8a4b165d 0x21142738bcb0a3a)) (q (w 0x2c3c36a86c30d9e 0x1e343668859111e 0x4fa15bc54f0a8a 0xbc209fc46108ce) (w 0x8d2041c0990106 0x26626984db13a6 0x187442185b91009 0x2ecc44042358c32))) (q (q (w 0x21643478a3505f7 0xa8c2da85bf0e8a 0x2d4428431d9152 0x8d418e86e088c3) (w 0x8d623087cd103e 0x35c0d789d70e65 0x1e4a18ec8591086 0x71a233c8bf108a)) (q (w 0x2ecc32241c78396 0x122a251c0c30b2e 0x168e264859980b6 0x16663fa85990fcd) (w 0x2062327cb9b0e71 0x147c1b789f517c6 0x21643618ba70a3a 0x150c36686d511a2)))) (q (q (q (w 0x16642d184d5114a 0x1ce41f0864e8e73 0x16642d187ab1006 0x6000874c87c3) (w 0x1daa2ccc3df0b81 0x1c2a2d1c05b1736 0x1b4c13b80e3088e 0x168c02d87490e4e)) (q (w 0x1662071c3e10b32 0xf8407183df109e 0xb4c0f581ef03ee 0xb140f381ab059a) (w 0x22fc44382ca81c7 0x109c09187e68357 0x4cc15842cb87be 0xf861b3882a8563))) (q (q (w 0x111e16c875f04e1 0x166637080b50429 0x5bc0e145a38b72 0x44c012825e8387) (w 0x11d2012c5c5117e 0xe43ba447588a6 0x22e438c82b115e6 0x1d7c16c876f04ae)) (q (w 0x234442180398e6e 0x1dac3b685470d9a 0x23942bc85d68c9f 0x1d8c3b8877911b6) (w 0x1b3c422854f0ab2 0xbb416482cd0a8e 0x188c2ac84630ef2 0x175e42d85470db2))))))) (q (q (q (q (q (q (w 0xbb436788450f7d 0x43c2a386d90c46 0x1d8c3b882a71576 0x210c14086d90b7e) (w 0x1c2e42d85470d9a 0xbe45d883c30efd 0x162439b86ff12b6 0x98c18147398ec2)) (q (w 0x91409a83cf060a 0x20cc27d82c50e72 0x1c2c3b08589111e 0x1b642df892b0ed6) (w 0x1b3442c86cf108a 0x216c2a386d71116 0x2ce40d9877484c7 0x1bfe37f82e50e72))) (q (q (w 0x15c22ebc5d704c5 0x1dd444a89e90592 0xbb436687630ee2 0x216c2a386d90c46) (w 0x7c41b85d70ed2 0x20b22b8c7610ed2 0x2c022ebc54f10b2 0xab43af80390372)) (q (w 0x16fc39b82dd0dfe 0x1b3446888430db2 0x15c43b4885b0a8e 0xabc0884039851e) (w 0xb441ed806b0672 0x28bc5ee846505a6 0x1d8c3b880390e32 0x216442186d90b7e)))) (q (q (q (w 0x1da442d85470d9a 0xccc38188f48073 0x119416982d100d6 0x28bc44888b91752) (w 0x1aec30a82d48373 0x6cc593870285ab 0x21640dc82e505aa 0x1b3c42286cd1086)) (q (w 0x1dc43b1885b0a8e 0x2caa16ac3370666 0x1c0c37f8775079e 0x16fc16a84490e0a) (w 0x6e41e184170db2 0x23942a7856106ee 0x1b3442188590072 0x216c2a386cf108a))) (q (q (w 0x15c417287710ec6 0x1dfa16ac7690666 0x1cdc3ba858910c6 0x1a4c52c864e87b7) (w 0x1b642d4828507b6 0x15841bb81b90786 0x216401c88e50a9e 0x1b3c42286cd1086)) (q (w 0x1d8c238885b0a8e 0xce42b882e50ee2 0x2fc07b42858ed2 0x2964139864f068e) (w 0x1b5436186d90b7e 0x1b3442c86fd07f6 0x15c401c854f08e2 0x216c2a386cf108a))))) (q (q (q (q (w 0xf3c04743db8ed2 0x1bfc1ed87750b12 0xa1416a86fd0892 0x6e41e186d90b7e) (w 0x23942a7856106ee 0x1b3442188590072 0x216c2a386cf108a 0xb943b887630ed2)) (q (w 0xf3c37f408f8ae2 0x162420b8449091a 0x1b642df8263050b 0x23941bb81b90786) (w 0xb943b8876310b2 0xe42b086cd1086 0x1b3c42285710a9e 0x98e3b4885b0a8e))) (q (q (w 0x2964200877b0c9d 0x1b642d484710366 0x15c401c86cd1086 0x216c2a386cf108a) (w 0x98c3ba41b38ed2 0x1a4a047c08f0366 0x6cc32785f10672 0x1dd452c84db0a0a)) (q (w 0x1c1423182850c02 0xf0c04788330afa 0x23942b083770372 0x15c4172854f0072) (w 0x16a4422884310b2 0x1b6436786cd0b7e 0x11c43b4885b0a8e 0x1daa01cc7630ee2)))) (q (q (q (w 0x103a01cc0390492 0x113460e408f968a 0x92622d8a508367 0x263a01cc0390ed1) (w 0x153c2d486bf0dd6 0xe601c877684c7 0x86412c81d10a39 0x12c5dd4285853a)) (q (w 0xce61e784f285ab 0xd021e1c3af0a35 0x2e7c30b43db8c62 0x216446884fd04e6) (w 0x100636a86c30d9a 0x334420853f0bdd 0x292c0f48616819b 0xe4429876683d3))) (q (q (w 0x17f41ed40398eee 0xce019807e87b7 0x72222c4451181 0x2bd43f9401d88da) (w 0x123605387f288db 0x291a276c4ed0a5d 0x177464244f396ea 0x133c1668bac8ae3)) (q (w 0x13f45f389930f1a 0x211449486cd10b2 0x195a2f7c54f0d9e 0x190a2fec6450caa) (w 0x210c1ca850708c6 0x21640fa461590b2 0xe20fac4fd11a2 0x190e14786179156)))))) (q (q (q (q (q (w 0x30ba0fac1f50bbd 0x1434441464f877e 0x16a4443852f019a 0x1a5436c86cf040e) (w 0x1d1c11383c50a8e 0x160c274805b0f36 0x1f5457187f3051e 0x110c57140cd8b06)) (q (w 0x160c4fd8583019a 0x1b64311852a819b 0x1b5c44586cf108a 0x6a60d48038844f) (w 0xe20afc15f0071 0x9fc55e41a5834a 0xe761ce86c68a1b 0xf5a071c0e30931))) (q (q (w 0x7ac09d452b86de 0x188c2d482ed10ee 0x2a5434a86d9007e 0x2fc14f85471502) (w 0x30e405e82c68277 0x11162c18444858f 0x175a297c59906a5 0x21645488349066e)) (q (w 0x16662278bac8693 0x2f4427387970692 0x1c5c1e3873b054e 0x1b64311854f0372) (w 0x216442186cf108a 0x150c36b892d0d9a 0x1b5c49684308373 0x6e401c83498a86)))) (q (q (q (w 0xc2432681410eb6 0x19743288369062a 0xc4c33f83290112 0x18dc4ca40898cee) (w 0x1a0419b86ae8373 0x19dc25e87cf0072 0xd243e743c7862a 0xc4c18a80390693)) (q (w 0x50c54e87010cfe 0x19fc1e386770626 0xcba218c089065e 0x211447340898112) (w 0xa9c1e386cf0952 0x1cec252865d0a8e 0x10c433f875b0626 0x1d6a044c0890626))) (q (q (w 0x19fc0448653000e 0x6cc44040898626 0x137c2a784531532 0xd220d9c1cb03d6) (w 0xd2633f8313062a 0x115444886b315f5 0x14641a543c781be 0x1c5c09780a100ae)) (q (w 0xc4c184864d078e 0x1b3442186d90b7e 0x19dc1a480390482 0xe141b48bc306f6) (w 0x24b418a8a9f0032 0x22434685430dae 0xe3a197c67f065e 0xa9c59f86950366))))) (q (q (q (q (w 0x2164445832f0e76 0x19742a186cd0dae 0xc54184864d003e 0x1a3419886510626) (w 0xc4c3ad867f0112 0xea4180859e8367 0x191413680b70186 0x10ac20d828f06a6)) (q (w 0x153c60c891711ca 0x1b3c42284d10166 0x1b5c49686cd10b2 0x1a343e786810a86) (w 0xc2418a8a9d0112 0x10bc34643018c9a 0x9b414789e90112 0x138a197c7cf153a))) (q (q (w 0x1ac41a9841b0aa2 0xcbc05b80c30b3e 0x2a4c19a833b0766 0x12a425e80390d5e) (w 0x19dc05986810602 0xc54184864d0282 0x1b5c49686cf108a 0x1f3c044868d0a86)) (q (w 0xc0618981b3092e 0xe425e82430345 0x50c54e86771872 0xc4c54f80190f9e) (w 0x22434683150366 0x1b5c2df892d0602 0x663e785430db2 0xc4c00c84b10eb9)))) (q (q (q (w 0x154c32e40198f9e 0x197400f867e8113 0xd5c1b1835d0d96 0x426a41438112) (w 0x6ce000886e8347 0x2044c0150111 0x14041ad43019356 0x76098801c8627)) (q (w 0x2197c9b50001 0x131435641bb8376 0xd262628a388663 0x119a0f4c1ed03d1) (w 0x131404c41ed8542 0x9606480248133 0x1852064c54f0f2d 0x136416b435b867a))) (q (q (w 0x72e0e583e885af 0xe2020c4930081 0x56401c4237846e 0x8a6114803882b3) (w 0xe211fc23f0071 0x12f401c42418482 0x9de13b803886f7 0xe213cc2790071)) (q (w 0x8b401c42438486 0x65e0cb8038845b 0xe2038c0710071 0x57401c406f80de) (w 0x9d613a803882bb 0xe20ccc1990071 0x5ec01c417982f2 0x56e0ad803882f7)))))))) (q (q (q (q (q (q (q (w 0xe20cdc19b0071 0x68401c417d82fa 0xe60cf80388343 0x5a20c0c1830301) (w 0x60c0b341698306 0x67e0c184c082cf 0x9ea03ac18300e9 0x30415f41838306)) (q (w 0xd741b180e484f7 0x197404483570286 0x3960af84aa8113 0x129c25581df02cd) (w 0x77e06c83a88287 0x9c2072c37b01c9 0xa8427b42bf84ee 0x3243e3833086af))) (q (q (w 0x97c0e88377049a 0x16a40f6885904b6 0x1b3c36686230b7e 0xa841ab85470db2) (w 0x2240a0864d0612 0x9dc18241d18cfe 0x53416e83578482 0x9021aec67704be)) (q (w 0xa3c181820717e2 0x16a42f3867706ba 0x1494256435d85ba 0x90411d814302ce) (w 0x5143c284ac8477 0x8ec181828f04be 0x16a416e835d0ca2 0x19dc2c480890032)))) (q (q (q (w 0x1f3c0e8865b0266 0x1c820e8c7cf156e 0x1f3c33f81d1118a 0xd9c04441d1817e) (w 0x7460e8868d0cfe 0x1b3c4228705044d 0x1b5c445847f0726 0xd4c33e8b38844f)) (q (w 0x91c611823b8caa 0x5d413a834d15ae 0xc2419b8ad50146 0x16fc0e881410c9a) (w 0x210c36786990db2 0x124c36b892d11a2 0x2242a486cd0d02 0x2f020a0c7cf0cfe))) (q (q (w 0xd6c181cc231756 0x1a0424986331702 0x1934184806d0f1e 0x210c36788450d32) (w 0x2242a486cd11a2 0x19440a087cf0cfe 0x50637086448113 0xd341b583831846)) (q (w 0x1a0419b89951702 0x16fc036864d0612 0x1b3446888430db2 0x3942a486d7125a) (w 0x19dc00c81d10112 0xc2a00cc7cf0cfe 0x4ec54086d90042 0x8605f829f0a8e))))) (q (q (q (q (w 0xbfa044c37b0a59 0x1aa42d340e584f2 0xcdc035413b8dee 0xdec29941d18fe6) (w 0x26c213cc2410b12 0xcb2184c7131126 0xc2e1c5835906aa 0x1c4c44983bf10f5)) (q (w 0xd7409a846e86bb 0x56c510873301be 0xd542568199032e 0x205c19b875b06b2) (w 0x209c22083290fe6 0xc2c1c5837f04f2 0x6427c812886bb 0x27c16180870516))) (q (q (w 0x1fc1bf83290882 0x66c0ad82df05fa 0x12b40b08199032e 0x120c2c3830b0eb6) (w 0xdc2328733090e 0xe2c1bf8279104e 0xd7419487f3102e 0xb7c2cd812880ff)) (q (w 0x9dc17e409f8eb6 0x27c04881bd0402 0x209c1f980ad0156 0x13ac27884f50032) (w 0x2741c6807100de 0x4d411f83cd0142 0x110419487f306aa 0x35c0b682be8123)))) (q (q (q (w 0xcdc27e8b070976 0x26fc39982df102e 0xefc40b875b013f 0x56c25640ab91a2) (w 0xc2431a80ab09ea 0x224c3898817066e 0xf2c27582788157 0x1fc0af84ac815b)) (q (w 0x1fe1948441071a 0xd6403f828d0155 0x2b441383290fe6 0x18d4468809e80ff) (w 0x1c4c4498309077e 0x27e40b83370eb6 0x1bc00c80cf07e5 0x8fc04880a100e2))) (q (q (w 0x79427a809f026a 0x209c03f837d09e2 0x110419487f3015a 0x21c0c04071902e) (w 0x6bc0ff812d088e 0x120c01b84650e66 0x1d6c3af888504ae 0x12aa03fc135102e)) (q (w 0x217c2af40318062 0x13f42a782ad0a3a 0x50c01880a1040e 0x16c415813500fe) (w 0x1fcc40b875b012a 0x1cc0a284aa8063 0x1c4c184863f0bce 0x13d4413819f0062)))))) (q (q (q (q (q (w 0x1344275837d03ca 0x205c038805b066e 0x1ca018c3290fe6 0x18fc25785e7028a) (w 0x1c4c2888309033e 0xce01984ac8123 0xe3401981dd0959 0xcdc04888270796)) (q (w 0xca43f9881700e2 0x209a019c0310882 0x12b40b388ad00fe 0x1ec1c6807d012a) (w 0xc40198135079a 0xca43f9875b00e2 0x67c19640318882 0x17f2019c35906aa))) (q (q (w 0x4641a684230706 0x210c468863b054e 0x16d42dd882b0b8a 0x99407d84450b6e) (w 0x207c23883690166 0x144403683370f9a 0xf7c0b3803307e6 0x205c01887a9092e)) (q (w 0x12b422083290fe6 0x1ec1c6807700fa 0xf3404984410652 0x5c401585228067) (w 0x178c5c089a30322 0x265403683370cde 0x209c4ee881680e3 0x1c647c807080f7)))) (q (q (q (w 0x87403886c100f5 0xcc26884eb104e 0x1ea43e6849707be 0xce3f988170062) (w 0xcdc04884d10c9d 0x1c4c3d487f3102e 0x1114368882a80f7 0x1ec4138991051e)) (q (w 0x86c038861d0d82 0x125c1ef80330e26 0xca43f988170f9a 0xcb2019c0310f52) (w 0xd641aa84eb06f6 0xa1c088407b8066 0xbb40708219041e 0x2e0407a811305e6))) (q (q (w 0x210c2de85c90c36 0x97c301860b117e 0x1fe03b87cd103e 0x1c4c1848b4b0381) (w 0xa8405f807e8123 0x205c256814502be 0x209c01987a90fe6 0x20ac018832900f6)) (q (w 0x16bc041873280ff 0x18fc06b80df0c46 0x224c184822110f6 0x1214240828d0e26) (w 0x171408a40838756 0x4a407e80fb0b6e 0x1f409882e1017a 0x19f41d480090e26))))) (q (q (q (q (w 0x1dc3ad80d701b6 0x11741a986450892 0xda43e6881f08c6 0x2601b84650e66) (w 0x186450388bd0c85 0x19e421c8009134e 0x118c22e86010bea 0x1fc2ac84fd006e)) (q (w 0xf7c2388369071a 0x20c01987cd103e 0xc43d4807b104e 0xca43f98817066e) (w 0xda004c3590882 0x265c10c820f0b32 0x1f3440f86eb0c46 0x185a03ec82b0f52))) (q (q (w 0x20ac13e87730582 0x146c31c802280ff 0x17c40c983af0c56 0x864107807f1162) (w 0x1f3440f8497132e 0xf0a03fc82b0f52 0x2f42f5408389fe 0x191431483a901f6)) (q (w 0x16e43618b810106 0x187430f884311f2 0x207c24b807f0c32 0x158c21183370f9a) (w 0x20ac3d482a700fa 0x18b41d7802280fb 0x1741d4859f0c8a 0xf7c03e402380ca)))) (q (q (q (w 0x134427884f50fe6 0xcc40b83690012 0x26018807b104e 0x6bc10388670e65) (w 0x5f402782710072 0x284026809c8063 0x13621b89168067 0x264c3c687ed027d)) (q (w 0x1b3c42284fd164a 0x153c2a286cd10b2 0x2dc127825c80f7 0x10c02480f680fb) (w 0x8740fa818e8087 0x13f430489dc80ff 0x24e0af826a8107 0xd4a04fc29914ed))) (q (q (w 0x21a426c8c1b0e9e 0x17cc2b78c028157 0x1bd44ef84cf0cfa 0x234435386730d7a) (w 0xcdc5f181510d52 0x2b601b846309fa 0x3f616685091139 0xe5a088c41904bd)) (q (w 0x15f4435888f0fde 0x44e2a78493134a 0x6a208ac453042d 0x5ec02881c502b2) (w 0x4fe15c856a80a3 0x2bea0a1c05b0f31 0x1440d041519756 0x4c007801880a3))))))) (q (q (q (q (q (q (w 0x99a007c3c5002e 0x1bc01c401382b2 0xaf4009401782fa 0xc941a9401384ea) (w 0x56e0e4880880df 0x2d6a0b0c40d12ed 0xa9c4f741678622 0x21144a683e482f7)) (q (w 0x1f9a0c0c427110e 0x1c0914193800e 0x17e0b8805e8247 0x15720cbc0b50dc1) (w 0x1a520ccc8db03a6 0x30820cdc211054a 0x72c2af41a980d2 0x24ac21782268383))) (q (q (w 0x72e36b888b054e 0x5400680110031 0x461d4834a801b 0x7340f7860d16b9) (w 0x25fc1788bf504fe 0x30e410e88d71346 0x73656088ae802b 0x1b0c366885910a9)) (q (w 0x5e436941dd8daa 0xcd429a8b3083cb 0x22c20f7cc190a0e 0x1e2a0fac9a50eca) (w 0x16a455541f783ee 0x1bc60842018c46 0x1914127824d0752 0x2682107c8df040f)))) (q (q (q (w 0xb5409d42118a1e 0x1b434f42178b8e 0xcec49d42199216 0x5ac5714221866a) (w 0x8fe0158326844f 0x155c26b81eb042d 0x6c45a786831116 0x13f423e8ba3039e)) (q (w 0xeb443f8c188363 0x1c4c4498b66839f 0x85e18f834e83d7 0x99615686dd1019) (w 0xdec2748b5113b1 0xb940b58241044e 0x9c40f282fe844f 0x7120f2c00d04ee))) (q (q (w 0x342b241c5801a 0x9f6006877e84f3 0x1eca143c00d1105 0x34580428b801a) (w 0x2560068094851b 0x22b215ec00d05c1 0x341a842bf801a 0xb0e006839e8583)) (q (w 0xb6216fc00d0841 0x3411842d9801a 0x75e00681d68463 0x111a158c00d0561) (w 0x3402842e1801a 0x27410184cc801b 0x2540f081e30066 0x4d4145830505ba))))) (q (q (q (q (w 0x63a028c589079e 0x218204ec16f03d2 0x13f42698283031a 0x2b142f2897a831b) (w 0x246c19081c90b76 0x864191896101f6 0x205a0a6c06d029a 0x78e413818f833a)) (q (w 0x256417c41e98fe6 0x205c19b87130612 0x234409542038fe6 0x42095c33709fa) (w 0x144c2c9824f047e 0x4621b86450c52 0x118c09586030c6a 0x205c19b80370816))) (q (q (w 0x20ac3f9881f0f9a 0x125c13b880100b6 0xc043f1421987be 0x205c095865f0432) (w 0x200402d882b0fe6 0x86613b882703d2 0x26243b9885d0d89 0x1b7c34b86bd0dea)) (q (w 0x4ac20584630d4e 0x153c01b8be30926 0x224c078428389a6 0x2034141881681e3) (w 0x16c41582770432 0x207c3e681e91002 0x7a63d487f3104e 0x16c40b819d1001)))) (q (q (q (w 0x4243e742198fe6 0x4a400d80870d96 0x35c33e812d0d12 0x303c07b401b8f9a) (w 0x10dc10183530036 0xcdc40f87cd017e 0x62a00dc7f3102e 0x4261bb836d16ee)) (q (w 0xf341c483870719 0x80c00d80090652 0x85a00dc801082e 0xeac0d3814b0cc2) (w 0x122407080db0cfa 0x1f8c20280c70686 0xb7408483530036 0x102c232873310ea))) (q (q (w 0xcdc01b88010892 0x1f3440b819d09fa 0x20ac2618417103e 0x1b43f987a90432) (w 0x165c31d8c528037 0x93c2dd814b047e 0x1b436480f70222 0x44631482ad017e)) (q (w 0x52c2c985e117d9 0x176408880e10cfa 0x108c21b864506a6 0x6c413411180da) (w 0x864415826503d2 0x6e3d4882703d2 0x4ec29b8673105d 0x4b6229833d09e6)))))) (q (q (q (q (q (w 0x4ee1b9836d1071 0x153c19e846309e5 0x118c33d84388317 0xcdc01b81090816) (w 0x440f87cd033a 0x4ea084c4fd0fe6 0x42440b413b86ee 0x2fc10385128213)) (q (w 0x223445e41a78542 0x10dc2118601034e 0x6c084881f0f9a 0x24bc3c841a7904e) (w 0x100c1fe80450a7e 0x1f3419983af0742 0x23e449489890fe6 0x1bcc37a88450cde))) (q (q (w 0x118c131888f0de2 0xa842a781a70a06 0x207c3e6801b0212 0x1ea200dc7f3104e) (w 0x116413882b0432 0x180405f820f1179 0x209c01b8463008a 0x1f3440f87f3102e)) (q (w 0x233c0ec86bc8213 0x31cc4fa80a900de 0x1804084829d0522 0x118c022881f0f9a) (w 0x1fcc40b8827006e 0x1af463783608213 0xed435488d1125a 0x5cc2de83a4834f)))) (q (q (q (w 0x96c07080db0c16 0x1fcc3e680bf08d6 0x2fc166892082e7 0x1b020b9c81702e6) (w 0x76610e8b4d00e2 0x14f40ec829f02e5 0xed40d384bb096a 0x13f400087cd0212)) (q (w 0x209c40b8045066e 0x12fc05641098fe6 0x1f3419b81091712 0x1fcc40b84fd103e) (w 0xda022c045104e 0x209c40b804508ba 0x27c32440458fe6 0x20cc57d80c30f5e))) (q (q (w 0x2b62ff86110dfa 0x1e2a084c3fb01ed 0x216444888330dfa 0x27720b9c45d1086) (w 0x9dc0558259030a 0x5b4162873f04e2 0x28345f380d70a7a 0x269c3618b810ada)) (q (w 0x210c468885902a6 0x1bac36f86e70b52 0x153c40f87cd0ac2 0x118c22e833709fa) (w 0x1ea415687f3006e 0x209c022801b102e 0x60c1428bba8157 0x133c0a98a0d0a7a))))) (q (q (q (q (w 0x205c27e856d0256 0x16a41728827103e 0x32437386c311a2 0x1bac31186df10b2) (w 0x114150801b11c2 0xfd200dc7f30156 0x14fc12540458012 0x20ec3f940ab8b6a)) (q (w 0x16c40080bf08a6 0xf840b6c7a90fe6 0x60e3f98817066e 0x224c07880ab0d91) (w 0x3da078c0bf0fe6 0x9dc03686c90156 0x2fc078824500a2 0x60c400801b0fe6))) (q (q (w 0xcdc0b6882b0f52 0x792055c7f3102e 0x6c1f0824102d6 0x1ea405582dd01ae) (w 0x276457140f18fe6 0x13a43898abf0586 0x246440683ab077a 0x1f340b580bf029a)) (q (w 0x1ea416e801b103e 0x3c403687f3066e 0x3c63f983e1102e 0x52c0a388d1091d) (w 0x183c19185b50a7a 0xab405f806d05f2 0x2d4c0de8210828f 0xbbc0048245157e)))) (q (q (q (w 0x1a2421d833906ca 0x207c3e681470e26 0x16c415801b0b12 0xd5c3f98817066e) (w 0x3c440088750b12 0xb7406b811b0036 0x198a004c7a90156 0x12e2078c7f3066e)) (q (w 0x14f435185a90386 0xc041f381ab0cd2 0xf4c06382ad086a 0x21d42c483570002) (w 0x205c19b80f11002 0x46c00d881f0f9a 0x1fcc05582dd01c2 0x2600487e30f52))) (q (q (w 0x107440686010ae1 0x1f34113842d08a2 0x2f02055c337103e 0x40c07f8371075a) (w 0x10bc08b811908ee 0x194055882b055a 0x1f3405f80f300ba 0x37c3d4801b103e)) (q (w 0x1fcc004873308aa 0x1a0c588883f0fc6 0x16fc2e588870d4e 0x19d433686711086) (w 0x1ccc22a881703a2 0x1cca055c7f30012 0x20ac3f980090f0e 0x1ea4055880100b6))))))))) (q (q (q (q (q (q (q (q (w 0x16d445f89628013 0x2a460440ab8b6e 0x2a1c34786830402 0x2ac07d810f0752) (w 0x36c07080bf08a6 0x2440f87cd08d6 0x2ae40b88010fe6 0x92078c7070e65)) (q (w 0xb242e1859d020a 0x188443b80a908ba 0x36c2db85bd117e 0x11ac17c8b5f01c2) (w 0x207c3e6829f017e 0x224c08d87f3102e 0x110c2248aeb0e26 0x2400d80ab07e2))) (q (q (w 0x963f9882b03f2 0x3ce2db85ab0b69 0xe8c28784ed05dd 0xf3c00e824315d6) (w 0x3ec38980570262 0x2405f80f305f2 0x2ac2c183f10886 0x20ac40b83370036)) (q (w 0x1cca00ec0250fe6 0x1fcc004801d024e 0x3cc07d401d804a 0x1b400487f3017e) (w 0x205c19b8025003a 0x21dc1af401d8fe6 0x117423188e10192 0x16d442c88450542)))) (q (q (q (w 0x2fc04f85bd0c42 0x1f34012c5b7117e 0x2400e87f3103e 0x25f42e4811881e7) (w 0x11742318645086e 0xea405080770542 0x15c09883cf0486 0x3d407d871301b6)) (q (w 0x207c3e680f305f2 0x1fcc05f80ab0036 0x1fcc0788009003a 0x15e004801d0542) (w 0x1f3405f802501f5 0x7400487f3103e 0x24e2012c05700da 0x16d445f884310ca))) (q (q (w 0x1fcc05f80fb0b6e 0x22202bc0250012 0x223c268880d09f6 0x1bac37c855f17a2) (w 0x1ae42ce80a90402 0x207c3e680bf08c2 0x19402e80250542 0x224c12180ab079e)) (q (w 0x1fcc02b806d0036 0x2600e80090a9e 0x104a00dc0610b39 0xfc200ec45f0206) (w 0x16c3d440258886 0x8543ef40579056 0x1de231886880c3 0x13f436d87c313b9))))) (q (q (q (q (w 0x25c42ce4089843a 0x16fc42188bd0502 0x11f434786830c46 0x2ae1dd84531576) (w 0x3c621583b30b49 0x2772079c0710c39 0x1b0c4c986db00ee 0x1de36f86e710b2)) (q (w 0x73207fc457039d 0x7241cd4105885a 0xd3402180e6822f 0x23541d4845301ee) (w 0x16a42df825b049e 0x24b436688590db2 0xeec4a285470dae 0x10e2d880090a4e))) (q (q (w 0x10c05b83a91769 0x1e2c45b822f0c02 0x1b3442c85ed0be2 0x151c36b888b125a) (w 0x10e0048527128a 0x127459c82230a41 0x1b642df83410b66 0x1b5436186d7125a)) (q (w 0x165431885f90776 0x2438e881881cf 0x2514073879081ef 0x96c05b8259004e) (w 0x39e00486d90b52 0x12542a0841104a1 0x17ea08cc1550b9e 0x14842a082230822)))) (q (q (q (w 0x2ce418c849d0936 0x1743e5834d0092 0x1b0c49685bf01ce 0x46429389450daa) (w 0x96412d8027016e 0x93436c85a9175e 0x222c1dd80430aae 0x242a386cf0dae)) (q (w 0x140c22b857a8093 0x14a421580ac81cf 0x124229847b01ee 0x16fc021855701ce) (w 0x216442186d90b52 0x151c36b888b0d9a 0x1261dd8009128a 0x167c3c883f906a5))) (q (q (w 0x96401386d50d86 0x1b642d4825b016e 0x1f2c24e8316804f 0x153c12c802700ba) (w 0x14c422684570a72 0x12428281dd04e6 0x1b3442c86d90b52 0x1b5436186d7125a)) (q (w 0xeec00489450a8e 0x1244e18ab08093 0x1b5436186d90b52 0x12600483bb0a8e) (w 0x39e4a281050be1 0x416032802b0f95 0x1b5c445829701cd 0x1b54361804902b6)))))) (q (q (q (q (q (w 0x141400485470776 0x173c31283408233 0x49e4fa815506ea 0x49c1fc849d07b5) (w 0x115c29c825d020a 0x39c0ee8273089a 0x24b436c85a901ee 0x56c4a286d71116)) (q (w 0x1b5436185310776 0x151c36688590a1a 0x9cc3c540f78012 0x143407b854f113a) (w 0x149c36688590232 0x1b0c1dd804902b6 0x2fc00485470daa 0x3de46e80088093))) (q (q (w 0x1b0c0d680491029 0x12600485470daa 0x115c31783730681 0x2ac45788bd0f8a) (w 0x188c4a283bb1246 0x151c36b892d0db2 0x1f2401040ab8012 0x1b5436181ad0156)) (q (w 0x12602480090a8e 0x2ae19d805d0699 0x26e460c844d004d 0x21640218557049a) (w 0x13f440e84010d9a 0xeec05586d50d86 0x242a186d7125a 0x9c28680e6804f)))) (q (q (q (w 0xeec27e8401103a 0x1b5c44586cd10b2 0x242a186d50d86 0x43406c86a0804f) (w 0x2fc0698a3501f6 0x91c3f840438012 0x6b401387a704ee 0x234439e86d50d86)) (q (w 0x8400485430d9a 0x6b436688d10e7a 0x242a186d50d86 0x1263fc80278092) (w 0x1f9a055c7570011 0x242a186cd0256 0x39c055880281cf 0x2ae3ff879d04ee))) (q (q (w 0x243da87fb0041 0x9e01380490156 0x9e01389830011 0x126105858d0931) (w 0x24ba055c4dd1031 0x2d5a073c333075e 0x22082c0090222 0x4463d880218042)) (q (w 0x9c3fa805b0f36 0x49e02d879a8233 0x3ec07a81df0bd9 0x51e2d485bf013e) (w 0x17cc51f8b45111d 0x27a431582d70a2a 0x2b6c397844f0192 0x1b6431182a1027a))))) (q (q (q (q (w 0x1b5c49686cd10b2 0x1b3c422854f131e 0x1df209ec0090a86 0x21cc12f414b898a) (w 0x50c3f2414d8bee 0x12d416a84b68287 0x49e09387f482b7 0x1cfa0a6c1170299)) (q (w 0xa843c58401068e 0x16fc04f80fb021a 0x1b3446886d90b52 0x21142a7898f164a) (w 0x5b600485430d9e 0x8841ca80230699 0x264c36b892d09ca 0x153c3c686cd10b2))) (q (q (w 0x13f415b84d30a86 0x8e05b80c70012 0xcec1a385b301f1 0xa643c584010e7e) (w 0x2dc09e80230e0a 0x16fc0b680c70186 0x264c59288d10db2 0x153c4c786cd10b2)) (q (w 0x242a186cf108a 0x8c03d80088047 0x150c36688d10e7a 0x9c23881190012) (w 0x13f40a640238fd6 0x8e3f68022816f 0x2eea061c0ab0011 0x15f4286878b0112)))) (q (q (q (w 0x14f429a86e301c6 0x15b405b8a0d02a6 0x13f445c8be3112a 0x11c40d981a30186) (w 0x210c36c85a9004e 0x1b0c366885911a2 0x2401185430daa 0x441d48108804f)) (q (w 0x13641278645015a 0x27a42738a5904b6 0x211436c85a90b7e 0x24b442c88430d9e) (w 0x1b3444a80070dae 0x5cc15680090a86 0x211436687bd0556 0x1b642d4809f0d9e))) (q (q (w 0x4640880090a86 0x440f684d30419 0x4600485430d9e 0x39c58c80070209) (w 0x242a186d7125a 0x2b60a580088113 0x24008849f0112 0xaac39f878a8023)) (q (w 0x2114004809f164a 0xa4c36c85a90d9e 0x150c19b86cd11a2 0x96a044c0110012) (w 0x23442d482a10e82 0x242a186cd0db2 0x9c00889bf0112 0x2401185430d9a))))))) (q (q (q (q (q (q (w 0x18f40044011817e 0x9e0ca85ea8047 0x9a044c2f90e1d 0x30e4004402781de) (w 0x31e0088814816f 0x2c3a071c0110fe1 0xaac4d288b10e7e 0x210c1ad8c230dca)) (q (w 0x2404f833711a2 0x1b642d480bf01df 0x150c36686cf108a 0x1c6c41481058012) (w 0x4440d87c901c6 0x1c52008c009018e 0x90413b805105f2 0x38e3d78758818f))) (q (q (w 0x42635a8ac307b9 0x46606180f70ff1 0x153c5258c630a99 0x242a386cd10b2) (w 0x24053879a827b 0x464053c0110a22 0x38a088c7ed0222 0x16fc36680df08ca)) (q (w 0x38e00485470db2 0x1e2c587839d1065 0x1b642d482ab013e 0x1b3442c86cf108a) (w 0x1fe208cc0090a8e 0x288c3fd414b8f02 0x2fc08c414d898e 0x534288814b0233)))) (q (q (q (w 0x242a386cd10b2 0x2f7418780e28297 0x242a386cd1086 0x38c0a580c281c7) (w 0x52e00885110222 0x90413b80510111 0x151c36c85bf0f42 0x226008814b0012)) (q (w 0x1b409e80e30231 0x4440618089015a 0x82044c0110a22 0x1b3c42282e5186a) (w 0x2243de80090a8e 0xb0438440898186 0x1fd42c282f904ee 0x242a186d90b7e))) (q (q (w 0x254277856a815b 0x43406b828f03ca 0x1c7c2c280bf01a6 0x90400480ad0e6a) (w 0x299c34e40ad8022 0x124c4358a63068a 0x17445608a868187 0x1f406181550ba6)) (q (w 0xaa414b85b3134a 0x2a04086805d00ca 0x2fc069842d146a 0x4428880ad0f2a) (w 0x1b3446886d90b52 0x2242a186d71116 0x1963f687e70012 0x79203ec3a9150d))))) (q (q (q (q (w 0x2fc07a80d7012a 0x161412086d90b7e 0x222c552841703fa 0x4400485430dae) (w 0x2fc03e8a80815b 0x1b5c44580d301b2 0x1f4422d80090a86 0x7d203ec7ed015a)) (q (w 0x16fc51a80430552 0x216412486d90fda 0x116c5d984590d9a 0x242a186d71116) (w 0x1f9c044807d0f2a 0x3dc021c0a700ca 0x14241698b0e80cb 0x16a4155814680fb))) (q (q (w 0x150c36788450db2 0x1f9a053c00900fa 0xf2c007406580ca 0x10240df84d10942) (w 0x20cc325850708d2 0x243c585f1161e 0x3e3f684710a9e 0x2c3c3f7853d0a25)) (q (w 0x27c2c4800f0a12 0x59a007c0090556 0x1742ec80a7061a 0x3c03e80fb0bda) (w 0x16a42df809f0556 0x234436788450db2 0x242a186cd10b2 0x19405f87ed0482)))) (q (q (q (w 0x1e6c02180890022 0x3c3f68020801f 0x5d4540400f8f62 0x210c476853b0087) (w 0x242a186cd066e 0x1f6264880280cb 0x50c00f80c70f55 0x3bc03280a780fa)) (q (w 0x211436c85a90b7e 0xcdc14980070d9e 0x242a186cd11a2 0x2ffc28384a280cb) (w 0x1b5c4458453022a 0x234419b82931702 0x150c36688431846 0x29c00440ad8012))) (q (q (w 0x16fc03280ad020a 0xcdc14980070db2 0x242a186cd11a2 0x234419b82930042) (w 0x8600485430d9a 0x1644315805d0bd5 0x2eea02ec5cf0ba6 0x12e404f81f30556)) (q (w 0xc440d18023170e 0xcdc14980210006 0x1b642d48011001e 0x1b3446886cf108a) (w 0x2dc00480890a86 0x1d2c3004003817e 0x262168a351582 0x153c42c8bad1059)))))) (q (q (q (q (q (w 0x27a406482c906ee 0x3e42c83e311ca 0x16fc07a803f1501 0x1f9a008c54b0db2) (w 0x6cc3f64021824e 0x1c00f81428047 0x6a01fc7570042 0x3d407d801101b6)) (q (w 0x6e06687f08023 0x1963f3848d0f35 0x22621e84df1509 0x27e2318af915a5) (w 0x24b436688590fa5 0x5f404040a78dae 0x2cc2c082ed152a 0x9d430b8093051e))) (q (q (w 0xc2a586d90c46 0x3e40148026815b 0x1b44ca8c39066e 0x1b5c49686d90b7e) (w 0x2ac05680278a96 0x1f441ef84970fea 0x2b600180ba8053 0x2a52014c0290f56)) (q (w 0x5e4040c6ef0102 0xa3c14380b3016f 0x9d430b80930916 0xa41ef815f1136) (w 0x45c1eb40bb8006 0x22a43fe89dd0772 0x188c10e84cf169a 0x1b0c36688590db2)))) (q (q (q (w 0x2fe27e854b0daa 0xa8c4a880a90ddd 0x1b5c4458b190012 0x152c36c86231152) (w 0x1d7c16c82fe8187 0x122c2c282310572 0xf7c01180bb0186 0x24d2061c0030052)) (q (w 0x310402a84491062 0x1c2407a80d705c2 0x2cc06780730032 0x1d7c16c814502ca) (w 0x2fc245889b04a6 0x16fc1ef84970156 0x216446886d90bce 0x30c3f8854b0d9a))) (q (q (w 0xc014801f0176 0x179c02f801480ab 0x30e436c80b50c46 0x2ac10e87b10a96) (w 0x1543f380210036 0xa400f80bb0046 0x8606e855a802b 0x33c116800d0f9d)) (q (w 0xdec12b8287056a 0x209c13a86170126 0x205c001815f033a 0xa1c0d781fe801b) (w 0x9d430b813104ae 0x1c4c22484650e66 0x209c40b8647006e 0x200400184430d16))))) (q (q (q (q (w 0x5441587f3001a 0x1ae2006c0150f52 0x17b42ad80a90aae 0xa8c45480fb021e) (w 0x2a1c34786230b7e 0x114c55d823508c2 0x8e03687cd103e 0x3400a87a90fe6)) (q (w 0xa44cc88008053 0x235a014c0151056 0x1b0428e808303a6 0x1c427e845d0c3a) (w 0x1f3424b8817006e 0xf7c03684c3043a 0x3401488270fe6 0x4fa006c0150f52))) (q (q (w 0xc17284e902d6 0x3402d880103c6 0x3600a882b0fe6 0x561ec84230039) (w 0x9aa00ec69b06a5 0x2a4a014c003019e 0x6641a4836f087a 0x13202ac54f122e)) (q (w 0x174c5ca405f89b2 0x21c4226805480e7 0x1b5c49686cf108a 0x1562a3806d014e) (w 0x20e21b85790661 0x136c2118a5f0f15 0x26e403d82b709ca 0x17c2a78be709fa)))) (q (q (q (w 0xc5437d82b68177 0x24b44ca84fd033e 0x30e205fc5470dae 0x16fc12a40c3832e) (w 0x17c36b892d01ce 0x151c36c86cf108a 0x297c0cc878a818f 0x6940eb804e819b)) (q (w 0xc0be82750342 0x1c941628c5c81a7 0x61c3d8807b17ce 0x1b3442c87eb0fe2) (w 0xdec2a386d71116 0x640be861701a6 0x9d412b815f0052 0x1e9a03dc003001a))) (q (q (w 0x3ac40982710cb2 0x1e8206cc8250e62 0x3ac40982710cb2 0x364412812b0e56) (w 0x1b3404980b300f6 0xdec006817d0a8e 0x95c014801901a6 0xc0af861704ea)) (q (w 0xcec02e8b9480f7 0x18c3f585b3008e 0x3e405282a7058e 0x2c6403687ed1872) (w 0x24b436c85e70b7e 0x11e00185490dae 0x2c6424b842f00a9 0x297c14d808e80ab)))))))) (q (q (q (q (q (q (w 0x84c2f6859f14a2 0x1c2419580dd016a 0x1c9461c80f900c6 0xafc3af82b1026a) (w 0x1e6c04e854f014e 0x144402a87eb0fce 0x16fc58c806d001a 0x1b3c42286d90bce)) (q (w 0x1524366885911a2 0x61c02a405d8006 0x1562a486d71116 0x1fc4053809d0175) (w 0x11c02e80550fd6 0x179c42288d110b2 0x2c6436c86cf0d9a 0x125c3f6806d0a92))) (q (q (w 0x11e03d800d07be 0x5405782d10e05 0x211402f854f145e 0x176297864480ab) (w 0x2914104817700e5 0x28ac34a83a500c6 0x199407c802701b6 0x179c2df85591872)) (q (w 0x2c6403685450db2 0x310c5ea40738006 0x10bc49580c3085a 0x1b642df8b190ab2) (w 0x1b5c44586cf108a 0x3403d80470a8a 0x2c6401387f8811f 0x1e8204ec49707be)))) (q (q (q (w 0x1caa052cb19004e 0x2c643af82b1004e 0xf7c5d880a50006 0x1b642df806d092e) (w 0x205204ec09d0a8a 0xf7c24b809d004e 0x2fc3d0409d9632 0x2962888b190f46)) (q (w 0x108c52f8a6102e5 0x1d7c0958811018e 0x1b3c42286cd014a 0x23c04e8b190a8a) (w 0x11c24b83df00e6 0x11e001800d00f6 0x9e402782290071 0x5f430b815f05b2))) (q (q (w 0x75c00b404f8006 0x1ea441380910062 0xcdc069804f06f6 0x95c3f9828f0f9e) (w 0x57c13a86170052 0x5e0018047102e 0x8c014c0470fe5 0x1b2a018c047002e)) (q (w 0x3cc368404f8216 0x1a2402740738436 0x13e17781310252 0x211421b836f0ac5) (w 0x16dc231845d0caa 0x1ee07c883d10f6 0x13e15e804f0389 0x28421d8b2d00e9))))) (q (q (q (q (w 0xb40f080870116 0x13c0b1823d04da 0xf3c0238045036a 0x2652016c0030262) (w 0x308c1c185fd0636 0x210c468863b0b3a 0x16d42dd82c908e6 0x3ec5af88571232)) (q (w 0x36c070802d0166 0x1cc389807b01ae 0x125c5e78733054e 0x1f3440f800d07be) (w 0xa419b801700da 0x11c0188801102e 0x187441a402d8a22 0xb4413821d00e2))) (q (q (w 0x1f3400683df092e 0x11c0148817002e 0x118400e8754805b 0x3fc49880f1067e) (w 0xcdc036842f08a6 0x2f3c399401d8a9e 0xc6001875f0562 0x112c015866705c1)) (q (w 0x265449781af06d6 0x11942ef86350e66 0xdc261812b08ba 0x744008031104e) (w 0x207c00683df092e 0xcdc00b806d0f9a 0x1d7c12b88170052 0xc023802d0f52)))) (q (q (q (w 0x5e0018266801b 0x9a200ec00304d5 0xc3af40298006 0xb6001826e8057) (w 0x342022c003019d 0xc0ab40478006 0x1c600182b8809f 0x9f2039c00304f1)) (q (w 0xc43c40758006 0x21e00181da80f7 0x94a045c003050d 0xc44d408f8006) (w 0x276001889e8123 0x2a050c0031141 0xc53a400b8006 0x2be00188a2814b))) (q (q (w 0x10ca05dc0030239 0xc05840bf8006 0x30e00188a68163 0xafa063c0031729) (w 0xc16f40cf8006 0x34e00188b281a3 0x1e2206cc0030625 0xc15840dd8006)) (q (w 0x38e00182e081c3 0x57a04cc0030131 0xc0ae40e78006 0x3be001827481d7) (w 0x185a078c00302b1 0xc04940f38006 0x39600180e48127 0x31a001c0030025)))))) (q (q (q (w 0x2e42ea859f02e2 0x10f40dc4013818a 0x21a40fd40b98376 0xfac1ea83af083e) (w 0x31618f80c5042e 0x2224063c3f10b81 0x26207bc7f307a6 0x12426789dd018a)) (q (w 0x216449686c30322 0x1b542f38887108a 0x1b6436786cd0dae 0x153c10e84fd00da) (w 0x5bc0dd8bac8093 0x1fc37882a5052a 0x1fe2a7884d082a 0x1dc2af80b90575))) (w 0x1fc16682c910d2 0x153c01b88a508ba 0x3bc06d043a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(1,16979959848),(3,8120885333),(4,1824151370245873730),(5,125358822826131),(6,1876181),(7,309078004545087811176308596978683734053818327892459564),(8,122414069957645869384892433),(9,8296238419530319735250864178372616),(10,1878069770197852191),(11,12617973924),(12,9798992004),(13,1139536614906527830),(14,12349374612),(15,139102516093015),(16,262463238002875734110356299797),(17,540485287437410345),(18,139103322218616),(19,36573806523029513833037865),(20,12617973908),(21,1581241),(22,103366442385556),(23,954846144130785364),(24,72846082535875281693491208),(25,7674638256168252833927),(26,13221855373),(27,62129319952471),(28,6789194543930004275240),(30,68725315903553),(31,1139478883566616640),(32,1612442605139566599),(33,124826055451200943527837716),(34,14295408787),(35,14295408773),(36,7646777939742566672671234419335209),(38,208915598770253),(39,1315106069726666756),(40,8892344059559383793809),(41,66527366406175),(42,8458710628695861901863241277521951),(43,123703380607040),(45,16980385985),(46,693278461854838530937994100777),(47,208915598811213),(48,58491711169031809867293682180838203412),(49,18790817797),(50,61579094310976),(53,1540282755446259743),(55,2292174755704676234238833057022001),(56,16980123837),(57,12953559214),(58,140753663172768),(59,2535581006945671939862292165304361),(61,12349448340),(62,1008874494372872279),(64,6789149483188074545172),(65,2535600815799910654848711963131950),(66,9961593115210722435078),(67,1135012672032931988),(68,114861087508187283341484109),(69,16980091054),(70,13577312605488510672941),(71,16980123796),(72,16980123812),(73,125906430623784),(74,12953575596),(78,12953551012),(79,14094852772113718894671),(80,1153027620096835743),(81,180326685523973),(82,3910993498443583160338),(83,207266331090952),(84,1819512527936544812),(85,8322490470),(86,138551418126457),(87,869298093987987615),(88,117108324352147),(91,55617044607670033446141972),(93,125350835830825),(95,12617973893),(97,6788964835605768577109),(99,14228095096),(100,14094753692918695297071),(101,7121289990347640266801),(102,63140865403077903924534068358391644190),(103,132506252222624),(104,140754468700334),(105,117110606332051),(108,1139543209829400753),(110,139104395952321),(112,1085491218207932575),(113,125907034751126),(114,9445602264933595480104),(115,15369281576),(117,11074052136),(119,1515560),(120,11611185192),(121,15369469992),(123,116556286304278),(126,1720443784045010991),(131,76169411036720840718901395),(132,65804533973913154066591558146112192578),(135,1824111785142272006),(137,520010942143569022035702651878717310582828),(139,1657386792661786669),(145,1013426477343907925),(146,1153060607929000124),(147,123703380328512),(150,4169428086951825301583),(156,563017030879060050),(157,4169459612149284053069),(160,5679337159514837245444047673565202),(161,1013426472713093184),(164,13909308957866978517030),(168,3969998169230718473196140661183904215261003817),(173,7261375016956275485885103471951912),(176,1860040528415645746),(180,1026915284114505769),(186,15237474529527617568777),(188,11745419304),(189,68727597604929),(190,11208286248),(191,1026937271394009175),(192,15385147560759206051860),(196,77379554490089514263109777),(197,4612194981816908308559),(198,563012082741321820),(199,65978281762903),(201,123153423269973),(205,563016478237237289),(208,8560118009300832780328),(209,68177841807427),(211,13245271212161403379789),(212,277318517883936931957121892361),(215,87421308928120),(216,279806489213199925879486677032),(217,68177841971287),(218,72845455396146612939251857),(219,1824004582758588422),(224,34712057849259261828109794213942641811667414368305),(227,1603336999258169389),(229,1697925785505513537),(245,648584323549347910),(247,1720441585022017615),(251,33551602492314600683700254),(258,1932167391753191509),(271,14906410421716555120686),(276,106114751782952),(277,562997787881906196),(283,132503030833192),(284,563017030140936257),(285,381134862293565197579861111206051354001412),(288,132504104607784),(289,132503030603816),(291,1860087808086777943),(304,68727597809758),(315,12953526312),(317,106398017173123666428043349),(320,188022797295635),(324,4132561611055247695909),(326,58337681405932864185557137),(337,175926222889001),(345,1139516821147476115),(350,12819202207),(357,7121006228932003545173),(362,32039153918680209994088487),(365,139103522725988),(371,58492522465415955934110635123087515689),(372,14906410421716555005996),(373,279807698323495988993156718633),(378,4612194981816908365865),(379,87421308928086),(381,520009944837184115238220122572245734637612),(384,22817726549),(385,32522225002338378100278861949629648480227016458246),(387,15237839329344845758551),(398,15237690721003643789377),(407,5839167548),(425,15053020595190753755202),(429,1860055372493676623),(444,4464589500728956428319),(445,132506789388328),(448,563000535318773820),(456,1860180166660776015),(460,33854018585800178959499308),(467,13578406981846893895725),(472,34155954888307702462160927),(480,1585329197751697425),(484,13909353997715435724841),(488,14228652096),(503,563003286044246078),(504,16980279416),(507,8854982138218859167761),(519,1711436585125773371),(526,53332421566486),(530,193520556744781),(543,13208377720165559361615),(551,175930249584699),(560,6308945939),(566,1540297050171359254),(570,563016480385065026),(584,10920927390935567114245),(613,1878091761571389541),(615,210014103412795),(624,1878069770869030957),(627,68727597793340),(645,4612194981814492168223),(651,1603420021110743107),(659,66528037576735),(661,37480722248666069948809260),(685,32038969482772916761436166),(691,107602515472442520020607012),(692,1008922872884494423),(697,13909408043659944566850),(698,8296451425309334873990044362555453),(699,13209309965288424874031),(703,2695441),(715,1787965337157812228),(718,1823994134176776196),(719,1842008532686258180),(720,5839167553),(721,15534000700569934118953),(726,3318031),(729,25994340227052891329839108),(735,3547417),(736,16913170556),(742,3547423),(744,3252517),(748,3252519),(749,53332153114644),(754,3481897),(755,3547433),(756,1769972931565568044),(758,1783483730447679532),(759,933444572722481283285197013057),(760,1819512527466643500),(768,14942340130748496445506),(770,9335137996365679403184),(771,292756518183534609),(777,4612231016111821070402),(785,3547457),(787,563003285909987388),(793,13208332683068834127879),(800,1878069770868858897),(802,14610298737421724516418),(818,153937466695687),(821,14906410425567597305902),(830,1842020080779714564),(834,436900846740611092),(835,208924121587772),(840,10921215642202641129513),(842,66524816048176),(844,3416421),(850,15385147566807593812028),(851,3481959),(859,193520556793943),(860,549490835948290108),(865,3481969),(867,33854018585804027250196524),(877,1720437186975457367),(880,14647975850254233051154),(884,436899747228794902),(886,1860038328989499414),(887,66524816064572),(894,210015110283311),(899,562997786539687967),(904,4612194981816639873109),(929,1878056575655247892),(936,68727597703255),(937,1080932088410931287),(961,14228070502),(967,114861087508186733451255816),(978,139103255036000),(987,4612235513111626752041),(989,68725987008577),(992,3579091739247999762454),(1003,4612194981816908365884),(1033,869295894293635207),(1040,6788946816809346777175),(1057,3383639),(1058,3416445),(1059,105561505579069),(1060,563017030879158366),(1061,4612235513113774637133),(1063,139102449565760),(1068,3383679),(1078,68727597793345),(1082,725145517147291678),(1086,549499634189058140),(1091,3416405),(1093,3514721),(1097,9664659465),(1099,3579060207452061687830),(1100,3407993),(1106,62128246087728),(1108,175926222905385),(1111,66528037576798),(1112,262470492037476332793191841836),(1115,210013231210558),(1116,188023401275423),(1121,279807395833728110513388732462),(1128,3383655),(1131,1441214007528095785),(1136,208915598639164),(1138,208915598770236),(1140,292768063391170577),(1141,2629929),(1148,3449161),(1151,8120868905),(1153,1012738319093439253098075930628),(1156,14093821435702678134815),(1159,193520556802135),(1166,1008872293067825172),(1170,4612235510914550038588),(1171,4612235516959917588540),(1174,3514697),(1177,153934379532305),(1178,10603995231),(1185,7748358370276404903083675552161841),(1187,4612194978517433884692),(1192,1819512527936528430),(1203,617028887238901780),(1209,18790817814),(1222,2454434031626752461518774110044164),(1227,175930249584688),(1229,202317723689008),(1231,2251609936497299083896645445173292),(1244,1720442135448969310),(1250,68725181661244),(1262,1657386792527913008),(1268,68727597662268),(1272,121504155836510),(1275,68727597678654),(1280,4169428086951623770150),(1281,1477288986585784361),(1290,1612349146651205670),(1301,138545310736445),(1306,23623114843),(1307,193520556793941),(1314,222655533981702),(1320,210013029621791),(1324,1711436585461653564),(1327,208915598639163),(1337,195720251220004),(1341,153937332477957),(1345,8120352776),(1352,210013029670971),(1353,180325276221481),(1373,6308945927),(1382,115154353777909426801123369),(1398,68727597703262),(1399,37782510954696409709248534),(1400,6788964835605902794839),(1407,1860034479222153238),(1418,68727597457458),(1420,8120721449),(1424,66527702065219),(1432,544996034964373574),(1433,1441187619047546897),(1435,1139543212447015076),(1439,68727597441086),(1442,15053034108739421585474),(1449,15638233129),(1453,108209708004949294739423238),(1461,175926223011871),(1470,153937466695711),(1471,1333122117302255623),(1472,188023401275411),(1484,68727597703185),(1491,210014103625815),(1492,1720563081526566943),(1494,262472003526792244406432153644),(1496,153937466613768),(1497,193520556818509),(1501,32038674249289998237229062),(1512,14020088513049668362285),(1518,188022327492639),(1521,1612350795918647383),(1526,89471357796387604540751878),(1553,188023401308247),(1556,10920927390935567114248),(1564,8120508436),(1582,855785095411523719),(1595,1603338098971279396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f9403fc37b166d 0x266073800d0fc2 0x43f8807f0b81 0x1fe073800d0132) (w 0x21141ad844f0381 0x1b6436786cd0c46 0x151c34a84370846 0x1f7424b854f13d2)) (q (w 0x343ed87d50f5a 0x3cc147800d0fc6 0x1fc0bd809980fe 0x31648e87f28173) (w 0x24c059822b0fe5 0x26405c807f01de 0x1cc0bc81a080ff 0x1e641bd80998482))) (q (q (w 0x3bc073800d0fc2 0x26205cc07f01e6 0x341bd83d101de 0x1fe03f80f301ce) (w 0x1fc3f88007104d 0x2043f1407f8172 0x3cc147808b02f2 0x3407780930166)) (q (w 0x1f8c2f785448103 0x1f6c3ea87ad0fba 0x3403f80810fca 0x170405b808a8103) (w 0x3cc147800d018e 0x26607780930166 0xa3c0c981811131 0x3bc04980b301e6)))) (q (q (q (w 0x2cc06280810132 0x2de04080ef0126 0x105c39284490311 0x27a4285870904c2) (w 0x1e0c2c583f709fa 0x3cc147800d000e 0x204172807f0a22 0x26605b80990ab2)) (q (w 0x2643f985a10101 0x34048884e8103 0x38a048c08101ce 0x8a40bc8039005e) (w 0x39c006879900e6 0x204077809301e6 0x1fcc16589e8805f 0x1c4440040998f36))) (q (q (w 0x251c3fc40b7800e 0x3cc1478099016e 0x1fc07780930166 0x3404885c10102) (w 0xcbc3f9407f805e 0x3403f83d10246 0xbc04080f3051e 0x277408b852a805f)) (q (w 0x235c45484cf0a3e 0x1b5431188590d86 0x87424b86d90d9a 0xd4a03fc4fd005e) (w 0x30e40f784250026 0xc4425c401380da 0x125c0094081861a 0x23fc0174013805e))))) (q (q (q (q (w 0xbc0db8c388123 0x2cc14780288127 0x1fb451b80128133 0x1b5c44587eb0f62) (w 0x1b642f386cd10b2 0x170400d87a50a8e 0x4e3f9800d0faa 0x17440278b7f0125)) (q (w 0x66c22785ed0be2 0x179c4548a7b0026 0x151c36c86230b7e 0x343ea84970fe6) (w 0xbc3f587b10fda 0xe4435b82fa8027 0x249200dc85908a6 0x114c2ed84270132))) (q (q (w 0x9a027c0010a9e 0x9e3ed84970f5a 0xbc009800d0fc6 0x24c2d080128127) (w 0x151c024807e8027 0x1fb43d887eb0fe6 0xbc009800d0faa 0x4c2f7807e8093)) (q (w 0x1eb43ed87e30a96 0x1fe024800d0fba 0x207c3e680770001 0x12403f8007102e) (w 0x1f52009c02f0026 0x2443f94049801a 0x14c39140498092 0x14e0068783000e)))) (q (q (q (w 0x1f8c39980df01ed 0x14e006804900a6 0x4e009800d07a1 0x1240068027005d) (w 0x2002013c049000e 0x12402980e1009e 0x9c3f180130056 0x250c348404f801a)) (q (w 0x2164183809d175a 0xa6c15784d90bce 0x4e4334865f051e 0x2dc0998301138a) (w 0xbc2a7804f104e 0x1f34009802b00a6 0xf4c063881f102e 0x12400680270fc6))) (q (q (w 0x34c05f8018801b 0x11402380188027 0x11c075801c804f 0x5f40458012803b) (w 0xaf4138801382f2 0x1fd2017c0ef0006 0x1c9417b802f0396 0x3bc00e83790a8e)) (q (w 0x1f543d887f30176 0x2daa022c00d0fda 0x22a461c87ed0042 0x1b640368a830c46) (w 0x1143f340218a8e 0x16404240458f36 0x9ea024c09b012e 0x1b5c2df88871116)))))) (q (q (q (q (q (w 0x1f9c2a386d90d9e 0x1143f987e90fda 0x16140724045801a 0xb2027c0710482) (w 0x34c00c804701d6 0xa3c09780ae805b 0x2bb44f48709126a 0x2ec3f882411732)) (q (w 0x1ec4309800d085e 0x11e00687ed0fd2 0x204c3f885270e49 0xb404a817d009e) (w 0x11c3fa80710006 0x14e00680bb04ee 0x1f9c02980470b81 0xa343844047808a))) (q (q (w 0x10a449a82b30782 0x1b5c445820501aa 0x25402787f10a96 0x1c40478003017e) (w 0x9dc02987d5008e 0x3402287e70176 0x134c42440458fe6 0x13e0ea8168808f)) (q (w 0x3bc0bc82e304e1 0x150c12386cc80a7 0x5f462e405981de 0x164055407781de) (w 0x7ac121803280b3 0xfb419b8019006a 0xfc400e84070016 0xe00680ef0006)))) (q (q (q (w 0xa009c0ef0025 0x225c37483ab082e 0x1ccc09b82c501be 0x1ea4229802f04e2) (w 0x1141f8801301de 0x1a9c01d8b5a8007 0x2433880ed0bba 0x101c236800b066e)) (q (w 0x35c18e81af0d06 0x1f3422984930006 0x743d4880d103e 0x3402283f101de) (w 0x164413882b102e 0x1d440224003808a 0x8e43d440098006 0x114c001854f0012))) (q (q (w 0x1eec0224003808a 0x12cc0a480a48013 0x22dc5d3816107fa 0x2164421845307b2) (w 0x502009c4930d9a 0x12442cb40339766 0x2e9c00981090d8e 0x243c5d980330aaa)) (q (w 0x19941408a910722 0x210c42c888b1152 0x1b5c31185bf0bce 0x1f442a386d90d9a) (w 0x114c415880f1046 0x7c0114013801a 0x4e02280130047 0xce3d4801f0f55))))) (q (q (q (q (w 0x4e00180450026 0x222c15188a90035 0x1b6436686d70c46 0x1e643ee87ad0a8a) (w 0xc00080130fc6 0x2bb43d44003808a 0x2602284530012 0x2b441540038006)) (q (w 0x6e3a988268027 0x1ccc16280df0dd1 0x364050841705fe 0x1c400f858501ba) (w 0xc00d802b0026 0xabc4cf4035808a 0xfbc43e87c104fe 0x10bc20e8aef1096))) (q (q (w 0xd202cc54f08a6 0x7da038c0450ea2 0xfbc06f827f055e 0x10bc02c862710fa) (w 0x1c43e6881f101a 0xb9422980350a9e 0xd600680450006 0x6c3f189f101b9)) (q (w 0xc22980010b82 0x5fa02cc035008a 0x30c3ed4071801a 0x1c60158af100e2) (w 0x1c43f180c10d09 0x114229803500b2 0xb6c40740038006 0x2aa01ac00d101a)))) (q (q (q (w 0x3bc41580599042 0x3440f3866a80e3 0x28d423c8601082e 0x4b41dc86190d06) (w 0x3bc22981b1060e 0x7c3e6881f102e 0x14442c7845300e2 0x11401980350006)) (q (w 0x114c457882a80e3 0xc01980710046 0x3bc02c4023808a 0x222c1c882e700b3) (w 0x1b6436686d70c46 0x1f8c3ee87ad0a96 0x114c00080230f32 0x260048003008a))) (q (q (w 0x8e006817f1019 0x114009801f031d 0x203200fc0090006 0x11c00687b908ea) (w 0x153c001804508a6 0x222c030401f803e 0x1b5c05985bf00b2 0x114c2a5808f0db2)) (q (w 0x43d687dd0b82 0xc02280010fc6 0x8a004c01f0012 0x242a78453008e) (w 0xe0228003003e 0xc022807d1001 0x22c41ad87f88013 0x27a406484370846))))))) (q (q (q (q (q (q (w 0x21643fd87b5054e 0x1b3c4228bd10d9a 0x188c22787f70a9e 0x1e7400485470db2) (w 0x7e00680450006 0x2002011c0db12e5 0x1fe200fc003003e 0x5f440987271172)) (q (w 0xc022801d0032 0xc0a023c8430056 0x1ed431984931702 0x210c36786990ff6) (w 0x1142a186cd11a2 0x1fe400680030fee 0x11c03680a70f1e 0x1b340058699108a))) (q (q (w 0x20042a184070d9e 0x7c00187f70012 0xc0228569001a 0x1fa2001c0031002) (w 0x20c4724009801a 0x1b3c42282a713d2 0x151c36c8623089e 0x188c15380c9006a)) (q (w 0x151c36688590db2 0x1a45d8400b806a 0x38409a87290e1a 0x2c3cf802b019e) (w 0x202c2a386d90b7e 0x203400680090006 0x4943ea4009801a 0xa40a280b30e86)))) (q (q (q (w 0x6a2005c0ef002e 0x3d454181c7016a 0x14c3f580d70926 0x2dac17981e70e4a) (w 0x1ec4005828f0116 0x188c00187f50b06 0x1b3c34c86d90b7e 0x1faa005c0090a8a)) (q (w 0x2f405a85b30082 0x1b461c80211506 0x1b342df88d10016 0x1ec400485450db2) (w 0x211c21189e88017 0x1ec43f580890226 0x216446886990fda 0x1b64311844f0d9a))) (q (q (w 0x1514367884517a2 0x1e6c005854f0f36 0xb94032400b8012 0x1fc400184710016) (w 0x44112400b8fe6 0x17a42f885f9148a 0x1bbc34a82c9038e 0x1b3c34c86d90b7e)) (q (w 0x46004800b0a8e 0x124c008855b0085 0x188c2bb85bf0082 0x151c36688d10db2) (w 0x68c05580090016 0x20200fc00b0366 0xa9c34380111776 0x16fc24980fd0082))))) (q (q (q (q (w 0x1564366885911a2 0x1b3c422854f17a2 0x151c36c8623089e 0x1ef400740118012) (w 0x1b340088a2b1022 0x1b5c49686d90c46 0x21142a78bd10ab2 0x2400585470d9e)) (q (w 0x4c019400f803e 0x1c2388143007e 0xd4c33e8a828023 0x5d419b8c230146) (w 0x1b5c49686cd1086 0x24249800b0a8e 0xc3c5ee871e8027 0x131c5d4872c803f))) (q (q (w 0x2241ad80128043 0x153c36788450d32 0x210c42c8021003e 0x2c00485470d9a) (w 0x294437e83988027 0x2c2328ba900d6 0x7c29d84e0803f 0x1b3c009872b17ba)) (q (w 0x151c36688591086 0x8ea009c0090016 0xcdc611834d0146 0x124c044835b02ea) (w 0x1a6436c85bf08e2 0x1b3442186cf108a 0x2c2a386d7125a 0x1e8c3ca854f0012)))) (q (q (q (w 0x3c001801301c2 0x4c070800f0f42 0x3bc00780110006 0xba007c00b0006) (w 0x43c10f401f835e 0x118455d86190b6a 0x119406f82cf0dda 0x79c00e801f0e66)) (q (w 0x941f887a901a2 0xc415858300b6 0x2c2014c7cd103e 0x9c00c807b020e) (w 0xe2017c01d005a 0x3c411b80b312ce 0x1dc16282bd010e 0x1ccc0d7802f02fa))) (q (q (w 0x156400e82a70e0e 0x3c077802905ca 0xf43f1402f8016 0x3c0778029005e) (w 0xcdc01840298016 0x90402888171126 0x3c07780290f52 0x1672007c00b0006)) (q (w 0x18c4c689510046 0x16fc33281a30366 0x151436c86231152 0x29458a40238016) (w 0x18c343898d000a 0x1b3c42282a7167e 0x22a42df86650ab2 0x2f442a286d90c46)))))) (q (q (q (q (q (w 0x1b3c42280230a9e 0x2c004800f0a8a 0x2c0088002800b 0x137c0264023800a) (w 0x124c27081128053 0x1b642df805c805f 0x2114036878f014e 0x242a286cf0d32)) (q (w 0x1bf406640338016 0xcc22e842313ee 0xe601580e08067 0x2c6401c87a30065) (w 0x211400180130236 0x151436688590d9e 0x14011800b0a9e 0x16d45be4005801e))) (q (q (w 0x1ea439980df15fe 0xccc32081508027 0x5442183ff0a76 0xc42db85b50d32) (w 0x4d438980671266 0x16c2c480751056 0x1ccc23280df0026 0x3c00580090006)) (q (w 0x4e00287cd103e 0x18745a285a30c89 0xbb4231845d09be 0x2c35c89270702) (w 0x5615380090a9e 0x23e440b8a0307e5 0x2ccc474861d0166 0x6d45a986048047)))) (q (q (q (w 0x341e781310466 0x29140a786068063 0xb242f680a90b2e 0x30a447582a28067) (w 0x118455d8032807b 0x122019c0090016 0xc6403c8a930afe 0xcc2318bad076e)) (q (w 0xb2401e80a90b5a 0xc4389821b0046 0x160c01280d103ce 0x46c3e6881f0016) (w 0xc00980390f52 0x3c002806d0012 0x179463b8bec8047 0x16ec0a783210d32))) (q (q (w 0x2aec37085970b6e 0x962ec806d08c2 0x16dc07c80db0dc1 0x2eb426f83190d4a) (w 0xb3416485ed004a 0x153c3db82a7002a 0x2403680231056 0x1f3440f800f0016)) (q (w 0xc00980390f52 0x16843f1400f800a 0x4c01c87a9001e 0x160058003000a) (w 0x105c01d80270acd 0x297c481859f0512 0xbc1a9829b081e 0x2e04051834b069a))))) (q (q (q (q (w 0xcdc0ba835b1846 0x210c34c83df0926 0x24b4366885911a2 0x1b3c42280290dae) (w 0x2054004800b0a86 0x209c00d80070fc2 0x1440d87c90016 0xe9c267815a800b)) (q (w 0x1a6427e84930aee 0x1b3442c88d10d9e 0x142a286d50d86 0x1b6431187eb0013) (w 0x1fb43f487f30a8a 0x291461c400b801a 0xe9c50a804b0152 0x1ec427e84931662))) (q (q (w 0x234436786990fda 0xbc436a86c30d9a 0x1fcc2a286d90c46 0x14005821d0fd2) (w 0xa005c7eb001a 0x184a005c00b024e 0x143f487ed0f62 0x2e3f9800d0016)) (q (w 0x1b6c26788c30791 0x21642bb8009087e 0x1b64366862311a2 0xd40d981a30a8a) (w 0x44005800509fa 0x26055800b0006 0x17c470842300dd 0x113c04f82a7132e)))) (q (q (q (w 0x188c422884310b2 0x151c36c86cf0d9a 0x2c00287b9100e 0x21b2007c00d0012) (w 0x24002800f09a6 0x9dc09980ca801f 0x1e8c010899b0afa 0x153c0028003098e)) (q (w 0x1b0c2b9800b0012 0x1b3436a884310b2 0x462738545051e 0x6403980e900a5) (w 0x1ca416e8077005a 0x210c42c809f00aa 0x742a286cf0d9a 0x1ee4403879f0fb2))) (q (q (w 0x240058007000a 0x1e00680ef001e 0x1c2698b210021 0x1e0078009000a) (w 0x2fc00b804f015d 0x172008c00d0056 0x4414789e90846 0x17c02a87290266)) (q (w 0xc403879f013e 0x211436c85bf001e 0x145c36688591086 0x2c2a486cf0d32) (w 0x1400380090ab2 0x145c2b94007801a 0x1b3c00385590d32 0x3400280090a92)))))))) (q (q (q (q (w 0x29cc0a2809c8027 0x296414780130f46 0x1b3c34c8845000e 0x24002800f0a92) (w 0x230c04682d4800f 0x484081810103e2 0xcf42e686c3023e 0xec450086f90dea)) (q (w 0x1440b84fd1212 0x119440687cd103e 0x1ccc06f8057059e 0x1f8c077801d003e) (w 0x1c001882b0002 0xba2000c00d0016 0xbac300862309ae 0xcdc22e86ab034e))) (q (q (w 0x13f4249803717c6 0x229440687cd103e 0x1402b8001043a 0x340058003000e) (w 0x5a000c007102e 0x26e414786f10996 0x4269854f0fae 0x34003880d000a)) (q (w 0xd4c2ba8a588013 0x117442286bd0dea 0x1a8c46886a70276 0x124c5f1818d0012) (w 0x207c00584fd0316 0x4269854f0f9a 0x340038005101a 0x260778007102e)))) (q (q (w 0xa9c3d488750021 0x119452c8733051e 0x11c427e82f5159a 0x4269800b0006) (w 0x140048007101a 0x38817001a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4138 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1169 85),(R (R Z2194 u44 44) u59 59),Z3560⟩,⟨(R (R Z298 u69 69) u78 78),(R u21 Z1452 21),Z2466,Z3756⟩,⟨(R u14 Z621 14),Z1655,Z2813,Z3901⟩,⟨(R Z985 u115 115),(R u101 Z1936 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4039⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4157 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1202,(R u14 Z2336 14),Z3618⟩,⟨Z405,Z1513,(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R Z749 u16 16),(R u36 Z1728 36),(R (R Z2885 u52 52) u64 64),Z3968⟩,⟨Z1037,Z1983,Z3328,(R Z4072 u115 115)⟩⟩,⟨⟨(R u1 Z91 1),Z1226,Z2366,Z3661⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1550 u78 78),(R (R (R Z2698 u100 100) u115 115) u124 124),Z3828⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩,⟨(R u85 Z1069 85),Z2031,Z3445,Z4091⟩⟩,⟨⟨(R u12 Z152 12),Z1326,(R u63 Z2398 63),Z3708⟩,⟨(R u12 Z521 12),(R u91 Z1591 91),Z2771,Z3874⟩,⟨Z925,(R u101 Z1896 101),(R (R Z3181 u58 58) u64 64),Z4019⟩,⟨(R u85 Z1110 85),Z2135,Z3509,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4143,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,Z2276,Z3568⟩,⟨Z334,(R u85 Z1475 85),Z2483,Z3761⟩,⟨Z657,Z1659,(R u63 Z2824 63),(R Z3908 u107 107)⟩,⟨Z1001,(R u101 Z1940 101),Z3310,(R Z4043 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1213,(R u14 Z2342 14),Z3635⟩,⟨(R u1 Z421 1),(R u14 Z1517 14),(R (R Z2589 u113 113) u122 122),Z3791⟩,⟨Z773,Z1755,Z2906,Z3973⟩,⟨Z1041,(R u101 Z2000 101),Z3339,(R Z4076 u124 124)⟩⟩,⟨⟨(R u1 Z103 1),Z1230,Z2382,Z3668⟩,⟨(R u14 Z476 14),(R u63 Z1557 63),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨Z896,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4000⟩,⟨(R u21 Z1078 21),Z2047,Z3456,Z4095⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1337 u89 89) u122 122),Z2404,Z3715⟩,⟨(R u91 Z550 91),(R (R Z1627 u16 16) u28 28),Z2790,Z3878⟩,⟨Z932,Z1905,(R (R Z3205 u122 122) u125 125),(R Z4024 u107 107)⟩,⟨(R u21 Z1130 21),(R Z2142 u58 58),Z3517,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1193,(R u37 Z2287 37),Z3610⟩,⟨(R Z352 u69 69),Z1501,Z2487,Z3765⟩,⟨(R u14 Z690 14),(R u37 (R u1 Z1678 1) 37),Z2859,Z3913⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),Z3317,(R Z4047 u124 124)⟩⟩,⟨⟨(R u65 Z64 65),Z1217,Z2346,Z3644⟩,⟨(R (R Z455 u89 89) u105 105),Z1527,Z2606,Z3817⟩,⟨Z812,(R Z1762 u100 100),Z2910,Z3977⟩,⟨(R u21 Z1057 21),Z2019,Z3425,(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u27 27),Z2387,Z3680⟩,⟨Z505,(R u63 Z1569 63),Z2753,Z3860⟩,⟨Z901,(R u37 Z1873 37),(R u57 Z3111 57),Z4007⟩,⟨(R u21 Z1083 21),(R Z2060 u100 100),Z3491,Z4099⟩⟩,⟨⟨Z179,(R u91 (R Z1388 u89 89) 91),Z2435,Z3721⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2796,Z3882⟩,⟨Z946,(R u37 Z1909 37),(R Z3210 u122 122),Z4028⟩,⟨(R u21 Z1141 21),(R (R Z2167 u105 105) u122 122),Z3524,(R Z4129 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4152 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1197,Z2330,Z3614⟩,⟨(R Z378 u16 16),Z1507,Z2547,Z3776⟩,⟨(R (R u14 Z697 14) u16 16),(R u36 Z1724 36),Z2875,Z3963⟩,⟨Z1030,(R u37 Z1970 37),Z3322,Z4068⟩⟩,⟨⟨(R u65 Z71 65),Z1222,Z2350,Z3654⟩,⟨(R u12 Z463 12),Z1539,(R (R Z2618 u52 52) u59 59),Z3824⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R u57 Z2925 57),Z3984⟩,⟨(R u85 Z1062 85),Z2025,Z3434,Z4087⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1310 u28 28) u58 58),Z2391,Z3691⟩,⟨(R u12 Z513 12),Z1582,Z2767,Z3864⟩,⟨Z920,(R u101 Z1891 101),Z3158,(R Z4011 u124 124)⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),Z3501,Z4116⟩⟩,⟨⟨(R u14 Z262 14),Z1431,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3742⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1643,Z2803,Z3886⟩,⟨(R u91 Z967 91),Z1931,(R u63 Z3231 63),Z4032⟩,⟨Z1154,Z2185,Z3546,(R Z4134 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4139,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3563⟩,⟨Z300,(R u21 Z1456 21),Z2467,Z3758⟩,⟨(R u14 Z622 14),Z1656,(R u63 Z2814 63),Z3903⟩,⟨Z989,(R u101 Z1937 101),Z3304,(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1203,(R u14 Z2339 14),Z3619⟩,⟨Z406,(R u14 Z1514 14),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨Z751,Z1729,Z2886,Z3970⟩,⟨Z1038,(R u101 Z1986 101),Z3331,Z4073⟩⟩,⟨⟨(R u1 Z92 1),Z1227,Z2367,Z3663⟩,⟨(R u12 Z473 12),(R Z1551 u78 78),Z2700,Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1819 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3996⟩,⟨(R u85 Z1073 85),Z2035,Z3447,Z4092⟩⟩,⟨⟨(R u12 Z155 12),Z1328,(R u63 Z2399 63),Z3710⟩,⟨Z525,(R u91 Z1596 91),Z2776,Z3875⟩,⟨Z927,(R u101 Z1898 101),(R Z3182 u64 64),Z4020⟩,⟨(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),Z3510,(R Z4121 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1189,(R u37 Z2278 37),Z3569⟩,⟨Z335,(R u85 Z1481 85),Z2484,Z3762⟩,⟨Z660,(R u37 (R u1 Z1666 1) 37),Z2829,Z3909⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1941 101),(R (R Z3312 u124 124) u127 127),Z4044⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4165 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1214,Z2343,Z3639⟩,⟨(R u65 Z434 65),Z1518,(R (R Z2591 u113 113) u122 122),Z3792⟩,⟨Z774,Z1756,Z2907,(R Z3974 u115 115)⟩,⟨(R u21 Z1044 21),Z2011,Z3341,Z4077⟩⟩,⟨⟨(R u1 Z104 1),Z1232,Z2383,Z3670⟩,⟨(R u14 Z477 14),Z1561,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨Z897,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4002⟩,⟨(R u21 Z1080 21),Z2051,Z3458,Z4096⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1338 u89 89) u122 122),Z2412,Z3716⟩,⟨(R u91 Z555 91),(R (R Z1628 u28 28) u64 64),Z2791,Z3879⟩,⟨Z934,(R u37 Z1906 37),(R (R Z3206 u122 122) u125 125),Z4025⟩,⟨(R u21 Z1131 21),(R (R Z2143 u44 44) u58 58),Z3519,(R (R Z4126 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4149 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1194,Z2299,Z3611⟩,⟨Z353,(R u14 Z1503 14),(R u57 Z2490 57),Z3773⟩,⟨(R (R u14 Z692 14) u16 16),(R u101 (R u65 Z1692 65) 101),Z2862,(R Z3915 u124 124)⟩,⟨Z1016,(R u37 Z1960 37),Z3318,Z4048⟩⟩,⟨⟨(R u65 Z67 65),Z1218,(R u14 Z2347 14),Z3649⟩,⟨Z459,Z1530,Z2613,Z3820⟩,⟨Z813,(R u36 Z1770 36),Z2911,(R Z3978 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),Z3427,(R Z4084 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),Z1288,(R u63 Z2388 63),Z3684⟩,⟨(R (R Z506 u76 76) u78 78),(R u63 Z1573 63),Z2764,Z3861⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z4008⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),Z3495,Z4100⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u91 Z1421 91),Z2437,Z3722⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2797,Z3883⟩,⟨(R Z957 u27 27),(R u37 Z1910 37),(R u63 Z3225 63),Z4029⟩,⟨(R u21 Z1142 21),(R (R Z2168 u105 105) u122 122),Z3525,(R (R Z4130 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4154,Z35,Z35⟩,Z1199,Z2332,Z3615⟩,⟨(R Z379 u16 16),(R u14 Z1510 14),Z2551,Z3778⟩,⟨Z724,(R u36 Z1725 36),(R (R Z2880 u52 52) u64 64),Z3964⟩,⟨Z1031,(R u37 Z1971 37),Z3323,(R Z4069 u107 107)⟩⟩,⟨⟨Z88,Z1223,Z2356,Z3656⟩,⟨(R u14 Z465 14),Z1541,(R (R Z2619 u52 52) u59 59),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R u57 Z2926 57),Z3988⟩,⟨(R u85 Z1064 85),(R u36 Z2028 36),Z3436,Z4088⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1311 u28 28) u58 58),(R u63 Z2392 63),Z3694⟩,⟨(R u12 Z516 12),(R u91 Z1584 91),Z2768,Z3866⟩,⟨Z922,(R u101 Z1892 101),Z3166,(R Z4012 u124 124)⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),Z3503,(R Z4117 u115 115)⟩⟩,⟨⟨Z286,(R (R Z1446 u76 76) u124 124),(R (R Z2459 u16 16) u64 64),Z3746⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1646,Z2806,Z3897⟩,⟨Z968,(R u101 Z1932 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4035⟩,⟨(R u85 Z1157 85),Z2188,Z3551,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4141 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1180,(R (R (R (R Z2273 u76 76) u100 100) u107 107) u124 124),Z3564⟩,⟨(R Z326 u5 5),(R u21 Z1458 21),Z2479,Z3759⟩,⟨(R Z644 u5 5),Z1657,(R u63 Z2815 63),Z3905⟩,⟨Z990,(R u101 Z1938 101),Z3305,Z4041⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4159,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1205,Z2340,Z3620⟩,⟨(R u1 Z408 1),Z1515,(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨Z755,Z1732,Z2898,(R Z3971 u107 107)⟩,⟨Z1039,(R u101 Z1987 101),Z3333,Z4074⟩⟩,⟨⟨(R u1 Z99 1),Z1228,Z2369,Z3665⟩,⟨(R u12 Z474 12),Z1553,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z883,(R u36 Z1822 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3997 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2045,Z3452,Z4093⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1331,(R u63 Z2401 63),Z3712⟩,⟨Z530,Z1606,Z2777,Z3876⟩,⟨Z929,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z4021⟩,⟨(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),Z3512,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4145 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1190,(R u37 Z2281 37),Z3570⟩,⟨Z346,(R (R Z1496 u89 89) u125 125),Z2485,Z3763⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),Z2842,Z3910⟩,⟨(R (R Z1013 u28 28) u52 52),Z1957,(R (R Z3313 u124 124) u127 127),Z4045⟩⟩,⟨⟨(R u65 Z62 65),Z1215,(R u14 Z2344 14),Z3641⟩,⟨(R u65 Z437 65),(R u14 Z1519 14),(R (R Z2592 u113 113) u122 122),Z3810⟩,⟨Z775,Z1758,Z2908,Z3975⟩,⟨(R u21 Z1046 21),(R u36 Z2016 36),Z3388,Z4081⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),(R u63 Z2385 63),Z3672⟩,⟨(R u14 Z478 14),(R u63 Z1562 63),(R u101 (R u85 Z2736 85) 101),Z3858⟩,⟨Z898,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4003 u115 115)⟩,⟨(R u21 Z1081 21),Z2052,Z3467,(R Z4097 u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1339 u89 89) u122 122),Z2417,Z3718⟩,⟨(R (R Z560 u76 76) u107 107),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2793,Z3880⟩,⟨Z936,(R u37 Z1907 37),(R (R Z3207 u122 122) u125 125),Z4026⟩,⟨(R u21 Z1133 21),(R (R Z2164 u105 105) u122 122),Z3521,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1195,(R (R Z2325 u105 105) u125 125),Z3612⟩,⟨Z366,Z1504,Z2511,Z3774⟩,⟨(R (R u14 Z693 14) u16 16),Z1712,Z2863,Z3916⟩,⟨Z1020,(R u37 Z1961 37),Z3319,Z4065⟩⟩,⟨⟨(R u65 Z68 65),Z1219,(R u14 Z2348 14),Z3652⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,(R (R Z2615 u52 52) u59 59),Z3821⟩,⟨Z823,(R u36 Z1771 36),(R u57 Z2923 57),Z3979⟩,⟨(R u85 Z1060 85),(R u36 Z2023 36),Z3432,Z4085⟩⟩,⟨⟨(R u65 Z126 65),Z1293,Z2389,Z3689⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1574 u27 27),Z2765,Z3862⟩,⟨Z906,(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),Z4009⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),Z3496,(R Z4114 u107 107)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u91 Z1422 91),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1633,Z2798,Z3884⟩,⟨(R Z960 u27 27),(R u37 Z1911 37),(R u63 Z3226 63),Z4030⟩,⟨(R u21 Z1143 21),(R Z2169 u122 122),Z3543,(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4155,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1200,(R u14 Z2333 14),Z3616⟩,⟨Z403,Z1511,Z2560,Z3780⟩,⟨Z743,(R u36 Z1726 36),(R (R Z2881 u52 52) u64 64),Z3966⟩,⟨Z1033,(R u37 Z1972 37),Z3325,Z4070⟩⟩,⟨⟨(R u1 Z89 1),Z1224,Z2358,Z3658⟩,⟨(R u14 (R u12 Z470 12) 14),Z1544,Z2686,Z3826⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u57 Z2927 57),Z3989⟩,⟨(R u85 Z1066 85),(R u36 Z2029 36),Z3437,(R Z4089 u115 115)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1312 u28 28) u58 58),(R u63 Z2394 63),Z3697⟩,⟨(R u12 Z517 12),(R u91 Z1585 91),Z2769,Z3868⟩,⟨Z923,(R u101 Z1894 101),(R (R Z3179 u58 58) u64 64),Z4014⟩,⟨(R u85 Z1108 85),Z2086,Z3505,Z4118⟩⟩,⟨⟨Z289,Z1447,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3752⟩,⟨Z618,Z1653,(R u63 Z2811 63),Z3899⟩,⟨(R u91 Z970 91),(R u101 Z1934 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4036⟩,⟨(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3557,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R (R (R (R Z2274 u76 76) u100 100) u107 107) u124 124),Z3566⟩,⟨Z331,(R u21 Z1461 21),Z2480,Z3760⟩,⟨Z656,Z1658,(R u63 Z2823 63),Z3907⟩,⟨Z992,(R u101 Z1939 101),Z3306,Z4042⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1206,Z2341,Z3632⟩,⟨(R u1 Z417 1),(R u14 Z1516 14),(R (R Z2588 u113 113) u122 122),Z3789⟩,⟨Z772,Z1737,Z2903,Z3972⟩,⟨Z1040,(R u101 Z1988 101),Z3337,Z4075⟩⟩,⟨⟨(R u1 Z102 1),Z1229,Z2372,Z3666⟩,⟨(R u12 Z475 12),Z1556,(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z894,(R u36 Z1825 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3998 u107 107)⟩,⟨(R u21 Z1077 21),Z2046,Z3454,Z4094⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1336 u89 89) u122 122),(R u63 Z2402 63),Z3713⟩,⟨(R Z538 u27 27),Z1608,Z2778,Z3877⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),Z3204,Z4023⟩,⟨Z1129,(R (R Z2141 u44 44) u58 58),Z3515,(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,(R u37 Z2284 37),Z3608⟩,⟨(R Z349 u69 69),Z1500,Z2486,Z3764⟩,⟨(R u14 Z688 14),(R u37 (R u1 Z1677 1) 37),(R (R Z2858 u115 115) u127 127),(R Z3911 u115 115)⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,(R (R Z3315 u124 124) u127 127),Z4046⟩⟩,⟨⟨(R u65 Z63 65),Z1216,(R u14 Z2345 14),Z3642⟩,⟨(R u65 Z443 65),(R u14 Z1520 14),(R Z2593 u122 122),Z3816⟩,⟨Z811,(R Z1761 u100 100),Z2909,Z3976⟩,⟨(R u21 Z1052 21),(R u36 Z2017 36),Z3399,Z4082⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),Z2386,Z3677⟩,⟨Z495,(R u63 Z1563 63),(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨Z899,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u63 (R u57 Z3106 57) 63),(R Z4004 u115 115)⟩,⟨(R u21 Z1082 21),Z2057,Z3488,(R Z4098 u124 124)⟩⟩,⟨⟨Z173,(R Z1340 u122 122),(R (R Z2434 u107 107) u127 127),Z3719⟩,⟨(R u12 Z567 12),(R (R Z1630 u16 16) u64 64),Z2794,Z3881⟩,⟨Z943,(R u37 Z1908 37),(R (R Z3209 u122 122) u125 125),(R Z4027 u115 115)⟩,⟨(R u21 Z1140 21),(R (R Z2166 u105 105) u122 122),Z3522,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4151 u115 115) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,Z2329,Z3613⟩,⟨(R Z377 u16 16),(R u14 Z1506 14),Z2541,Z3775⟩,⟨(R (R u14 Z694 14) u16 16),(R u36 Z1723 36),Z2869,Z3962⟩,⟨Z1028,(R u37 Z1969 37),Z3321,Z4066⟩⟩,⟨⟨(R u65 Z69 65),Z1221,(R u14 Z2349 14),Z3653⟩,⟨(R u12 Z462 12),Z1537,(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R (R Z826 u76 76) u78 78),(R u36 Z1773 36),(R u57 Z2924 57),Z3982⟩,⟨(R u85 Z1061 85),(R u36 Z2024 36),Z3433,Z4086⟩⟩,⟨⟨Z141,Z1296,(R u63 Z2390 63),Z3690⟩,⟨Z512,(R u91 Z1580 91),Z2766,Z3863⟩,⟨Z908,(R u101 Z1890 101),(R u63 (R u57 Z3118 57) 63),Z4010⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),Z3500,Z4115⟩⟩,⟨⟨Z247,(R u91 Z1425 91),(R (R Z2457 u16 16) u44 44),Z3735⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1635,Z2802,Z3885⟩,⟨(R Z962 u27 27),(R u37 Z1913 37),(R u63 Z3227 63),(R Z4031 u124 124)⟩,⟨(R u21 Z1144 21),Z2181,Z3545,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4156 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1201,Z2335,Z3617⟩,⟨Z404,(R u14 Z1512 14),(R (R Z2562 u52 52) u58 58),Z3782⟩,⟨(R Z747 u16 16),(R u36 Z1727 36),(R (R Z2884 u52 52) u64 64),Z3967⟩,⟨Z1036,(R u37 Z1974 37),Z3327,Z4071⟩⟩,⟨⟨(R u1 Z90 1),Z1225,Z2361,Z3660⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1547 u78 78),(R (R (R Z2697 u100 100) u115 115) u124 124),Z3827⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u57 Z2928 57),Z3991⟩,⟨(R u85 Z1068 85),(R u36 Z2030 36),Z3439,(R Z4090 u115 115)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1314 u28 28) u58 58),Z2395,Z3707⟩,⟨(R u12 Z519 12),Z1587,Z2770,Z3873⟩,⟨Z924,(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64),Z4017⟩,⟨(R u85 Z1109 85),Z2117,Z3508,Z4119⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u21 Z1449 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3755⟩,⟨(R u14 Z619 14),Z1654,Z2812,Z3900⟩,⟨(R u91 Z979 91),(R u101 Z1935 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4037⟩,⟨(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),Z3559,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
