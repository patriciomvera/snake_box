import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2676070 : Store4 := (node (node (node (node (node (lf 57349) (lf 99517413499013) (lf 8781650092566125265038) (lf 3359063)) (node (lf 112710479126669) (lf 11879702695) (lf 6376054863) (lf 125353990062096)) (node (lf 84022336846697872777953286) (lf 12819325083) (lf 15906676941) (lf 15301640227)) (node (lf 8191210140627843104918) (lf 680003) (lf 3375385) (lf 14362173526))) (node (node (lf 4630585349) (lf 127005338443943) (lf 1008921229322190992) (lf 3539297)) (node (lf 6493974569610265067656) (lf 106114751783081) (lf 193520556818464) (lf 125354526933016)) (node (lf 18143619768341) (lf 106115557187765) (lf 140753327751344) (lf 126455112319016)) (node (lf 35736342732825) (lf 5839052807) (lf 3162407) (lf 16644923512))) (node (node (lf 2617434119) (lf 10994736881380318609442) (lf 1540282755446358038) (lf 3252619)) (node (lf 29139004497941) (lf 3691421747) (lf 6778560549) (lf 126454307012636)) (node (lf 10404369013426501156891) (lf 35738356146207) (lf 25636487262) (lf 12214362166)) (node (lf 106113677910169) (lf 1794253) (lf 3506485) (lf 106113677910169))) (node (node (lf 22541666230281) (lf 12685025453) (lf 14967087323) (lf 3383707)) (node (lf 702645114753925252) (lf 1499191) (lf 991335) (lf 15771877406)) (node (lf 121506572230805) (lf 864796144299327662) (lf 3293443) (lf 15772155968)) (node (lf 303139) (lf 15906611405) (lf 3547567) (lf 303139)))) (node (node (node (lf 1106053) (lf 8412490009117514285188) (lf 6510223437) (lf 3490135)) (node (lf 87420906365063) (lf 16040452263) (lf 123710025195735) (lf 85772107743256)) (node (lf 118207768879251) (lf 4362575931) (lf 1957999) (lf 1925155)) (node (lf 1318945) (lf 1613893) (lf 3522841) (lf 126458870415456))) (node (node (lf 4630814725) (lf 8486285992611741450374) (lf 6107619411) (lf 3342691)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 123709890961617) (lf 136349643374616)) (node (lf 1261021641035644936) (lf 106115557138589) (lf 2040023) (lf 100067638165556)) (node (lf 53330676293661) (lf 1035945575865442498) (lf 3162411) (lf 53330676293661))) (node (node (lf 10134560903) (lf 1532079) (lf 136904298930391) (lf 3449251)) (node (lf 3556974613) (lf 3691405331) (lf 15369535652) (lf 10603487262)) (node (lf 120407194837147) (lf 4228341791) (lf 210014103650366) (lf 125356540198966)) (node (lf 123708011454623) (lf 1925327) (lf 3424567) (lf 123708011454623))) (node (node (lf 92918464454791) (lf 12684992653) (lf 123709890977949) (lf 3539327)) (node (lf 17044108140551) (lf 1396149973036711958) (lf 8120999977) (lf 12080021539)) (node (lf 8117414157133615890572) (lf 1441187619047702560) (lf 3449251) (lf 15033172035)) (node (lf 1351843) (lf 5436465223) (lf 3490121) (lf 1351843)))) (node (node (node (lf 1335431) (lf 56628540153895) (lf 12396644407632502292496) (lf 3211615)) (node (lf 96217938911367) (lf 8781505959783715618958) (lf 123710025097375) (lf 92369177608216)) (node (lf 100615582834823) (lf 35738221977629) (lf 16040911055) (lf 98967321215016)) (node (lf 53328528793629) (lf 6778626117) (lf 3490077) (lf 126459138850916))) (node (node (lf 13221568645) (lf 97318121824393) (lf 22817685524) (lf 3211631)) (node (lf 82814444134824463330082835) (lf 11879686313) (lf 9445746397716005191840) (lf 92369446043676)) (node (lf 119307280490633) (lf 851282596235411612) (lf 1761463) (lf 117659824472116)) (node (lf 53330676293649) (lf 4765294601) (lf 3326251) (lf 53330676293649))) (node (node (lf 13355835527) (lf 1053944579064430754) (lf 136354476007638) (lf 3219847)) (node (lf 83417800140907063963435012) (lf 1387141674136125460) (lf 7449927751) (lf 100066161770526)) (node (lf 1286173) (lf 96111964126363120197550110) (lf 17248821441) (lf 136351656640566)) (node (lf 106113677893777) (lf 5436448837) (lf 3178813) (lf 106113677893777))) (node (node (lf 92919001325701) (lf 3288719399) (lf 6510338139) (lf 9663963152)) (node (lf 47830433718279) (lf 12819292327) (lf 909419) (lf 12885426211)) (node (lf 34636831121431) (lf 869299194305052832) (lf 3244301) (lf 15435874371)) (node (lf 29139809902597) (lf 7449731143) (lf 3293515) (lf 29139809902597)))) (node (node (node (lf 873787397950718084) (lf 56628540137479) (lf 15101206733) (lf 3408225)) (node (lf 1187857) (lf 35737416605737) (lf 1843297) (lf 10201096216)) (node (lf 118208171532435) (lf 4094074925) (lf 140753462198448) (lf 13087604776)) (node (lf 35736342749201) (lf 125357547602052) (lf 3178789) (lf 15435915366))) (node (node (lf 13221798021) (lf 92919873962120) (lf 52232641470487) (lf 3482023)) (node (lf 29138736029715) (lf 106114751733905) (lf 6913040483) (lf 13087506460)) (node (lf 972865490711134344) (lf 4362592315) (lf 3113068) (lf 12080472116)) (node (lf 88521357631633) (lf 745549) (lf 3309873) (lf 88521357631633))) (node (node (lf 22541666164743) (lf 4094009381) (lf 1794139) (lf 3441021)) (node (lf 86321931657349) (lf 103366241058964) (lf 130857387475110) (lf 123155906297886)) (node (lf 10478020867438799962132) (lf 106115691372703) (lf 3195139) (lf 123158187999296)) (node (lf 123705863905425) (lf 14832771277) (lf 3408193) (lf 123705863905425))) (node (node (lf 756688309476966532) (lf 7449468967) (lf 6510338079) (lf 100065222246416)) (node (lf 30238650327047) (lf 4094124083) (lf 1941613) (lf 14362001443)) (node (lf 87421577519247) (lf 1153027620231053472) (lf 3326229) (lf 16644595832)) (node (lf 125905692598437) (lf 14027448463) (lf 3391829) (lf 125905692598437))))) (node (node (node (node (lf 155655) (lf 125906229502117) (lf 1712209) (lf 3408215)) (node (lf 918828891648401540) (lf 12819243183) (lf 6376054815) (lf 126453501706256)) (node (lf 84023517438318590189256710) (lf 104466222637210) (lf 15906676909) (lf 15302156388)) (node (lf 8191210140627843104910) (lf 811075) (lf 3408153) (lf 15772336214))) (node (node (lf 4630618117) (lf 100616656707719) (lf 712787) (lf 3195235)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 1585320401457250336) (lf 126454038577176)) (node (lf 18143619751945) (lf 106115557187741) (lf 679987) (lf 11275165736)) (node (lf 53328528777241) (lf 127008023109831) (lf 3211559) (lf 53328528777241))) (node (node (lf 4764917767) (lf 1433773) (lf 1540278906820018198) (lf 3375481)) (node (lf 1946361877) (lf 3959857203) (lf 15839568068) (lf 10469859356)) (node (lf 10404369013426366930962) (lf 4362592303) (lf 25636487230) (lf 13087719478)) (node (lf 123705863954585) (lf 1925325) (lf 3522869) (lf 123705863954585))) (node (node (lf 1677860873) (lf 15906250925) (lf 14832853147) (lf 3408255)) (node (lf 1237015) (lf 34638307680295) (lf 8121016361) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 1581121) (lf 3326211) (lf 136352327729216)) (node (lf 319523) (lf 14832738445) (lf 3375433) (lf 319523)))) (node (node (node (lf 1335429) (lf 1368103) (lf 5436448785) (lf 3539287)) (node (lf 113809185431687) (lf 12819226767) (lf 123710025195679) (lf 86871619387416)) (node (lf 87421443301511) (lf 4094124085) (lf 7449927759) (lf 1925283)) (node (lf 18144022470681) (lf 630853) (lf 3162395) (lf 15033262176))) (node (node (lf 9463472261) (lf 8486322024707295297670) (lf 5839151123) (lf 3178861)) (node (lf 1543675923) (lf 11879702673) (lf 141302345474257) (lf 86871887822876)) (node (lf 1261025489527685128) (lf 106115557073053) (lf 2039991) (lf 105565196386356)) (node (lf 35736342700049) (lf 963883583311200390) (lf 3195179) (lf 35736342700049))) (node (node (lf 11208302727) (lf 1925295) (lf 123709622509721) (lf 3506553)) (node (lf 1946329093) (lf 1482805) (lf 129757741613220) (lf 10940039198)) (node (lf 120409073885339) (lf 4228309039) (lf 17249018081) (lf 126456051843126)) (node (lf 88521223381137) (lf 1794243) (lf 3506487) (lf 88521223381137))) (node (node (lf 92919001325703) (lf 15906349229) (lf 123709890863261) (lf 83572547584016)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 827433) (lf 12080930868)) (node (lf 1302559) (lf 1441187619047604256) (lf 3514795) (lf 15033983072)) (node (lf 1368227) (lf 6376005711) (lf 3162443) (lf 1368227)))) (node (node (node (lf 1597575) (lf 56627600613383) (lf 15101206735) (lf 3293535)) (node (lf 113810124955783) (lf 1450033) (lf 122610245099679) (lf 98966247473176)) (node (lf 118207768879239) (lf 4362575925) (lf 16040911023) (lf 100066832859176)) (node (lf 18144022437905) (lf 6778560517) (lf 3490079) (lf 15301697636))) (node (node (lf 13221601413) (lf 97318121808009) (lf 186922480205844) (lf 3244399)) (node (lf 10134659219) (lf 106114751766673) (lf 9445746397716005126304) (lf 98966515908636)) (node (lf 720660063086346376) (lf 1564735) (lf 2039929) (lf 123157382692916)) (node (lf 87046200935750735069642768) (lf 663623) (lf 3440943) (lf 87046200935750735069642768))) (node (node (lf 13355901063) (lf 3288703013) (lf 123159866687640) (lf 3375485)) (node (lf 86321931657363) (lf 1387137825643986964) (lf 7449927719) (lf 105563719991326)) (node (lf 33537319477275) (lf 106115691405495) (lf 141303889002688) (lf 12885450816)) (node (lf 123705863938193) (lf 7315529805) (lf 3211583) (lf 123705863938193))) (node (node (lf 92919001391241) (lf 4228259887) (lf 6510338135) (lf 10939924496)) (node (lf 47832447000599) (lf 12282290327) (lf 876643) (lf 12886237248)) (node (lf 52229017165847) (lf 1153027620231151792) (lf 3490067) (lf 15436636262)) (node (lf 55528894275589) (lf 7449862223) (lf 3342667) (lf 55528894275589)))) (node (node (node (lf 1089541) (lf 88859811084653856798556166) (lf 123709085556881) (lf 3440993)) (node (lf 26940249612297) (lf 35737416605713) (lf 53332689952801) (lf 13087473688)) (node (lf 100615985488007) (lf 4094074909) (lf 130857723101360) (lf 117659019165736)) (node (lf 53328528793617) (lf 1630279) (lf 3195173) (lf 15772467302))) (node (node (lf 1105927) (lf 96768366002312) (lf 47834326425623) (lf 3359091)) (node (lf 1677893651) (lf 12953460905) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 972865490711117960) (lf 35738356211759) (lf 25502253116) (lf 15772057652)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 3375413) (lf 106113677910173))) (node (node (lf 1677795335) (lf 7315234853) (lf 6376087635) (lf 3506557)) (node (lf 99516339658901) (lf 12617949348) (lf 8121016421) (lf 125354929586206)) (node (lf 10478020865789331144716) (lf 106115691307167) (lf 3227907) (lf 125357211287616)) (node (lf 123708011454617) (lf 15906513101) (lf 3440961) (lf 123708011454617))) (node (node (lf 9887797121270329483268) (lf 7449600047) (lf 6376087639) (lf 13087408144)) (node (lf 47830836371463) (lf 11584834534455804051482) (lf 7315693645) (lf 14362632278)) (node (lf 105014031999119) (lf 1153027620096835744) (lf 3211543) (lf 123159664394326)) (node (lf 99517145063557) (lf 14966972615) (lf 3424597) (lf 99517145063557))))) (node (node (node (node (lf 548871) (lf 125906229436549) (lf 6510223439) (lf 3424599)) (node (lf 918828892453707908) (lf 12819226791) (lf 6375989279) (lf 15771762704)) (node (lf 87421443301523) (lf 1548349) (lf 15906480301) (lf 15435874339)) (node (lf 8191210140627843072142) (lf 1614019) (lf 3424537) (lf 136353804124246))) (node (node (lf 2483200005) (lf 127005875314855) (lf 745555) (lf 3228003)) (node (lf 7674638256168252850316) (lf 11879702697) (lf 1585320401457250336) (lf 10201423896)) (node (lf 10330320810210796666888) (lf 103916399665309) (lf 203416228479026) (lf 15771959336)) (node (lf 35736342732817) (lf 118211393151111) (lf 3309863) (lf 35736342732817))) (node (node (lf 4765048839) (lf 1417379) (lf 1540282755446259734) (lf 3408249)) (node (lf 29138736029701) (lf 3557187603) (lf 15839568036) (lf 15771861020)) (node (lf 87421711769747) (lf 4362592287) (lf 25636356158) (lf 117659958689846)) (node (lf 106113677910161) (lf 1695939) (lf 3359031) (lf 106113677910161))) (node (node (lf 2751668233) (lf 12684992677) (lf 14967070875) (lf 3441023)) (node (lf 30238247673875) (lf 34638307680279) (lf 843817) (lf 11274616867)) (node (lf 8117414157133615939732) (lf 35738356260897) (lf 3350935) (lf 14362001475)) (node (lf 417827) (lf 15906480269) (lf 3408201) (lf 417827)))) (node (node (node (lf 1597573) (lf 30239724216359) (lf 53331750395921) (lf 3391835)) (node (lf 96217938927759) (lf 16040583343) (lf 123710025162959) (lf 10200834072)) (node (lf 100615985504407) (lf 4094124061) (lf 7449927727) (lf 16643981347)) (node (lf 18144022470673) (lf 827461) (lf 3195163) (lf 15772418144))) (node (node (lf 10000343173) (lf 1384489) (lf 22817685572) (lf 3309933)) (node (lf 1812111379) (lf 106114751766697) (lf 123709890896033) (lf 10469269532)) (node (lf 1261025489527668744) (lf 103915996946589) (lf 1892567) (lf 12080144436)) (node (lf 53328528744465) (lf 1035941177349128326) (lf 3244331) (lf 53328528744465))) (node (node (lf 13355786375) (lf 1532067) (lf 136903762043033) (lf 3539321)) (node (lf 3557007381) (lf 33538661834773) (lf 1892455) (lf 92369580261406)) (node (lf 102815008776339) (lf 4228309023) (lf 17249018049) (lf 12214689846)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 3522871) (lf 106113677893785))) (node (node (lf 84122371432581) (lf 15906218125) (lf 123160135155916) (lf 85771570872336)) (node (lf 47830836387863) (lf 1396149973036613654) (lf 991273) (lf 12214255651)) (node (lf 18144022454295) (lf 1441187618913386528) (lf 3547567) (lf 15301640259)) (node (lf 1351717) (lf 7449747535) (lf 3195211) (lf 1351717)))) (node (node (node (lf 1335443) (lf 30239724199943) (lf 123709085573265) (lf 3318163)) (node (lf 927837190414786694) (lf 35737416622121) (lf 122609976598687) (lf 100065759117336)) (node (lf 118209782161559) (lf 4362575917) (lf 1076488969238724782) (lf 105564391079976)) (node (lf 35736342749209) (lf 125907840311429) (lf 3244321) (lf 15772450916))) (node (node (lf 11074183301) (lf 792726454291169416) (lf 22817570836) (lf 3285391)) (node (lf 84672462880915) (lf 12953460909) (lf 9445746397715736690848) (lf 100066027552796)) (node (lf 7969714099905612644488) (lf 35738356244535) (lf 3080313) (lf 125356405981236)) (node (lf 87046201075363972919820304) (lf 663621) (lf 3178801) (lf 87046201075363972919820304))) (node (node (lf 7305658333200028598407) (lf 4094042157) (lf 136354006220952) (lf 3391869)) (node (lf 99516071190675) (lf 11363464594523139899412) (lf 6912794663) (lf 13087522846)) (node (lf 33537051025429) (lf 106115691405471) (lf 3162371) (lf 13087801408)) (node (lf 123708011454621) (lf 7315497029) (lf 3350935) (lf 123708011454621))) (node (node (lf 684626317392527492) (lf 7449485359) (lf 53332690001951) (lf 92368640737296)) (node (lf 47830836371475) (lf 104465886920854) (lf 1941739) (lf 1597475)) (node (lf 34636696870935) (lf 1153027620231151776) (lf 3178773) (lf 1925315)) (node (lf 88255274378863047984037892) (lf 14027448519) (lf 3178833) (lf 88255274378863047984037892)))) (node (node (node (lf 1409359877) (lf 100617059377319) (lf 14027432081) (lf 3490145)) (node (lf 44533509398537) (lf 35737416572945) (lf 193520556818512) (lf 117657945423896)) (node (lf 118208171532423) (lf 4094009373) (lf 1153052362329948336) (lf 123156577386536)) (node (lf 53330676293663) (lf 5839118407) (lf 3227941) (lf 136354877866086))) (node (node (lf 1543577607) (lf 96768365985928) (lf 52232641372183) (lf 3391859)) (node (lf 1946329107) (lf 11879653521) (lf 1876069) (lf 123155772080156)) (node (lf 32437673631771) (lf 35738356211743) (lf 3113020) (lf 136351522422836)) (node (lf 123705863954589) (lf 1695949) (lf 3391797) (lf 123705863954589))) (node (node (lf 22541666164741) (lf 7315365933) (lf 6376087579) (lf 3539325)) (node (lf 99516071190661) (lf 12617949332) (lf 843877) (lf 126454441230366)) (node (lf 10478020867438799912972) (lf 105015911309471) (lf 3252619) (lf 126456722931776)) (node (lf 123708011454609) (lf 15906480325) (lf 3506497) (lf 123708011454609))) (node (node (lf 86321394720901) (lf 7449468943) (lf 52232909938719) (lf 117657408552976)) (node (lf 47832447049751) (lf 12819341499) (lf 7315693613) (lf 15033172003)) (node (lf 7010483411371519295630) (lf 565315) (lf 3277079) (lf 125358687682646)) (node (lf 125906229469349) (lf 13893165199) (lf 3490133) (lf 125906229469349))))) (node (node (node (node (lf 9518817198302440767492) (lf 6641602578041397330052) (lf 53331750412305) (lf 3473751)) (node (lf 17043571204103) (lf 11745419407) (lf 105784551419033653416149022) (lf 136349106503696)) (node (lf 100615582834835) (lf 35738222026805) (lf 1067481769849749676) (lf 15436374118)) (node (lf 8191210140077751713934) (lf 1630403) (lf 3490073) (lf 125359358771296))) (node (node (lf 4630683653) (lf 127005338427527) (lf 679955) (lf 3309923)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 193520556703776) (lf 15771828248)) (node (lf 1261025489527685140) (lf 106115557138605) (lf 2040039) (lf 136350717116456)) (node (lf 53328528777233) (lf 127007486173319) (lf 3326247) (lf 53328528777233))) (node (node (lf 9597689991) (lf 1532077) (lf 999917878962077846) (lf 3424633)) (node (lf 1677893637) (lf 3959873587) (lf 129757741613220) (lf 136349911810076)) (node (lf 102815008792731) (lf 4228341815) (lf 210014103650366) (lf 123157516910646)) (node (lf 123705863954577) (lf 1794255) (lf 3408183) (lf 123705863954577))) (node (node (lf 84122371432583) (lf 15906218149) (lf 122060556427418) (lf 3506559)) (node (lf 47830433718291) (lf 1396149973036711974) (lf 991333) (lf 11275624488)) (node (lf 8117414157133615939724) (lf 1441187619047702576) (lf 3416479) (lf 14362894422)) (node (lf 811043) (lf 1695823) (lf 3457353) (lf 811043)))) (node (node (node (lf 1204359) (lf 30239321546759) (lf 6510223377) (lf 3490139)) (node (lf 113810124972175) (lf 16040452239) (lf 123710025162911) (lf 10939990040)) (node (lf 118208171548823) (lf 35738221977645) (lf 13503516619794991923246) (lf 16644333688)) (node (lf 35736342749213) (lf 565253) (lf 3244315) (lf 136354475212896))) (node (node (lf 11074084997) (lf 97318121824421) (lf 186922480205844) (lf 3342701)) (node (lf 1812127763) (lf 97318390276241) (lf 8302034753247350751392) (lf 10940022812)) (node (lf 119307280507017) (lf 864795044787617948) (lf 1892535) (lf 13087703092)) (node (lf 53330676293657) (lf 581701) (lf 3309867) (lf 53330676293657))) (node (node (lf 10134610055) (lf 1925307) (lf 136904298930329) (lf 3187075)) (node (lf 3556941829) (lf 1387141674136125476) (lf 6913024039) (lf 98966650126366)) (node (lf 981886983818403986) (lf 4228243487) (lf 141303956119745) (lf 15772074038)) (node (lf 123705863938201) (lf 1679437) (lf 3440955) (lf 123705863938201))) (node (node (lf 92918464454789) (lf 8707709976289488437388) (lf 1826911) (lf 86871082516496)) (node (lf 30238247673863) (lf 11437260579116744491030) (lf 893035) (lf 12215148598)) (node (lf 34636831121435) (lf 106115557105825) (lf 3383707) (lf 15302418532)) (node (lf 29140078370853) (lf 6375989319) (lf 3244363) (lf 29140078370853)))) (node (node (node (lf 1597587) (lf 56628540203047) (lf 14027448465) (lf 3375457)) (node (lf 927837191354310790) (lf 35737416622097) (lf 1008928926708973774) (lf 105563317338136)) (node (lf 100615985488019) (lf 4362575901) (lf 140753462198480) (lf 11274838056)) (node (lf 53328528793625) (lf 112163408068740) (lf 3293473) (lf 136354743648356))) (node (node (lf 13221666949) (lf 96768366002340) (lf 1761367) (lf 3342703)) (node (lf 1220629) (lf 11879686289) (lf 9445746396616225063072) (lf 105563585773596)) (node (lf 972865490711134356) (lf 35738356244511) (lf 17181909208) (lf 126455917625396)) (node (lf 88521357631641) (lf 1477224662940811272) (lf 3211569) (lf 88521357631641))) (node (node (lf 1122313) (lf 7315267629) (lf 136354476007576) (lf 3416479)) (node (lf 99516339626131) (lf 1387141674136010772) (lf 61029808136231) (lf 117658348077086)) (node (lf 33537319477269) (lf 106115691372719) (lf 3187075) (lf 117660629778496)) (node (lf 106113677861009) (lf 14027432133) (lf 3375425) (lf 106113677861009))) (node (node (lf 756683911430455428) (lf 4228243495) (lf 6510338127) (lf 98965710602256)) (node (lf 47832446984211) (lf 4228358203) (lf 1958123) (lf 1335363)) (node (lf 86441664369572064459407374) (lf 9445602264933595480224) (lf 3227925) (lf 16643981379)) (node (lf 99517413531813) (lf 14966989007) (lf 3375445) (lf 99517413531813)))) (node (node (node (lf 2483101701) (lf 96218610196615) (lf 15101206673) (lf 3514795)) (node (lf 114909770817679) (lf 11215841098488869093392) (lf 1585320401457250336) (lf 123155503644696)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 140753461969072) (lf 125355600674856)) (node (lf 18143888220177) (lf 6912925767) (lf 3309861) (lf 16643981419))) (node (node (lf 2617319431) (lf 483375) (lf 1540282755446358086) (lf 3506547)) (node (lf 3556941843) (lf 12953460881) (lf 59930162520101) (lf 125354795368476)) (node (lf 10404368998033204142098) (lf 4362592311) (lf 25502253116) (lf 105565330604086)) (node (lf 88521357598865) (lf 1679555) (lf 3424565) (lf 88521357598865))) (node (node (lf 1677795333) (lf 7315234829) (lf 1558297154224275482) (lf 3359103)) (node (lf 99516339626117) (lf 12148048020) (lf 6913040425) (lf 10604077086)) (node (lf 86322065875085) (lf 105015642808479) (lf 3260675) (lf 12885778496)) (node (lf 1335331) (lf 13758931085) (lf 3522881) (lf 1335331))) (node (node (lf 95118293082253) (lf 91277957943850287122137102) (lf 6376087583) (lf 123154966773776)) (node (lf 47832446984199) (lf 12685107355) (lf 13429720636300764741676) (lf 15033720928)) (node (lf 8191075032088930599054) (lf 581699) (lf 3326231) (lf 126458199326806)) (node (lf 125905424130181) (lf 16040714383) (lf 3539285) (lf 125905424130181))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186a3d1c39f087d 0x12843d2c5850c92 0x80419682d88f4f 0x7ec16c420181be) (w 0xd342a247a981be 0x1eb621184408f57 0x1ebe16080c905a1 0x18023d8c32905b9)) (q (w 0x19842e247b38cc2 0xba43dac5810b8b 0x32416081270f6f 0x1eee23c87aa8f73) (w 0x18643dec6570ca9 0x1f0625085390f7f 0x16023e1c0f3024d 0x19942a247c58f66))) (q (q (w 0x1f2630287c78ad2 0xba23e5c5230881 0x1f3e07e87cd8582 0x197a3e8c4230861) (w 0x1f5632987d38cc2 0x120c3ebc53d0a8a 0x41408580188fb3 0x108c07e84428fb7)) (q (w 0x120c3e484408fbb 0xb423efc42301fa 0xd6c12847e18182 0x70409c435586aa) (w 0x197c33086428fc7 0x19842fb47e58a6a 0x10bc3f4c6010fcf 0x1d8a217c423087e)))) (q (q (q (w 0x1fae3c786e30392 0x17b23f6c6570bb1 0x70436c45ed8ca2 0x198430b47ef83b6) (w 0x12943f9c65f0fe3 0x15bc31d85248feb 0x16fe32485be8c77 0x17e23fbc5c50b75)) (q (w 0x1fee30c87f98cae 0x1ff62b486470a69 0x1fc624f87f10c01 0xb4a30ec61f0c39) (w 0x17ea3ffc5670b7a 0x186425348018c92 0x186a401c5f90ace 0x1fd42a248058ffa))) (q (q (w 0x7f43ca82508feb 0x1512403c1e903ee 0x191429a4809867e 0x20362fc880b8ace) (w 0xdac3fec7fd0bb5 0x204626d8786901f 0x1aaa2c6c6510b19 0x15ec0804813839a)) (q (w 0x205615682508203 0xb4c405c80b0b79 0xdaa40cc2c1102f 0xaec1bd481b867e) (w 0x207e16082d2903b 0x17c22b5c56b0b21 0x9041dd85af0c2a 0x20860fb82d88b23))))) (q (q (q (q (w 0x16c612085650b61 0x152411c22305e9 0x15942bf40558446 0x209632b85bc8aff) (w 0x1de638787790031 0x209e2fe861f0b81 0x10d2414c21d05e9 0x7dc11e48039006)) (q (w 0x187c2fe482b855a 0x1ccc0ed872a8bfb 0x1dec0ed8756905b 0x20c615d823c905f) (w 0x20ce0e781b70db1 0x191241ac6490c8d 0x108c29a84330ff2 0x20e62478446906f))) (q (q (w 0x147a2d7c5af0481 0x1b5400c483b8aa2 0x44c08486cb8d96 0x1f6c36b46d5821e) (w 0x1b5636a86fb0ece 0xb442dfc5bf0cb1 0x30418d87db8a7a 0x20fe3248658907b)) (q (w 0xda2420c5bf0a79 0x13e429d4843867e 0xb9c2e28652908b 0x211e189833f0a7a) (w 0x1952424c33f05cd 0x4ea3f6c3690fda 0x119424b484b81b2 0xfee0c2817d07f6)))) (q (q (q (w 0x119618d8841059d 0x1804426c473087d 0x148c168484f8ade 0x214e0ce868a90a3) (w 0x143c1dd85ed0c61 0xb9c3e385c890ab 0x18123e3c33f08e6 0x216633288578c92)) (q (w 0x1f1c2918809087e 0x19242e447c788e6 0x19042ad45c98cca 0x217600385ad10b7) (w 0xeec003885b0bdd 0x159c32a853c90b7 0x1efe3df853c90bf 0xb041674861894e))) (q (q (w 0x213e42785f690c7 0x1512432c2c105cd 0x11e43fa48678fe6 0xc041b047f5868a) (w 0x158a1b0c18502fe 0x187424e45638aca 0x15963dd84790cce 0x1822434c7b30ca5)) (q (w 0x21b62e5886b8c3e 0x1512437c0d705b9 0x1994250853d06ca 0x15bc2b486170ca6) (w 0x108c21f86010c0a 0x21c619f886486cb 0xdd2439c0cd0861 0x13e428b487586a6)))))) (q (q (q (q (q (w 0x21e6182837690ef 0x14f243dc423087d 0x1efc25047ed8fda 0x147c131851690fb) (w 0x21fe436844484c7 0x98e28b82630a0d 0x16222f4c61f0bd1 0xcac1aa45898ada)) (q (w 0x22060dd837b06f2 0x10b2441c38d0869 0x30c3594885871a 0x22264008658910f) (w 0x13e41c48539086a 0x1a445c4c50992 0x10c22adc55d0ab6 0x196429185690bf6))) (q (q (w 0x1576420853d05a2 0x15a6211884f0861 0xdea2fdc4530a6d 0x4b2427c2bf03a2) (w 0xf6c28347a78f4e 0x6021edc5190a3e 0x11e436b488d828e 0xc4c2ae488f88e6)) (q (w 0x18da449c0c91123 0xf5429c48958b62 0x17362b685cc912f 0x207a44cc22104a1) (w 0x15b42e1489b8192 0x170e42e82408adb 0x90242ec20305b5 0x17bc1dd45ad8b5a)))) (q (q (q (w 0x227619082508bdf 0x227e196832504a1 0x16f62de86570b05 0xb4a450c26505b9) (w 0xd343dc48a38192 0xa4c11e48a581d6 0x179a454c057114f 0x32444345e78c72)) (q (w 0x15bc32f88088c73 0x221e0cb88a48adf 0x19d2455c5db06d5 0x129a456c06500c6) (w 0x10ca3d2c12d0f4a 0x3ac17648af8712 0x1ed63da812a9163 0x1a459c7f90b05))) (q (q (w 0x22c22aac5570aaa 0x17e42184557869a 0x16ea2fcc5830ace 0x1f1422148b58f66) (w 0x1f0e21180f30f86 0x15a245bc4231099 0x11cc1b248b98192 0x49a45dc72b06cb)) (q (w 0x228a45ec4311166 0x176245fc1e103ca 0x210e42188c190be 0x1612461c0ef0255) (w 0x176e2ed85858c92 0xeaa462c0ed0da1 0xb0417543ab870e 0x23262918442918f))))) (q (q (q (q (w 0x14e22edc5db0255 0x2922b3c5670caa 0x193c2c5465580fe 0x232e15b80a48b17) (w 0x1df2466c0650259 0x51405a48cf89d6 0x234e066856891a3 0x1f6a3efc34d0fbd)) (q (w 0x15723edc31b019a 0x64443e48d5819a 0x219c25048d78636 0x236618d88d490cf) (w 0x149428781e71129 0xc2c16683ed04f6 0x15042a284ef04ba 0x18fc29c853d093a))) (q (q (w 0x187c32986170cca 0x181430486610c92 0x108c45b85690c02 0x215c21f460188e6) (w 0xeec2f686108c0b 0xa1e14380a08bdb 0x110a304c14502fd 0xbbe177861190da)) (q (w 0x18fe18b81a910f9 0xb42324c3271139 0xf7426246618fee 0xfd425747f78992) (w 0x2276444842c912b 0x120c46dc3450a89 0x237e444853c91bb 0xc6c06688e18fa2)))) (q (q (q (w 0xd3407e82ee91c7 0x3ac3da88b091cb 0x120c22247b5867e 0xa9c32448b1873e) (w 0x1f42473c37906ea 0x237c21848e98186 0x1eb43f4843091bf 0xc8c195825091d7)) (q (w 0xcae2fc81248647 0x1642476c1d506f5 0x110a477c50b0a1a 0x108c1cf87d10fd2) (w 0x23ce24187aa91e3 0xde41bd83570645 0x944191887491eb 0x21d647a82b50552))) (q (q (w 0x197a47ac8890a7d 0xad41aa465f8fce 0x12d23f3c37506f6 0x12c247bc413091a) (w 0x4da47cc48908d2 0x14da47dc139005a 0xa041bc48fd8a96 0xc9c324835511ff)) (q (w 0xdec15983549203 0x234148490386ea 0x19244808355054e 0x942480c903064e) (w 0xdec1a98357056a 0x20fc323490586ea 0x154428c46478a7a 0x241e3d98642907f))))))) (q (q (q (q (q (q (w 0xb62484c35304a1 0x150a485c02d005e 0x222429c490d8cc6 0x158e2b18006921f) (w 0x1922488c2a90c91 0x244e1bd837906ae 0x61248ac7df0dc5 0xd143ec4917811a)) (q (w 0x246610282de8fb3 0x177a450c8a105bd 0x107c05445df8bc2 0x237442c84408bc3) (w 0x434371891b8906 0x23c200491d81c6 0x7241aa8378923f 0x90c12483309243))) (q (q (w 0x23ae21188ea8493 0x1812491c35905e9 0x203a302c6650906 0x24444824925868a) (w 0xad41bd49059226 0x13dc28a4911864e 0xea61c383a88a2b 0xe5a1c3c3870759)) (q (w 0xe141cc4397870a 0x8ae0f5822a8733 0x141a114c1eb0451 0x7a410443ad89ea) (w 0x81e0f482068413 0x13fa283c0db0f61 0x78c10d44ff89de 0x143e278850e8437)))) (q (q (q (w 0x7d225dc4f30975 0x3b445841f583c2 0x1ed60ca87b48f63 0x23ba458c1c51205) (w 0x71448048ef89e2 0x15862b080069203 0x1a2acc559000d 0x15cc05840078abe)) (q (w 0x157e2d482408163 0x9fa120c5ab0481 0x173c17d427f8b66 0x15ce2f583ba85f7) (w 0xeea2d4c5f10775 0x183422f43bb8be6 0x117e307845e8b57 0x12ea2d9c6250975))) (q (q (w 0x188c25d45cf8c52 0x12ee31384ba8bd7 0x16aa292c63d0a49 0x195c29245ab8cae) (w 0x161e30f85868a4b 0x2c22c9c61f0b25 0x187c22f40b18c3e 0x168632785a088bf)) (q (w 0x15ca2afc64f0abd 0x19442cd45738c9e 0x156632885588b37 0x17aa120c6510481) (w 0x19042bb45eb8ca2 0x1676320859c8aef 0x1a2d9c6410b65 0x18542cb40078c6a))))) (q (q (q (q (w 0x17c630a86128b2f 0x16a22b0c6150ac1 0x17542d345a98c2a 0x15e62ea85788b4f) (w 0x622eac7750031 0xe1400c43c5878a 0x17ce37a8018870b 0x621dfc3bf0031)) (q (w 0x1c6400c43cb8796 0x183e3b780188c1b 0x62309c7550031 0x1d0c00c46158ece) (w 0x188e3b980188c3f 0x62312c69b0031 0x1cbc00c46278ed6 0x18d633d80188c53))) (q (q (w 0xf3200cc6b90031 0x341e64017802e 0x4e00983cc801b 0x17ca1e6c70b0ba9) (w 0x79c2e745d583be 0x12ee0f384ba8b9f 0x16ca2f5c1e70bd5 0x1b9c30645b383ce)) (q (w 0x1836381860e8be7 0x1852307c6f30c25 0x1bbc30f46138df6 0x187e38386228c2b) (w 0x189a311c68f0c49 0x1bac31446258dfe 0x18a633986348c4f 0x1fd200cc6af0031)))) (q (q (q (w 0xb0c2e14635833a 0xb5c16881f1058a 0x2284017820883e3 0x5c3bc420985be) (w 0xb163d0800d0026 0x170e08881070ef1 0x18f619e80fd05d1 0x190633485cd05d1)) (q (w 0x3f4160834d11e6 0x19460fe82de8c9f 0x156a32bc39f0e6d 0x1104222842b0742) (w 0x19ee0fd82de8ce7 0x1d2234dc4e70db5 0xc5c35946af89ce 0x139c39a46b98626))) (q (q (w 0xa9c15989088ddf 0xb6a379c37b06ea 0x109442d46f5806a 0x30c21a470b884e) (w 0x1cbe06188028e33 0x4b43a1c8b30869 0xacc15382508eab 0x1d9e072855a8567)) (q (w 0x15123b5c33306e1 0x2bc09f476f88e2 0x51408c80b4815f 0xacc343413f81ae) (w 0xba2159c70f0f42 0x1fcc25047738242 0xba23bac4710ede 0x200e07287f58592)))))) (q (q (q (q (q (w 0x128242dc5310ea1 0x148c174490388e2 0x16043fc85c50862 0x242607581270b06) (w 0x124e24a84930589 0x282489c20f05d5 0x24a6044892780fe 0x1d9a1a4c3490a89)) (q (w 0x3ac174476781de 0x24b6277853a9257 0xdda18fc5d1063d 0xc3429e45d18666) (w 0x46408e8778861b 0x9cc13a85428233 0xe041be842c925f 0x9cc13a85469263))) (q (q (w 0x15ce2b985f49267 0x9c6139827105d9 0x14f2139c4ef0a71 0x31c09645f58612) (w 0x1624326493580ba 0x24e62788540926f 0x150249dc30506d1 0x24f623b84a507da)) (q (w 0xda249fc33906d1 0x230a19bc309066e 0x18cc287405980b2 0x250623b85449187) (w 0x2921a0c34106d5 0x14e24a1c08f082e 0x18b427f494587a6 0x252612e89478b52)))) (q (q (q (w 0x24fa4a5c6370a1d 0x4c309493f8612 0x25363c18017001a 0x1e5a4a7c3050a79) (w 0xda24a8c4ed09d6 0x109421649538bbe 0x464249844692ab 0x25661a585ae92af)) (q (w 0x21f24adc33306e5 0xc5c3f6495d88f2 0x11dc23885a892bf 0x11dc23885ee92c3) (w 0x2596204849e92c7 0x2404473828d0c91 0x942473c1c51162 0xb62480c2b50552))) (q (q (w 0x14a44a849678652 0x175c2e282e892a3 0x22ae2c288aa92d3 0x29237ac6f505b9) (w 0x25b6155896b811a 0x1b5a4a8c951119d 0xa5c1a0496f81d6 0x25c627d85388683)) (q (w 0xac05249738f7a 0xa6c1b64975814e 0x25de40689308537 0xe4e1c980c70869) (w 0x13fa4bcc3130a75 0x153429b497b8c56 0x29c015808492fb 0xa2c04a402b814a))))) (q (q (q (q (w 0x198a042c18102fe 0x199c2a140958a4a 0x3403b497f90d6 0x1de20f84190026) (w 0x11024c0c501098d 0x260e25086170f66 0x1f5a46bc47911ad 0x1b409d49858636)) (q (w 0x17ce03685f2930f 0x19c0df810b0271 0x262e07e87ac9313 0x4ea4c6c4e10e41) (w 0x1c724c7c1370092 0x80c262499188e6 0x1fa444242038a06 0xe7c1b247e98f46))) (q (q (w 0x26561c687189327 0x150a42ec32d10b9 0x116c21849978fca 0x78c0f282e688b7) (w 0x266e07984429333 0x24c2483c9070a69 0x171432149318ff2 0xb424cfc535133b)) (q (w 0xcfc17449a18582 0x1d0e3a181269347 0x257e0c7833d12bd 0x49a4d2c0711095) (w 0xcf41b549a78182 0x11cc19f87c89353 0xc5c44e853c9357 0x26b641382d0913b)))) (q (q (q (w 0x1dda4d7c6430a69 0x7f416c49b192ee 0x225624688949367 0x14d24dac0cd05a1) (w 0x241c22149b78c96 0x26e60e08136920f 0x10c2323c6470a69 0x1ecc45b480d901a)) (q (w 0x113421687650bee 0x26ee1be838106fe 0x4ca4dec2c11255 0xda20dfc1bf00e6) (w 0x113c47e496992d2 0x113c2a78536937f 0x270e16085249383 0x180a4dec34d1379))) (q (q (w 0xe9422349319262 0x1d4a4e2c11d074b 0x21ac333854d1012 0xe041bf8473109a) (w 0x4aa426c7650ea7 0x11cc40449c780c6 0x12641b185529393 0x27361aa83709397)) (q (w 0x273e1a687e50a89 0x20224dbc587136d 0xa141bc49d18fca 0x44c1d249d3846e) (w 0x275619f8366874b 0x1dda4d1c2c11345 0x1ddc2a589770a6e 0x24c44cd49d792ee)))))))) (q (q (q (q (q (q (q (w 0x11243b2837f0702 0x275c3a0844f0d32 0xb3a34cc9770eee 0x14a442649318626) (w 0x14dc34c87690e82 0x1a644dd8768909b 0x10dc2fd484d909a 0x1d0434c87690ea6)) (q (w 0x2040544699909a 0x1d923a9c41d0e83 0x1a664d886990a52 0xb7a426c9b10a56) (w 0x4ca4bbc1fd01aa 0x1f2c17549b1839e 0x275e0fe82da9377 0x241a40ac2a11029))) (q (q (w 0x14b41d549078846 0xd2c2c849d989b2 0x67433749db868e 0x6bc42949dd8362) (w 0x2fc067856290a7 0x53e180814e93bf 0x171407987cb05d1 0x62c4d343018f66)) (q (w 0x53e0a7817e934f 0x14f24f0c31b0a79 0x114409b49e38632 0x3fc48981f493cb) (w 0x16bc2d685610b3a 0xbac02284429227 0x193432185cd0f66 0xe7c3e349e781fe)))) (q (q (q (w 0x1f1e0f185270e0a 0x1a3443584231335 0x21241cf844f0b96 0x149c3e387050dfa) (w 0x24c23e3c1e503c6 0x1bc2498c1e103ca 0x14ac37649e990e2 0x27b629486f893d7)) (q (w 0x1c024f7c7d311b9 0x138c26d86e50ca2 0x27ce06e891893e3 0x1c024fac4231235) (w 0x8e44fbc1fd09b6 0x1754111806b13f3 0x14ac38680d501ba 0x1c344f8852f0e0a))) (q (q (w 0x27c629787050a56 0x24de29a89370259 0x27ee0fd802d0471 0x27e24dbc9b7024d) (w 0xbcc4fd85d50092 0x1c3429787050166 0x27dc38642f38a56 0x175629787050a56)) (q (w 0x19244fcc3571051 0x1c240ef85d505b6 0x22a409645d585e6 0x19342ef858906da) (w 0x227c35681a10a6a 0x1a3405b870903be 0x1c342ea86f113e2 0x175616d83050a56))))) (q (q (q (q (w 0x87417a8283046d 0x1c144fb82f30baa 0xbce295870d0a5e 0xbcc32884e70e01) (w 0x1b92179c52b0e1a 0x14ac38682f309da 0x17560c8886685e7 0x76620f81d9014d)) (q (w 0x7940f1899f1091 0x14dc3e386f89153 0x7041ba47c78a52 0x27c629a870c933f) (w 0x150a4fbc3331331 0xf741cb49fb8b92 0x27fe05b888a93fb 0x108c29286031335))) (q (q (w 0x79c0f289c10d1a 0x1c141cf82f30dda 0x280629486f90a4e 0x1f1a501c1db06f1) (w 0x1bb450086f10a96 0x108c29247c785e6 0x1502500c1e703ca 0x180c43d4a0588e6)) (q (w 0x1c14239839f1402 0x1be43e386fd0a4e 0x22a438647c78a52 0xbce17986ed0f8e) (w 0x8dc110864913ad 0x1c0437282bb03fa 0x1c240ef84e709da 0xbcc37887c70e1a)))) (q (q (q (w 0x1c0620784a685e7 0x22a629a8a010c89 0x281e26c83f513b1 0x275a4e6c1c11399) (w 0x67c0964a098642 0x1f1c270870c9417 0x1c32179c2f30e0a 0xbac37647c789da)) (q (w 0x1b2446b86ac941b 0x76c0e081cd0dfa 0x27a2507c2f30dd2 0xbcc37481e30a9a) (w 0x14f418287e693d3 0x1bc43648653141e 0x78c43887df0c76 0x79c38481df03ca))) (q (q (w 0x27a421182f30dd2 0x77c454870c83bf 0x77c50085c683bf 0x7840f2846483bf) (w 0x27aa232c2f30dd2 0x77e454870d03be 0xbcc37485bb117d 0x108c0f381e50c76)) (q (w 0x22fa0efc1df0d1a 0x79440b41e79016 0xbcc374870983c2 0x22a6239849c902f) (w 0x14da4f4c34506d1 0x210449845378892 0x24c617986e90626 0x4ea4f5c1df13d9)))))) (q (q (q (q (q (w 0x27ac4f849ed80e2 0x38c08a8a0c93e3 0x77c37c81e503c6 0x1f1e4f587c69403) (w 0x1c3201cc039072d 0xbcc37489eb03ce 0x4da506c68d03cf 0x77c37c8a010896)) (q (w 0x1ba418d86ad03aa 0x22fc3464a0185e6 0xb3c49886f11402 0xbcc37481e503c2) (w 0x24c440e86f0917f 0x11e44ad85449403 0xaec50081bb0d92 0x24c437887c70dca))) (q (q (w 0x1ab418286430fa6 0x1bf40f082cf0636 0x79417986e9117e 0x2dc32685cd0ada) (w 0x27ac38689f1102e 0x1bb44fb83708f8f 0x1c14372852f0576 0x27ac38684e109da)) (q (w 0x17342b682cf060a 0x7942a985350c9a 0x1ba44f5870d03c2 0x6240f0c7c705e6) (w 0x19c40e581e08dcb 0x1a3437284a7081e 0x78623286ad0dfa 0x78430d883513e1)))) (q (q (q (w 0x1be40f3868d0896 0x14c437c41e183be 0x1c2438641df83be 0x79e17986e913d6) (w 0x38c36489b91419 0x17144cc82eb069a 0x1bb40f081e503c6 0x26bc0f380b703be)) (q (w 0x1bc20efc9eb0e1a 0x12ea0efc1df1262 0xe0c2d941e18706 0x7961c185ce83c7) (w 0xd020f3c3830bd5 0x104c03b42f38332 0xd0615089d280ef 0x1e421c1c1a30e5d))) (q (q (w 0x2632232c4e309d2 0x23bc0f144bb89da 0x97413d82f70b5a 0x9cc29c85450a82) (w 0x1ef429285ab0cce 0x2b43d6860310d6 0xb8434c82c901ee 0x16b2056c1df0846)) (q (w 0x150412e827b05ee 0x199c13985390a8a 0x110c301886b0f7a 0x15dc2aa83a101fe) (w 0x77c17086990aea 0x97417b89588aef 0x199c13985390a8a 0x77c301886b0f7a))))) (q (q (q (q (w 0x14e412e85ac8b67 0x18ec33186531272 0xb9417b834b0a4a 0x55422f45cf83be) (w 0x9cc16683bb01a2 0x198c33387bd0a4a 0xe7c0f285cf0a8a 0x158c2d9843f073a)) (q (w 0x3fc079855b0ac2 0x77c2bb82e10d32 0xd2c2af897a82ab 0x14e42a2825d05ee) (w 0x21ac3de866704e6 0x2b40aa87ad0c06 0xe2c1c7838d0846 0x79431d40ad83be))) (q (q (w 0xe7c07b82e50ac6 0x10fc22085450742 0xb8434c87b30fa6 0x2b4218415583be) (w 0x55432985f70a7a 0x2b6211838d071e 0xd2c12e85b11295 0x14f41ce839f05ee)) (q (w 0x15142a089390a72 0x1ecc3e9865b087e 0x2b421685f70bfa 0xb4a056c1df0846) (w 0x1ecc4dd415583e6 0x1f143d641f38b8a 0x3cc47842d3824e 0x117e079812885cb)))) (q (q (q (w 0x11022bbc4730881 0xe7c22145b381ce 0x3dc16482ea8b9f 0x1fe444b842c8bd7) (w 0x15d4068461b8f7a 0x261a2bac1df0aaa 0x35409b467181ba 0x257436b468d8212)) (q (w 0x1b26270879a8d5b 0x1e22372c4e70f0d 0x41431246e989c2 0x69c35546ed8216) (w 0x66c33646f18cde 0x211a378c6f10322 0x3fc2ba46f98582 0x12ca37ec0f301ee))) (q (q (w 0x14f2382c41908d6 0x6ac14d4709862a 0xb9c02081028537 0x134223410385d2) (w 0x11f4220470d8092 0x12042c8447d81da 0x32397c1df08f6 0x4aa3e2c41b082a)) (q (w 0x77c47747c7832a 0x7c60ef81f0902f 0x1a2aac1df0aa9 0x77c2ac400783be) (w 0x1c2e0ef870a8ab3 0x156a2b1c1df0ac5 0x77c2b0455b83be 0x16be0ef85ae8ac3))))))) (q (q (q (q (q (q (w 0x16b22d8c1df0b61 0x77c2af45ad83be 0x9060ef82408abf 0x1642339c1df0ce5) (w 0x77c3b3459183be 0x211e0ef89da8ecf 0x244a45fc1df13bd 0xc4c29e41df83be)) (q (w 0x1ac111823a91df 0x34c06c877891e3 0x15842d2821a9227 0x24c62b085ae8b4b) (w 0x146a46dc47911b5 0x254c33449398a2a 0x236e0ce834511b6 0x167e0fa85610b3d))) (q (q (w 0x23b24a9c5630775 0x7441bb48ed8646 0xd2c4fd886492b3 0x12da4adc2170a1a) (w 0x22624aec1db0896 0xe1c223489983d6 0x942cf49878a5a 0x4022cfc2cf05a2)) (q (w 0x2ac2ba41018ab2 0x263613a850e8aeb 0x254a188c3111369 0xdc09d49998716) (w 0xba201bc3970062 0x11024d7c2c101e6 0x13124dcc48301da 0x1c9201cc4c30072)))) (q (q (q (w 0x1e8415d89bb89da 0x13d41e1803893a7 0x276e02683aa8073 0x21924efc4730159) (w 0x64c09642118422 0x27c60c9812a93d7 0x4a24fbc0c90251 0xe43ca49fb8b12)) (q (w 0xaec39284df0073 0x14de2a785369403 0x280650085270f35 0x11cc506c0f303e5) (w 0x1364105852d0f06 0x3cc2224a0f89ee 0x274e50089d29423 0x26ee29389bb0f41))) (q (q (w 0x1bf621680270df9 0xd86029805106c1 0x1e0a4a9c3eb12a5 0x201c2624a018a5a) (w 0x13d4127824b0f2a 0x275418282da849f 0x1d844dd8293045e 0x8be32685df13a6)) (q (w 0x1b840c4836113b1 0x1e0c19f88f3101e 0x13dc11784d90a5a 0xb8414983c90496) (w 0x190c3e989d30ec2 0xa4c1898366845f 0x1cec2ef89d30ec2 0xcfc29a822f0c9a))))) (q (q (q (q (w 0x1e82117c9d30ec2 0xdaa117c22f0a4e 0x1d3a125c345032a 0x1e82117c22f0a5e) (w 0x14bc3a7852713a2 0x8bc23789d30ec2 0xd86189885e845f 0x23ce29a88078c8a)) (q (w 0x1e6a4ddc10f0265 0xe601c822f09ba 0x8be183830f0b61 0xd9a183c54b0f19) (w 0x36c197430f9182 0xf32460c2db05be 0x8c411449d381a6 0x16c431b42318096))) (q (q (w 0x2856149881a9427 0x13d427b80390a31 0x1d8250cc54d142f 0x2864293879b1326) (w 0x285c18385290f06 0x1f243e58640860f 0xcfc07988090c83 0x222644488848f93)) (q (w 0x1d5250cc051070d 0xe342194a1b871a 0x28462398a10943b 0x1ecc507839b1402) (w 0xc1c3d085350c86 0x287e0728126941f 0xc1c3d08a0f0d91 0x93e1278724941f)))) (q (q (q (w 0x1d3c364c52f0d91 0x1d842a8878d141e 0xb3a507c3070f42 0x142c2a04a218586) (w 0x283c50b4a2388ee 0xc1c4e58a0f8d4e 0xc1c27087a09397 0x1d3c0798a00942f)) (q (w 0x4ac50b879b0a5e 0x107c34280630356 0xe427a84f70a36 0x28061c689548d0b) (w 0x14d432685890d09 0x1a1618387a10f1a 0x104250bc55f0c55 0x272c34244118ae6))) (q (q (w 0x13dc28c8a0f0d4e 0x1e822b9c03909ea 0x16da342c30709da 0xa7c02f805b0ab2) (w 0x16b4107855a8b6f 0x39c07885628d4f 0x86c12085a281cf 0x283e211861a9397)) (q (w 0x93a512c41f0a39 0xc1c3d084ed09ce 0x93c479873a849f 0x20fa513c3070f42) (w 0x1e3401c84f509ee 0x1e3451387608f1b 0x20fe1f685908f1b 0x11d407e87cb0c79)))))) (q (q (q (q (q (w 0x28a607f855a944f 0x1e08180070af9 0x1b122bec031072d 0x3644e94a2b8636) (w 0xe340fa49d38ae6 0xc1c36487a0945b 0xb0418982d08d93 0x2dc06d873b145f)) (q (w 0x14d4326856d0ae6 0x6dc4f283070f42 0x289c37084990ae6 0x1ecc32685cd0f06) (w 0x1b243a785350c86 0x1b263c683070f42 0x6a425384030a35 0x1e3401c84f509ee))) (q (q (w 0x1384296879a8dc3 0x187437086c50d92 0xc1c3d085350c96 0x1d3c0f688188d93) (w 0x274c03588f1047a 0xc1c3d08039016e 0x108428d46e18ae6 0x1cec370813300e6)) (q (w 0xf0c27b81cd049e 0x126401c84f50792 0x15cc34287250f1a 0x1cec51588d48787) (w 0x1d841e186c5049e 0x1ecc2bb424f8d92 0x93c07185350c86 0x1e3418387a10846)))) (q (q (q (w 0x7fc27387948787 0x1c941e68071047a 0x1e0c34281130212 0x1e8401c824f0786) (w 0x150201cc573060e 0x120421f824f87e2 0x93e1f7824e860f 0x265a1e1c4fd0a75)) (q (w 0x108c50e43c98666 0x6ec0ea86d8879b 0x13d619f854287df 0x10cc22183b10251) (w 0x25e43af43b18846 0xc541e144f789de 0x15ce184853a8787 0x15122bbc4f30c75))) (q (q (w 0x16a40f04685868e 0x1b161858a2083c3 0x2c2364c1c30d55 0x3dc3fa40b181ee) (w 0x94601c82508dc3 0x22021aac03906a9 0xe41ed47258072 0x1cee01c889e87b7)) (q (w 0xc8a324c0390c91 0xe413143238072 0x1d3e01c87e684c7 0x22c23afc0391209) (w 0xe449047618072 0x3601c800c8f07 0x4a379c0390de5 0xe400b40138072))))) (q (q (q (q (w 0x1de01c8076802f 0x24023c6c03911cd 0xe443a47958072 0x1e8601c88148f37) (w 0x27323e2c0390f89 0xe447647e78072 0xe601c88988feb 0x40240ac2c70c75)) (q (w 0x1a2a43ac84d0156 0x22063f7869f0392 0x189a3afc5510ebd 0x46c17a4899801a) (w 0xcee19d85ae913f 0x187a18fc55f063d 0x22c600680170026 0x235645f82c113cd))) (q (q (w 0xfbc35e81c90d55 0x239e10e864887df 0x226600b80131131 0x131a476c06b0455) (w 0x24060fc88f18a06 0x24160fe83410c91 0x24861cb80710479 0x25e61aa87a106e1)) (q (w 0x204a4e6c7a106f1 0x53c0c248138382 0x23520a7c10b0126 0x16c40f248d58846) (w 0x167c129836693a7 0xe842214253859e 0x1a2406686928887 0x3fc221459f8c72)))) (q (q (q (w 0x20cc36486bc81ff 0x1b260fe84c88c73 0x1892411c1111045 0x1b4a419c0d301b2) (w 0x110a369c1bd03aa 0xd74128444381f6 0x33c43a435d86be 0x279e199886490eb)) (q (w 0x1a2406b80df0c45 0x1a044bb8628943b 0x2886035807300e2 0x86a513c35304a1) (w 0x17ac3708a2b84ee 0x39c1f483ba8bd7 0x31c252890312ca 0x39e1bf84730242))) (q (q (w 0x5941f4c14712f1 0xf8c15c808292f3 0xd544bc816306e2 0x88c44f408387d2) (w 0x1ac085813287c7 0xdec156835487d3 0xd5c513499f933e 0x26661c7899886af)) (q (w 0x289e08b811b0c49 0x28c605d80c70ac5 0x1492414c35f1051 0x15443cd41e583ca) (w 0xd7444682509467 0x154415d8724911b 0x96612c81f4946b 0xe3c1c6856303c9))))))))) (q (q (q (q (q (q (q (q (w 0x21cc18d88f483cb 0x4340e1813691eb 0x7a416f86ea946f 0x46c08b87789473) (w 0x1b1c06186a89477 0x73c2278136947b 0x1eb4073843e947f 0x39e211886b0c3a)) (q (w 0x246a520c25d063d 0xc5c46f491b81da 0x2408880e091bf 0x11cc47540b38166) (w 0x181630288dc81c3 0x14f2521c0630d0d 0x42c3bc48899112 0x20840414a45820a))) (q (q (w 0xb12041c3290f52 0x1c1420987a988d2 0xb12410c4b50962 0x1c0220ac4150836) (w 0x124416241b18362 0x291e03587788e03 0x26ae23989ab0f59 0x21ac1d84a4981e6)) (q (w 0x24a603489288763 0xb624fec9fd0989 0x182a525c0db0e76 0x27fc16f49fb93f6) (w 0xb1c04a8542949b 0xabe1578928812b 0xdea494c1971305 0x293e0e4878304ca)))) (q (q (q (w 0x150a494c4751251 0x22ac0954a5184f2 0x294e0fe8a4c9157 0x21ea3d4c46b0f51) (w 0x12041ce880910b2 0x295e02d812894ab 0x1eb252cc50909b1 0x11cc434c53d10d2)) (q (w 0x1fa621187e894b7 0x8aa188c8270621 0x238c35e48278502 0x1dae182876a94bb) (w 0x21ca50bca1709fd 0x2722188c2c10622 0x1d4252fc53d0faa 0x1fec24e4915922a))) (q (q (w 0x106425b47fb8862 0x122c24882c50f52 0x3cc45e48219042 0x1f74436863c94c3) (w 0x1f7607980e08c7b 0x21b60f481eb046d 0x1a82531c18906f5 0xe6c52c4a65937e)) (q (w 0xcee19a833a94b3 0x21e24e6c3551399 0x5140b34a678666 0x50e0a1817682cf) (w 0x1d2a0bbc0510755 0x29a629383ab8a56 0x26624fdc9fb0f59 0x62c169499986fa))))) (q (q (q (q (w 0x270a169c0ed0906 0x72436644cf899e 0x246048825094d7 0x29b638e84e90f0d) (w 0x1fe41d986190939 0x11cc211887311a6 0x22be05b88ae91a7 0x1eba537c2bb10d9)) (q (w 0x1ce212cc89b04b2 0x13943ce489b9386 0x29ce270875c94e3 0x296253ac1a10d79) (w 0x43409c4a598416 0x8c6140823094ef 0x11f2140c3810e15 0x2134080447d8852))) (q (q (w 0x15d642685748203 0x28ca058c2c90161 0x32443a470b83aa 0x28ce0f48a4e90eb) (w 0x267a007c00f029d 0xc2f5414f8382 0x2561a380948007 0x7922f5c1bb12f1)) (q (w 0x10ac05841e586fa 0xabe0dc82ae8163 0x3a1bec31b10bd 0x6ec041400f878e) (w 0xb4e06182d28107 0x117a494c0ed1251 0x13943a5497980ca 0x293e26e86a0933f)))) (q (q (q (w 0x10ca53cc4e50d45 0x122c38044339332 0xd7448b888c8e03 0x245e26e8796911b) (w 0x6bc3444a7b8f3a 0x6ac4554a7d8352 0x13743c448ab80c2 0x2a060de84b294ff)) (q (w 0x1b6a541c4dd0f0d 0x1c82542c6cd09d2 0x1196232871f09b6 0x136e38e84e30f11) (w 0x138e27684e70e3d 0x1e42408c8110f11 0x134421f4a8789c2 0x2a2e27087369513))) (q (q (w 0x1832546c4e10e95 0x139c5434a8f89ce 0x2a4627386a0950f 0x147a549c4e70e05) (w 0x13b43884a958a26 0x5e43e280a2952f 0x23c0c241798292 0xa0c12847c58922)) (q (w 0x2a6640284a08507 0x5e603e81bd02f1 0x50622e858d0281 0x50222ec2c305a1) (w 0x168c220816f02a6 0x169410d842b0162 0x9dc02d805f05ee 0xbac22f81271342)))))) (q (q (q (q (q (w 0x16242b687b3135e 0x1934321864b0b9a 0xb8434c82c10a6a 0x10ac2d240b181e6) (w 0x86e52c85408283 0x7cc220834b0281 0xb8434c87b30602 0x114222414181e6)) (q (w 0x117e15f851e84ef 0x1b8a2c6c9db09b1 0xe0421f49db8d36 0xfc4461437f86fe) (w 0xfc622285410ce6 0x230e2a0827b0a89 0x9dc0a043f187e2 0x5063d980f303e6))) (q (q (w 0x9de3d987d307e1 0x23121f8c1ab138d 0x10a422048c581e6 0x3ec339442988f6) (w 0x22405140fb8ab6 0x271e0388a468883 0x26824a5c5b11295 0xdca523c1270b7a)) (q (w 0x1f2c1684a9b8576 0x160c2c088250f66 0x1f2e07680c1134e 0xd3407e887f0f9d) (w 0x3f4079868a8f9f 0x1f2e24187ca90ff 0x1f3a4d3c0c11341 0x1ecc3d847cf8906)))) (q (q (q (w 0x2a7e273875a953b 0x16ba330c661135d 0x10242534aa1868e 0xd0c14a836a9547) (w 0x294134802a86d7 0xaae15582508057 0x3ea491c10d1245 0x143a07ac67301ea)) (q (w 0xde207dc54104f6 0x3dc51446738312 0x28a627386be81ef 0x150a552c4e10d45) (w 0x29ac38a4aa78a1a 0x10ae21585b294d7 0x16d2181c3530605 0x4021a9c29f0abe))) (q (q (w 0xcfc38941018742 0xa8c14382348b67 0x2c03e81fb1496 0x12ca0e5c0730396) (w 0x112447e428783a6 0x1d3429887808b6b 0x2146428843091fb 0x1a9a554c0c9024d)) (q (w 0xf5427f420d841a 0xb442df853e8d4f 0x262a2dfc31b019a 0xc843ca498b8906) (w 0x24443a787831557 0x161c2fe83b0955b 0x3344d688728763 0xa1614288fe935b))))) (q (q (q (q (w 0x1dfc47fc4dd0ef9 0x2ac6273877c955f 0x190a559c9bf0f09 0x65433749ef93de) (w 0x2a5c39e4ab58356 0x1df42748784952f 0x13b438d44e98e36 0x18603089f0956f)) (q (w 0x31c09680210869 0x18643fc86210b12 0x269e18d89a693e3 0x2ae6095801d024d) (w 0x10c401e80210501 0xf6093812d086a 0x203c29a899d04e1 0xb1c01f893084e3))) (q (q (w 0xba41768ab90256 0x1734401858904e2 0x24ba138c5350c9a 0x15343cd47e58fca) (w 0x267618988da8f37 0x24e23cdc1cd0f35 0x198255cc3bd07ae 0x91446046618582)) (q (w 0x1832122c24d03d2 0x14ac30a44df89be 0x2306008800b002a 0x1c3c26e85270e0d) (w 0x84410c82529577 0x17342b688710dc2 0xb0429d865d0bbe 0x149c30f88c1067e)))) (q (q (q (w 0x1c0c26284f90626 0x183c37b81e91576 0x91431385290df6 0x5400580110e1e) (w 0x132454942118d1e 0x14244ec83bd072e 0x14bc30a833f132e 0x1c1c30781eb03d2)) (q (w 0x91600a80110016 0x912129c5ed090d 0x1a108c21109c2 0x1e16080bf019e) (w 0x91605f84270861 0x111c04283fd02fd 0xfd61fa8386810b 0x1b9c2f6c2bb046d))) (q (q (w 0x8440f581e909ca 0x1c0e0f487f68def 0x1fde29a85670c89 0x259a438c8b51335) (w 0x7a4347821101b6 0x112c08788388d1f 0x2ec06385609073 0x230603289f6916b)) (q (w 0x3e24881c3001d 0x259e06a80dd0c25 0x276608381110c25 0x184a4d8c0db1361) (w 0x1eba549c06b00e2 0xdb2438c42310e2 0x26b255dc29d0332 0xfe405049ad8636))))))) (q (q (q (q (q (q (w 0x4aa1fcc1d10152 0xb5a55ec05b0082 0x147a55fc0c10636 0xc5c4214ac1940e) (w 0x261e24789869587 0x20164a28805094d 0x226243ec47310f9 0xfde23083f707b2)) (q (w 0x2024230c52b0e51 0x2b1e2728736958b 0x1fb2147c28f012d 0x2b2618b87ed868a) (w 0x1c42565c28d04a1 0x106444c4ac7958e 0xec4cc4acd8826 0xedc03a84590592))) (q (q (w 0x100c20f8acd11ca 0x147c02b84d30a16 0xa340ff823b0a92 0xd04142834d0906) (w 0x7543fa86cf06f2 0xaec47486b3146a 0x1cd43fc85e70cce 0x1374301860710d6)) (q (w 0x195c39484231336 0x1cdc39c86eb0a56 0x1cc44df86930a9e 0x1cf2142cac70a6e) (w 0x9ac56544599516 0x153e17e85210a3e 0x145628b82a90a29 0xdda28bc7bf0939)))) (q (q (q (w 0xd2c18f45e78646 0x14542904347868e 0x11864ef84608a2b 0x1184303c5290e61) (w 0xc1443e44618e7a 0x190632085448f7f 0x22620c1c1490305 0xaa41914ac7883a)) (q (w 0x1c940dd8acb8e9e 0x11cc0798640959f 0x23a4459897895a3 0x25e445987d095a7) (w 0x1ccc29382849167 0x130a142c73d08c2 0xffc14744618a02 0x17c02d855a851f))) (q (q (w 0x1cc42968a8a87ff 0x187424e873308e6 0x1ccc20185350c96 0x9c021857492f3) (w 0x10c4216843f0f5a 0x186430b87f90f66 0x15d62118473093a 0x191a56ac3050c8d)) (q (w 0x2b342348ad78d72 0x24041984ad992f2 0xdec01b837905fa 0xde39587110576) (w 0x1b3c39483590301 0xcac07180ed01e6 0x1a4c2cf819f00c6 0x11a423186b3006e))))) (q (q (q (q (w 0xfdc37784ed159a 0x12b425484ab07b2 0x108c4bc841f0cee 0x14b456c872b0e62) (w 0x83417540379516 0xd1a195c523084e 0x167c4704347867e 0x26fc56684690d72)) (q (w 0xdc39e82850e56 0x1ccc01b873d0c0e 0xdc294873c8953 0x12b623987ac8957) (w 0x6040c3809f0841 0x151419984ad01c6 0x185c36787b30fa6 0x1cc423984a30c6a))) (q (q (w 0xfdc20181af0956 0x1cac254849907b2 0xdc23183c7050a 0x1f4c2398ac4813f) (w 0x61e25386070c2e 0x6a429485750e61 0x12a4201809f030e 0xdc142872b0e7a)) (q (w 0x12a424c83d908da 0x205c291861a806f 0x27e19f84f505d2 0x61e23c83450a8d) (w 0xa9c0e2808d0055 0x71623c89ce8057 0x2562153c08f1131 0x3ec2a243c7857e)))) (q (q (q (w 0x11dc202849c81f7 0x12d401b84b087b3 0x1086211892887ef 0x11b615f85511449) (w 0x128e244848d1131 0x25a254c1d3095d 0x7044f240978516 0xcc1ef83968517)) (q (w 0xbf413082828067 0xa0e456812884c3 0x132a255c8dd0db1 0x176a1cac205072a) (w 0x132a125c24b032a 0x66436c40338066 0x1f6c35d44ad8cfe 0x12d621189ac8963))) (q (q (w 0x2902265c4250b55 0x304505454785ee 0xef41e084968aeb 0xa1e20f82868783) (w 0x125e1748a2b05d5 0x167e4c687e51425 0xc541b382570a75 0x9ee13d854084af)) (q (w 0x16ae0e1844f14ed 0xc3e19f8317061d 0x108c079861105d9 0x181e08a89d88bb7) (w 0x153a308c1c70f89 0x13bc2a3426184c2 0x153e278894a8a8f 0x2ab231ac1b91119)))))) (q (q (q (q (q (w 0xf7455c46ef8aa2 0xa7614e88aa87bb 0x1a07ac37f01e9 0xe041954007909a) (w 0x1d144ea87568657 0x7e4490890086ff 0x13cc44d874c8f8b 0x282401c85ec89e7)) (q (w 0xc0a101c20303fa 0x2a02181c3230296 0x131a2f6c4690916 0x1f6e0fe8651115e) (w 0x275c3ed83051089 0x211654485408fb7 0x100214dc3150535 0x138436044018826))) (q (q (w 0x15dc0f08524911b 0x1b240fe89fc83c3 0xc0f288368aef 0x1a6416085a711aa) (w 0x19342e6864505c2 0x10b20f2c4230a6a 0x13b438a46c99332 0x226e3918998906f)) (q (w 0x22ae276852f0e25 0x1b22456c4231019 0x241c21f80ab08f6 0x2ae27387930846) (w 0x2ac364c3af0859 0x1f4c18386450ff2 0x108c29a86430f66 0x14e44f184fe8157)))) (q (q (q (w 0x25ea317c8bf0c5e 0x14e4323855504ba 0x19143de80cb017a 0x1fe43e840bd8a6a) (w 0xeec23d80fa8197 0x2ac06546378c6e 0x1aba055c5350c8a 0x1ecc05580ff0a5e)) (q (w 0x2ae21185350c86 0x15dc39482cd0c8d 0x10c405b813300e2 0x14bc36886950386) (w 0x78448380e30ff2 0x1ecc183843f08f6 0x19143218a0f0fa6 0x2ac25e84cd0a6a))) (q (q (w 0x3fc22188ab0846 0x1ecc00284230742 0x241a002c5350c86 0x1600280f10742) (w 0x18da065c52f0e99 0x22b429786991462 0x1ecc18384cd0196 0x283c21186430fa6)) (q (w 0x266a065c5350c8a 0x1421180cb0d92 0x190c3d986450ff2 0x9c21640cb8a6a) (w 0x169c2bc800301a2 0x22b431b80bd0c5e 0x12f42668a5309e6 0x1fe432685cd109a))))) (q (q (q (q (w 0x1ecc18384ed0f7a 0x283c21186430fa6 0x34617085350c8a 0x1b8423d889b0859) (w 0x34441b833f1012 0x13b43fc864d0b9a 0x190c3e987b3060e 0x34629a86450846)) (q (w 0x22ac2978a530e51 0x12f406888ad0c5e 0x191450787bd109a 0x80c39440d18a6a) (w 0x22b431788ab0a5e 0x283c3de884d097a 0x3c606885350c8a 0x18bc3598a350d9d))) (q (q (w 0xaec43688ad017a 0x1ef442684bd0406 0x34429a8645141e 0x1406580f10fbe) (w 0x1bbc38841e18156 0x1b9c36688ad0c5e 0x3c43ef888103c2 0x12642768a0f01a2)) (q (w 0x1ef44268005097a 0x2ac06585350c8a 0x73c1f4861e800b 0x6c36086a312ee) (w 0x2dc05e8a311516 0x1b7445681e50ac6 0x12ec3ef80ff0006 0x17342738a8709da)))) (q (q (q (w 0x1dc431b85a70c9a 0xc1c3cc8645141e 0x14d432187b30fa6 0x2ae27080050846) (w 0x1c1c38588070eb9 0x1f6c54588d90d82 0x12ec3fc80ab151a 0x2a1c29a86450f7a)) (q (w 0x1600284e10846 0x218a055c0c91159 0x15b418c853b04b6 0x2f632287bd0c9a) (w 0x28c2065c5310c29 0x346096812b01de 0x16c2b18a31143d 0x1d5a078c0d100be))) (q (q (w 0x1f820f0c763000a 0xbdc17441e58636 0x25fc4cd42cd85f2 0x4a217cc4d509a6) (w 0x83202ec05d018e 0xb2416382e304ae 0xa0e05b82828593 0x70c09c804d130d)) (q (w 0xb8e08788390896 0xcfc17482c905d9 0x1502164c2e10d32 0x14d2183c3ed07d6) (w 0x11a423340bd817a 0x1e8411b43e98292 0x15021f5c1fd1412 0xaec1bc443f89ae)))))))) (q (q (q (q (q (q (q (w 0x119e1d988a88887 0x186445b83b3093d 0x11cc2fb87f90f66 0xed43f888b6893f) (w 0x108c24f842d075e 0x14414843af88e6 0x2662028c22709b2 0x10d42188425084e)) (q (w 0x211c2bf81028523 0x148c21284270776 0x135603287a6893f 0x9b613683e50759) (w 0x129a1d6c4731185 0xb1c4b443e5835e 0x232417444f38612 0x13d22b1c5c50f66))) (q (q (w 0x176c2e684d10cd2 0x3cc21182f905da 0x149c39b42f9867e 0xa14395872905f2) (w 0x14ac4df86930a66 0xaae15b82aa8aef 0xade2bb85b50e61 0x10b22bbc8b50b5d)) (q (w 0xa1445d45798846 0x195c15b87330a66 0xa1629487310a4e 0xade29c85470a79) (w 0x232a2bfc285152d 0xd1436745a780fe 0x18be237848f0a8a 0x14bc22cc28508b1)))) (q (q (q (w 0x195e4a2849c8c6f 0x10d2364c0ed0889 0x20141c5815782ae 0x1dca370c7bd0ff2) (w 0x68c2918435068e 0x1ce4402861b07aa 0xa1439e86370e52 0x1c4612e87bd0ff2)) (q (w 0x132a39bc47313a1 0xd2c15b859102a6 0x15042a2849d07da 0x2a6432b88090d0a) (w 0x190c3e9872d0e72 0x14e412e864b0c3a 0x191c29a86450f7a 0xa1439e86370e52))) (q (q (w 0x20141ea815682a7 0xcfc1a582b7108e 0x9743fc872d0e72 0x14d432287bd0a72) (w 0x1cf431b87290c8e 0x54c23b8471050a 0x19dc15e851882a7 0x15fc1b181b10aa6)) (q (w 0x13e4325861d0e66 0x19143de82850a72 0x139c4a341578a12 0x18741ec872d0e72) (w 0x1ef429c825d0c96 0x1cf432385350c8a 0x1f142f541b1850a 0x1a4c35980b7079e))))) (q (q (q (q (w 0x1c443708735086a 0xdc0d889730716 0x55c39582bb0a36 0x19342e6857f0dd6) (w 0x14e427c83050ff2 0x1b3c32386450f7a 0x1f4c31b87290f76 0x1cf439985350c86)) (q (w 0x1dbc4cb8509050a 0x1ccc29a86430fa6 0x1ccc0a982850e7a 0x54e20b8ac6806f) (w 0x2a40538081054d 0x54c0db82bd00e6 0x1ca435c884282a7 0x73c0c4872b0c6e))) (q (q (w 0x2b5c39e4157806e 0x1c409a41b1850a 0x2140a281610c4e 0x22641d2810f02a6) (w 0xdc23584a308d2 0x111c1d18a8a810b 0x226425182850e7a 0x6c401b846b08d2)) (q (w 0x9e404f854e82a7 0x1f4c2b782ed08fe 0x190c18483150b9a 0x265c323864d0c8a) (w 0x1b3c0a980e30a6a 0x11a444c83e7010a 0xcfc01b872d08d6 0xa1439e86370e52)))) (q (q (q (w 0x13842a740858362 0x95c0cc82f3127e 0x19342ef86450f7a 0x190c3e9854507e6) (w 0x27e19f89970a6a 0x19dc04f83e90d9d 0x18bc257841f159a 0xdc29a86430fa6)) (q (w 0xa1439e86370e52 0x1cc2042c1b1010a 0xdc042809f800a 0x1cac0ab82850e7a) (w 0x1cf4225809e810b 0x15fa04fc037050a 0x8aa042c09f010a 0x116c21941538096))) (q (q (w 0xbb4090852301de 0x167c13c881b1092 0xfcc19f88030a9e 0x1f4c12b85450bea) (w 0x177c2e687f90f7a 0x265c32686450c86 0x1ca439c833f0a6a 0xa1439e86370e56)) (q (w 0x116426680850d26 0x123c4e786ce810b 0x21dc29c41578e62 0x86442a41618a12) (w 0x11fc216838b1332 0x150c13c8523090a 0x155c401892b0a8a 0x190c2e687f90fa6)))))) (q (q (q (q (q (w 0xd3429a864d0c8a 0x18dc394872d0e72 0x295a0d8c2850e7a 0x14241e442a781de) (w 0x191c182874e856f 0x1bac0d886cf0392 0x1cf401b80850aa2 0x140ab41b1850a)) (q (w 0xfdc23786370e52 0xa1439e8551013e 0x12640428363105a 0xde0d88693006e) (w 0x184a042c3fd1431 0x262436a89e501aa 0x19f422886d70ce2 0x68c0d381910d3a))) (q (q (w 0x14cc30e84a10312 0xb7204fc77b0d76 0x2aac1bc415781aa 0x1e120d8c54d06ea) (w 0x223c433428589ce 0xd8c41781890666 0x1bec54d881d029e 0x704356882e829f)) (q (w 0x53c18283630312 0xaec48283da85e7 0xbcc1bc828d064e 0xaec37d814f0c92) (w 0x53c2a68284829f 0x7f4549823c829f 0xaec0a7877d12ee 0x2494270859e829f)))) (q (q (q (w 0x95c4cb8173127e 0x19143de864d0bbe 0x190c3e98545090a 0x1642142c3450a6a) (w 0x148c16382790c36 0x265c14282e905da 0x19342ef82570b9a 0x11fc24286450f7a)) (q (w 0x14d432187d30a8a 0x95441f4279868a 0x1dbc1a48965094a 0x18744f481871266) (w 0x190c32585df0fa6 0xd140ce880f0c9a 0xa163248036830f 0x251a146c80b0f5d))) (q (q (w 0xbce2a2854307e6 0xc8a1a2c3d90521 0xb6401b43a386b6 0xe9646b86ba85b3) (w 0x151a1e4cacb0e49 0x190429c853d075a 0x23ac073865b0cce 0x3242ae40e788e6)) (q (w 0xfb606487dc87b7 0x7960f285bd0ae9 0x1ffa1fbc0c911d5 0x2aa445e85830a46) (w 0x205c2a7442d8192 0x22940dd86d68867 0x11660c487450d76 0x1eaa1f4c48b07d1))))) (q (q (q (q (w 0x254a234c9bd0b92 0x109401083d101de 0x49c253812d084e 0x30c21887190942) (w 0x1fe432685890346 0x14d4325861d0c8a 0x275c47383ea8043 0xfae18d8646824f)) (q (w 0x2532245c0050d75 0x12417a44a3800a 0xc6c3e544a58096 0x151e127854e8a83) (w 0xc6429d825b05ad 0x9042e9835084b7 0x14e029818486a3 0x1d1a29dc0c90fa1))) (q (q (w 0x18fc35a45578a56 0x10e02188748aff 0x13ca2cfc0c91165 0x11344be4335866a) (w 0x1e020800689e7 0x1fe44d586fd0fa1 0x272452f86630626 0x16f621182e10d32)) (q (w 0x268a2e4c31714bd 0x14f432e85cd000e 0xc4c19f86f911b6 0xba400382e68ba7) (w 0xd342ea40078582 0xb7401b42e788f2 0x173402e82c88bab 0x182c2eb86530b02)))) (q (q (q (w 0xcfc079899b0ac6 0x3cc4b7405d8846 0x1d5c18b86ba8593 0x12a620d84a88bd7) (w 0x2b4a2fac0eb0f8d 0x24d449846278186 0x24fc1b5880300b2 0x1a642ef85cd0b12)) (q (w 0x16b202cc33f05c2 0x15341e4462f852e 0xc1453143c98376 0x18fe0c58a468c6f) (w 0x19063d987d31089 0xb94324c52b0e25 0xaac4ba46778192 0x1a4e19480368557))) (q (q (w 0x1c4c29489df0e35 0x1ace38e86ad8a56 0x1b9c3778677006d 0x113c34885270e42) (w 0x1acc4be84490e36 0x213c14182dc8cef 0x1c4c32780370652 0x1ac4305870b0b12)) (q (w 0x1b9c16987b101da 0x1a442a685270e42 0x25f4224871b089e 0x29ac33b42838d66) (w 0xd8c35982830d9a 0x74415f87408507 0xca4146803683a3 0x1bd401b428d860a))))))) (q (q (q (q (q (q (w 0x17c062812885bb 0xca610b82ec80bf 0x86610b82190aed 0x5bc18384cb0b21) (w 0x127432b825d069e 0x14e42a286470942 0x192c30e86450f7a 0x14d432187d30692)) (q (w 0x1341fa444988f2 0x21403f86550142 0x61e23c81868143 0xfd639085270e4d) (w 0x210a06dc0db006d 0xcb401b44cb8626 0x7de0fb8036865b 0xda283c507006d))) (q (q (w 0xb7c01b42db85b6 0x806100803685bf 0xda190c321006d 0x37c01b4327864e) (w 0x35e06b803681bf 0xda06ac0d5006d 0x7ec01b40dd81ba 0xcc6165833083f7)) (q (w 0xda192c325006d 0x81401b41fd83fa 0x81e1658206840b 0xda2bbc82b006d) (w 0x244401b46558e76 0x1ac648580368cef 0xda359c8a1006d 0xb2c12446b99232)))) (q (q (q (w 0x4fe09f80368493 0xda165c651006d 0x1e3401b42098412 0x1b3642e80368ca3) (w 0xda367c9b3006d 0x1a3401b46e192ee 0x19c633880368d1b 0xda373c9f3006d)) (q (w 0x21bc01b46eb943a 0x1be64eb80368deb 0xda37ec75f006d 0x20c01b47119442) (w 0x1c4e52580368107 0xda394ca4d006d 0x72c01b472b94a6 0x1bbe37780368397))) (q (q (w 0xda396c9b1006d 0x80c01b468f8d1e 0xe561ca80368407 0xda33dc67b006d) (w 0x49c01b409f813e 0x6c60d88036824f 0xda398c967006d 0x55c01b414f829e)) (q (w 0x1d1416489b6806f 0x5ec04b41578f0a 0x5ee48a8784812f 0x55a164c2c11369) (w 0x55e36b818b0186 0x14bc399c4e10efd 0x1a740e4853302ae 0x55e0ea848b03b6))))) (q (q (q (q (w 0x154415d894f06f5 0x14d432287bd02ae 0x15141f9825282af 0x55c55b42538a86) (w 0xb5e0f782d682af 0x1cd608d81170c25 0x131a2bac0630ae9 0xf5e280852107ae)) (q (w 0x1ce629384e50efd 0xa1239dc32505b1 0x6f4382402b8056 0x7cc10d8444837b) (w 0x1b1a0f9c7d30f66 0x1cc2f9421b8916 0x279409d898f020e 0xed41d9842e888b))) (q (q (w 0x19d21d9c4230ff6 0x260c0cd8629134a 0x263c22280e3020e 0x11d421b81cd026e) (w 0x10be297888c8337 0x1a8a0c8c191075d 0x1144217819b0a5e 0xecc05b8191086e)) (q (w 0x14211842108ea 0x1e220c8c4e109da 0x140c8819b8a5e 0x11243a3419189c2) (w 0x140c886990e9a 0xebe297879c8323 0x185c2bc83b50939 0x1e8c30187b30ff2)))) (q (q (q (w 0xeba1d9c3af0846 0x11d41d943b589ca 0x1e3c387870a8767 0x1b1a217c3b30843) (w 0x1bf4217c42f11c6 0xecc3c781db0e1e 0x49c2978a7a8767 0x1a4c2ea41278e1e)) (q (w 0x4a405b8a3d088b 0x1e742e7860b0b12 0x49c39380650a5e 0xecc35480ed085e) (w 0x49e21181910ea2 0x1d4409385310f09 0x1a1c1598926824f 0x1fe44284129848e))) (q (q (w 0x5d44324191904a 0x8c09e820d0656 0x3340ae815904be 0x109c16485c10ad6) (w 0x5b40b782e88047 0x83c07c82ea827b 0x1ec2ad857081f3 0x4f40ad80f904be)) (q (w 0x8c1c7838b031a 0x26b4213853f086a 0xb0406681910b8e 0x19742e085fd0ad6) (w 0x8da011c2c90ada 0x1de203dc23d11da 0x4e409d811301ba 0x127a07cc68d138e)))))) (q (q (q (q (q (w 0x4f6218843507aa 0x1e140acc527155d 0x5762e9889082b7 0x5b6559877b023e) (w 0x1dfc0b6872b11fd 0x5b63ab87850a4e 0x1e140b6852b0e89 0x1ee1a0807a82db)) (q (w 0x100c1aa85650dad 0x1ec0ad826103f2 0xaec2a6844306f6 0x2acc3bd85270df6) (w 0x1e14295874502da 0xd344c2814e80f7 0x70435d86d7111e 0x14ac3a2807b039a))) (q (q (w 0x2acc3bd878502da 0x1c6c39c878480f7 0x1b9c303407b80f6 0x5b6276807a82b7) (w 0x4ea0b7c1870a69 0x36c2f5417581b6 0x5b438d83050d9e 0x208c1bf416d86c6)) (q (w 0x229c1b183670666 0x1cc429a864d0bbe 0x2a4c0fe816d00f6 0x61e0fe82df0dc2) (w 0x1dea106c7fd00f5 0x19f4149819d03b2 0x83455d836706d2 0x13c02486d5067a)))) (q (q (q (w 0x1cc416f40498012 0x61c38d87450092 0x1e0413c404982da 0x12410286d50eca) (w 0x1260ad874500f6 0x5b603d8187156d 0x1cc403384510271 0x1ec0ab853313ca)) (q (w 0x61e0b6875703ae 0x11e436a84510ce1 0x55c3bd8533013e 0x1ea0ecc1d700f6) (w 0x1eec36a420d8a6a 0x36c34982d9040a 0x190c32587d303b2 0x61c0ad8745041a))) (q (q (w 0x5b43ab81570ef6 0x141c3ab415b80f6 0x252429e418782da 0x11c4253840d0a72) (w 0x1aec04f81a708ee 0x1dec03d87650f02 0x192c30e86450f7a 0x1ec0ab84bd030e)) (q (w 0x5b43ab815b0cfa 0x1bba04fc07b0a6a 0x13b43c2415b8392 0x61e0d384a682db) (w 0x5020e4c0f3148d 0x11cc5068a11087e 0x50606287d30f66 0x12ea0ecc33315a1))))) (q (q (q (q (w 0x71c257420d899a 0x258413d876e838f 0x18ac31689470abe 0xd22107c4ff07b2) (w 0x108c3d1425f88f2 0x14d439385290e36 0x16ca13cc83510ae 0x8342a287270a56)) (q (w 0x14a425d8726841b 0x9e4332820c84f7 0xa0c2708726841b 0x83a106c20d0e2a) (w 0x1fdc32b82f704ba 0x1874107c5450c8e 0x190c32587bd0fa6 0x1c5c39185350c8a))) (q (q (w 0x9e62938727097a 0x1c74002852d0e35 0x1c84293872704f2 0x44c099420d841a) (w 0x324003427980ce 0x9ee296827a800f 0x1c6c10680051321 0xbe4390420d84f6)) (q (w 0xa0e14187150a4e 0x1c7414189bf0d21 0x1c6c10687270d5a 0x834393864904f6) (w 0x9ee01d8290841b 0xb341768215063d 0x1043e6421581de 0xc142ea404190ca)))) (q (q (q (w 0xf4401e42838c8e 0x13741fa403d886a 0x836106871f09c6 0x108c06181a114c1) (w 0xace276820c8187 0xb2616285271161 0x2192166c4890589 0xd2c2e287d314a2)) (q (w 0x1bd416e877885d7 0xf8c38788290caa 0x28ec06f867a85bb 0x14bc55242dd85ba) (w 0x149c26e86a285ef 0xc7e29586a885f3 0x39607280ef0aa9 0x231c4fb803f092d))) (q (q (w 0x9642cc85a101ca 0xd2c05e8aa0807f 0x16242b6803e81cb 0xfe29a864d0b9a) (w 0x9663a380050e89 0xcae22581db13d9 0x1e1201fc2c1007d 0x1f6219ec44b13ea)) (q (w 0x26c1db43418626 0x17bc4cc81b30816 0x3dc23d843d0b2a 0xd9c4d180ff1012) (w 0x1794301866306d2 0x2fc1b085d90b8e 0x238c2118313019e 0x224452a89df0682)))))))))) (q (q (q (q (q (w 0x14cc0a784e88137 0x1e3a07fc09f00f6 0x53e3c3852909ce 0x13b40d9c23d0419) (w 0xb641b785290f1e 0x37409d814f040a 0xd0601782de829f 0x1b920a7c0dd029e)) (q (w 0xd2606e82d9040a 0x81403882a10479 0x139c2768787041a 0x11343c78349050a) (w 0x53e00580ff029e 0x13b427584c90f2d 0xbc018820d0a52 0xcac0ed844b0276))) (q (q (w 0xc607f80dd029e 0x187c10682030c19 0x53e27084ed09ce 0x76c34685290ef2) (w 0xb2c3c342038896 0x81627684e7041a 0xc4101862501aa 0x14a43c7432b81fe)) (q (w 0xc4101832b0693 0x11fc2c8403181fe 0x14b43744203890a 0xcae07f85290f1e) (w 0xdea1a5c1fd0419 0x14521b3c5510552 0x1dc25b83e10a5a 0x122424680130aa2)))) (q (q (q (w 0x44c09c806b0e1a 0xc419581db0896 0x1bdc383403181fe 0xcae06a82de80ef) (w 0x20c21b7c1c11375 0xb9c514437f83f6 0x1abc19087e70d36 0x7f4543852f0072)) (q (w 0x21b42bb823d0476 0xe601882b30576 0x4cc0848113151d 0x36c34981cd0d9e) (w 0x3fc159837f0072 0x1a3c06d80828073 0x103c3884083823e 0xdc182886109ce))) (q (q (w 0x1c40358031029e 0x1c421bfc2b30072 0xb2c27386bf034e 0x1ac041814f01aa) (w 0x35422243b380e2 0xdfc1d9814f0de2 0xe4039807100d6 0x9ba01cc0310566)) (q (w 0xa3c053414f8066 0x1a1c28d807304f2 0x159427c8403081e 0x49c3dd86630ace) (w 0x36c0e680830dc6 0x49a041c5290576 0x4c42bb427985ce 0x1c3c3f381f705b2))))) (q (q (q (q (w 0x61a098c2790dc6 0x2dc0df8687081e 0x186432c88011106 0x4c4182885f0a7a) (w 0x8f2098c2790dc6 0x61e37081fd138e 0x43c0e0813101f1 0x61c3cb82790dc6)) (q (w 0xaec29480830d8e 0xc6018803901fe 0x3fc041c52d14e1 0xc601c8031041a) (w 0x1de201cc6710d0d 0xc207cc1090226 0x612018c0ff0a52 0xac15583c1148a))) (q (q (w 0xc843498031086e 0x7043878285011a 0x1b1c0d387be8057 0x145a07fc6930062) (w 0x3fc343802b0806 0x1c3c182832706aa 0xae01884730932 0x3fe21b800502f5)) (q (w 0x1f7c3a341138062 0xb9c36341318db2 0xc20c3c7510dc6 0x270408941a78262) (w 0x14387815a8227 0x44e01889c10226 0x1b6435e818d0cfd 0x223c3eb418d8de2)))) (q (q (q (w 0xde41998131086e 0x44c2ea8305057e 0x1942098c03103ae 0x1e3a098c1311472) (w 0xd540d8402b8056 0x27320dfc52700ee 0xac276820d14de 0xc84193811f037e)) (q (w 0x6fe0e081130baa 0xc14018887d034d 0x44c09881bf031a 0x69a098c5d50d26) (w 0x15340c3418d8226 0x63409885d50d26 0x61e2ea83050c8e 0x10dc14580e310d1))) (w 0x11cc0c38113060a 0x63601885d50a66 0x44c0c6854d0055 0xae0c385d50262)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,15100485719),(3,93694924139367856106356757),(6,119860593524869),(7,8301967165713808564359),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,36573917189971610389684249),(17,262463237818381275624458412061),(21,7121262951706640785460),(24,106113140441140),(25,129757741351053),(27,103364361871412),(28,614083547383455033781020688400),(30,841883855432506189052977029140),(31,2454424132035447047184275103490052),(32,1396149973036736519),(33,2619680881985705926677),(36,69218899068534829827498036),(40,8781690615065086386311),(41,67102725648525156399825031),(42,59848580340445931772117127),(44,1072088112953683557489525915673),(46,32039744268544210326855705),(47,1261037034399776773),(48,10330361345906179227665),(59,15436374040),(61,117658012811350),(65,136353871233065),(66,15436669071),(72,6862963503626974257287),(74,495449840583925815),(75,927846536733384838),(77,262469584900340222257155973144),(79,1031441972680376372),(80,69520577224711166858862737),(85,66526292385817),(86,6308945975),(87,10404368998033204142103),(88,299612320325443395514253123604),(89,824244503850426503),(94,66524144902189),(97,391848905400360985),(101,968354193227153462),(104,123622995529544924586516488),(106,84122639949876),(107,86321663205428),(109,86321931657268),(110,84122639835188),(111,86321663090740),(112,53332152598548),(114,14905514205390574116917),(115,2150175604651196436297927125835798),(120,15090697696477651927065),(122,14648255077280829923332),(123,14647106643980540108804),(124,9150553418602596302968),(125,1720576275129286734),(127,1117016414861115479),(128,215423027261337808645434523652),(129,6288235297788053268561628361850898),(137,1013416031245508660),(140,9150553421901131186296),(147,1116998818513469471),(148,5030515478852723785504544193970192),(152,9445602260533199929396),(158,3791548651998069488692495782028578905546489876),(159,968361341596360756),(160,1022567792110830957768873287701),(161,389329884951174371177438964367626783047694),(167,8707894630471481794724),(169,1035927981531652233),(170,11363649242107861958661),(171,1013427576855535702),(172,136904500232278),(173,1013416029903380532),(174,3579055695605426200600),(176,208924390850671),(179,66497856775239681491230860),(182,136353803845673),(183,4464589500728956428319),(186,7969714102104837128244),(187,117661570228367),(188,557121078272726585324201902213),(189,1117010367547162744),(193,67103463518288104782012558),(200,229252201357332),(205,123157584068704),(216,9187347847899916795956),(217,96768030212136),(222,9445746397714998091933),(226,66526963490847),(227,68010268698602297355395217),(228,26296350433634148407255060),(229,6235706646177697013812),(232,7674768878700193783944),(236,860240860980633625),(239,28317776298909169624835092882556359134184931999748),(240,1117016417008877632),(241,218259904036963),(242,1955580067739177459720),(243,216060880781411),(248,51177427936563469212387987541813526534),(249,15238050988080897646614),(250,10773348923201055662084),(251,95119098552372),(253,92919806599220),(256,95118292983860),(257,262472003120918834389696479263),(258,1008887688512405556),(259,774711505958502453),(260,1026913083950440500),(262,1376296),(263,7748821409414731706546521004294210),(264,12886237208),(266,421967748551135582466626908128227593756679),(268,2150190453584585946951140925186069),(269,1117016417008582684),(276,1035923583082487942),(277,1035927981531652230),(279,15089914069593136472110),(280,126455716831369),(288,1769972931565568044),(290,22817447955),(292,103915594154037),(293,2398292919408463626248),(295,25636233287),(296,102266259734690),(297,7748142940900807074601850343243806),(299,1711543784623816749),(300,963870383936372790),(301,1711537186748604436),(303,210013230948383),(304,1153035866635477154),(305,1153052361793077452),(310,15906668685),(312,20106723535092572172617941517043179542),(313,3113067),(315,124825354434387697194942468),(317,1531298097455022100),(319,126941269622481847775969294),(320,3911083585281550499844),(321,9933103156),(322,869298643609600052),(323,9445746397716004708497),(326,7121294479101243351065),(327,131402243891334),(328,1531282152656896006),(333,1441187617906565137),(334,2398355975300804952081),(339,1261038133911388167),(343,6383334645262242160775),(345,1376377),(347,16040583289),(354,1117012568181407864),(356,981897982155620454),(357,125905423990836),(358,74961702855361106359713912),(361,47830836420633),(363,11363464594522804396052),(364,103365100077108),(365,12617809972),(366,614075690214249837972197146676),(367,11007066164),(369,1013428127484076185),(370,463918594066161684),(373,227052842557487),(375,215426352397781691466688806934),(377,7748150371563726288815945375268908),(379,100615515480088),(380,136899399032856),(381,15495544278082228994074),(384,15237433991081979469849),(385,66195809909387146512580765),(387,25636249679),(390,25501851677),(391,35737819283485),(392,369330907263705117),(399,100615515471896),(401,869298643609600157),(402,103916399468596),(404,11437445230550092996630),(405,90170222338100),(406,103915459944500),(408,851282595698409525),(410,292766415063351318),(411,1441187618846146591),(413,14905446628856175190060),(414,614086269569477983949035921430),(416,81373055459380),(418,12988039110045456302086),(419,32038858784290777862602780),(420,123159731699808),(421,125905154768936),(424,262462633466165444101101944862),(425,32038674262801896899411984),(426,869299742987010207),(427,869299743725289634),(430,860288145685758111),(432,27984928821),(434,53332152991809),(435,1013416031648342176),(437,1441187618040913952),(439,7932969233844632977544),(446,27984830493),(449,436893148883689497),(450,887298196832829572),(451,126457663250566),(457,186923754921989),(458,1062975419899224116),(459,13691822212),(460,15302434948),(465,7121303503895436451997),(466,7895909078421643632671),(468,126458200178887),(469,136904633532470),(470,210013231177775),(471,136351723749478),(472,1932092070575652884),(474,136351723749417),(477,15053020595190753755202),(479,923326993851793540),(481,208913987805229),(482,932334193106534532),(483,9445602264933595324561),(484,1121502420960272541),(485,986377388634980484),(486,186923755429908),(491,1153047412446986404),(492,23623114831),(493,4026966041),(494,1035940627458949294),(498,1585320400517603353),(500,123709756268701),(501,8120606749),(502,436896996302168089),(503,869283245211238428),(504,1261043631469543441),(507,423386197285609494),(508,62569032400989367489888392),(509,554661822473859659052858130574),(511,1787965337627672585),(512,8781663611061588770958),(520,262472305868950137102397882384),(522,9150598490336890331256),(528,9150454355903871123552),(532,188022595969046),(533,1540282755445891091),(534,238710573607624726),(537,274849892430330135542183084076),(544,62870046294216368882516103),(548,544993835538202655),(556,529896674200279133167345172505),(557,186923352809492),(558,1387141674538803220),(559,1153052360450777233),(560,15369609412),(562,126459139391609),(563,193520556761159),(564,423368605099614233),(566,1071986468787331217),(574,1540281106178498585),(581,1013427574372507676),(585,9150589481488032718968),(587,767611684168060962188527058950),(593,8302016735549635264633),(594,104465886683271),(596,68010268698602297154052241),(597,14094321365498490183745),(598,8264852992934283845665),(600,963856087936049202),(602,47832312987677),(605,15436415097),(613,35737819324448),(615,15385048473319053369383),(618,3579091711206761898004),(621,1035951070872805472),(623,8412372896833289904169),(633,136903627645081),(634,210014103412791),(635,208920095055925),(639,1639370194458083372),(647,1648378493358686254),(658,229254751731762),(667,136904298913985),(669,186922815627289),(672,391842306719981593),(675,115456511409787648252166188),(679,4095636594410358423596),(683,136904230830134),(684,1769950938648330244),(685,1787965337157812228),(686,4026966036),(687,1751958533056086060),(688,1823994134176776196),(689,15237402456538739040278),(690,53331683106847),(692,53332152991764),(694,3547445),(695,227055459901495),(697,208914457567291),(698,1261037034668236817),(702,13691822217),(703,6715317457704769298486),(706,3449113),(707,3514649),(708,3547417),(709,3186971),(710,8781690628261239111817),(712,262470492037476332793191841836),(713,3514655),(715,3318049),(717,3219749),(718,3252517),(719,391843407708102681),(722,252559716987521837668862312452),(723,7674624745370176069774),(724,14942340130748496445506),(725,9187491959239500570760),(726,1783483730447679532),(727,1819512527466643500),(728,1842030525603495980),(730,16711950551),(731,1338760365869130634451910846971913),(734,436896996973273116),(735,59377185079325),(737,9150409303414520447096),(738,3383607),(740,436896996973273117),(742,3547447),(743,1540287703248683030),(744,9445602263833278414911),(746,12617678900),(749,3210048754887929675801),(751,3547457),(752,8301827554674377588872),(755,633883637795466583818462560413),(756,3514697),(758,9445746396065931976861),(760,3318111),(762,10330469445491778330632),(764,18858262548),(765,1153058408838643864),(766,3514709),(768,459420494144782389),(770,391858252256124959),(771,824242854582845526),(772,67101286662874168734933134),(774,1026900988382969956),(775,864771401797632064),(776,8301967182756440096913),(777,963850593599782998),(778,819735405523927094),(781,27985068109),(782,3514721),(783,1035908187637710950),(785,684627416702812184),(786,1008886589873487968),(787,391843406902698009),(788,657604719426961424),(791,119687567144357779625836561),(794,549700692145365843257385468049),(795,1153027619290587169),(796,725163659088871452),(797,227055728476210),(798,3210048756537197215775),(799,148569429399759833485304578068),(800,1860043277261791314),(803,991292),(807,47832447229983),(810,851275997957562420),(815,3137877),(816,26296424243129542303227924),(825,1153027620231053345),(827,1153027619090071604),(829,92918665748532),(834,210013029621815),(838,7969961801733610037300),(841,106115556941876),(844,1491011),(845,125354929758238),(851,1639370194458026028),(855,125356540370998),(856,103363288014900),(857,11611045940),(860,125904014581812),(866,169328750534692),(868,12617996332615759814681),(869,711649014467035166),(870,125905692500020),(873,1013398437381013534),(874,689133764974657566),(882,125359358943328),(883,125904350126132),(885,5608481308422950846488),(886,8264857501485405077600),(889,77378373745326065200660625),(890,103364630306868),(891,10939588632),(892,125906699231284),(894,8301904128513567621172),(896,9150598493085333971064),(897,15369609379),(898,9445746397714998100125),(900,25501900845),(901,1013416031312691357),(905,6420205617060791918644),(908,186921540362265),(914,9445602257235269116061),(916,15369273396),(918,8301741982433502363700),(919,262472003526792244406432153644),(920,7895895596213285339188),(921,126458199482454),(922,7896030709700805820502),(923,544988887064780855),(924,136903559659561),(925,842263300809064500),(929,306262368525139988),(937,7563957791726800871560),(938,306262368525123592),(944,9445602263832338882705),(947,14647012062339038109700),(949,869291495843684413),(951,210013231210558),(954,53332421361696),(956,1116972980930379896),(961,77379554359460933129224351),(970,106115355779234),(973,9187347844051626074265),(977,1540287703718486098),(978,3579028655863706583048),(980,9150598491985956544632),(982,188022797295638),(983,1387141674270367769),(985,3383639),(986,2398324448454548594696),(987,1265545583842967574),(988,2287643992258695602198),(989,210013230915615),(990,3416445),(992,59380138229792),(993,3210048751038095368212),(996,423386198091161625),(999,391851654179627039),(1000,22817726484),(1001,3383679),(1002,3137917),(1007,5838921759),(1009,7969862721992052097160),(1010,8120573999),(1011,58337607564905675761115289),(1012,56631627595863),(1013,9150310206077084893214),(1014,35738154696735),(1015,869283249036984350),(1017,3137889),(1018,77379554359460933263442077),(1019,991340),(1020,3416405),(1024,3449173),(1025,1396149973036507155),(1027,25300574261),(1028,210013029670967),(1030,8120844308),(1031,544971293200875552),(1032,1035953273654157408),(1033,869283249036443676),(1034,1860040527677186103),(1035,33551491928950896100589612),(1036,544965795038658580),(1037,1441187618577842208),(1039,1387138925356941332),(1040,633900261816938506417595457656),(1042,3416373),(1043,1035927981732978822),(1044,824254950418931862),(1049,8264848494286016135264),(1052,1013428126947205273),(1053,1071980420332527792),(1054,29140413816857),(1056,2531388),(1057,35738154885152),(1059,262470492037476332793527459884),(1060,1396151622304153638),(1061,7969714102104837128325),(1062,67),(1065,711652310518341665),(1067,3449175),(1068,3137879),(1069,136353871233078),(1071,3416124),(1075,53332622688288),(1077,3514711),(1080,3210048753788418170905),(1081,186922480082973),(1082,1992487067235100303366),(1084,9445602264932790042685),(1085,188022797295686),(1087,711652309847171095),(1088,869283245211238424),(1089,22817841172),(1090,22817841234),(1091,436879403981725721),(1092,6778667068),(1093,15369273364),(1094,126454307168284),(1096,4362510356),(1097,4362510361),(1098,68010194893611054185111712),(1099,25501999173),(1102,45084540674077),(1103,855784545655709831),(1105,1387137825643986969),(1113,391843406902665236),(1114,1823994134646661126),(1115,188022998622278),(1116,436896997308801049),(1120,1261037035473543190),(1122,819741999438700567),(1123,1396146124611698710),(1126,1261030437799796756),(1127,125358687567913),(1128,716158662482231443),(1129,53332152852509),(1132,434205),(1133,53330676514847),(1134,210012559908895),(1135,45084339052564),(1137,5838905373),(1138,26297162157928486757777439),(1140,186922815430681),(1143,25501900853),(1144,125907236135076),(1145,8120705077),(1146,59379131260957),(1147,9445746394417134690464),(1148,77379554476576516559077533),(1149,972865490711134341),(1150,7181353014),(1153,193520556793888),(1156,2287643980713756401684),(1158,27918188606),(1159,2793580),(1161,9150292209824074612856),(1163,136354743648359),(1165,391858251920302105),(1166,614073573487179781710100971585),(1167,71939277558301698171330705),(1169,869295344537821337),(1174,25502244924),(1175,25635987503),(1179,544953148775759880),(1180,8707899145068238733486),(1181,1441255788969967648),(1182,1720568578212225056),(1183,175926223003680),(1184,210013231112254),(1185,7637744768021773295756),(1187,269902968788186869195566759980),(1192,15301525545),(1194,22817759300),(1195,614083549412826601206813065336),(1197,56628540252207),(1198,77379554481079565961142425),(1199,35737819144221),(1200,14942340134597927993410),(1201,14610298741271156064322),(1205,62870636662092569238446220),(1206,7674633752569565028492),(1208,25502195789),(1209,27985223757),(1214,16711876801),(1216,125907840303268),(1218,51681207689245),(1221,188022327271455),(1223,972865490711117959),(1225,56631359103041),(1226,186923754954777),(1227,8121073726),(1230,53330676457503),(1231,126456051449897),(1232,1387141674270367764),(1235,1387138925356883993),(1236,11806208971389683367967),(1239,11437373172956055117849),(1244,1540278906819698713),(1246,1396146124611641369),(1247,16711950489),(1248,136904298733721),(1249,1878054926186635317),(1250,8191327264457945768071),(1253,262474118076930293647676858374),(1257,32040297805993102333558828),(1261,136354743959582),(1262,711647912471830561),(1263,6510272567),(1264,25501802525),(1265,25501802541),(1266,74961665921310322167300244),(1267,1396220891536728102),(1269,10330316306611035054088),(1271,207263780839455),(1272,194065949990917),(1274,47833118138390),(1276,869295345141883030),(1277,3468379712770348843016),(1279,15369273493),(1280,22817841243),(1281,9445746381771072995481),(1282,210014103674967),(1283,1071983718934298758),(1287,27985109069),(1290,1441249191900143648),(1291,32947139744644019507281964),(1293,454881156228349960),(1297,210013633912911),(1299,8264965591174996852832),(1300,125354795540508),(1302,10773209311612607176708),(1303,1387144423049437204),(1304,1842008533156143110),(1305,9445746381770133381279),(1307,8302007711304795758740),(1308,10939957300),(1309,9150409306713055330424),(1310,1116978479696379925),(1311,9187491944945446731924),(1313,1116971880478351369),(1314,9150301217023463555192),(1316,436896996973273113),(1319,125354526957592),(1322,47834057941047),(1324,127001042673703),(1325,53332152909846),(1326,1008892084881121333),(1330,1121521666641133592),(1331,9445602257235134111805),(1332,16710942774),(1334,1026943871618064480),(1336,136354877866025),(1337,126456723087424),(1338,8264843959344669401113),(1340,126454038077464),(1342,702645111263600673),(1343,126458870407264),(1345,125359358795872),(1346,1026913084621398046),(1347,15436906617),(1350,126456051998774),(1352,125354527105048),(1353,7895967656007152246870),(1354,1153048512159940783),(1356,66526963810336),(1358,1860043276791570457),(1359,125357211459648),(1361,193520556679200),(1362,126454038732824),(1363,210013633626159),(1368,125358687854678),(1370,711647910324084761),(1374,1261029338288168967),(1375,1387137824704405529),(1376,9445804949456010133638),(1377,35737819152413),(1380,35736275640349),(1383,1153027618351866013),(1386,1548409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676070,get4 s2676070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a098c54d0261 0x44c01581310c8e 0x1e3a015c5d5060a 0x14ac01541138a56) (w 0x834015852f14e2 0x14ac33d85c28263 0x28e4142813113f2 0x2a1a098c02b0baa)) (q (w 0xacc01582cb0a5e 0x1bf407f402b8262 0xc44e0813182b6 0x61e0ed811f0dee) (w 0x1fbc0d8867706a9 0x1ecc3d184830db2 0x2dc2b487d10bee 0x108c08f86f70056))) (q (q (w 0x1534018839f030e 0x108c2398640831b 0x2dc0d3c7d10bee 0x1e3a0d8c0310056) (w 0x6340d881bf89c2 0x2dc4064187830e 0x63601884230056 0x4c2035c06b0419)) (q (w 0x634387803103b6 0x1e3c23385688263 0x1f443fc86190262 0xc401580b7031a) (w 0x262c0ad86dc8263 0x47c03b852b0e96 0x2dc3e885f70f66 0x61c01581310a4e)))) (q (q (q (w 0x277c1d5402b8062 0x61c01587890062 0x1af2015c1310a4e 0x1dc4e087470f36) (w 0x285a018c11f0a4e 0x97c29c89e3075a 0x1b443de861b0cce 0x1e8c567860310d6)) (q (w 0x108c3a5874d0fd2 0x1dc015879b08e6 0xc6018811f0a4e 0x1534018852b0d69) (w 0x277c018c02b11c6 0x61e26786028263 0xb04211898b11ca 0xf2452e418d873e))) (q (q (w 0x27043c4818d0db2 0xc408f852700ee 0x8a018c1310056 0x10644ae40238636) (w 0x13cc03d407788d6 0x1472018c5330062 0x8e410641318a06 0xce414c85b0831b)) (q (w 0xdac117836906da 0x75e15a826e8363 0x1874489803b0689 0x198c33386c70ff2) (w 0x1e7c1a687bb130a 0xac05b84790062 0x153a01dc031024e 0x149c3bf41fd87e6))))) (q (q (q (q (w 0x1aac0e586ca845f 0x6940c7866e8397 0x1b5c00286e28473 0xe601c8778847b) (w 0x214c36c81950d3d 0x29f453a869e84bf 0x640c786ca84df 0x1b5a13cc0dd01aa)) (q (w 0x63c11e428b800a 0x8f6227844b0436 0x1b2c0d2806d0cdd 0x1b433642ab8d56) (w 0xaac0c781990032 0x4dc4c7813b020e 0x8e410d40198312 0x4e429880670a56))) (q (q (w 0x8f400c82790166 0x1434340198312 0x86c0d280b38cfa 0x3c17180670a56) (w 0x108c46f40678032 0x15425d8785031f 0x86c0d280b30112 0x19c09985ab016e)) (q (w 0x3c29782e30752 0x3e00c810d0312 0x112c3bc80050e61 0x4e42d580dd01aa) (w 0xb1202ac10d0266 0xf2c2958731000a 0x3541df83c50196 0x47c10882e101ba)))) (q (q (q (w 0x1404f8ab080cf 0x1acc19740cb8896 0x1de405a814d006e 0x1b422783630196) (w 0x112c10d81a50166 0x1540338a37089e 0x62400c810d001e 0x14bc25d400f86c6)) (q (w 0x640028a928033 0x234451b844b0e5a 0x66007810d01b6 0xde25286b306b9) (w 0x6401b83410ef1 0x43451f872d11a2 0x36c1b1811f0422 0x21643d14019801e))) (q (q (w 0x1e7424188dd0846 0x82404f84bb0dc6 0x6644ed40558896 0x6416580730166) (w 0x36c09b844b147e 0x14bc02a8189001e 0x36c0c48a3f026e 0xb1202ac019001e)) (q (w 0xf141e580050a56 0x8443738049077e 0x44408a8363023e 0x66401c4049820e) (w 0x181a01cc1890dc6 0x6641454067800a 0xe4033806d0166 0x444083812f0a56)))))) (q (q (q (q (q (w 0xe600c8055022a 0x12408a80051561 0x36c0c480390266 0xcf43714049801e) (w 0x4ec071844f0092 0x36c00c80390266 0x1b6a007c189001e 0x149c37386dd09ba)) (q (w 0x38c4fa86e30d96 0x1ec0838111021a 0x6743654019822a 0x277425640398c4a) (w 0x67433d8a6c8093 0xe400c86e701ba 0x3c0868111020e 0x6a40e58a8480ab))) (q (q (w 0x12400c80550db2 0x44408380390dce 0x4ca00cc00f021a 0x640c480dd0682) (w 0xdc46886248073 0x47c10880db0266 0x3c1028112806f 0x1560c7877a8093)) (q (w 0x1af402480b70a62 0xd8c0c486d9006e 0xde01c8019001e 0x2dc29881a70d75) (w 0x6a406d852f0d82 0x14ac29889e48073 0x3c0c480370072 0x27bc3bd40198032)))) (q (q (q (w 0x14ac3c785310a6a 0x3e0078019033a 0xa2a00cc19505ee 0x1cd200cc0190a62) (w 0x143094037800a 0x57c20d84408073 0x12c308817d0026 0x12604483e905e2)) (q (w 0x1b341068005119d 0x12417a835d055e 0xbdc00881ab0166 0x37c06b80370072) (w 0x3c0c485310506 0x58a00cc0190a66 0xde03e86b102f2 0x37c35c867b08c9))) (q (q (w 0x1be201cc52f144e 0x204426d88290caa 0x6bc37f852f0072 0x3c00c825f05ee) (w 0x44c0d7831e8033 0x28a01cc00f0032 0x37c35c807d0412 0xfa451d841505ba)) (q (w 0x1261af808d0a56 0x28ea01bc0df006d 0xde32a80370a56 0x12401b852b0e1d) (w 0x1b8c0ca86a8806f 0xe401b852b0093 0xde00780190312 0x1bac31186b9149d))))) (q (q (q (q (w 0x1a8c345811b022e 0x1aa433585270332 0xdc00c8151001e 0x1ae426e868080cf) (w 0x149c314868301be 0x2ad4343811b022e 0x6401b80670356 0x6ac2958686806f)) (q (w 0x64007831f0032 0x64007831e80cf 0x1c04040844080db 0x169c1ae8635094a) (w 0x28e20f870f0112 0xfa44b680810589 0xbd430882dd0452 0x2ce051841f0a5e))) (q (q (w 0x195410086f50ef1 0x28c059835f06ba 0x65429586e30e1e 0xe401b806700da) (w 0x1aa200cc1890032 0x14ac01bc6c70342 0x9bc298848a8073 0xbdc00c81a1001e)) (q (w 0x3c00c8039001e 0x661dc8486801f 0xe5a01cc4e10c3d 0x19e1cc83850e06) (w 0x1fdc036c4f90989 0x13e02780968147 0xc0a04bc4951389 0x11ac25440b3849a)))) (q (q (q (w 0x35620e81d08197 0x285a028c51300a1 0x6544d4411189de 0x45627789468227) (w 0x83208bc2ad0419 0x7dc106411b8562 0x57e150820c829b 0x8320bcc2b90419)) (q (w 0xaf4106417d8576 0x676152820c831f 0x8320d0c2a30419 0x1cc10641a58466) (w 0x1c6038820c80e7 0x832037c06f0419 0x7ec106406980d2 0x6a610e820c834f))) (q (q (w 0x8320e5c21f0419 0x89410641d18442 0x7e60fc820c83ef 0x8320fdc1ff0419) (w 0x8dc10641ff8446 0x82611a820c840b 0x81a106c23b0419 0x8b403c4207845a)) (q (w 0x87627782f280f3 0x203c1b4825504e1 0x8861a584c8843f 0x81a111c5290ef1) (w 0x81e26184c904ce 0xe6111852d0071 0x7a60f481eb0409 0x7a20f5c2210c19))))))) (q (q (q (q (q (q (w 0x7a608f821102fa 0x13b403384e703d5 0x2b4297861483d7 0x184c270861f08e6) (w 0xe425140ad8072 0xf2c1e280ad0c4a 0x2b627681e9077e 0x14a430a89df0c25)) (q (w 0x1de44df86250a56 0x81c26f40ad815a 0x81e2e485bc83d3 0x1832108c17d06f1) (w 0x18dc438422389ba 0xe7c29586150f86 0xe4309817d0a9a 0x187c05686230192))) (q (q (w 0x224c30742258a4e 0x8960568623044a 0x184c05680ab0c45 0x7a430f40398072) (w 0xe43bc8527044a 0x139430f403980ce 0x88411140ab8a4e 0x187c01c80670156)) (q (w 0x7aa033c7790a4e 0xd4a055c0670072 0x7a61e180ad925e 0x7ae0c781d30bc1) (w 0x17c2d2422380fa 0x1e62022c045073e 0x1d72112c79f0a4e 0x8a629386a30062)))) (q (q (q (w 0x8b608d819d04a1 0x8ce3c2839f0d91 0x148211ac48d0599 0x1064280817d0aa2) (w 0x6860d0896a846f 0x11e05480470149 0x2aa11cc02d00f1 0x940fa423b80d6)) (q (w 0xc2c16186c505a2 0xb62012c59b0482 0x29fa06ec0dd034e 0xd2c39441f58a4e) (w 0x36c02a86bc847b 0x8f45414055816e 0x20ca120c5270f12 0x93609b813900d6))) (q (q (w 0x1bb441980710275 0x18e436c824d0216 0xb04188863d0d7a 0x14ac3a384230482) (w 0x1e241cf80310eb2 0x209c0c642418a4e 0x1bb40fd818d8366 0x199c255810d0216)) (q (w 0x13742e7878710d6 0x149c3c480e3025e 0x90421180310eb2 0x1d6430286d88217) (w 0x149c3c4839f0062 0x15416f412f8846 0x26a02ac0310eb2 0x1da402a8241867e))))) (q (q (q (q (w 0x1d6408f84370f16 0x15629587470062 0x19a126c1f91505 0x6140a281470122) (w 0xccc04d40678302 0x1ecc43d846f00ce 0xb3c35e86390b76 0x1da418982c10622)) (q (w 0x14cc08f878b0dfe 0x1e241cf80310eb2 0xc60b584230a4e 0x934018834b1505) (w 0x4bc08585270f12 0xc62ab805503da 0x149c3c481fb1505 0x14ac0c640558062))) (q (q (w 0xc4004807100aa 0x149c3c484e50a4e 0x66c018c1bf0013 0x19e185853c80ab) (w 0x95c23d821d0a71 0xac3ac833f1012 0x1ef432685df0ed2 0x1f4c3228a0f097a)) (q (w 0x1543a385350c86 0x274a048c0090f1e 0x2f417589c300ce 0x1e2c25e84230122) (w 0x190c32287bd0062 0x1e3c02a87470a6a 0x243c786e50012 0xc603981328013)))) (q (q (q (w 0x9e0148027103d 0x2a9a014c30b08b9 0x5340d940558686 0x2460e5804b04a2) (w 0x3400980170155 0x4e0ed837a801b 0x179a00bc1d50e09 0x244102409b83aa)) (q (w 0x42e209800c8123 0x23dc47c80770019 0x144560407783b6 0x5f404d851303a2) (w 0x1364026820c80a3 0x98428981d1140e 0x5f41bc837b050a 0x1ac0388038809b))) (q (q (w 0xc605b80308073 0x2aa097c0090ef5 0x67404881b300e2 0xcac06d87130e76) (w 0x23c006418d8696 0x6fe0e6884a833b 0x2aa0bac1cf02e9 0x2e00a800b0022)) (q (w 0xe2008c12f0d3d 0x27aa00ac13b020a 0x203a082c67900c6 0x16a4068833b013a) (w 0xb8434c84070776 0x6bc29a864d0b12 0xac34a409d881a 0x1fc0eb40d18e7e)))))) (q (q (q (q (q (w 0x97429c413b8a06 0x18c2db41cb8c8e 0x7ee1f586b480c7 0x14e0428053070d) (w 0x6e43a9819d014d 0x67420b800c833b 0x23f20cec18f0ea6 0x1562106c4f109ea)) (q (w 0x1c2bd8435004e 0xb0442680410206 0xcc0eb4007848a 0x2a32019c50303f2) (w 0x572020c5310a5a 0x6ca081c041086e 0x24dc0f68057142a 0x40c06481af1146))) (q (q (w 0x19342b685df0582 0x29ca081c0410a6a 0x1a081c1030a5a 0x7343dd86470ed6) (w 0x19342b685cd154a 0x190c3e986450ff2 0x40c296817d0a6a 0x10d2081c041086e)) (q (w 0x19143fc821d804e 0x14d4326856d0192 0x1a64270803e848b 0x91612284e705c2) (w 0x2232081c0410206 0xdc2126c64506fa 0x204c182833302fa 0x191c00386890d6e)))) (q (q (q (w 0x10dc0ae89e10f76 0x1fe4326856d0b9a 0x190c3e986450f7a 0x1e02085350206) (w 0x8438c84c10f25 0x97617086991452 0x97425e821d007d 0x133400380c91146)) (q (w 0x15b43fc8103049a 0x14d434c864d0c8a 0x1e02082e10582 0x102424d81b10775) (w 0xa3c28d403f88e2 0x6760dc819c8207 0x53a0d8c2750a9d 0x53e08d850303f2))) (q (q (w 0x112c41c889505c5 0x6a417a421d839e 0x97618c82d6849b 0x4aa12fc00b159d) (w 0x290a095c3ff0ece 0x1c2a130c05701aa 0xd3c13f42678016 0x1c407c426f902e)) (q (w 0x112c2a8807684e3 0x1f403783f880ef 0x6ec04781850232 0x20f4363411982f2) (w 0x1aa442d81798582 0x9d642089a0830b 0x25843b389f11545 0x16bc2d688670f72))))) (q (q (q (q (w 0x9e613a830b0632 0x111c037804f0251 0xd540dd849312ae 0x1e92027c00b0d0e) (w 0x4a63438a43081e 0x6c2168a2d0e85 0x14c223895701c6 0x6e0dd84930232)) (q (w 0x1d5426e86a70f81 0x6c1e7826112c2 0x1ddc13c81290666 0x157c315859d0b5e) (w 0x1e744ad83190b5a 0x6e3cf82750616 0x58c11580350411 0x47403e806f011a))) (q (q (w 0x111c4ab81830292 0x124c08c8053001a 0x59a01ac1bb02fa 0x68449c80ab07c2) (w 0x20420e806900de 0x5f401a83bd01aa 0x141449c40358376 0x1fc4a1804f083a)) (q (w 0xd41ad83550142 0x115c00d81ad0d0e 0xc140dd82e102fa 0x1aa43c7818504ea) (w 0x16b200dc52d0016 0x6a01ac30b0632 0x1b8a00dc6a90192 0x1e3c354801b110e)))) (q (q (q (w 0x224c3b1401b90b6 0x160a00dc6a90036 0x6c032812d06fa 0x1aa4060878f0346) (w 0x14e0058760809f 0x18842538405007d 0x4b42c385890bba 0x14e201fc06509aa)) (q (w 0x101445181ef022a 0x10c422d84a70a46 0x20943fc87bd0c42 0x1d542c185890716) (w 0x3243bb88cd09aa 0x452046c4eb00ca 0xf6408cc4250716 0x188421884350a72))) (q (q (w 0x160c2c487f90f7a 0x10d408c85388253 0x4663fc87bd0862 0xbc0a381d704a1) (w 0x25b411c807902c6 0x10740408501008e 0xbe00582bf01aa 0xdc41aa852d0141)) (q (w 0x38c0178493088e 0xc6418281291182 0x1b8c34382bf07b6 0x2340c48197035a) (w 0x1ddc22b84eb0f2e 0x1aa4064878f0036 0x2c3b1804f0d8e 0xf4423b8114805f)))))))) (q (q (q (q (q (q (q (w 0x14e425084a71206 0x1fe43de8621086a 0xfa027c5830b12 0x6bc06487770f3e) (w 0x6c3c786a9005e 0x1a1c52189ea8037 0x230419987b6805f 0x1d4416080eb06ea)) (q (w 0xc140c8403f8d52 0x23040ea8583007e 0x1d4401180eb0d8e 0x1aa406487770f3e) (w 0xfe00582508047 0x1c9203cc00b06a9 0x2c32a408d8016 0x35600583228143))) (q (q (w 0x1bca094c00b0f05 0x2c3ca412d8016 0x58e00587e6828f 0xd5a0b3c00b0fe9) (w 0x2c1ae41838016 0x68600583a2830b 0x6320adc00b02b5 0x2c028418d8016)) (q (w 0x26e005809a80a3 0x8b2026c00b0099 0x2c04841ad8016 0x2460bc86a88017) (w 0xa9c0aa855b0069 0x16242b682eb1006 0x10d42ff85f70b9a 0x3242ae82c1071a)))) (q (q (q (w 0x171c2428118806b 0x1e437189bd08d2 0x1e7c01a87970066 0x157418c83050eee) (w 0xc141bb83330192 0x2440ea80c90aba 0x1d8c0be801b0aa2 0x11b201ac85b0d52)) (q (w 0x11e02380a5051e 0xd640c1826904d6 0x107c0ee812d06f2 0x15f40d940918aa2) (w 0xafc29040a5898e 0x16fc34384f9083e 0x1b8c12f86c703ca 0x15443a882c10046))) (q (q (w 0xd4032801b0ec6 0x9941eb40238d52 0xbfc231803f001a 0x12cc30881810492) (w 0xafc247835900a6 0x62c34386e3083e 0x23342ba80e30312 0xc6c0c885831182)) (q (w 0x6c3b1855102a2 0x13ac3cb80c90046 0x97a029c0350d52 0x14c363812d8aa2) (w 0x60a0aac01b0ec6 0x7542a8837711e2 0x21c109826e82f3 0x14b414085910f3a))))) (q (q (q (q (w 0xaa405982c507ce 0x5c0bc8293028e 0x10942a887770f3e 0x5c4c08234802f) (w 0xc1429188a303da 0x64412e80290862 0xe3c1c588250ff2 0x1d542c185850712)) (q (w 0x19404c8193005e 0x13ac3cb80c90046 0x14c36380350d52 0x554371801b0ec6) (w 0x60c0f6813a802f 0xc1429183c71146 0x20943fc81910862 0x14340f8402f8192))) (q (q (w 0x17fc2b6854904ba 0xf9c29682910f3a 0x11a043c7770f3e 0x107c0ea85010102) (w 0x14240984047857e 0xc141e385490306 0x8d414387a9010e 0x3a40b98171008e)) (q (w 0x160c33188c1119a 0x1a1c20f82bf005e 0x6c3b18551002e 0x13ac3cb80c90046) (w 0x14c36380350d52 0x1aa444981550dc6 0x6e46c86c6802f 0xe2011c1270dc5)))) (q (q (q (w 0xbe087836f11a2 0x244a01ac07906e9 0x11e3cf80b704f6 0x4e409b80d30071) (w 0x3e401c81be80a7 0x1e5a040c0530212 0xc1427d81630066 0x19c29c89e3102e)) (q (w 0x196c2a1876f0a7a 0x1ddc2fb85fd0fa6 0x1fcc1ec403382fa 0x11c01740879446) (w 0x6c0438033005f 0xba019c79d002e 0xc1429e86591002 0x734019833306e2))) (q (q (w 0x5c00d808702fa 0x1f407c402f8f3a 0x1a1c03980a90266 0xec2b28403081e) (w 0x73401786e3024e 0xbe00b801b02fa 0x5c00d81cd0101 0x29c401787628067)) (q (w 0x10dc0ae885a805f 0x1e3c00b802f023e 0xce0198762805f 0x1ea409a80971225) (w 0x73c225821d021e 0xe201dc0170036 0x20e401d80850c12 0x6c0e7810f091e)))))) (q (q (q (q (q (w 0x28ba01dc017005e 0x4d405b83131082 0x5c00d81cf0896 0x1a1c039822301f2) (w 0x14c43a884cb0332 0x6c00b844b0066 0x1394017803b0dc6 0xd200bc52d0f3a)) (q (w 0x6e04681bb022e 0x6cc26383dd0af9 0x90c08d850303f2 0x5e2948016805f) (w 0xce10281530365 0x49201ac2f90d41 0xee3438a43033e 0x18fa023c701038d))) (q (q (w 0x5f453340738182 0x167c4d787af0aa2 0x172c2e0878f0fd6 0x1d8c3a883b107da) (w 0x5c3c286a90192 0x1aa406480e080fb 0x2302040c0170f0a 0x1fac2a882110bf2)) (q (w 0x1f41ac80810f1e 0x1d8c3c280c90846 0x1f6354801702d6 0x2060dd80d506e1) (w 0x1e141cf88b90d51 0x13941084085802e 0x2143c787eb0aa2 0x1d441ac816b0f3a)))) (q (q (q (w 0x1e14354807d01e6 0x1d4429780170ec6 0x5c3c2807d01e6 0x2a5404d407d8d52) (w 0x1f3c37140858aa2 0x5c3c2839f00fa 0x180c3fc853a810f 0x11d4354879d0466)) (q (w 0x5c3c2807d0dc6 0x1aa44438750812f 0x25c297807d0dc6 0x1ce18d8072812f) (w 0x30401d8a9d0b01 0x1d4413380910d8e 0x1b8c076879d010e 0x1aa400b878500fa))) (q (q (w 0x1d8c0be80970f1e 0x8fc13e81428077 0x3d42c786330a1e 0x17c23e842b0a92) (w 0x16042c9886b0cd2 0xe7418085cb0b9a 0x1f3c039834d137a 0x1d42039c48301da)) (q (w 0xec26680730a5e 0x1b8c35480170f0a 0x1394039403b80fa 0x1e1403e86e30ea2) (w 0xee01d86a9002e 0x1e1403e85410dc5 0x1082039c6a9002e 0x1b1c01d8763012e))))) (q (q (q (q (w 0xd7c126403b80e6 0x1aa4449803a80e7 0xfec1fe81768077 0x6c0af80d480fb) (w 0x296c3c2401b811a 0xc43434087802e 0x187424e840f05a2 0x14f432e865b0ada)) (q (w 0x5c3c282c108e6 0x21c071803b0382 0x234c36340318ec6 0xbd40d4817d0102) (w 0x1d8c018875106b2 0x5c3c2808701c6 0x1e1407e81268063 0x1d8c01886e3002e))) (q (q (w 0x277c3c24031810e 0xed43a84087802e 0x8a018c031010e 0x8c43f1408d86b2) (w 0x14bc17a837108a2 0x73424c8359021a 0x1d4418d86c70046 0x1d8c0188305010e)) (q (w 0x2242011c0170076 0x296c1b283a110ea 0x236c00b8785010e 0x8e01183130046) (w 0x12fc3cb82370149 0x17dc2b6863b05aa 0x33447a88730bfe 0xb0400b87850846)))) (q (q (q (w 0x9ac36383050ea2 0x280c17e833104ca 0xec2a8817d0026 0x4e3b180230f1e) (w 0x1544009801b01fd 0x1e3c00b87850ec6 0x1ddc12040138046 0xec08f87850f3e)) (q (w 0x4e3a88013002e 0x76c2a8808d0421 0xb84011878f0076 0x7e448b401b8026) (w 0xbd40c2811b0412 0x1b1c099891303fe 0x181447186e30c72 0x108c00d87630046))) (q (q (w 0x4c297879d073e 0x247400b87850076 0x6c3b1803b0026 0xc600b87850846) (w 0x1b1c0a289130169 0x1d8c30288e30dc6 0xe7c03584230036 0xe4083852f0f3a)) (q (w 0x1e1401d80130062 0x4b43b14013802e 0x1e7c3bb80ff0482 0x12d4363803b023e) (w 0x1d4416080230f1e 0x4a00dc0170f0a 0x4e00d852f14e2 0x14a00dc07b0d39))))))) (q (q (q (q (q (q (w 0x1ce200ac1b7002a 0xca011c013002e 0xc651981290486 0x16ec2e289bd0dae) (w 0x153429382e10f5e 0x25f408f845302fa 0xe600b80130eae 0xc1418d845906f5)) (q (w 0x5f42a687450072 0x14ac00980170eae 0x8e01188930026 0x19840e483330ce5) (w 0xdcc0ec83ee8073 0xe4182831b06f6 0xfda01cc0c90c9e 0xc436888c50906))) (q (q (w 0x47c4be84530a4e 0x5f40098039002e 0xc6009852b0046 0x149c3ae80c905c9) (w 0xc4011873f0026 0x1cfa018c0130a56 0x15343ac83ed0a56 0x8c00980310a96)) (q (w 0x167c3a540319126 0xc400985270046 0x4a011c03109ca 0x29e2011c0230a56) (w 0xc600980230a4e 0x5c01189df0035 0x14e41d681108073 0x186c333806713c6)))) (q (q (q (w 0x22dc301886b0f7a 0x5c011801b0846 0xec23987e88077 0x6c0098229073e) (w 0x1eb201dc0170046 0x11cc1b2899d0202 0x2fc01c83610c06 0x8c00d8891019e)) (q (w 0xbba01cc03b002e 0xb041a6898b030e 0x4a434a868b10fe 0x152c211802f0a56) (w 0x6c29386a3073e 0x444df869702fa 0x8c00980170072 0x444df86a3149e))) (q (q (w 0x4c29380170072 0x2134120402f8046 0xe400889bf0d4a 0x8c00d802f0026) (w 0x14ac34a402f802e 0xe400889bf005e 0xc400980170046 0xe40088013137e)) (q (w 0x2c2009c0170046 0x4c29a86430282 0x8e2708012802f 0xbe36085750d05) (w 0xeda018c4ed0025 0xe644b81b50816 0x17c13b403b8b2e 0x19e18380fa80bf))))) (q (q (q (q (w 0x1d12035c2450025 0x1ac3a38013000e 0xf64441811880d7 0x19342b680c904b6) (w 0x1ef4325861d0ff2 0x1ee00985350c8a 0x1ee03d85310ec9 0x1ac03d85310ef5)) (q (w 0x279a035c01309da 0xa415383771396 0x15440be80c9051a 0x1624360875d0da6) (w 0x26f405e856d134e 0x190c175864d0b9a 0x1e203dc0130a6a 0x14602881a1029e))) (q (q (w 0x14d4403852d00f5 0x1d5a03dc06b0026 0x236009808782ae 0x15440be83ef0ba1) (w 0x13dc361828d132e 0x26f4046807b09e2 0x15b42e689a7100e 0x14d432287bd0c9a)) (q (w 0x1ee03584990026 0x236435a80510d5d 0x1d2c009873f0aa2 0x14d432283610da2) (w 0xadc04240518026 0x412042c5510a3e 0x236435a8085083e 0x19342c4817d0192)))) (q (q (q (w 0x1cfa042c0130a6a 0x1d2c0288085100e 0x1ac009853500f6 0x1ac298808c80a3) (w 0x23cc009405180a2 0x4c276805100d7 0x165c02d803880a3 0x2af40228481108e)) (q (w 0x231c02f80e50ac2 0x1e2c06280b90852 0x2f407989af05d6 0x173400b89a70162) (w 0x1ef4326856d0b12 0x17a432187b30c8a 0x5e00985350c96 0x1f426c81d10101))) (q (q (w 0x17c284833301c6 0x28140be81bb0a8a 0x1d1c39f86d108e6 0x162400b874b03f6) (w 0x14d432187d30c9a 0x1a6402884370026 0x3b4241805e802f 0x14d432685890c86)) (q (w 0xec42340398026 0xee00980bd01ca 0x24b42a8817d10f1 0x2af40c4803b09ee) (w 0x1694022848100b6 0x10a4463805f0666 0x26bc17580c50172 0x17344d380b101e6)))))) (q (q (q (q (q (w 0x1ef4326856d0b12 0x17a432187b30c8a 0xe400985350c96 0x7f42a2403b8932) (w 0x96c0148351132e 0x19143de864d0ada 0x4c29a86430fa6 0x126401d8258808b)) (q (w 0x4c34c8039002e 0x66a00bc051086e 0x28143c5403b875a 0x324022405b89e2) (w 0x1f4c02d82e10076 0xee00985350c86 0x1ecc4dc83810071 0xe600985350c86))) (q (q (w 0xee00b80510076 0x7b45198abf0d55 0x24401781f7040a 0x7842a8817d04ce) (w 0x162429980170076 0x4c29a864d0ada 0x13b40288039086e 0x42a00bc06b0026)) (q (w 0x138400b402f8832 0x14b435140178026 0x1a5201cc0170d3a 0x19c1db403b8a5e) (w 0x149424b843b0872 0x78c0008027003e 0x206401485ad03be 0x17a43e986450582)))) (q (q (q (w 0x168c00186310c96 0x190c175856d004a 0x4c29a864d0b9a 0x9c00e83b68003) (w 0x16b407b824f060e 0x15b434281f301f6 0x192c2f487d30c9a 0x4c29a864305d6)) (q (w 0x5f456a83768007 0x22044cb83330aa2 0x1204239850f0d3e 0x9431880010006) (w 0x213432784e705d6 0x19342b686970d4a 0x1a8c01d85350c86 0x2f40098039002e))) (q (q (w 0x5c00986a30076 0x4c270801311e6 0x20ea000c01309da 0x23cc043400382fa) (w 0x14b40008013025e 0x201c03b875c802f 0x446c8535111a 0x5c3c4877f0026)) (q (w 0x181c038884a802f 0x2200ec00100a6 0x4c00b8001000a 0x277c40387568013) (w 0x4c26680090a6a 0x4c2668009000e 0x1a142a3887a803f 0x1ecc0048473140a))))) (q (q (q (q (w 0x190c17580bd0fa6 0x1b52012c0130a6a 0x1b5c029801501b2 0x1eec40980250962) (w 0x400f82c113c2 0x190c3e986450f7a 0x4c29984510a6a 0x1c26680090932)) (q (w 0x5600984cd0012 0x1ef429788ef0e7d 0x4c29a80150c8a 0x1abc25e820e803f) (w 0x1f4c297861d00b6 0x1914321864b0f7a 0x126400a884d0a6a 0x133400484730026))) (q (q (w 0x1f4402187ac804f 0x191432187f90f66 0x213400985350892 0x73400e402988e6) (w 0x1b5c22883a50002 0x9c3a281f71246 0x12642998001003e 0x5400984cd0012)) (q (w 0x4c2668009000e 0x2601180088003 0x5600980010e65 0x14d401286410c85) (w 0x4c2398423151a 0x180200ec0090002 0x427087990052 0x2400e82e10026)))) (q (q (q (w 0x4c0038001802a 0x1c2708016800f 0xc400084370026 0x1e1e981148003) (w 0x14e2004c527133d 0x411e401380da 0x5e296879c802b 0x7600a84ed0105)) (q (w 0x12642a98161132d 0x5400e816c803f 0x8e2768014803b 0x434e802b0ead) (w 0x11cc39b857e804b 0x13b4000801d031a 0x9c39b8694804f 0x81c3a84027803a))) (q (q (w 0x72013c01d004e 0x401380d113be 0x4e3de8012803b 0x9e000834b0145) (w 0x27445a85b9053d 0x2a642538477007a 0xda43f2825501de 0x83440d8903043e)) (q (w 0x16242ef81af067e 0x1f4c32287f90c9a 0x14d4325861d0c86 0x129c23880068053) (w 0x10ca003c93d0942 0x13d449780ad081a 0x1864331881b07ca 0x1dd423b80130bb2))))))))) (q (q (q (q (q (q (q (w 0xcfc184831510ce 0x41a581af1086 0xe64ff82d88063 0x1e7c01887630d26) (w 0x14e2018c0010696 0x188432e8669000e 0x6bc421831500b2 0xe60008038800f)) (q (w 0xc43cf84bd000d 0x7401187510d32 0x1e7c07980e68077 0x20c3c2403d8002) (w 0xec0188151007a 0x1a6400e80230ea2 0x13c18e885e8063 0x222a01dc1a30b06))) (q (q (w 0xec46680010696 0x47c51e81a3097a 0x1a6400e80310d8e 0x277c04f401d8046) (w 0xc6000801d0a52 0xc406889930e95 0x742938529013e 0x14a400d40318002)) (q (w 0x74299869513be 0xc9416d40318062 0x1f54106403b8002 0x1e524800704e6) (w 0xd2c42183050071 0x12f40038001035e 0x153429485fa800f 0xf627280148073)))) (q (q (q (w 0x149c34c80070eba 0x74018811f0072 0x2400e40078932 0xcb2003c007002a) (w 0x416d401d8002 0x10e00082de8063 0x1752022c0010401 0x416c404f8002)) (q (w 0x14e00080a080a3 0x4fa02cc0010d71 0x4346405b8002 0x19e00086e680bf) (w 0x1cb2035c0010de9 0x41a3406d8002 0x1de000839480e3 0x36a03dc00101ad))) (q (q (w 0x4349407d8002 0x20e00080de8103 0x852042c00102b5 0x4110408d8002) (w 0x25e000834a8123 0x69a015c0010055 0x4007409b8002 0x276000814c801f)) (q (w 0x37204fc0010319 0x40ba40a18002 0x136000804c814b 0x42000c0010015) (w 0xf400387890a5a 0x4629480168017 0x24410d83891139 0x2464df8423013e))))) (q (q (q (q (w 0x1f452288d10155 0x24c1d38400813f 0x1632049c4910a22 0x14c0998513044e) (w 0x1dc0b48a45013e 0xb24280846107be 0x73c4df879d0f52 0x27a03bc3e900fa)) (q (w 0x1e7403b809300ce 0x444df80ff137e 0x18c40f3881480cf 0x150c240850f0362) (w 0xa6432987d30a8a 0xc5c187853d052a 0xcfc04880670436 0x4400d8423097a))) (q (q (w 0x8c00589bf007a 0xac01189bf0ec6 0x14b434e40678016 0x1a8c29386a9000a) (w 0x2e005803d00ce 0x19e00380230691 0x814105839f0bb5 0x25c01d81ad067e)) (q (w 0x1af427285270f12 0x1c29387890186 0xec01c87588077 0x8c3c780670ef6) (w 0xe6005811f000e 0x13fc057858b0c55 0x18c10c87b48077 0x44c19b83150176)))) (q (q (q (w 0xcfc0ca87ed1212 0x4442f8801880c7 0x6612b85390b5e 0x2dc090893b00a1) (w 0x6432c88010522 0xbb442480ef058e 0x150c285806309a6 0x1a6425e880900aa)) (q (w 0x4c2e3879f000e 0x25c29484370146 0x4c331833f0016 0x4c2ec4019812e) (w 0x2b0a009c0970032 0xde3638019806e 0x15cc174803b05f5 0x5a01dc2c70612))) (q (q (w 0x14a404b80130146 0x15604180aa8027 0x4a031c4ed0025 0x14a4031801709ca) (w 0x95c01d872e8027 0x175c32985cd141e 0x182c3018857042e 0xe7c2e785db0ac6)) (q (w 0x30c21180f3067e 0xee3e4847b0fbe 0x11c3d48511123d 0x1a1c237841f0196) (w 0xa743e4839b0f3a 0x17407984e502f6 0x1e7c3c28455006e 0x243201bc33f023e)))))) (q (q (q (q (q (w 0x10041dd8509141e 0xb24459808f1462 0x11ec20f81bd0bda 0x1b74360868308de) (w 0xe6c1d0829d0f92 0x3cc3ef8a550c4e 0x1394112877f00ba 0x5401b85270a96)) (q (w 0x4c0118699067e 0x812009c00b0072 0x5f400180330512 0x1d401680588007) (w 0x6cc001804b083e 0x5c0be84cd040a 0x47c04b80270ec6 0xe429480130016))) (q (q (w 0xa016c4ed0007 0xe016801109ca 0x782008c005010d 0x117a016c75d0a4e) (w 0x15243438509083e 0x21ac2c0866700c2 0xd3424189b90602 0x1b8a019c0f30aa2)) (q (w 0x86c0ea80331042 0x1e1422a84230c4e 0x13a019c551023e 0x120c04089fb016e) (w 0x189c07986dd0d82 0x149c3bf808500ca 0xf401680150066 0xe400980030022)))) (q (q (q (w 0x1bc11140038016 0x14a401387508017 0x14a43a884ed0006 0x2400a40118006) (w 0xc00882590ea2 0x14dc34b4003800e 0x14dc3ce40078d52 0x8bc3c240098eba)) (q (w 0x29413881368023 0x4e225807d039e 0xc297803d0f39 0x237c36340158046) (w 0x14ac00a4023947a 0x5240ce40038006 0x474044806902fe 0xc55840158372))) (q (q (w 0x1d8c0018a9e804f 0xde00186e48067 0x26c02140398f1e 0x10e001869a807b) (w 0x14640c481a50265 0x142425380b700a2 0x250427c813d060a 0x14e432389970806)) (q (w 0x17342a9801f0e12 0x19143de87f90c9a 0x8340b7864b0c3a 0x1a6429a86430fa6) (w 0x5bc021810f067e 0x1a6432187d3041a 0x13b40018a910a6a 0x94a00fc0030d5e))))) (q (q (q (q (w 0x10e3fc8a0112e6 0x1aba00fc01f006d 0xc34c89510052 0x7e001801f0dca) (w 0xc3cb84dd002d 0x156a00fc033003e 0x72c0388963011a 0x1734010864712e6)) (q (w 0x1fe41c987bd0c9a 0x200a014c5350c8a 0x191c0e5802900e2 0x1ef432685cd0042) (w 0x7a014c5350c8a 0x9c3c2401f8a62 0x1e41b8401f803e 0x2a42019c0810376))) (q (q (w 0x71434d40378056 0x405540478006 0xcc123809d008a 0xdc00f400180b6) (w 0x1c42a240378006 0x1a6432380290396 0x1f4c32287bd05c2 0x1afa014c5350c86)) (q (w 0xb8434c87930042 0x27401840458006 0xce040817d0066 0x11413980210051) (w 0xb8434c83630066 0x11c29a86450f7a 0x152010c01f006e 0x84020402980f6)))) (q (q (q (w 0x2542010c0030dca 0x8601380210006 0x65c23c834d10cd 0x1b8a013c02b0d52) (w 0x5f43c780270002 0x13ec48787188003 0x205c00b40278722 0x14e427e88470a86)) (q (w 0x186432d8903061a 0x1fe42fe84050fa6 0xe344ca83830bee 0x436381a3004e) (w 0xac354879f0eee 0x216c001878f0f2e 0x7c010878512a2 0x5e29480018006))) (q (q (w 0x562008c4dd0021 0x13a000c0010006 0x5c000401f8052 0x5e00180348003) (w 0x2010c3171111 0x14bc3a4402793be 0x138427380030f22 0xebc00189168067)) (q (w 0xce01380330ea2 0x1d2a01ac1ff113d 0x14ac00187490fd2 0x9c000852708e6) (w 0x7d401c80018066 0x600180010f0e 0x14a43cb84cd150d 0x1e42013c0030efa))))))) (q (q (q (q (q (q (w 0xc3be80270a5a 0x9c0028000804f 0xc5328000800b 0x1e4c3b6803a8067) (w 0x1e5c01985270f22 0xde0018027000a 0x1e5c01b852b0e91 0x5f201bc003000a)) (q (w 0x754040837b09ca 0x21436d82d30d7e 0x9c01980370eb6 0x149c3c880010a96) (w 0x1600180050f2e 0x8ea013c0031521 0x43c02f813911f6 0x12019c44b0386))) (q (q (w 0x257c363403789ce 0x401980130dc6 0x3c56440398a52 0x4c37187510d8e) (w 0xe42da80010066 0x13ac002400f8002 0x1aa2007c00f0027 0xdc00d800f0b6a)) (q (w 0xac54f400f8002 0x6e013800f0006 0x1c01585290ec5 0x400780250036) (w 0x2c00a80aa800f 0x2041b381668017 0x3e0be855103aa 0xfc006814b02c9)))) (q (q (q (w 0x146c289851100a6 0x7ac3a9826d00fe 0xc0e9818f083e 0x1ef43e981e8801b) (w 0x17d412585830b02 0x2a00ac0eb000a 0x10a005c05b091e 0x12642e385cd0cd2)) (q (w 0x6e17086990002 0x9608f8a3d1435 0xa5c4b982030add 0xfc412585830b02) (w 0x1ddc3cf86871486 0x22c081402781d6 0x34053826d0f52 0x74c00a805703d6))) (q (q (w 0x9c04c841f031e 0x1374484879d016e 0xcd41a680010f3e 0x210c18a86e301d6) (w 0x1d44002811f0092 0xdc00284eb0006 0x13ac007400d800e 0x1d8c298800c802b)) (q (w 0xdc0008005002a 0xa6c095862e801b 0x177c2c4893f1036 0x25c412940278356) (w 0x17fc32e866912aa 0x1d5440180c7004e 0x290c19f801b0356 0x14c400587510d0e))))) (q (q (q (q (w 0x340b584eb071a 0x424c80150ec6 0x1ddc3cf8005000e 0x62c564400b806e) (w 0x7745218024801b 0x62c26e8009009a 0x1b8c00687630aa2 0x2627580010d8e)) (q (w 0x1d44363811f0031 0x2404287630a62 0xdc00380010016 0x4400085b5000a) (w 0x8ea003c037000a 0x284522806d00d6 0x3fc26e83ae8013 0x2e00380050002))) (q (q (w 0x2600483051111 0x2c00480210d8d 0x1aa401587630846 0x1c0028001006e) (w 0xbb452c85428013 0x2e2e287d30ac6 0x158c17684d70a85 0x176a006c5c50fa6)) (q (w 0xca2008c4d309a2 0x254334872f0b9a 0xf0c4b8801109ea 0x3cc25c800d0ca6) (w 0x1f242118005067e 0xe841db400d800e 0xfc40918a310822 0xeec1c680f1079a)))) (q (q (q (w 0x16042f185f712e2 0x343ce800b0ca6 0xcfc3e4848108f6 0x14000849901e6) (w 0x1c01b87770f3e 0xd400f400b8012 0x1cc01e8a3a8023 0xd4008802900a6)) (q (w 0x27400e80308023 0x2c3a88011030a 0x108c48d80230dc6 0x1c0048037023e) (w 0x1b1c16986e28017 0x2c3b1800f010a 0x1c0008009006e 0x26fc00b40098026))) (q (q (w 0x29a2005c0090002 0x3436e401189ba 0x3600387df0dbe 0x23a43ae800f0d81) (w 0x3e18085f709ba 0x3a00ac4dd0db9 0x3400a8483069a 0x1a6429380050022)) (q (w 0x1c004800b0a56 0x1f24008400d8002 0x13d2007c007000a 0x98c28488850cbe) (w 0x1b041f481bd005e 0x149c00280c309ba 0x1c21180010a96 0x3c23780110006)))))) (w 0x3400280090016 0xc26e802c8007 0x10dc002800d010a 0x98001000e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h92 h100 h106 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676070 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z926,Z2009,Z3716⟩,⟨Z288,(R u85 Z1156 85),(R u63 Z2399 63),Z3910⟩,⟨Z533,(R u85 Z1487 85),(R u120 Z2791 120),Z4001⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),Z3432,Z4127⟩⟩,⟨⟨(R u1 Z39 1),Z969,(R Z2059 u100 100),Z3764⟩,⟨Z400,Z1213,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3932⟩,⟨Z566,Z1527,(R u120 (R Z2911 u116 116) 120),Z4027⟩,⟨Z789,(R u36 Z1774 36),Z3498,Z4157⟩⟩,⟨⟨(R u1 Z102 1),(R u21 (R Z1059 u5 5) 21),(R (R Z2193 u44 44) u59 59),Z3854⟩,⟨Z471,(R u57 Z1239 57),(R u52 Z2557 52),Z3954⟩,⟨(R Z642 u5 5),Z1561,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4051⟩,⟨Z809,(R u101 Z1891 101),Z3569,Z809⟩⟩,⟨⟨Z158,(R u85 Z1104 85),(R u101 Z2304 101),Z3881⟩,⟨(R Z507 u106 106),Z1341,(R u52 (R u36 Z2655 36) 52),Z3976⟩,⟨Z704,(R Z1601 u127 127),Z3325,Z4074⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),Z3620,(R u21 (R u1 Z836 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z932,(R u36 Z2022 36),Z3722⟩,⟨Z331,(R u85 Z1168 85),Z2409,Z3918⟩,⟨Z542,(R u62 Z1504 62),Z2806,Z4006⟩,⟨Z777,Z1712,Z3439,Z4134⟩⟩,⟨⟨(R u1 Z45 1),Z985,(R u57 Z2076 57),Z3774⟩,⟨Z405,(R u120 Z1217 120),Z2472,Z3937⟩,⟨(R (R Z589 u28 28) u44 44),Z1538,(R u123 (R u121 Z3028 121) 123),Z4034⟩,⟨Z793,(R Z1812 u100 100),Z3517,Z793⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1066 85),Z2255,Z3861⟩,⟨(R u42 Z475 42),(R u57 Z1251 57),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3961⟩,⟨Z648,(R u63 Z1569 63),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4057⟩,⟨Z813,(R u101 Z1896 101),Z3575,Z813⟩⟩,⟨⟨Z173,(R u85 Z1110 85),Z2359,Z3886⟩,⟨Z517,(R (R Z1364 u28 28) u59 59),(R u52 Z2662 52),Z3983⟩,⟨Z723,(R (R Z1629 u28 28) u64 64),Z3333,Z4085⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z3658,(R u85 (R u65 Z862 65) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z945,(R Z2035 u56 56),Z3752⟩,⟨Z343,Z1180,Z2417,Z3922⟩,⟨Z546,Z1512,(R u120 Z2838 120),Z4017⟩,⟨Z781,(R u42 Z1729 42),Z3456,Z4141⟩⟩,⟨⟨(R u65 Z65 65),Z1021,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3820⟩,⟨Z429,(R u120 Z1221 120),Z2484,Z3943⟩,⟨Z606,(R Z1551 u126 126),(R u123 (R u121 Z3041 121) 123),Z4040⟩,⟨Z797,(R u36 Z1822 36),Z3525,Z797⟩⟩,⟨⟨(R u65 Z127 65),(R u85 (R Z1075 u69 69) 85),(R (R Z2270 u100 100) u106 106),Z3868⟩,⟨Z480,(R (R Z1311 u28 28) u58 58),(R u52 Z2600 52),Z3965⟩,⟨Z671,Z1574,(R u120 Z3310 120),Z4062⟩,⟨Z817,(R u37 Z1906 37),Z3598,Z817⟩⟩,⟨⟨Z181,(R u21 Z1130 21),(R u63 Z2385 63),Z3898⟩,⟨Z521,(R u123 Z1385 123),(R u37 (R u21 Z2716 21) 37),Z3987⟩,⟨Z730,(R Z1653 u92 92),Z3375,Z4089⟩,⟨Z897,(R u37 Z1970 37),Z3668,Z897⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z956,(R u120 Z2051 120),Z3759⟩,⟨Z353,Z1193,Z2435,Z3926⟩,⟨Z551,(R u62 Z1518 62),(R u120 (R Z2907 u116 116) 120),Z4021⟩,⟨Z785,(R (R Z1762 u100 100) u106 106),Z3488,Z4148⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1039 u92 92) u116 116),Z2183,Z3830⟩,⟨Z462,Z1225,(R u57 Z2490 57),Z3948⟩,⟨(R Z616 u92 92),(R u63 Z1557 63),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z4044⟩,⟨Z805,(R u37 Z1875 37),Z3550,Z805⟩⟩,⟨⟨Z149,(R u21 Z1081 21),Z2276,Z3876⟩,⟨Z496,(R (R Z1335 u89 89) u92 92),(R (R Z2643 u113 113) u116 116),Z3972⟩,⟨(R Z694 u46 46),Z1585,Z3319,Z4070⟩,⟨Z821,(R u101 Z1933 101),Z3615,Z821⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1142 21),(R u63 Z2392 63),Z3902⟩,⟨Z529,(R u21 Z1452 21),Z2753,Z3997⟩,⟨Z761,(R Z1657 u92 92),Z3420,Z4098⟩,⟨Z922,(R u101 Z1988 101),Z3708,Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z927,Z2011,Z3718⟩,⟨(R Z296 u69 69),(R u85 Z1157 85),(R u63 Z2401 63),Z3911⟩,⟨Z534,(R (R Z1496 u89 89) u125 125),(R u120 Z2792 120),Z4002⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),Z3433,Z4128⟩⟩,⟨⟨(R u1 Z42 1),Z970,(R u57 (R u42 Z2067 42) 57),Z3767⟩,⟨Z401,Z1214,(R (R Z2459 u46 46) u64 64),Z3933⟩,⟨Z576,Z1529,(R u57 Z2928 57),Z4028⟩,⟨Z790,Z1808,Z3500,Z790⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1060 85),(R (R Z2194 u44 44) u59 59),Z3858⟩,⟨(R u42 Z472 42),(R u57 Z1242 57),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3955⟩,⟨(R Z643 u5 5),(R u63 Z1562 63),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4052⟩,⟨Z810,(R u101 Z1892 101),Z3570,Z810⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1106 85),(R u101 Z2311 101),Z3882⟩,⟨Z512,Z1352,(R u52 Z2656 52),Z3978⟩,⟨Z718,Z1606,Z3327,Z4076⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),Z3652,(R u21 (R u1 Z842 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z936,(R u36 Z2024 36),Z3724⟩,⟨Z333,(R u85 Z1169 85),Z2412,Z3919⟩,⟨Z543,(R u62 Z1507 62),(R u63 Z2823 63),Z4008⟩,⟨Z778,(R u42 (R u36 Z1723 36) 42),Z3441,Z4135⟩⟩,⟨⟨(R u65 Z62 65),Z988,(R u57 Z2080 57),Z3810⟩,⟨(R u1 Z408 1),(R u120 Z1218 120),Z2475,Z3940⟩,⟨(R (R Z590 u28 28) u44 44),Z1540,(R u123 (R u121 Z3029 121) 123),Z4035⟩,⟨Z794,(R Z1813 u100 100),Z3519,Z794⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1068 85),Z2256,Z3863⟩,⟨(R u42 Z477 42),Z1288,(R (R Z2592 u113 113) u122 122),Z3962⟩,⟨Z654,(R u63 Z1571 63),(R u120 Z3307 120),Z4058⟩,⟨Z814,(R u101 Z1898 101),Z3578,Z814⟩⟩,⟨⟨Z175,(R u85 Z1111 85),Z2370,Z3895⟩,⟨Z518,(R (R Z1365 u28 28) u59 59),(R u52 (R u36 Z2663 36) 52),Z3984⟩,⟨Z724,(R (R Z1631 u28 28) u64 64),Z3337,Z4086⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z3661,(R u85 (R u65 Z868 65) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z946,(R u120 Z2045 120),Z3755⟩,⟨Z344,Z1182,Z2421,Z3923⟩,⟨Z547,(R u62 Z1513 62),(R u120 Z2839 120),Z4018⟩,⟨Z782,(R u42 Z1732 42),Z3465,Z4142⟩⟩,⟨⟨(R u65 Z68 65),Z1027,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3821⟩,⟨(R u65 Z434 65),Z1222,Z2485,Z3944⟩,⟨(R Z612 u92 92),Z1553,Z3052,Z4041⟩,⟨Z799,(R u52 (R u36 Z1824 36) 52),Z3539,Z799⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1077 21),(R (R Z2271 u100 100) u106 106),Z3873⟩,⟨Z486,(R (R Z1312 u28 28) u58 58),(R u52 Z2601 52),Z3966⟩,⟨Z674,Z1580,(R (R Z3313 u126 126) u127 127),Z4065⟩,⟨Z818,(R u37 Z1908 37),Z3608,Z818⟩⟩,⟨⟨Z184,(R u21 Z1131 21),(R u63 Z2388 63),Z3899⟩,⟨Z522,(R u123 Z1387 123),(R u37 (R u21 Z2719 21) 37),Z3988⟩,⟨Z731,(R Z1654 u92 92),Z3408,Z4090⟩,⟨Z903,(R u37 Z1972 37),Z3670,Z903⟩⟩⟩,⟨⟨⟨Z35,Z959,Z2052,Z3760⟩,⟨Z370,Z1196,Z2444,Z3927⟩,⟨Z555,(R u62 Z1519 62),(R u120 (R Z2908 u116 116) 120),Z4024⟩,⟨Z786,Z1765,Z3489,Z4149⟩⟩,⟨⟨Z88,(R (R Z1040 u92 92) u116 116),Z2185,Z3833⟩,⟨(R u42 Z463 42),(R u120 Z1226 120),Z2511,Z3951⟩,⟨(R Z617 u92 92),Z1558,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4045⟩,⟨Z806,(R u37 (R Z1888 u5 5) 37),Z3563,Z806⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1083 21),(R u37 Z2287 37),Z3878⟩,⟨Z497,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u52 Z2649 52),Z3973⟩,⟨(R Z696 u46 46),Z1587,Z3321,Z4071⟩,⟨Z822,(R u101 Z1934 101),Z3616,Z822⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1144 21),(R u63 Z2394 63),Z3905⟩,⟨Z530,(R Z1470 u61 61),(R u62 Z2770 62),Z3998⟩,⟨Z767,(R Z1658 u92 92),Z3424,Z4124⟩,⟨Z923,(R u101 Z1995 101),Z3710,Z923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z929,(R u36 Z2016 36),Z3719⟩,⟨(R Z298 u69 69),(R u85 Z1166 85),(R u63 Z2402 63),Z3913⟩,⟨Z539,Z1500,(R u120 Z2795 120),Z4003⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z3434,Z4130⟩⟩,⟨⟨(R u1 Z43 1),Z971,(R u57 (R u42 Z2070 42) 57),Z3769⟩,⟨Z403,(R u120 Z1215 120),(R (R Z2460 u44 44) u64 64),Z3934⟩,⟨(R Z587 u44 44),Z1532,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4029⟩,⟨Z791,Z1809,Z3505,Z791⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1061 85),(R (R Z2195 u44 44) u59 59),Z3859⟩,⟨Z473,(R u57 Z1245 57),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3956⟩,⟨Z645,(R u63 Z1563 63),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4055⟩,⟨Z811,(R u101 Z1894 101),Z3572,Z811⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1107 85),(R u101 Z2317 101),Z3883⟩,⟨Z515,Z1353,(R u52 (R u36 Z2657 36) 52),Z3981⟩,⟨Z720,Z1609,Z3328,Z4083⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),Z3653,(R u21 (R u1 Z847 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z941,Z2026,Z3735⟩,⟨Z334,(R u85 Z1170 85),Z2413,Z3920⟩,⟨Z544,(R u62 Z1510 62),(R u63 Z2824 63),Z4011⟩,⟨Z779,(R u42 (R u36 Z1726 36) 42),Z3443,Z4136⟩⟩,⟨⟨(R u65 Z63 65),Z989,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3816⟩,⟨(R u1 Z411 1),Z1219,Z2476,Z3941⟩,⟨(R (R Z591 u28 28) u44 44),Z1543,(R u123 (R u121 Z3039 121) 123),Z4036⟩,⟨Z795,(R Z1814 u100 100),Z3521,Z795⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1069 85),Z2259,Z3864⟩,⟨(R u42 Z478 42),Z1294,Z2594,Z3963⟩,⟨Z656,(R u63 Z1572 63),(R u120 Z3308 120),Z4059⟩,⟨Z815,(R u101 (R Z1904 u69 69) 101),Z3579,Z815⟩⟩,⟨⟨Z178,(R u85 Z1112 85),(R (R Z2376 u106 106) u126 126),Z3896⟩,⟨Z519,(R (R Z1366 u28 28) u59 59),(R u52 (R u36 Z2667 36) 52),Z3985⟩,⟨Z725,(R (R Z1632 u28 28) u64 64),Z3339,Z4087⟩,⟨Z883,(R u37 Z1961 37),Z3663,Z883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z953,Z2046,Z3756⟩,⟨(R Z349 u69 69),Z1187,Z2426,Z3924⟩,⟨Z548,(R u62 Z1515 62),(R Z2858 u127 127),Z4019⟩,⟨Z783,Z1757,Z3471,Z4143⟩⟩,⟨⟨(R u65 Z69 65),(R Z1036 u92 92),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3823⟩,⟨(R (R Z455 u89 89) u105 105),(R u120 Z1223 120),Z2486,Z3945⟩,⟨Z613,Z1554,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4042⟩,⟨Z801,(R u52 (R u36 Z1830 36) 52),Z3545,Z801⟩⟩,⟨⟨Z139,(R u21 Z1078 21),(R (R Z2273 u100 100) u106 106),Z3874⟩,⟨Z488,(R Z1313 u58 58),(R u52 Z2604 52),Z3968⟩,⟨Z677,Z1582,Z3317,Z4066⟩,⟨Z819,(R u37 Z1911 37),Z3613,Z819⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1133 21),Z2389,Z3900⟩,⟨Z525,(R (R Z1388 u89 89) u92 92),(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨Z736,(R Z1655 u92 92),Z3412,Z4094⟩,⟨Z906,(R u101 Z1985 101),Z3689,Z906⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z967,(R u120 Z2053 120),Z3762⟩,⟨Z372,Z1199,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3930⟩,⟨Z556,(R u62 Z1520 62),(R u120 Z2909 120),Z4025⟩,⟨Z787,(R u36 Z1770 36),Z3491,Z4151⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1041 u92 92) u116 116),Z2188,Z3835⟩,⟨(R u42 Z466 42),(R u120 Z1227 120),Z2541,Z3952⟩,⟨Z621,Z1559,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z4047⟩,⟨Z807,(R u101 Z1889 101),Z3564,Z807⟩⟩,⟨⟨Z155,(R u21 Z1085 21),(R u37 Z2291 37),Z3879⟩,⟨Z499,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u52 (R u36 Z2650 36) 52),Z3974⟩,⟨(R Z697 u46 46),Z1591,Z3322,Z4072⟩,⟨Z823,(R u101 Z1937 101),Z3618,Z823⟩⟩,⟨⟨Z284,(R u21 Z1145 21),Z2395,Z3908⟩,⟨Z531,(R u85 Z1475 85),(R u62 Z2771 62),Z3999⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z3427,Z4125⟩,⟨Z924,(R u101 Z1997 101),Z3713,Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z930,Z2020,Z3721⟩,⟨Z305,(R u85 Z1167 85),Z2404,Z3915⟩,⟨Z541,Z1501,(R Z2804 u126 126),Z4004⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z3437,Z4133⟩⟩,⟨⟨(R u1 Z44 1),Z981,(R u57 (R u42 Z2074 42) 57),Z3773⟩,⟨Z404,Z1216,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3935⟩,⟨(R (R Z588 u28 28) u44 44),Z1537,(R u123 (R u121 Z3027 121) 123),Z4031⟩,⟨Z792,Z1810,Z3506,Z792⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1062 85),(R Z2218 u105 105),Z3860⟩,⟨(R u42 Z474 42),(R u57 Z1248 57),(R (R Z2590 u113 113) u116 116),Z3958⟩,⟨Z647,(R u63 Z1566 63),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4056⟩,⟨Z812,(R u101 Z1895 101),Z3574,Z812⟩⟩,⟨⟨Z172,(R u85 Z1109 85),(R (R Z2325 u105 105) u125 125),Z3885⟩,⟨Z516,(R (R Z1363 u28 28) u59 59),(R u52 (R u36 Z2661 36) 52),Z3982⟩,⟨Z721,(R (R Z1628 u28 28) u64 64),Z3331,Z4084⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,Z3656,(R u21 (R u1 Z849 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z944,(R u36 Z2029 36),Z3739⟩,⟨Z335,(R u85 Z1171 85),Z2415,Z3921⟩,⟨Z545,Z1511,(R Z2829 u56 56),Z4012⟩,⟨Z780,(R u42 (R u36 Z1727 36) 42),Z3445,Z4138⟩⟩,⟨⟨(R u65 Z64 65),Z1016,(R (R (R u42 Z2139 42) u44 44) u46 46),Z3817⟩,⟨(R u1 Z417 1),Z1220,Z2483,Z3942⟩,⟨Z600,(R Z1550 u126 126),(R u123 (R u121 Z3040 121) 123),Z4037⟩,⟨Z796,(R u52 (R u36 Z1821 36) 52),Z3524,Z796⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1073 85),Z2268,Z3866⟩,⟨(R u42 Z479 42),(R (R Z1310 u28 28) u58 58),(R u52 Z2598 52),Z3964⟩,⟨(R Z669 u69 69),(R u63 Z1573 63),Z3309,Z4060⟩,⟨Z816,Z1905,Z3593,Z816⟩⟩,⟨⟨Z179,Z1128,Z2382,Z3897⟩,⟨Z520,(R Z1367 u59 59),(R u37 (R u21 Z2710 21) 37),Z3986⟩,⟨Z727,Z1646,Z3341,Z4088⟩,⟨Z894,(R u37 Z1969 37),Z3665,Z894⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z954,(R u120 Z2047 120),Z3758⟩,⟨(R Z352 u69 69),Z1190,(R Z2429 u127 127),Z3925⟩,⟨Z550,(R u62 Z1516 62),(R u120 (R Z2906 u116 116) 120),Z4020⟩,⟨Z784,(R (R Z1760 u100 100) u106 106),Z3473,Z4145⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1037 u92 92) u116 116),Z2170,Z3825⟩,⟨Z459,(R u120 Z1224 120),Z2487,Z3946⟩,⟨(R Z614 u92 92),Z1556,(R (R (R Z3104 u92 92) u116 116) u122 122),Z4043⟩,⟨Z804,(R (R u36 Z1840 36) u44 44),Z3546,Z804⟩⟩,⟨⟨Z141,(R u21 Z1080 21),(R (R Z2275 u100 100) u106 106),Z3875⟩,⟨Z491,(R (R Z1314 u28 28) u58 58),Z2613,Z3971⟩,⟨Z683,Z1584,Z3318,Z4069⟩,⟨Z820,(R u101 Z1932 101),Z3614,Z820⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1140 21),(R u63 Z2390 63),Z3901⟩,⟨Z528,(R u21 Z1449 21),(R u101 (R u85 Z2742 85) 101),Z3991⟩,⟨Z750,Z1656,Z3415,Z4097⟩,⟨Z920,(R u101 Z1986 101),Z3707,Z920⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z968,(R u120 Z2057 120),Z3763⟩,⟨Z388,(R Z1205 u56 56),(R (R Z2457 u44 44) u46 46),Z3931⟩,⟨Z565,Z1521,(R u120 (R Z2910 u116 116) 120),Z4026⟩,⟨Z788,(R u36 Z1773 36),Z3495,Z4156⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1050 21),(R (R Z2191 u44 44) u59 59),Z3840⟩,⟨(R u42 Z469 42),(R u120 Z1228 120),Z2548,Z3953⟩,⟨(R Z640 u5 5),(R u63 Z1560 63),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z4050⟩,⟨Z808,(R u101 Z1890 101),Z3566,Z808⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1086 21),(R (R Z2299 u46 46) u61 61),Z3880⟩,⟨Z502,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u52 Z2651 52),Z3975⟩,⟨Z702,Z1596,Z3323,Z4073⟩,⟨Z830,(R u101 Z1938 101),Z3619,Z830⟩⟩,⟨⟨Z287,Z1154,(R u63 Z2398 63),Z3909⟩,⟨Z532,(R u85 Z1481 85),(R Z2776 u56 56),Z4000⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z3430,Z4126⟩,⟨Z925,(R u101 Z2000 101),Z3715,Z925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
