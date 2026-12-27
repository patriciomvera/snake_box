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
private def s2676070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436636262) (lf 57349) (lf 57349)) (lf 1859747) (lf 118211393151111) (lf 3490073)) (node (lf 756688309476966532) (lf 1925295) (lf 1540282755446259734) (lf 3490133)) (node (lf 47832447000599) (lf 3959857203) (lf 7449927719) (lf 117657408552976)) (node (lf 981886983952629915) (lf 106115557138589) (lf 2007219) (lf 1335363))) (node (node (node (lf 1409359877) (lf 16644833400) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 1925325) (lf 3162407)) (node (lf 113810124955783) (lf 15906218149) (lf 136354476007638) (lf 3391845)) (node (lf 118207768879239) (lf 1387141674136010772) (lf 843817) (lf 117657945423896)) (node (lf 86440483642843358226989070) (lf 4228309039) (lf 16712130743) (lf 100066832859176))) (node (node (lf 1105927) (lf 100616656707719) (lf 7449731143) (lf 3424565)) (node (lf 10403111059) (lf 11745419407) (lf 123710025162959) (lf 3539315)) (node (lf 18143619768341) (lf 105015642742935) (lf 1639370194860933164) (lf 14362574934)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 892989) (lf 15033860148))) (node (node (lf 22541666164743) (lf 96768366002340) (lf 15101206733) (lf 3506497)) (node (lf 99516339626131) (lf 106114751783057) (lf 15504023779) (lf 3359103)) (node (lf 7969714099905612644488) (lf 16845889723) (lf 16040730801) (lf 15033679902)) (node (lf 123705863938201) (lf 1630403) (lf 3326211) (lf 12885450816)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 1035941177349128326) (lf 3244315)) (node (lf 95118293082253) (lf 1417261) (lf 119311441649815) (lf 3424599)) (node (lf 30238650327047) (lf 12282405043) (lf 131407143297191) (lf 15771762704)) (node (lf 6936696433977169445004) (lf 864795044787617948) (lf 2023603) (lf 1835043))) (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 1794243) (lf 3326247)) (node (lf 26939175854089) (lf 8707709976289488437388) (lf 14967070931) (lf 3178861)) (node (lf 118209782145171) (lf 1098981675319574692) (lf 991273) (lf 10201423896)) (node (lf 87421577519247) (lf 106115691405471) (lf 2039929) (lf 117659019165736))) (node (node (lf 9597689991) (lf 127005338427527) (lf 14027448463) (lf 3408183)) (node (lf 7748434236364146507923) (lf 16040452239) (lf 122609976598687) (lf 3424633)) (node (lf 1261025489527685140) (lf 1107989974220161190) (lf 1067481769849749676) (lf 1278059)) (node (lf 1297071879269629968) (lf 141300197728417) (lf 25636356158) (lf 15772057652))) (node (node (lf 22541666230281) (lf 96768365985928) (lf 1728595) (lf 3408201)) (node (lf 99516339626117) (lf 97318390276241) (lf 59930162520101) (lf 3506559)) (node (lf 972865490711117960) (lf 1548349) (lf 140753462198448) (lf 15771877406)) (node (lf 106113677861009) (lf 827461) (lf 3490053) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 565257) (lf 3178785)) (node (lf 112711552966797) (lf 7315234853) (lf 9076798002144061571222) (lf 3211615)) (node (lf 84023517438318590189256710) (lf 12282388627) (lf 1108012517094375590) (lf 10200834072)) (node (lf 846763051944411276) (lf 4362592315) (lf 1859763) (lf 15435874339))) (node (node (node (lf 11074084997) (lf 16643981419) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 15906513101) (lf 3244331)) (node (lf 7674638256168252850312) (lf 7449485359) (lf 1126021967331868826) (lf 3211631)) (node (lf 118209782145159) (lf 1098981675319459988) (lf 909419) (lf 1277987)) (node (lf 7010483411371519295630) (lf 105015911309471) (lf 1153058410315284696) (lf 11275165736))) (node (node (lf 10134610055) (lf 8486322024707295297670) (lf 14966972559) (lf 3391803)) (node (lf 3556941843) (lf 35737416622097) (lf 123709622460577) (lf 3187075)) (node (lf 88520954929301) (lf 9076653868811560468630) (lf 13503516619794991923246) (lf 10940039198)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 17249018049) (lf 13087719478))) (node (node (lf 92918464454791) (lf 876603) (lf 14430134419) (lf 3195211)) (node (lf 17044108140563) (lf 11879686289) (lf 1099008066820260004) (lf 86871082516496)) (node (lf 155035032051730) (lf 35738221977645) (lf 140753327751344) (lf 12080021539)) (node (lf 1335331) (lf 125357547602052) (lf 3211535) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 15302656100) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 181426532761666) (lf 3178789)) (node (lf 87420906365063) (lf 11879686285) (lf 136904298930391) (lf 3195235)) (node (lf 87421443301511) (lf 33538661834773) (lf 843877) (lf 100065759117336)) (node (lf 34636831121431) (lf 35738356146207) (lf 16712114357) (lf 1925283))) (node (node (lf 13221601413) (lf 88859811084653856798556166) (lf 1062963875027648652) (lf 3178801)) (node (lf 82814444134824463330082835) (lf 7449468943) (lf 6375989279) (lf 3482023)) (node (lf 7896026202252887867526) (lf 1396149973036711958) (lf 1925347) (lf 12215091254)) (node (lf 8191210140627843072142) (lf 860289795624386718) (lf 140754200477912) (lf 105565196386356))) (node (node (lf 13355901063) (lf 10920688686960707141640) (lf 184723389923344) (lf 3350935)) (node (lf 3556941829) (lf 11215841098488869093392) (lf 9445746397715736690848) (lf 3416479)) (node (lf 119307817394325) (lf 12819341499) (lf 17248936173) (lf 105563719991326)) (node (lf 123705863954577) (lf 581699) (lf 3187075) (lf 126456051843126))) (node (node (lf 92919001325701) (lf 1532077) (lf 1761367) (lf 3178833)) (node (lf 30238650343447) (lf 12953460881) (lf 1099008066820014244) (lf 100065222246416)) (node (lf 102814874558611) (lf 106115557187765) (lf 2023669) (lf 12885426211)) (node (lf 811043) (lf 6912925767) (lf 3227927) (lf 1835203))))) (node (node (node (node (node (lf 155653) (lf 876611) (lf 155653) (lf 155653)) (lf 1351717) (lf 127007486173319) (lf 3522841)) (node (lf 147337511043085) (lf 1532067) (lf 12617996332616565440534) (lf 3539285)) (node (lf 30238650327059) (lf 3557187603) (lf 6912794663) (lf 15033565200)) (node (lf 981886983818403986) (lf 106115557073053) (lf 2056439) (lf 1597603))) (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 1695939) (lf 3211559)) (node (lf 927837190414786694) (lf 12684992653) (lf 123159866687640) (lf 3424615)) (node (lf 118209782161559) (lf 103915996881045) (lf 991333) (lf 15033630744)) (node (lf 86441664369572614550798358) (lf 4228309023) (lf 16577781975) (lf 105564391079976))) (node (node (lf 2617319431) (lf 127005875314855) (lf 7449862223) (lf 3506485)) (node (lf 14161207443) (lf 16040452263) (lf 123710025162911) (lf 3252619)) (node (lf 18143619768329) (lf 135802505322663) (lf 15906676941) (lf 1835164)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 25502253116) (lf 125356405981236))) (node (node (lf 1677795335) (lf 792726454291169416) (lf 123709085556881) (lf 3522881)) (node (lf 86321931657349) (lf 12953460911) (lf 1876069) (lf 3383707)) (node (lf 972865490711134356) (lf 12550824091) (lf 17248919761) (lf 125354929586206)) (node (lf 106113677893777) (lf 1728707) (lf 3350935) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 581701) (lf 3277083)) (node (lf 112710479126669) (lf 3288703013) (lf 122609976533143) (lf 3473751)) (node (lf 47830836371463) (lf 12550840499) (lf 1108016365720846534) (lf 136349106503696)) (node (lf 720662262378037388) (lf 1564735) (lf 2056403) (lf 1835171))) (node (node (node (lf 78582687194285503361908741) (lf 15435915366) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8412526040113556504708) (lf 1925339) (lf 3522857)) (node (lf 6493974569610265067656) (lf 1433647) (lf 14967070875) (lf 3244397)) (node (lf 100615985488007) (lf 1098981675319574676) (lf 1621361843396968488) (lf 15771828248)) (node (lf 122606218076311) (lf 106115691372719) (lf 3080313) (lf 15033761832))) (node (node (lf 10134560903) (lf 127005875298439) (lf 14966972615) (lf 3424567)) (node (lf 1220629) (lf 8781505959783715618958) (lf 1008928926708908190) (lf 3449251)) (node (lf 1261021641035644936) (lf 1107989974220161174) (lf 1957999) (lf 1925276)) (node (lf 88521357631641) (lf 869299194305052832) (lf 210014103650366) (lf 136351522422836))) (node (node (lf 1677860873) (lf 385069) (lf 712787) (lf 3457353)) (node (lf 702645114753925252) (lf 11879686313) (lf 7315693605) (lf 3539327)) (node (lf 1269787) (lf 35738222026805) (lf 130857723101360) (lf 136350046027806)) (node (lf 123705863905425) (lf 565253) (lf 3547567) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 14362173526) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 1477224662940811272) (lf 3211553)) (node (lf 918828891648401540) (lf 7315365933) (lf 9076770979996205891734) (lf 3318163)) (node (lf 87421443301523) (lf 12550824083) (lf 1108016365720617126) (lf 10939990040)) (node (lf 846764701413179532) (lf 35738356211759) (lf 1728691) (lf 15436374118))) (node (node (node (lf 13221568645) (lf 16644923512) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 15906480325) (lf 3260715)) (node (lf 7674638256168252833928) (lf 4228243495) (lf 1826911) (lf 3244399)) (node (lf 6715326495144419672198) (lf 1499191) (lf 876643) (lf 1335452)) (node (lf 8191075032088930599054) (lf 105015642808479) (lf 140754200477940) (lf 15771959336))) (node (node (lf 11208351879) (lf 1384489) (lf 16040714383) (lf 3440955)) (node (lf 29138736029701) (lf 35737416605737) (lf 1013431976446263456) (lf 3219847)) (node (lf 88520954929289) (lf 1531963) (lf 16040911055) (lf 92369580261406)) (node (lf 88521357598865) (lf 1153027620096835744) (lf 141303956119745) (lf 117659958689846))) (node (node (lf 92919001325703) (lf 10994736881380318609442) (lf 981902380672499858) (lf 3244363)) (node (lf 30238247673875) (lf 106114751733905) (lf 1062975421309026468) (lf 10939924496)) (node (lf 87421711769747) (lf 4362575925) (lf 811059) (lf 12080930868)) (node (lf 303139) (lf 1630279) (lf 3391763) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 15436873830) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 1695949) (lf 3195173)) (node (lf 96217938927759) (lf 15906250925) (lf 123709622509721) (lf 3228003)) (node (lf 100615985504407) (lf 1387141674136125476) (lf 6913040425) (lf 105563317338136)) (node (lf 52229017165847) (lf 4362592303) (lf 16443547829) (lf 16643981347))) (node (node (lf 11074183301) (lf 100617059377319) (lf 1695823) (lf 3211569)) (node (lf 10134659219) (lf 11879702695) (lf 1576312102153994270) (lf 3359091)) (node (lf 7896026205551489900678) (lf 1396146124410372118) (lf 2056427) (lf 12886179904)) (node (lf 8191210140077751713934) (lf 1581121) (lf 140754200461528) (lf 12080144436))) (node (node (lf 13356032135) (lf 97318121824421) (lf 15101206735) (lf 3375425)) (node (lf 10182836929063844724740) (lf 106114751783081) (lf 1153045214162190496) (lf 3441021)) (node (lf 119307280490633) (lf 12685107355) (lf 16040960177) (lf 10603749406)) (node (lf 123708011454623) (lf 680003) (lf 3227907) (lf 12214689846))) (node (node (lf 92919001391241) (lf 1925293) (lf 1540282755446358086) (lf 3375445)) (node (lf 47830836387863) (lf 7084346957107568115856) (lf 1892455) (lf 105562780467216)) (node (lf 120407060603027) (lf 106115557187741) (lf 2056437) (lf 12886237248)) (node (lf 1351843) (lf 5839052807) (lf 3375385) (lf 15301640259))))) (node (node (node (node (node (lf 155655) (lf 1925187) (lf 155655) (lf 155655)) (lf 29140078370853) (lf 127008023044231) (lf 3162395)) (node (lf 86321394720901) (lf 1925307) (lf 122610110882003) (lf 3359063)) (node (lf 47830836371475) (lf 3959873587) (lf 61029808136231) (lf 125353990062096)) (node (lf 981886983952621714) (lf 103915996946589) (lf 2023651) (lf 14362001443))) (node (node (node (lf 2483200005) (lf 15301697636) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 1794255) (lf 3227943)) (node (lf 927837191354310790) (lf 15906349229) (lf 136354006220952) (lf 3211625)) (node (lf 100615985488019) (lf 134702322458773) (lf 8120999977) (lf 125354526933016)) (node (lf 86441664369572064459407374) (lf 96111964126363120197550110) (lf 16577781943) (lf 11274838056))) (node (node (lf 2617434119) (lf 127004935774343) (lf 14027448519) (lf 3522869)) (node (lf 12013756563) (lf 12819226767) (lf 123710025097375) (lf 3375481)) (node (lf 18143619751945) (lf 135801968320663) (lf 15906676909) (lf 15302099044)) (node (lf 35736342700049) (lf 141300197744801) (lf 25636487262) (lf 126455917625396))) (node (node (lf 22541666164741) (lf 92919873962120) (lf 14027432081) (lf 3547567)) (node (lf 99516339658901) (lf 11879702673) (lf 7315693667) (lf 3408255)) (node (lf 972861642219094152) (lf 16845856923) (lf 17248919729) (lf 126454441230366)) (node (lf 123705863938193) (lf 1859779) (lf 3416479) (lf 117660629778496)))) (node (node (node (node (lf 1204357) (lf 15034138710) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 4765294601) (lf 3490079)) (node (lf 112711552868493) (lf 7315267629) (lf 9076798002144061571270) (lf 3490135)) (node (lf 47832447049751) (lf 12148170899) (lf 1108016365720846502) (lf 10470227992)) (node (lf 846764701413228692) (lf 35738356244535) (lf 2056371) (lf 15301640227))) (node (node (node (lf 9463472261) (lf 15772467302) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 1053962173398220994) (lf 3162411)) (node (lf 7674566190327676371080) (lf 3288719399) (lf 14698569883) (lf 3309933)) (node (lf 118208171532423) (lf 1098977826827436180) (lf 1925227) (lf 136349643374616)) (node (lf 122606218076303) (lf 106115691372703) (lf 141303956299993) (lf 125355600674856))) (node (node (lf 11208302727) (lf 6715398561535624495238) (lf 16040714439) (lf 3506487)) (node (lf 29138736029715) (lf 1450033) (lf 141302345490649) (lf 3506553)) (node (lf 1261025489527685128) (lf 1107986125593821334) (lf 7449927759) (lf 16644276344)) (node (lf 88521357631633) (lf 1153027620231151776) (lf 210014103650366) (lf 105565330604086))) (node (node (lf 2751668233) (lf 483375) (lf 5839151123) (lf 3490121)) (node (lf 810731505810817156) (lf 106114751766673) (lf 13134568224772871192612) (lf 83572547584016)) (node (lf 155033153003538) (lf 4362575931) (lf 1153052362329948336) (lf 11274616867)) (node (lf 123708011454617) (lf 125907840311429) (lf 3383707) (lf 12885778496)))) (node (node (node (node (lf 1335431) (lf 15772336214) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 647235) (lf 3244321)) (node (lf 918828892453707908) (lf 11879686309) (lf 9076798002144061472918) (lf 3342687)) (node (lf 100615582834835) (lf 6863008549520194945170) (lf 9076870067985174806694) (lf 92369177608216)) (node (lf 1302559) (lf 35738356211743) (lf 9224480056518695862450) (lf 1925155))) (node (node (lf 10000375941) (lf 56628540203047) (lf 13758931085) (lf 3309867)) (node (lf 1812127763) (lf 7449468967) (lf 6376054863) (lf 3285391)) (node (lf 7895918115861830975622) (lf 30239992635415) (lf 1941739) (lf 11275567144)) (node (lf 8191210140627843104918) (lf 864796144299327662) (lf 1153058410315284696) (lf 136350717116456))) (node (node (lf 13355835527) (lf 26940786663461) (lf 8781650092566125265038) (lf 3211583)) (node (lf 1677893637) (lf 35737416605713) (lf 1153045214564909216) (lf 3375485)) (node (lf 119307817394327) (lf 4228358203) (lf 16040911023) (lf 98966650126366)) (node (lf 106113677910169) (lf 1597507) (lf 17248821441) (lf 15033876534))) (node (node (lf 84122371432581) (lf 1433773) (lf 679957) (lf 3293515)) (node (lf 47830433718291) (lf 12953460905) (lf 1099004218327990436) (lf 92368640737296)) (node (lf 102815008792731) (lf 4362575917) (lf 679987) (lf 12214255651)) (node (lf 319523) (lf 5839118407) (lf 3490067) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 1835115) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 1679555) (lf 3227941)) (node (lf 113810124972175) (lf 12684992677) (lf 136903762043033) (lf 3309923)) (node (lf 118208171548823) (lf 1387141674136125460) (lf 991335) (lf 10201096216)) (node (lf 52231030448159) (lf 4362592287) (lf 16712130791) (lf 16644333688))) (node (node (lf 13221666949) (lf 96218610196615) (lf 6376005711) (lf 3375413)) (node (lf 10403094675) (lf 12819243183) (lf 123710025195735) (lf 3391859)) (node (lf 7896026205551422750854) (lf 1396149973036613654) (lf 1941613) (lf 1278019)) (node (lf 1318945) (lf 1441187619047702576) (lf 16846119099) (lf 13087703092))) (node (node (lf 7305658333200028598407) (lf 92919941079177) (lf 123709085573265) (lf 3408193)) (node (lf 86321931657363) (lf 97318524493969) (lf 6913040483) (lf 3506557)) (node (lf 119307817394313) (lf 16845873339) (lf 17248936145) (lf 13087522846)) (node (lf 88521223381137) (lf 811075) (lf 3252619) (lf 15772074038))) (node (node (lf 684626317392527492) (lf 1433763) (lf 1540282755446358038) (lf 3391829)) (node (lf 30238247673863) (lf 1466419) (lf 6913024039) (lf 9664225296)) (node (lf 120409073885339) (lf 103916399665309) (lf 2007267) (lf 548899)) (node (lf 1368227) (lf 56630687883271) (lf 3408153) (lf 15302418532))))) (node (node (node (node (node (lf 548871) (lf 1597547) (lf 548871) (lf 548871)) (lf 55528894308389) (lf 963883583311200390) (lf 3195163)) (node (lf 95117487743109) (lf 1053944579064430754) (lf 122610110881991) (lf 3408215)) (node (lf 47832446984211) (lf 3691405331) (lf 13208364209366475784230) (lf 126453501706256)) (node (lf 86322065875085) (lf 864795044787683500) (lf 2023635) (lf 14362632278))) (node (node (node (lf 4630683653) (lf 15772450916) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 1925327) (lf 3309863)) (node (lf 1187857) (lf 15906218125) (lf 136354476007576) (lf 3228009)) (node (lf 118208171532435) (lf 846776247694688404) (lf 827433) (lf 126454038577176)) (node (lf 122606352326807) (lf 106115691405495) (lf 16577650871) (lf 13087604776))) (node (node (lf 4765048839) (lf 127005875364007) (lf 14966989007) (lf 3359031)) (node (lf 14161240211) (lf 16040583343) (lf 122610245099679) (lf 3408249)) (node (lf 10330320810210796666888) (lf 855784546461073558) (lf 15906480301) (lf 15436316774)) (node (lf 1297054836638023696) (lf 106115557105825) (lf 25636487230) (lf 12080472116))) (node (node (lf 1677795333) (lf 96768366002312) (lf 15101206673) (lf 3375433)) (node (lf 99516071190661) (lf 106114751766697) (lf 6778806309) (lf 3441023)) (node (lf 972865490711134344) (lf 9224227824150620029082) (lf 140753462198480) (lf 10604077086)) (node (lf 123708011454621) (lf 1613893) (lf 3449251) (lf 15033958464)))) (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 88255274414894044227608610) (lf 581641) (lf 3522847)) (node (lf 112710479093893) (lf 4094009381) (lf 8191327264458147414166) (lf 3539287)) (node (lf 47832446984199) (lf 12550856883) (lf 1071983720075411622) (lf 86871619387416)) (node (lf 846764701413228684) (lf 35738356244511) (lf 1859795) (lf 15302156388))) (node (node (node (lf 10000343173) (lf 136354877866086) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 14027432133) (lf 3195179)) (node (lf 7674638256168252850316) (lf 4228259887) (lf 16846119067) (lf 3162479)) (node (lf 118209782210711) (lf 9002857884217955877012) (lf 893035) (lf 10604478494)) (node (lf 122608365592719) (lf 106115691307167) (lf 141303956283609) (lf 126455112319016))) (node (node (lf 13355786375) (lf 8486285992611741450374) (lf 13893165199) (lf 3522871)) (node (lf 1677893651) (lf 35737416622121) (lf 123710025179297) (lf 3539321)) (node (lf 1261025489527668744) (lf 1107989974220062870) (lf 7449927727) (lf 10603487262)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 17249018081) (lf 12214362166))) (node (node (lf 84122371432583) (lf 876591) (lf 14698602707) (lf 3162443)) (node (lf 1237015) (lf 12953460909) (lf 1099008066820260036) (lf 10470162448)) (node (lf 155035032076315) (lf 4094124085) (lf 140753461969072) (lf 11275624488)) (node (lf 123708011454609) (lf 112163408068740) (lf 3293453) (lf 15772155968)))) (node (node (node (node (lf 1597575) (lf 136353804124246) (lf 1597575) (lf 1597575)) (lf 125905692598437) (lf 876623) (lf 3326241)) (node (lf 9961593105863934074886) (lf 12685025453) (lf 9076798001593970114710) (lf 3514795)) (node (lf 118207768879251) (lf 1482805) (lf 8121016421) (lf 98966247473176)) (node (lf 34636831121435) (lf 4362592311) (lf 16712114405) (lf 1335403))) (node (node (lf 11074117765) (lf 56628540137479) (lf 15906480269) (lf 3326251)) (node (lf 3422740499) (lf 7449600047) (lf 6376054815) (lf 3342703)) (node (lf 7896026205551489900690) (lf 1396149973036711974) (lf 1958123) (lf 12080873524)) (node (lf 8191210140627843104910) (lf 864796144299262110) (lf 136905708437720) (lf 100067638165556))) (node (node (lf 11208417415) (lf 26940786663433) (lf 1712209) (lf 3326271)) (node (lf 3556974613) (lf 35737416572945) (lf 1153045214564843680) (lf 3391869)) (node (lf 119307280507017) (lf 11584834534455804051482) (lf 1076488969238724782) (lf 100066161770526)) (node (lf 123705863954585) (lf 565315) (lf 3162371) (lf 125356540198966))) (node (node (lf 92918464454789) (lf 1417379) (lf 186922480205844) (lf 3342667)) (node (lf 17044108140551) (lf 11879653521) (lf 9003074083391570215076) (lf 98965710602256)) (node (lf 120407194837147) (lf 4094074925) (lf 203416228479026) (lf 12215148598)) (node (lf 417827) (lf 6912860231) (lf 3326229) (lf 1835075)))) (node (node (node (node (lf 1089541) (lf 1925344) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 1794253) (lf 3309861)) (node (lf 96217938911367) (lf 11611185293) (lf 136904298930329) (lf 3342691)) (node (lf 100615582834823) (lf 1387137825643986964) (lf 8121016361) (lf 13087473688)) (node (lf 52231030431767) (lf 4228341815) (lf 16712130775) (lf 98967321215016))) (node (node (lf 13221798021) (lf 127005338443943) (lf 6375989319) (lf 3391797)) (node (lf 14161191059) (lf 12819226791) (lf 123710025195679) (lf 3506547)) (node (lf 1253401) (lf 11437260579116744491030) (lf 7315693613) (lf 1597596)) (node (lf 18144022437905) (lf 1441187619047702560) (lf 138004414546106) (lf 117659824472116))) (node (node (lf 1122313) (lf 792726454291169416) (lf 14027448465) (lf 3440961)) (node (lf 99516071190675) (lf 11879702697) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 720660063086346376) (lf 12819325083) (lf 17248936113) (lf 117658348077086)) (node (lf 106113677893785) (lf 1614019) (lf 3293443) (lf 136351656640566))) (node (node (lf 756683911430455428) (lf 1532079) (lf 1540278906820018198) (lf 3424597)) (node (lf 47830433718279) (lf 3691421747) (lf 7449927751) (lf 13087408144)) (node (lf 981871590655615122) (lf 106115557138605) (lf 2007251) (lf 1597475)) (node (lf 1466531) (lf 127008023109831) (lf 3424537) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a41ac3f908f5 0xcc21a3c3470b12 0xe14193c3270b02 0xd2a10fc0e9043e) (w 0x86419343318612 0xe8c2e4434f81d2 0x20e6235847c906f 0x20ee14e829f0311)) (q (w 0x1202350c6d90d41 0x5342fd85ed0d0a 0x20fe21a8092907b 0xbfc420c0d70639) (w 0x211637186849087 0x17ec423c6e30c8d 0xbfc0a483391093 0x1b6436b484b81ae))) (q (q (w 0x213e21a8190909b 0x13ce279857d09f1 0x13e62c485910a19 0x612428c1010291) (w 0x6160c5819306b6 0x1722429c8450bf5 0x1a2442ac5e70dce 0x131425f842c90af)) (q (w 0x216e2ba847c90b3 0x43442ec2ff0671 0x218637186e090bf 0x218e08981190039) (w 0x11ac432c10d08fd 0x12dc42b847c90cf 0x1252434c46b021a 0x59a247c48f0b0e)))) (q (q (q (w 0xebc143449583ae 0x1b8c36243a98752 0x19ea435c5ab0dc2 0x1fc2342c6850dc6) (w 0x21b6410876b03b6 0x16e2437c6d90cb9 0x19c22dcc5bb0af2 0x7543b045bb8da6)) (q (w 0x1a1423b487183da 0x17b435d85768d0b 0x17b437085c88d77 0x190243ac65b10e7) (w 0x211c31e46418d96 0x21e636c867c90ef 0x179e2f386c90b55 0x19fa43dc86f0c7d))) (q (q (w 0x130c248467f8d96 0x86c413828690fb 0x172243fc1fb0426 0x91402e4881872e) (w 0x1b8e371865a9107 0x22162f286c70b55 0x179c32f467d8cfa 0x2062443c3c10bcf)) (q (w 0x1b4c30348898a2e 0x17b432d83c08c0f 0x211c32d488b8dc2 0x223e0e581b0911b) (w 0xa1a448c5890655 0x221431f489385ce 0xbfc44ac31f110b 0x22661cb83c0912f))))) (q (q (q (q (w 0x6ca44dc2f507a5 0xbfc18f489d8396 0xd2c2c085b6913f 0x228e2d085b69143) (w 0x106431a86930ce9 0x167c2da48a584e6 0x22a6120834c914f 0xcaa455c5a10b69)) (q (w 0x178c31b48ad861a 0x9041a3463784e6 0x17e636185f8915f 0xa1a458c3090655) (w 0x1b6431f48b3852a 0x1e74405801c916b 0x1a0434b86429017 0x90c2d28512916f))) (q (q (w 0x22ee11d83469173 0x1a02371c6e30dc1 0x7b43dc46818d2e 0xbd413448bd8f82) (w 0x72c3b048bf8436 0x1b2c36448c183c2 0x1b1a461c65f0d93 0x23162d5847710f2)) (q (w 0x130c24748c788d6 0x161c2c9834c9193 0x23362ba84769197 0x99a31ac63504e5) (w 0x5dc0d948cf848a 0x234e2ea856e91a3 0x1d763a8875d0039 0x235608e8121022e)))) (q (q (q (w 0x1e1c3fa88630ebd 0x169c1a6486391aa 0x235e17a826691ab 0x1b6a46cc88d077d) (w 0xe5c1df46418c82 0x18fc2f2865d11b7 0x170a2f2c2ff063a 0xe5c19b48dd8a7a)) (q (w 0x191e2f6864711bf 0xcda470c65b077d 0x1b5a46cc39711b2 0x38c0b446d790de) (w 0x191e323865a90df 0x1ac2471c5bd0b29 0x23962a884190b76 0x215619b88550c95))) (q (q (w 0x1b9c344c6cb0d11 0x23a62ce85b691cf 0x1b9c325c6cb0c95 0x18c436185da91d7) (w 0xbfc18d48ed8012 0x23c61b485c291df 0x9a2479c3090659 0xbfc19b48f580ee)) (q (w 0x6cc1af83b491ef 0x178c2f048f98372 0x13c42b282688bc3 0xa7414345e38436) (w 0xcc4196832b0762 0xc3c2ca48fb8612 0x1a3247ec46f0b7a 0x23fe326868d8d2e)))))) (q (q (q (q (q (w 0xa1a456c0e11159 0xe5c47b4901861e 0x24162cc85b29207 0x16ca483c5270e49) (w 0xe9c1e649098b3a 0x243629387149217 0x11ea487c369079d 0x21ec1df491188d6)) (q (w 0x15bc14d85669227 0x245647f84808537 0xa6e2b3829b0a91 0xcea36bc6d70b85) (w 0x1a5c336491791fe 0x180e2f586028cdb 0xf4c1e883830751 0x165c2d94919839e))) (q (q (w 0x17742ed80089237 0x17762cb84ee8bb7 0x246a48ec4a30b71 0x78c1e9491f8b3a) (w 0x1fa2490c2f903c7 0xaec1e749238a4e 0x149c3e14925857e 0x15bc2188548924f)) (q (w 0x5d40da44318ad2 0x238e23788e29253 0x15aa495c3e90f85 0xfa43eb492d8a7a) (w 0x91c480834a925f 0xc24194490183fa 0x18ae2f5862a9263 0xa1a327c5eb0c9d)))) (q (q (q (w 0x149c3d14933847e 0x24de06b889e926b 0x9ca2f5c5eb0c89 0x884498464591da) (w 0x18c6318827291db 0x106249cc1bd029d 0xde414346738ce6 0x24d649a87e89277)) (q (w 0x24f61c2837d050d 0x18fe31f86d90bf9 0xcaa49fc0310101 0x35c18f4941853a) (w 0x3e41d1884a9287 0x251616682689097 0x1cda335c6b90cd5 0x1b8444046b981ae))) (q (q (w 0x197c1e045ed8bda 0x1b403586f48dc3 0x25261f38476928f 0x5324a5c0f90679) (w 0x21e42fe494d9092 0x175c004494f88ee 0xe8c4a545d78bb2 0x2546422863c8bb3)) (q (w 0x404428885308fd 0x245c23f485188d6 0x245e1c5833090a7 0x254e0f981f71285) (w 0x10b24aac0fd0299 0x1b2c2ff495782ee 0x5244acc65f0bff 0x3ec3ab495b8782))))) (q (q (q (q (w 0x257e1f0840692bb 0xcea18fc63f063d 0x15d423f496185fe 0x25964ac814c92c7) (w 0x34c0a749678786 0x25ae02d895e92d3 0x18124b6c089015d 0xbc405746058da2)) (q (w 0x25c6293874492df 0x3224b9c527101d 0x90c3d1497582e6 0x12742db49778f9a) (w 0xe8c43449798b3a 0x25ee25985c890d3 0x101a489c9130635 0xd8c2ca44078896))) (q (q (w 0x122c203436386ca 0x1a2423d436587c2 0x10642dd8690880f 0x1a4616080aa8b77) (w 0x28a4bec35b070d 0xb5c1e1497f8582 0x260e47f847e9303 0x16642db433f867e)) (q (w 0x24ee1bf893a930b 0xc724c3c29d0711 0x223419e498990ee 0x113c4ab488d8782) (w 0xf8442c81b9036a 0x13d421984f092af 0x263624f89849317 0x17224c7c44509a5)))) (q (q (q (w 0xd2a4c8c4b7073a 0x43419f49938236 0x25344a549958746 0x2924a5c39701f2) (w 0xffc251494d8582 0xfe425b8480932f 0x229e24c88a69333 0x16ca4cdc09b0161)) (q (w 0xeda4cec59d0b9e 0x14424cfc27504f2 0x229a4d0c59d09c2 0x124a4d1c5990ba6) (w 0x26962d3812908e2 0x64a4d3c1291015 0x133c24949a983ce 0xe0c14349ab892e))) (q (q (w 0x79c1e9437b86f6 0x16402d834c935b 0x26c6270850c935f 0xcb24d9c04d02cd) (w 0x26d607381690062 0xdea4dbc4b7106d 0x26e61e883d30756 0xb8c143837b1215)) (q (w 0x1d52485c9b905de 0x21663de87c910b2 0xf341e982ef0751 0x11ac49584769377) (w 0x116c26084d8937b 0x26fe25e84d489b3 0x27060b3802f02c5 0x16744e1c5970b6d))))))) (q (q (q (q (q (q (w 0x271e2e785b8938b 0xcb41958359130d 0x272615d83d0930f 0x272e1c580ef0695) (w 0xe9c1d582ef050d 0xd224e6c3cd07a6 0x17542b449cf848e 0x274e42286c493a3)) (q (w 0xd9a4eac3a7050d 0x239c41c436782ea 0xbc018832693af 0x276e2a5850a93b3) (w 0x22ca4eec1750319 0x13c28848b3857a 0x15f42c8832893bf 0x15f42c8832c93c3))) (q (q (w 0x17862f0800893c7 0x279627085a30a21 0xd324f3c2e31275 0xeac49d49e98496) (w 0x1daa4f5c3d307a2 0x26c0dc49ed90d2 0x27c61ac83b693df 0x27ce2cd82250659)) (q (w 0xc2419882bf0699 0x273e2d289ce93eb 0x27c24fbc5a50661 0xcb24f8c33113ea) (w 0x1a3424149419282 0xd742ca49f98dd2 0x198e332866293f7 0x64a4fec4670165)))) (q (q (q (w 0x239c23e49ff806e 0x1dac500c4b71322 0x27c2501c0ef0236 0xc2419589f511f6) (w 0x13402980aa93e3 0x4ec0098136940b 0x76c1d483d0826f 0x4c00580ea8277)) (q (w 0x282602b8348940f 0x276a351c6cb0d45 0x138428546cb87e6 0x1b9c25b840693b7) (w 0x183e332860e880f 0x222a332c39d110d 0x2732445c991073a 0xf4a4e6c9eb13ce))) (q (q (w 0x4f24f3c37f05de 0x172209ec309061a 0xe441f49eb896e 0x2536029894c907f) (w 0xc524bfc05312fd 0x14ec2df431583fe 0x155e29b85568b7f 0x11ca204c3e10811)) (q (w 0xf7c1f7447387c6 0xfc61ef83f087df 0x942126c1fd0499 0x7f4127425183fa) (w 0x152629a8548849f 0x89a114c1fb0451 0x7ec115422783f6 0x282e2cc89308457))))) (q (q (q (q (w 0x23ca506c5a10661 0x168448248f38b32 0x22ce0fd88b2941f 0x8e22a0c52f0a81) (w 0x7cc106423983ea 0x15462988550841b 0x84226fc53309bd 0x7cc107421183e6)) (q (w 0x264e2d08992841f 0x24024ccc0fb1331 0x7444ab49018b4a 0x252e0e0894a92af) (w 0x178a47dc9f511f5 0x177c00445e38b32 0xae2f4802a8013 0x2e22efc5f30171))) (q (q (w 0x18b413940b98bea 0x17ce31782728bd3 0xd5a139c63304e5 0x194c1ab45f58ca2) (w 0x18b6337841886af 0x1062317c6710831 0x19dc20c46338cea 0x194634d84de8833)) (q (w 0x137a329c69f09bd 0x1a7426f466f8d32 0x19c635e857689bf 0x15da33ac6c10aed) (w 0x1b642ef45778d7e 0x17d636c85f48bbf 0x1802338c6d90ce1 0x1a5c30646018d2e)))) (q (q (q (w 0xae34b802a8c1b 0x188205cc6970171 0x1b4435746218da2 0x17a636885e88cef) (w 0x186a316c6d10c59 0x1b4c2f9461b8da6 0x18be369862e8be7 0x1872337c6d30cdd)) (q (w 0x1b0c312461d8d86 0x1a5e36186a68c4b 0x9ca328c6c30ca1 0x1a4c2f742738d6a) (w 0x2634980088bdf 0x195a319c6930c65 0x196431446578cb2 0x17de32c85f68c53))) (q (q (w 0x7230bc6590c2d 0xf8c00e44238846 0xf7e1ef801c87c7 0x7232cc77f0039) (w 0xf5400e4693900e 0xf861f0801c87ab 0x721f2c3e50039 0x10a400e441d883a)) (q (w 0x1a663d3801c8853 0x7234dc7fd0039 0x1fd400e469d8fc6 0x1a9e3e8801c8d3f) (w 0x72357c8010039 0x1fe400e46b58e3e 0x1afe3de801c8d7b 0x72360c6ff0039)))))) (q (q (q (q (q (w 0x6c216401d8e7e 0x1b0e3c1842c8037 0x10b2008c0110859 0x1e643614017802e) (w 0x19660f88658885b 0xf52349c7970d25 0x8041f243d58f02 0x194e0fc865287cb)) (q (w 0x19ba26fc1f909bd 0x7e4328466f83f2 0x1a663b786988ca3 0x1a7234dc78f0d35) (w 0x1e1c34f469d8ef6 0x1a9e3bb86a68d3f 0x1ad2357c7930d5d 0x1e2c35e46b58e26))) (q (q (w 0x1afe3b986be8d7b 0x72360c6f30d81 0x24041a3401d8e66 0xc0c18086448d87) (w 0x1b4601882288c8b 0x202a369c32d1282 0x20cc00880170036 0xe5408683388db3)) (q (w 0x1bfe2d285108de7 0x193c19c471f8486 0xe8c4db873f8dd6 0x1e0e08682ff0eff) (w 0x13c418585450711 0x166c4f18327065a 0xc3419647978436 0x230c1df47a78436)))) (q (q (q (w 0xfe43e247bd8b56 0x11b41fd85da8fa3 0xcb23f1c47d0902 0x1d8a3fac3090432) (w 0x148c3eb47f98a46 0x232c12083e28ffb 0x201e29187c29003 0x1432461c8571071)) (q (w 0xbb44ea49018486 0x27561e983cd05c2 0xca2508c54b0b8d 0x233418e4a138076) (w 0xa1a466c8b510f2 0x176a170c2ed05c2 0x2d40b642ed81e6 0x11c409380c8816b))) (q (q (w 0x28560708173061a 0x3cc50bc3070671 0x286e1d6834a9433 0x52250ec0cb08ed) (w 0xce250fc0cf01e2 0xa541144a218aea 0x288e07c814c8453 0x1232512c97b0921)) (q (w 0x6c34e497b92f6 0x2aa513c011002e 0x532514c0990112 0xbb2515c06101ee) (w 0x4bc3ac42ed81fa 0x28be07c8338945b 0x170a0d1c60f0345 0xe2c1e74a318a5e))))) (q (q (q (q (w 0x269e09889a69467 0x28d615782b10b8d 0x19e251bc5e90c71 0xab419e46798c5a) (w 0x3540a742af855e 0x14c42e24a3980ca 0x28f61c883be9477 0xefa51fc03f07bd)) (q (w 0x25521c7c36d071e 0x5c34d406180c2 0x1b324aac0110036 0x7ec51f4a418cda) (w 0x290e0978350947f 0x1542513c7ef144d 0xe641e04a458d66 0x18cc35685408733))) (q (q (w 0x292635b8550948f 0x143251ec36d1479 0x1a7a525c555048e 0x205400d8011002e) (w 0x293e33183be949b 0xefa528c875077d 0x53a529c5ff0cbe 0x4bc3b54a5592b2)) (q (w 0x25e2f8809694af 0x25922f8c5550a25 0x28e42ed4a5981de 0x1f5a50fca2b143e) (w 0x1b5c1df4a2b8a4e 0x296e43085c68daf 0xbbe17782e3050d 0x144252ec5d10b65)))) (q (q (q (w 0xce252fc4970b1e 0x932530c65b108e 0x298e288850b0586 0xcaa370c5ff0dc1) (w 0x11c41f14a139426 0xb9404d80ae94cb 0x29a607c875e94cf 0xce21ccc2d10731)) (q (w 0xb62535c0f9072a 0x8dc19d4a37946e 0x18d4318800905da 0x2c401680ae94db) (w 0x29be16a83c2805b 0x170a538c23b0691 0x1641b24a7386e6 0x167c24e85b486cb))) (q (q (w 0x29d62e885b88b6b 0x28a53bc0e50655 0x29e60da81b3058a 0x165253dc6710dc9) (w 0x16944f44a7d88e6 0x1a3437485c693d3 0x126c08e887c94ff 0x5c008807e9503)) (q (w 0x277a541c46708c2 0x150c27949df809a 0x2a1e2a18570950b 0x2a261a6804d02c9) (w 0x93a545c1230921 0x2a3602d82c30a12 0x124a547c07502d1 0x20e2465c1231196)))))))) (q (q (q (q (q (q (q (w 0x14743d74a91821a 0x58c02581689527 0x151411084f0952b 0x2a6627084f0952f) (w 0x2aa54dc4e10bb9 0x1a6254ec09b0576 0x268254fc1250256 0x28245064aa18496)) (q (w 0x22ca504c3090b42 0x23b2551c931074e 0x3a44f948ed870a 0x69c0d5818a954b) (w 0x6ae43585c6834f 0x2a9e0fa81f7066d 0x1bf2554c10108fd 0x119c2098aab80d6))) (q (q (w 0x2ab61eb83d908ae 0x6f40f28aab0299 0x1ac1ba8a369557 0xf040a683bf04ae) (w 0x135c2ea87e10382 0x95e3be8aad1556 0x2aa451bc9d30b55 0x2732557c3db07b2)) (q (w 0x1fdc39e85d503ce 0x2312558c8050f02 0x2ace1eb83db01ae 0x2ac65598ab10f75) (w 0xf4c1e6835f1165 0x1a40df8a22956b 0xbe40ba86fd0eb6 0x288e402878105de)))) (q (q (q (w 0x1aec259830504ad 0x20dc2ec82ab01f2 0xa7c1d482870eb6 0x200c1ed88050f02) (w 0x95e1c5886107ba 0xcbc2cd85250ff5 0x135a55bc33905fa 0x3e43ad84c3155a)) (q (w 0xe2c1af8257156e 0x226c3d28a23079e 0x17540f38193031a 0x32c39e83810fee) (w 0x180c43c866d08ee 0x1b1436686630c9e 0x16ac3f986cf0d8e 0xf6c55887cf155e))) (q (q (w 0x95e55987bb07ae 0x16ac511c8470d89 0x2ac617f831c955b 0x1ffa55bc3970671) (w 0x5dc39e4ab989c2 0x30409f81331577 0x12b42cf84ab0922 0x2af62e784d48267)) (q (w 0x12ac55fc73d03c2 0x21be03c886e9583 0x4ce3fb84990265 0x12640998ac10e39) (w 0x5dc3ad41338fee 0x1ba44db8ac18e7a 0xf641ed8aa90d1a 0x115c2e784d69587))))) (q (q (q (q (w 0xf640368ac58826 0xf645624ac787ae 0x51423b4ac587ae 0x21e41eb81bd158a) (w 0x2aa4345866b0d0e 0x11da562c3d907b6 0x2b0c3f94ac981ae 0x2b2e2e787f69587)) (q (w 0x1c74566c49f0fed 0x2b3e3e781331586 0x1c745678abf0fed 0x4cc25587cf1586) (w 0x264425b89f88267 0x2b041ed83d9021a 0xf6c1ec8aa893f3 0x16ac33886c6957f))) (q (q (w 0x2b0e17f83dd07b6 0x166c567c5230ff5 0x1b142d54ad18f76 0x4cc561880895a7) (w 0x22fc3fd4ad58f9e 0x14a4291805f0f4a 0x22fe1eb83d90826 0x199c42288671581)) (q (w 0x115c24d87f3117e 0x12ac1ec84d709aa 0x2b543dd85d503da 0x1f3c09988090fee) (w 0x2b5e55487f2917f 0x202256ccab30f75 0x22fc38e813304ae 0x2b6e07c875a917f)))) (q (q (q (w 0x1fcc077849b0921 0x2b761ca86f30672 0x6f41cb86bb11c1 0xbfc1ee83db09a6) (w 0x2b0c3e748e186e6 0x29ac56e871c95bf 0x126c43387f294d7 0x2b545684add87b2)) (q (w 0x26d2568c1331012 0xbf417f87bb15ba 0x5ec0f08a6b07aa 0x1b1439e864f108a) (w 0x12ac25685ab0d9e 0x2a404b417b8eb6 0x5340d083750be6 0x183c1df838f055e))) (q (q (w 0x1b3c331864f0c06 0x1df420a85ab110e 0x7041ca80071006 0x5ec38e809781f2) (w 0x1f840b587cf0eb6 0x2b440998809117e 0xf6443240a99576 0x14743ff417b87b6)) (q (w 0x1fcc20ac5a30343 0x1cf40bb875b02f6 0x20242d586c5108a 0x5ac04b8ac08c1f) (w 0x183c054477d8e3a 0x2a63fb81330f9e 0x1a3a099c21b064d 0x1b3c2d541a38346)))))) (q (q (q (q (q (w 0x200e260898e8c1f 0x440c2c08f0309 0x219640283d502fe 0x200c43280c11449) (w 0x2184540849b12f6 0x1d6c1ca85ab0d8a 0x1cf245fc4151502 0x22fe45f897b83c2)) (q (w 0x263e0f081d702fd 0x2194260845b09a5 0x104c52085aa90cb 0x584269805f08ae) (w 0x263c432811d0986 0xf5c1ec88bf08e2 0x32c46248658936 0xf5c1ed8865117f))) (q (q (w 0xf640d1848290cb 0xe5408684b707b6 0x5ac0de81d70eb6 0x1d6a0d1c8650fe6) (w 0xf6423f417b82f6 0x14a43d248c587b6 0x57c520c079136b 0x3bc1eb88c70196)) (q (w 0x21943f981a3118a 0x2a43e787f70fc2 0xf540b9873c8347 0x21943f9817b0346) (w 0x1f3c05487e10fee 0x441ea417b946e 0x6e20d1c45b0036 0x166c3d344498892)))) (q (q (q (w 0xd6c1c081828f4f 0x29ae36685aa90cb 0x3bc540ca3708fd 0x2b0652081689577) (w 0x5fe0ef81d502fd 0x135a568c2a1044d 0x17c20984570baa 0x7b407784b302be)) (q (w 0x1fcc250847f08f6 0x16a41eb83db07b2 0x1b3433686c5108a 0x19b424d87f68cdb) (w 0xf5c1ed84770196 0x58a336c6c710f2 0x7b43fb4ad583aa 0x30452083d495bb))) (q (q (w 0x2b74336816302d2 0x1b1c43c8a1d02f6 0x3062d583d707b6 0xc9a0bdc4610345) (w 0xb6c09d41a3956a 0xe041bf893b0302 0x20143c081a306b6 0x68e09989b48303)) (q (w 0x1cf21adc21b1369 0x1fdc2ea818103ce 0xd6c3fd85250f4a 0x21940d1435b8152) (w 0xcb20d1c0a9159e 0x2b3c2cd81a3018a 0xf5c1ed88bf06b6 0x316060871d15b2))))) (q (q (q (q (w 0x13d40d1c51d1571 0x27921adc59b044a 0x14743ff823f07fe 0xfb40c98011127a) (w 0x14a43d2835b0072 0x1fdc0e888050f02 0x25c3ad817307aa 0x1c7455787f302d6)) (q (w 0xf5204bc7e10e7a 0x1cf404b80bd01d2 0x2a4567871d15b2 0x25e3e780c50182) (w 0x306248844b0925 0x31635d863d0639 0x28ba0b5c49910f9 0x16742d8435b85fe))) (q (q (w 0x219653083be8cdb 0xcaa43ec2d70781 0x20140bd4a2f8b32 0x271a470c8e102f7) (w 0x174c2dc4a41893e 0x220255cc49f156b 0xf741ed84b314f6 0x29044044ad985fe)) (q (w 0x19c256ec7f7012e 0x4042414ae185fe 0x2b5e24c8ad68907 0x16dc2cf8abf0fe5) (w 0xf6c1ec8ad695c7 0xf6c1ec848295af 0xd6e1d1835a8907 0x120c3f984c30eb6)))) (q (q (q (w 0x15dc33a868d0c9e 0x12cc1ee83db05fe 0x16c42cf87f295cb 0x602241cad70906) (w 0x14843d284770196 0x26742dc87ff099e 0x21e437488810fc2 0x166424186870d1a)) (q (w 0x12cc2e78ae50f76 0x135a0c0c3d707b6 0x174c0bd873d03ce 0xf6c17f85768907) (w 0x120c3f044cf87ba 0x120e34686e91102 0xf5456382190f49 0x32c0b981d1065a))) (q (q (w 0x12dc23b875b0e7a 0xbf44e384990fe6 0xf741eb83db0ce2 0x1a2c335868710f2) (w 0x1a3426787bb0b32 0x2b8a241c1810906 0x2a42418ad70b32 0x20243fb8add0e3a)) (q (w 0x1f82563c7cf012e 0x2b1c3dd88e1156a 0x1f3c0c0848315ae 0x1fdc04b88090152) (w 0x1a1204bcadd0e3a 0x12643f98abf01ae 0x1242054c3d707b6 0x123a0c0c48d00b2))))))) (q (q (q (q (q (q (w 0x14643fd44018802 0x12643fb44838436 0x11dc34084ce91c3 0x2b1e1eb83db01ae) (w 0x23840c0857f0b6d 0x23842db4ad78b3e 0x167c56c87bb0b32 0x13c2494ad995ae)) (q (w 0x5fc2db81670afe 0x167c0098121093a 0x166456387ba82ff 0x1c74470859f0b6e) (w 0x12ac56c87e102fe 0x5fe04b87cf15ae 0x16c2470c12d092d 0x167c563c4990b9e))) (q (q (w 0x2b661f784f495af 0x12cc3ad81d109a9 0x1a3448888670e7a 0x16643dd84cf0fee) (w 0x1f3c1ec8acb0b62 0x133e2ce817f0fe6 0x1fdc24f80a90e39 0x2a648485990f76)) (q (w 0x16c61eb83db1591 0x1f3c2678acb0151 0x1624241832c8153 0xf6c23b80cb0b66) (w 0x14843d2859907ae 0x1a1c43c85b10f76 0x173c24f871d157e 0x1fdc4e387f70907)))) (q (q (q (w 0x1ac0a644cf8ffe 0x2a426787f2957f 0x582054c7cf02fe 0x5fe1eb83db117e) (w 0x2202267c3a90795 0x10540c04ac98966 0x27e43f941818936 0x12ac25688090302)) (q (w 0x27920c0c8090efa 0x14743ff8405048a 0x14a43d285230ff6 0x231220acaaf0fe6) (w 0x4843f985ab13a6 0x1cc4da44ab81de 0x263c255817f0efb 0x5fe20a871d0026))) (q (q (w 0x12ac009898f02bd 0x1fcc1eb88c70196 0x105438e817f0936 0x25c05488090302) (w 0x1c743be87f70f9e 0x20243e78097082a 0x23143f9417f8152 0x231a0c0c0ef0242)) (q (w 0x12ae24d87f307ae 0x464462c8690eb5 0x1fcc25580cb02be 0x12ae3be81ed0936) (w 0x5a40c080cb0d09 0xf6c3be84ab02ce 0x17220c0c1ed07ae 0x1df61d184ab90d6))))) (q (q (q (q (w 0x29aa2b0c561079d 0x1c724c7c14d0c02 0x1f84404818104ae 0x25c05487f702fe) (w 0xe040c640978f9e 0x2b6c55540a983ce 0x7041df417f83a2 0x6d212bc3950303)) (q (w 0xefc0a6838b01de 0x21437e81c500d6 0x2b2450a841507aa 0x62c1b482570eb6) (w 0x180c430817f031a 0x1fcc36786c50cc6 0x1f3c04b8aaf0b56 0x21e41eb83db143a))) (q (q (w 0x16ac55986c70f76 0x2a439e44158e7a 0x11dc2d880cb0f76 0x19f4054c3d707b6) (w 0x105620a87e1012e 0x1d6c3dd89e70751 0xbd41e888691586 0x1e0429487a50baa)) (q (w 0x126c3f981ed100a 0x166c10d832c8cfb 0x2b0c33887bb05fa 0x16ac46386c70196) (w 0x1fec1ee83d707b6 0x1bf629487a50a46 0x39c01c818b0f2d 0x13d4278843307de)))) (q (q (q (w 0x2b7c3dd859b0436 0x1e943e7867d012e 0x14743ff84e10a52 0x105438e85230ff6) (w 0x105620a871d12f6 0x10cc3cb80e707dd 0x166c10d84f109ea 0x19f64da81ed03c2)) (q (w 0xf5c1ed894f0291 0x6441b486d6929f 0x7943f0883f072a 0x253c065873d03ce) (w 0x1f3c0de809701f2 0x1d6c0e8873c8323 0x151429e84f50322 0x14a43d2821b09e2))) (q (q (w 0x6462cd867d0e3a 0x1f8433ec86b1101 0x134c26d84b30baa 0x5ee00b817a929f) (w 0x12f425f88c50fe5 0x1354230845b02f6 0xfba0bdc80509b6 0x158c27884ef044a)) (q (w 0x166c0bd894f08c2 0x68c20a87cf0322 0xc3423880c882f7 0x2b3a0c8c11701be) (w 0xafc1e8417b82f6 0x179c1e141a384c2 0x10060908400918b 0x22fa4bdc4e109e9)))))) (q (q (q (q (q (w 0x253a45fc3d707b6 0x2b0404949d388c2 0x253c0c682a308ce 0x1cf40f0818b13a6) (w 0x1eec04b8ab30e3a 0x1f3c20a817b117e 0x5ee1cb83bc8127 0x40420ac2ff156d)) (q (w 0x24c2dc8808917f 0x274e2ce8984929f 0x24c40485cf129d 0x133456288da929f) (w 0xf6c554868f0cc6 0x1c7424c87f307b2 0x1eec2cc85b3093e 0x120c3ff859d0b62))) (q (q (w 0xf6c554868710f2 0x1c7424c87f307b2 0x5fc0c68369093e 0x2a423b87e10196) (w 0x180c04b83d70e7a 0x2aa434388790d1e 0x12643f983d907b6 0x253c24f871d0f9e)) (q (w 0xc6a049c0931012 0x22c059409786e6 0x24c3fb40a988ca 0x5fe27084ee8127) (w 0x120e039807907a9 0x22ca2d8c46f0921 0x99c1a68347061e 0x1ffc3d2824304ca)))) (q (q (q (w 0x24c402851d0a52 0x270c40481230f9f 0xd3246dc0930b4e 0x90c241894f8622) (w 0x147429487ff0f4a 0x24c09185a713f3 0x27e64fc809294d7 0x270c4048a6b11b5)) (q (w 0x26d246dc0930b4e 0xf6455d44838906 0x12dc23d49b587b6 0x12543ad8ad3108a) (w 0x1fcc1ed83d9136a 0x58a24ac7f711b6 0x12dc3ad81d7143a 0x1b1c43c87f707ae))) (q (q (w 0xf64362884508f6 0x16ac1ed88db0fe6 0x236c08a848291b7 0x270a241c093092a) (w 0x120c40484958b42 0x47c54444838126 0x26d60f0816291b7 0x48c3f983db1501)) (q (w 0x287604980ef07b2 0x2874535cacd1011 0x2b342414a1d8906 0x28744fc87ce9513) (w 0x2a2440480930b4a 0x27e62d383508f9f 0x120c53587cf0341 0x169c45041a1959e))))) (q (q (q (q (w 0x29043fb44838246 0x1f3c0d088088f9f 0x1f3e121834c8343 0x2286019803d02c9) (w 0x169c026804f1195 0x28762c8834c9197 0x29ae184859b0659 0x166c10d80df0659)) (q (w 0x2aae0f0815e9513 0x29aa557c29f044d 0x10145324abb8436 0x29962d1848f0922) (w 0x220e20280991105 0x270a560c08b0315 0xca2561c5a7093a 0x224a562c21b0616))) (q (q (w 0xb7c133489385b6 0x16941a44ac9847e 0x2a062358a809597 0x143428785a312bd) (w 0xe7c1d088a4959b 0x2b6e01f8226959f 0x178256ec4e10e3d 0x60a56fc0d101b2)) (q (w 0x216c19c435f86be 0x2b8e42288470202 0x1062572c359050d 0xc6c18e80250bc2) (w 0x1916322831c95cf 0x58a574c35f0365 0xba41314aeb8942 0x11fa10ac077042a)))) (q (q (q (w 0x193c422833b008e 0x11e08786cf0d8a 0x1c44346846b1551 0x237c1fc849f0c9a) (w 0x7d42ce87910f12 0x37432c426383ee 0x2642576c1631382 0x2bc631e8aef90c2)) (q (w 0x12aa358c6b10aa1 0x27ca579c4b7073a 0x11ac5004af581ce 0x294e529814895ef) (w 0x2be63c485cf141d 0x1cc2538c3ab14e1 0x173c3c44afb927a 0x26362d0898c95fb))) (q (q (w 0x22a257fc1230925 0x145c3c648a98262 0x2c0e1328b018436 0x1cc2582c57f0191) (w 0x3a43984b0781c2 0x9045838b098cb2 0x992583c309069a 0x1de2585c219005e)) (q (w 0xc941918aa315e6 0x1e1413282670e9e 0x1964098804b0256 0x1e6c3ca83411616) (w 0x2c22192c0bb15f2 0x2ec192834900ae 0x2c0a192c309160e 0xd1458586590096))))))))) (q (q (q (q (q (q (q (q (w 0xc942d287910176 0x2bea1a0caf90f36 0x15e4194879503e2 0x9821a2c309064a) (w 0xd1411d8347057a 0x16943c88b010682 0xc9657c879b064a 0xc9455d85230f19)) (q (w 0x26c2192caf90f36 0x14a43b64341848e 0xc9657c879b064a 0xd1623381eb0161) (w 0x59a4d8c069029d 0x2ab446f4aa39196 0x1e1257cc1f703ea 0x229c2dc85b304c6))) (q (q (w 0x220e038888284c7 0x171a2dac5990b69 0xfba453c39711d6 0x2b1c3c44afb8866) (w 0x2972563c59f0b32 0x1a1c5544a5d8b32 0x2ae4388846b0ce2 0xc943ba81f903ee)) (q (w 0x16644ce879107f2 0xf42563cac70f0a 0x173c1314b0183da 0xc943ba8ac70ef2) (w 0x11ac33842638b32 0x128a563c1f903ee 0x1b944404b03827e 0x98e1318788960f)))) (q (q (q (w 0x1dd41318af90f35 0x2b141434325864a 0x13c411f85451276 0x166c270821b04c2) (w 0x14a43c6876d05ea 0x1e6c3ca81f10a46 0x7c6192877904c6 0x1b1a192c23f0be1)) (q (w 0x2b322f8c5ab158e 0x133a3c6c50f088a 0xde456244cf83aa 0x14743cd47958b36) (w 0x7c60f8879104c6 0x98e286844d12bd 0x1e4608f807302bd 0x1e6a562c2630e3d))) (q (q (w 0xcec3ba4ac78a52 0x2c260f6878895f3 0x1e22586c5a11235 0x17c43cd85b9093e) (w 0x17c457e879a961f 0x18f44a945f1961e 0x7dc35d81f10ee2 0x17c4388846b03f2)) (q (w 0x17c6442895283f3 0x1dc40f981f71129 0x16842d9489583e2 0x111e22384da92a7) (w 0x16e21a0c5a50681 0x1e143c48b0f8932 0x90c2044b1183f2 0x2bf45884b138896))))) (q (q (q (q (w 0x2c4603c816895fb 0x7d4077812315f1 0x2be60fc878503ee 0x1db63b68afd158d) (w 0xfba563caad15f1 0x17c43cd4af9807e 0x17c60f8877115fa 0x2b1c3cd4b158e22)) (q (w 0x126c3c44ac795fa 0x7e43c285f10e22 0x232c57687308be3 0x48c2f88b0902ce) (w 0x1c4658a81f90f0a 0x1c443ba81f3112d 0x7c43b88afd0f36 0x1d3c56a8b1483e3))) (q (q (w 0x2a9c19d83a301de 0x17c40fb81f5108e 0x7c406587110eea 0x7c657e879b15a6) (w 0x7ce57e8ad30f35 0xc442488b130699 0x1e432c8471134a 0x1dd42d381651196)) (q (w 0x2b1c0f9884711be 0x7e43c281f703ea 0x2c540f887790be2 0x2bf43cd88950196) (w 0x68438e41f18eda 0x7ce1ee84de8343 0x194a0fac3dd0ca1 0xf7433741f787ba)))) (q (q (q (w 0xf7655981a083f3 0x5aa26fc59b11d9 0x169c454416b8b3e 0x194609688828be3) (w 0x1062329c1e51581 0x15e444846598a5e 0xe660e183988cdf 0x68a388c45b1505)) (q (w 0x161428941a385b6 0xc34544450f8a1e 0x147c29288228a27 0x1cc621a818e8e3b) (w 0x1f323a7c5291525 0x22dc190476d945a 0x1dd628c87e88ee3 0xfe423680f508fd))) (q (q (w 0x1e1625284d48ef3 0x25523c4c1010295 0x3d423e479b904e 0x1cc12082649107) (w 0x22561fc847e9123 0x22a608383070675 0x58a45bc0e7151d 0x20b2465c11701be)) (q (w 0x148c40c48ed8a3a 0x269628e881a92ab 0x28b608c81130d79 0x2a0e2c085790f9d) (w 0x135a223c44709a9 0x7145374a8988c2 0xbfc53083bc94df 0xa8c5724a61872e)))))) (q (q (q (q (q (w 0x22740c5818d058a 0x13c247489d836a 0x12d44524a8f8096 0x198c1de4a9383e2) (w 0x21061808840954f 0x2ace231845d0021 0x175a560c1c10299 0x7c42f045d783e2)) (q (w 0x176e0f885da8bc3 0x18d2004c1f10011 0x7c431b463583e2 0x18c60f886308c6f) (w 0x17ca2f4c1f10bd1 0x7c413945f383e2 0x1f8e0f887e284e7 0x287a452c1f11149))) (q (q (w 0x7c41764a1f83e2 0x29b60f88a6c85db 0x1912563c1f1159d 0x7c4573464583e2) (w 0x7c60f88ade959f 0x202a0c0c39d0301 0x8e2569c0dd01c6 0x18d256ac0090c4e)) (q (w 0x176c3594adf8012 0x13844804ae58aa2 0x2bb62ab856a95cf 0x15aa527ca4f0dd5) (w 0x187a57ec2a1052a 0x1af2584c2110012 0x207c00d8011002e 0x2c562f084189627)))) (q (q (q (w 0x12424d6c37b1359 0x2c5e23885a70252 0x2c66133803104c1 0x2c6e0f6849b09b5) (w 0x2c7615382a50325 0x143c499c1fd1265 0x2994204848e963f 0xc740128b089643)) (q (w 0x88c2794b098636 0x12d41fa847a8447 0x91420285109647 0xac42a84b258b46) (w 0x1f3e2d287ce964f 0x2ca617f81010671 0x2cae25b80fb08f9 0x13c228ac2430a29))) (q (q (w 0x1eca57cc4ef15f2 0x20cc17a8b2d8a52 0x14d42108af8965f 0x16945734af98a72) (w 0x2a0e0918a8295cf 0x2402598c04f12bd 0xfcc28749018b4a 0x143402d850a9667)) (q (w 0x2cde29c8537166b 0xd32470c40511c1 0x145c3cd4b398246 0x108621584270842) (w 0x1e6e28f82f50f65 0x20ca119c23311ed 0x6fc0a7479b8f36 0x2be62cb8af89677))))) (q (q (q (q (w 0x52a59ec1bf0299 0xd243ee4b3f81ae 0x1e6e57c879a9683 0x209a5a1c6030295) (w 0x81c190479b8f36 0x1ecc28d879a968b 0xa4190479b85ea 0x2d262e98b0e968f)) (q (w 0x142c59b895f103e 0x167429c84270a6e 0x1e6e597879b105a 0x2cbe2788adb09dd) (w 0x26ca5a5c0e302bd 0x119c2b349b380ae 0x14d429b881f0b9e 0x2d345968832969b))) (q (q (w 0xa0413d879b05f6 0x16402a88f885f7 0x2d3617b8708965b 0xa04413887f09e1) (w 0x21fe29c8535050a 0x240629c85371201 0x60a439c8730d89 0x142c05e83e101d2)) (q (w 0xca43b48579036a 0x6f4077819b064e 0xf0419e836905fa 0xe5c439817b11be) (w 0x8b4122825b076a 0xa1414087990a6e 0xbec16685390856 0x198c3cd87ef0666)))) (q (q (q (w 0x2aa205ec6cf0c9e 0x1b3c32781011442 0x2b320c1c6c5108a 0x221c3b481bd165a) (w 0x168c40a8397136e 0x14dc05e850d0a1e 0xb3429c84270502 0x21843cd87ef0666)) (q (w 0xdcc1de40bd8d8a 0x198c3cd87ef059a 0x16ac05e86cf0f92 0x2f63cd87ef072e) (w 0x271c1dac49912bd 0x20cc2ce8b370a16 0x14e42138537017a 0x7041e040bd903e))) (q (q (w 0x24043ee4799873a 0x2f617d80bd10e7 0x26de2ce867d1065 0x16c480850d0fba) (w 0x1e6c3f785390a6e 0x288605e84b305f6 0x12cc3cd867d0fdd 0xbfc42a467d817a)) (q (w 0x16dc1cb85990f92 0x1434116867d1066 0x1e6c3f785390a6e 0x2f424385a30966) (w 0x109c510895f10e6 0x169428a442785f6 0x142a28ac5390a6e 0x14dc28a87dd136e))))))) (q (q (q (q (q (q (w 0xbec3cd87ef0a72 0x2f621380bd0966 0x1cac53b83730f91 0x1c24213c1c50e96) (w 0x5ec1e0836905ee 0x1e6c3f782cd072e 0x1b3c33185890af2 0x16242bc84268a2b)) (q (w 0x1fbc16683c106d2 0xb345a683bd0f36 0x1b3c331879b0fde 0x19f608d8346884f) (w 0x19f439581c51699 0x1e6c3f7839d0ed2 0x1fbc16683c30716 0x145c43f47098f36))) (q (q (w 0x109c38483730f92 0x1b3c33185150fba 0x2f4416879b0fde 0x2d02213c5ab0af2) (w 0x80c18d82fd05fe 0x64c17b883e8a2b 0xe1c46680cb0e96 0x6f428a84f307ce)) (q (w 0x9ec1de83c30716 0x1fbc1668535050a 0x109c1b983170f36 0x1b1c36785eb0cc6) (w 0x10843cd87ef0b56 0xd2213dc0bd105a 0x166c43f43878612 0x1f2428b8421904e)))) (q (q (q (w 0x9ee05e882d04f6 0x109e05e85191059 0x14562138af9104d 0x20ca384c427104d) (w 0xef213dc27b0a2a 0x173c40f451590f6 0x1da625a8ace8e97 0x153441fc1f10cb1)) (q (w 0x171c18e85c3046e 0x218445a884d11ee 0xef432d865d108e 0x21ce1b9839705fe) (w 0x21ee03c821904c9 0xca419680e50711 0x21fe2c083488713 0xbea4dbc5211059))) (q (q (w 0x3bc1a8427b84f6 0x162419442fb8716 0x96c2784a218af2 0x96e13d85390a6a) (w 0x23b235bc6370d6d 0x16c20448ed817a 0x109e213842094ef 0x1e6c3f782cd1131)) (q (w 0x9ec116864695f3 0x1f2417f879b0fde 0x127453e4647884e 0x6f44d985af0b5a) (w 0x4c18a864715f2 0xa0429d833304a2 0x2f429c842b050a 0x109c13d88ed1066))))) (q (q (q (q (w 0x96c28c882684f7 0x1254384425b8b5e 0x23b4419827b0fba 0x20cc05e882d04b6) (w 0x127c40f425b91da 0x23b4419825b0b72 0x20cc2cb870884b7 0x404530427b91da)) (q (w 0x9ec4a983730fba 0x1fbc12d872b059a 0x20cc21387c90f36 0x126440f425b91da) (w 0x20cc2dc825b102a 0x23b4419874b11da 0x96c4db87b284b7 0x14dc2b480bd817a))) (q (q (w 0x240a12dc74b0a6a 0x240428687dd045a 0x233213dc5390a6e 0xe2c33e428181ae) (w 0x215c42d873e850b 0xc561cb81011102 0x75c08e89c114c9 0x10ae103831a884f)) (q (w 0x11da29cc0550811 0x3cc0a4453b87d2 0x108621087b28ad3 0x20ca2d6c3010635) (w 0x23322d7c25b0a3a 0x1aa2323c0d707d2 0x19e422c467d8bd2 0x96c294883288b3)))) (q (q (q (w 0x1c2615a86368cf3 0x3d607a80ff0bc1 0x231a395c05912bd 0x17cc311473f87ce) (w 0xe4431a474b8472 0xeb41e8479b8736 0x215e116833c904f 0x10822b6c4670ad9)) (q (w 0x96c41985290a46 0x11408387688843 0x218448183390b92 0x1b3c362864f0bd6) (w 0x14b41cb83730b56 0x24043ee82ff100a 0x19e43d985af105a 0x96c41984210f92))) (q (q (w 0x14d429b89d08a5b 0x9ea05ec81f017a 0x14b440a85a3155a 0x19e43d985af105a) (w 0x10843e4825b1066 0x2d2a05ec0bd0fde 0x43c2ed425b80f2 0x23dc12a831a84f7)) (q (w 0x198c32785eb077a 0x108601983ee84ab 0xc72296c31112e9 0x176a29ac2ff06e6) (w 0x11042e2453781b2 0x170a2d7c4b508f6 0xe2c0d5453f8a7e 0x1da6235853a8cf3)))))) (q (q (q (q (q (w 0x1ece0e781e70ec1 0x52a3e4c3970b8d 0x103623b847f081a 0x29cc3f647dd88d6) (w 0xfd420c47ef8a5e 0xc8207ac3d901ea 0x14fa402c3710412 0xdb42e1453f86ea)) (q (w 0xfac1fa8b14902b 0x20b61258510903f 0xe9c1d581fd050d 0x20ce05e834b069a) (w 0xc8235dc5330d75 0x17242dc20506e2 0x18cc0f9405d8132 0x16b61b785ac91db))) (q (q (w 0x1cba40fc3fb103d 0xdc557490183ae 0x7fc0fe8348936f 0x2e608380b893a3) (w 0xa1a50bc107142d 0x2f41d44287817a 0x1b0e05e86c28753 0x246247dc0bd11f5)) (q (w 0x2f42184919817a 0x24f605e893c8863 0xdea49dc0bd1275 0x2f44ab437b817a) (w 0xa6e05e829a92af 0x26ea4dcc0bd1371 0x2f44e649bb817a 0x22ce05e88b2939b)))) (q (q (q (w 0x27c209dc0bd0275 0x2f400849f1817a 0x275605e89d48023 0x5a170c0bd05c1) (w 0x2f400d4017817a 0x1c4605e87108037 0x242a177c0bd05dd 0x2f4449490b817a)) (q (w 0x29f605e8ab29127 0x133a44ec0bd1139 0x2f44d644cf817a 0x2ab605e8b1e935b) (w 0x57a05ec0bd1265 0x76c387493390e2 0x1d0a438c8710e46 0x2732557c1df03da))) (q (q (w 0x4435f4ab38baa 0x2c7e095834695f3 0x4400d80170d5d 0x209e17a8826966f) (w 0x2d061c081e71135 0x7c4023c2ff008d 0xbd44f3813a9697 0x76c3974b4d8baa)) (q (w 0x24ea3d9c7b30e86 0x5c57c4b4f8476 0x15142784af98036 0x6c34c4b51842e) (w 0xe9c4494b538022 0x6e25aac3d3079a 0x2ba608c80a115d2 0x2d5e3db80d70e31))))) (q (q (q (q (w 0x2d6638780d70ea9 0x7da5a5c46b1695 0xa2c1de4b5b8c6e 0x1f02584c31b1612) (w 0x1bba5aec72301ae 0xfec23f4b5f838a 0x7fc0fd832c96c3 0x1ae635c870c96c7)) (q (w 0x1d0a5b2c10f16c1 0x25ea460c8c11202 0x22ba480c59b0436 0x38c35e48af823e) (w 0xbac1434b6781ba 0x79c3ac4b6985be 0x42c5b04b6b83a2 0x166c10d893096c3))) (q (q (w 0xecc1d882869263 0xd9e2c0836696db 0x22725b7c38b11ed 0x3a435a4b7182e6) (w 0x1afa5b9c70d01c2 0x227403c807302e6 0xc6a5bac77302be 0x1f3a104c3710412)) (q (w 0x5c5a94b778622 0xe9e1d3828696a7 0x1c7a5bcc3090f9d 0x8e25bdc7cf0b22) (w 0x22a450b8b7d8566 0x2e061208b1e96ff 0x57a5a0c5d51681 0x2dc25c1c0730232)))) (q (q (q (w 0xb9c1d44b718226 0xe9e1d583a6970b 0x1af25c3c3eb1629 0x17825c4c1250256) (w 0x11dc5c5c0cf01aa 0x2dc600c8b70971b 0x19c25c7c3b31175 0x23040af4b9183ee)) (q (w 0xa4418d4b938196 0x2e5e2ea890a972b 0x24a65b68929050d 0x24625ccca350779) (w 0x2c525cdc5d505ea 0x2e7623b80d101b2 0x2e7e0ff87cf0f25 0x84207ac0f508f5))) (q (q (w 0x17845c8428f851e 0xdea5c8c3eb07d2 0x2d565aa89b905b6 0x2e8608d81d702c5) (w 0x7ec3b988f30f39 0x4ac092880a9747 0x2e9e1318510974b 0x2ea60f0849f02c5)) (q (w 0xc244a0883313e1 0x29c6538893a9757 0x254a5d6c0fb1401 0x47c0754baf8b9e) (w 0x29c25d8c0bb0016 0xb7c58c4a718612 0x1e460e587909767 0xa1c1758b3104cd)))))))) (q (q (q (q (q (q (q (w 0x13e438f82c7089a 0x2ed61878591068e 0x26425dbc5a1069a 0x1ac3854407880e) (w 0x44c08c880a9773 0x2ef62aa850c9777 0x2efe22e84630db1 0x3840b98b050655)) (q (w 0x131436c4b05861a 0x1f7634687dc9783 0x1a9a514c0711451 0x2bec2784bc38226) (w 0x39449e8326978b 0x2f262a5850c978f 0x1a3a5c6cb8d0831 0xf457d4b439686))) (q (q (w 0xcb457dc4f509e2 0x171a5e5c5850b12 0xa1a53dc30514f6 0xcac193830b0426) (w 0xba45144bcd927a 0x44e08986be9453 0x76c09d829d07a5 0x2e9c005822a979f)) (q (w 0x15e41328267052a 0xad42e34bd18afa 0x1b86370814c97a7 0x86c09989e115f5) (w 0xa1c05e8bbc97ab 0x90c5da87ce97af 0x22044738910976b 0x2e625ecc4b507ea)))) (q (q (q (w 0x18c0a54b998736 0x2ca25eec0ff17b7 0x21de1cb884310ee 0x2eda5efc54b0a1d) (w 0x7c34d4be18486 0x90c5d34be38bb6 0x15e42c284f497cb 0x2f0e08c8bc297cf)) (q (w 0xf825f4ca010ec1 0xaec1284beb935e 0x19f633e854097db 0x11ec1fa881f1739) (w 0x1b9437388790d12 0x264425b81050216 0x27b43ef481f9402 0x2e7623084da93db))) (q (q (w 0x135425f84c50db2 0x2f962d08be497df 0x1bca0d7c1af015d 0x2f42379c86711fe) (w 0x16841218be513be 0x219e58689090afa 0x23fe0fd81fd04c1 0x2e9a5e8cb190455)) (q (w 0x6f41e94bf18b3a 0x2fd6520872497e7 0x214a5efc3f317bd 0x2e4a1fec23707fa) (w 0xa1a5c9c1950236 0xd442c8830f177a 0x243a5fbc5a516da 0x5c40d24bf98716))))) (q (q (q (q (w 0x24645c283cc82e3 0x43c1fe41a5839e 0x8c41fd885287fb 0x2fee02a895e970b) (w 0x16cc48485a10fb1 0x2d0e5a188389213 0xf5c5c34bfd896e 0x2ffe2f58320970f)) (q (w 0x2b8214fc29f015d 0x18fc0a544fd89fa 0x300e0ed87529803 0x1dfa04fc09f050d) (w 0x149440c477f821a 0x28dc41c4c058f56 0x25260658948946f 0x1e12603c4f31051))) (q (q (w 0x40451b47858966 0x302617a88fe946f 0xa3e49b828f1085 0xc8249bcae10f8d) (w 0x14844174c0b8c7e 0x303e29187f0981b 0x266a608c51d0fd5 0x146c39242e585ca)) (q (w 0x2cbc14a84f09337 0x30561168bde9827 0x206a60bca4b050d 0x2db40dc4c198a42) (w 0x307615381889837 0x59a60fcb6d0d85 0xc3c4c94c218236 0x11ca4c9cb6d050e)))) (q (q (q (w 0xef2256c0c7095a 0xf9c466487590ea 0x3096037880a9847 0x2bd25c2c10f1709) (w 0x46c5e14af58612 0x292e2d28a4a9787 0x2e252fc5a314bd 0x79c5cb40b9860e)) (q (w 0x2f365b18bcc972f 0x23ea5e7c1fb179d 0x130c21348fb96c6 0x2ba60098ae8884f) (w 0x2f525e5c5791795 0x2d8c4f84bd58b36 0x22760e5889c93e3 0x29ea002c00516fd))) (q (q (w 0x72c5ba4a7b873e 0x2dfe1eb8b9096eb 0x28a205cc46d0171 0x126c2134a29839a) (w 0x2ba62128ae8884f 0x2dc25a6c1db1699 0x1b43c440dd81ba 0x2e4628d881896e3)) (q (w 0x1c92613c5210fb1 0x14843934c298a32 0x30b65c384769857 0x30be0e2806b029d) (w 0x1caa5e0c4bf1781 0x2b9c56e8bb5089a 0x2db44f789288e57 0x30c628c882893df)))))) (q (q (q (q (q (w 0x172a619cad302c5 0x71437046cb8d96 0x146440d46e180d2 0x1d1261bc819186b) (w 0x149c4114c398a32 0x30f60e884d69877 0x1f0a22ec45d09ad 0x30e43a34c3f8a32)) (q (w 0x310628c88189873 0x310e3a985250ec5 0x1c743d685170f5d 0x1eac28f881a8e3b) (w 0x311e2928744988b 0x1eb2624c51f0e8d 0xfba625c5290a46 0xa745974c4d885e))) (q (q (w 0x11ea627c4e11532 0x1b2e1ce84b70d96 0x2ed2444c8891035 0x14744114bb581de) (w 0x314e28e87c498a3 0x2f3262ac51d0fb1 0x148c34d4c5781ca 0x31462918c5098b3)) (q (w 0x2ab262dc5230e49 0x9fc2aa8ac91662 0x2ab6291878e84ff 0x2062089c1190225) (w 0x317e3d58c5d8a4e 0x1912630c9070e29 0x191640283210416 0x15ba3cdc79b077d)))) (q (q (q (w 0x7f41a648058aaa 0xb840574c6383fe 0x319617e835085c3 0x307e2d28c63183d) (w 0x5dc0d48a7d0159 0x6e2633c18b0353 0x2eda634c4c5013a 0x2e7e12184fb173e)) (q (w 0x2ede5f280590e3d 0x2b1215ec2bd050d 0x2942562c2430b4a 0xf8438f4be5873a) (w 0x7440d44c6b87ca 0x181c0b741a9810a 0x31be180831c98db 0x16ac2a58b330305))) (q (q (w 0x211c42b88610b8e 0x65c63641838202 0x2b5411c80b90c46 0xacc031806706aa) (w 0xcec3c481491562 0x193c30185eb1652 0xbfc2d586cf0d9a 0x2e608083330126)) (q (w 0xdc4190828b0785 0xace17c856e832f 0x1daa1aacb310a1d 0x2dac39d48578ff2) (w 0xf641ed847a9663 0x1f8c2208a4487b3 0xd1a220c4810b8a 0xfec41e4a4580b2))))) (q (q (q (q (w 0x14a4410483d80c6 0x3fc41e4b338f56 0x171415b85c8907b 0x1cd2220c441056f) (w 0x21842204c6d92e2 0x71455f4441908a 0x2576080895c957f 0x42e2ed810b0fc5)) (q (w 0x2b25bbc11516ed 0x18dc5244c718132 0x1b0e1d386c29493 0x2ac2215c5150855) (w 0xd2228ac1490c7e 0x217a31fc5870b26 0x217e1d1810d122a 0x245608681010e1d))) (q (q (w 0x217a605cc0b029d 0x148c3f4485f896e 0x31d61828ade98e7 0x2dc24c4c9891651) (w 0xb3c1e0431f863e 0xe8c08688c298ef 0x31de1cd8c76821b 0x4163f181050215)) (q (w 0xf42085c06f02bd 0x41c13d47e3837a 0x9ee28e8726820f 0x135a601cc030f45) (w 0x4ac1a84c7983b2 0x220e236888298f7 0x25ae285896b0a19 0x5820c1c3970305)))) (q (q (q (w 0x92c63d416193be 0x90c2d2838698f7 0xb642f48638870f 0x18e629387aa8bd3) (w 0xc6a63ec3970f41 0x188c10585f306d6 0x43c104823915aa 0x17ac47b8a170672)) (q (w 0x97a087c2ff0c9e 0x8645e382dd0d22 0x1ec0ee800f010a 0x8260f284d683bb) (w 0x2072105c3730dad 0x164c25984910936 0x8e609185a70696 0x19e411c886b1475))) (q (q (w 0x120a11cc7db0a62 0x17443f642dd893a 0x21344c287c714e6 0x14c429785cb0dca) (w 0xb741c5849d0b4e 0x12442bf88a285bb 0x48c2d382dd0966 0xb7624e85b9093a)) (q (w 0x1f6c16e82391061 0xb762a989da8473 0x1a521b5c499138d 0x105c25d83a50cae) (w 0x522137c26f04e2 0x9bc0cec19d033e 0x1ca429780d714e6 0x312a0cfc8130472))))))) (q (q (q (q (q (q (w 0x4c43498aa5069e 0x1f1c18489170252 0x17141b48749033e 0x180c42688610b86) (w 0x6ac36786c70d8a 0x169c298852f0b56 0xdac41887db1026 0x102424b419f9026)) (q (w 0x9be2cc88aa8473 0x82e0e0839d0415 0x2072138c5d11619 0x14f4539419f833e) (w 0x120e0d08b14882f 0x134a311c04515a9 0xd42224c4c50892 0x175441346578246))) (q (q (w 0x12244d7895e8d23 0x1434288834d0aa6 0x114402480a28d27 0x1a560ab81b5111e) (w 0x9321b3c57b06cd 0x209e286850b00b6 0xbba447c4b71521 0x279c4dd813b06f2)) (q (w 0x180434087dc86f3 0x22ae15f89c88fbb 0x203a48bc519101d 0x290440b49c98a46) (w 0x2a4657786c49477 0x1bc60e281c10de1 0x1bc43ac81bf0df5 0x21fe2bc887e95df)))) (q (q (q (w 0x1ea44078525102d 0x31fe29487a8962b 0x2bfa034c0691679 0xb6c12f4aff8b4e) (w 0x32061d188f6967b 0x123c24984a90995 0x17145ef847a891f 0x53401081488953)) (q (w 0x276e2ce89da8997 0x162e2c1858b1449 0x221c2d58a23055d 0xc140218ade9447) (w 0xce419e84cb029a 0x193c50c86031446 0x28d2511c5ab0d9e 0x164c246486b90d6))) (q (q (w 0xf8c24645938b12 0x28744ef4a2587c2 0x77c2e8890a943b 0x79c1bd83cc9217) (w 0x219e507886697bf 0x17124c0c1c51301 0x1a42641c54b0966 0xbac5b6469183b6)) (q (w 0x105c2794c859632 0x321e1b983210406 0x2bb620d842f15d9 0x14424c4c2ff1311) (w 0x19b2644c1fd0402 0x2b442ee466d8b9e 0xe22568c59709ea 0x7ec0ff82770b32))))) (q (q (q (q (w 0x146c34d42778506 0x322e1b5878a8713 0xeda439c2cd10e5 0x16844e88c631786) (w 0x5400780190d4e 0x1e4a13ec28304fa 0x8040fe851917e2 0xa0e00a879d1916)) (q (w 0x542ce82631341 0x2c22131c20103fa 0x240c50b8233046e 0x1b7c331864f0bd6) (w 0x9f41cb82ff0b86 0x14f41b982630d5e 0xa0c3c7859709e2 0x1a743c0820103f6))) (q (q (w 0x9dc35f8c8b0f0e 0x6400780150f3a 0xe5c35342638e26 0x7fc00c838b0cae) (w 0x7f42d18015001e 0x14342a581aa83ff 0x7fc0fe82010b46 0x545d341ff8f26)) (q (w 0x2ab213bc20103fa 0x2b3420d83ef17ce 0x1a9c1cb81ab0a96 0x7ec0ff82770b4a) (w 0x1e4c34e820103fa 0x7fe00c8015001e 0x7fa13ec5bb0975 0x7fe13187130a3a)))) (q (q (q (w 0x1022131c0d10a6d 0xbd41304283888a 0x7ec290876f088b 0x262a25dc1ff03fa) (w 0x2aa2100c20103f6 0x10bc059453792a2 0x26c2217c3ef086a 0x4bc4f745bb838a)) (q (w 0x126c08e88c88caf 0xbfc1b988648f03 0xce40318c748f1f 0x192c0a684cb1432) (w 0x35400444cb8bfe 0x1b459f45ff819e 0x2326293869a8c97 0x25461e688b307a5))) (q (q (w 0x262e26281d715d1 0x1a7a4d8c1c31115 0x1a7a4e8c0df01ce 0x2aaa566c115023e) (w 0x1e434f4aab81ca 0x14dc4214ae980e6 0x70c1e1453788d6 0x1c44674b0985ae)) (q (w 0x2e9e1ff82dc919f 0x246a18fc2ff063d 0x131c2d84bc38ba2 0x244e1b9891297cf) (w 0x2fc603180450299 0xa4e149828d1189 0x15ba63ac4e10dfd 0x72c06e4c8b8f1a)))))) (q (q (q (q (q (w 0x62c4be819281bb 0x16c625e85b08397 0x321a4bdc59712f5 0x1b3c36385eb109a) (w 0x323624e898492fb 0x1b2a590c4c31641 0x21f2365c84510c2 0x14843e2487d8386)) (q (w 0x61620f8184991f 0xee2164c2c90149 0xb5c4d843b986b2 0x324616382869363) (w 0x299409681271449 0x323e647879e944b 0x324e22d846115f1 0x32563e28597187d))) (q (q (w 0x1f41838041170d 0x115c23389950826 0x15bc02f85010a9a 0xb1c10e82670b9a) (w 0x68c45583a3096e 0x79c4d6875507a2 0x1ba417a87371736 0x1a2c34687c30cd6)) (q (w 0x1edc2358aa90a32 0x1f1c3b989530fa2 0x290438b85d30f8a 0x323c64a8b490f7e) (w 0x115e62987ca8347 0x15c42b782a51921 0x66c13e466b86b2 0x1f4652d867a8d17)))) (q (q (q (w 0xd8a52dc37b079d 0x30fc3e24c91895a 0x10c261fc867161a 0xe0e1bd83830aaa) (w 0x26ec64ac2e306f5 0x326648c81cf192f 0x1f0439b8773172d 0x246464a83cc9937)) (q (w 0x43446187550716 0x1dcc64d87b70202 0x79c52087170ba6 0x4363e087cb0e6e) (w 0x230e3e58b490f81 0xd8c2ca84af0b7d 0x1e7c5cd8736992b 0x12dc3aa8773124e))) (q (q (w 0x1f0446187bf021a 0x174c0d1859d1236 0x322086c7cb0f82 0x168c5d341a38626) (w 0x230e2a1817e8627 0x249e09785a7092d 0x176a164c4530591 0x2a2a229c06700c6)) (q (w 0x23c21c4a8b8b4e 0x1be0378c70974f 0x314a32bc1cd0cad 0x1cc46b810d048a) (w 0xc44094834c9937 0x17542b64c9d8b4e 0x130457c456d85f2 0x8545fb4c9f897a))))) (q (q (q (q (w 0x79426942158486 0x328e22986729943 0x78400680e30309 0xe421a83ee81c7) (w 0xd6414b82bc8073 0x90c58588f2830b 0x8c44b42bd8432 0xd42011c96901a6)) (q (w 0x90c27c850f06ca 0x8b45e443658b4a 0xd444bf81b089f3 0x52a4b4c30f02ea) (w 0x138454b4b0b928e 0xb1c1a84bc98b36 0xb1e2d282470682 0x329618483590655))) (q (q (w 0x2fc65280c313ed 0x4a44af40bf8b36 0x22c405d89f68187 0x2fc2ca835d06c2) (w 0x166c18484e10b4a 0xa9457d832e817f 0xa1c1aec22109e2 0x166c18484e1048e)) (q (w 0xd321b0c0bf0032 0x16941b083090176 0x13c4152832e994b 0x1d82653c59b0442) (w 0x32ae4068ca99322 0x329c14380c3058d 0x1bfc286844d194a 0x4c00c80bf06c2)))) (q (q (q (w 0x2fe18484e10b4a 0x166c1128afb13e5 0xa1c23989fa8187 0x2bec2a28425065e) (w 0x2c11284f112be 0x7f412583e10b36 0x1694286850b0682 0xb1e05f830909c2)) (q (w 0x166c18484e106b9 0x92c4d786fe86bb 0xd8618484e10b4a 0x283c212c5291015) (w 0x1a641ef84ef0ab2 0x166c270836118d6 0x138406182c7017e 0xbec54040c38612))) (q (q (w 0xfcc507879d0356 0x1e1c64484f10ab2 0x152c06181fb03fa 0xc2427085a5058e) (w 0x166c54b40c38b36 0xbee2128698858f 0xd862d284051059 0xf7c1f685530021)) (q (w 0x156450782fa88e7 0x11cc27a84ef044a 0x91c1ae828711c6 0x144456e850b1912) (w 0x2fc2cd83090b4a 0x91e27080c306c2 0xfb400888e3182d 0xd741f0822509ea)))))))))) (q (q (q (q (q (q (w 0x2fc2cd83090b4a 0x91c1ff84e106c2 0x80456c40bf8186 0x138405f800f03f6) (w 0xfb427b40bf8b36 0x31ea061c59b044a 0x70439742478b4a 0xd7609889e885f7)) (q (w 0x11ce3cc81c112c9 0x13de38181c30ec1 0x1e6621b84351535 0x10641498617038d) (w 0x2392149c1a1114a 0x171c15886178886 0x1b3c33183bd0b92 0xdcc51886c510c2))) (q (q (w 0x22ca416c6c7109a 0x8fc49e4965861e 0x2f2c09987970a1a 0x13842cd821b15f6) (w 0x42e08c810a935f 0xcea104c4670411 0x124a4fdc33916fa 0x17c42d387cf0812)) (q (w 0x1f3e2d88a7c8813 0x1ade593886b0d6d 0xdd41de828d0b85 0x75c24f8c2094fb) (w 0x1dc63b88476952f 0x4044c1c9830679 0x167c6464ad988d6 0x2b360918acc96fb)))) (q (q (q (w 0x286a60bc1d918d1 0x169c5214a1b8b42 0x28962d18a249487 0x2a8a335c1850cd5) (w 0x14c45244aa3823e 0x2eae5b18baa9493 0xde24f7c1cd13dd 0x10cc57643798baa)) (q (w 0x85600782148867 0x9fa370c2d70dc1 0xf64082427f84ea 0xf662d28692820b) (w 0x1a4e3e9817b0fc9 0x21ec34d811f16f1 0x2b741218b77100e 0x2244357487b8a46))) (q (q (w 0x31442898af50436 0x21ee28e887b0f8a 0x13845e38afb0f2d 0x14745e587d9064a) (w 0x1edc3fe859b0436 0x145c3b1479790f6 0x275c4f545178eca 0x10fc563487b896e)) (q (w 0x14cc49b87da887f 0x16ac39f897c9123 0x72c14e81928e7f 0x2f4222429d936e) (w 0x1384163821b0f2a 0x3bc6328670817b 0x6ac54086c70716 0x135a163c46b0b56))))) (q (q (q (q (w 0x209a222c5d50f66 0x24de2b5850d0576 0x1d924ebc4bf1879 0x288a4f5c7530a3e) (w 0x2bcc3874a2386ea 0x7840e881e70e36 0x2aec4a484f295db 0xda446e49498436)) (q (w 0x29ba46ec9311292 0x15f45e6494986ea 0x29be2d2871f064a 0x234222ac45b08a9) (w 0x23464af801700aa 0x1aee35d88ed0ce1 0x166c480821b1789 0x152c1634af389c2))) (q (q (w 0x2b7457385a507e6 0x2e1c0f888c6858f 0x16bc16388910832 0xf74181857308d6) (w 0x1b1443088450d8e 0x2bcc12280410b56 0x11e43954add8016 0x7cc591863296ef)) (q (w 0x1b145e2c671108a 0x24c3ed85ab0d8e 0x13ec2358add16ee 0x2f1256ec4e3002a) (w 0x16ac36386c51122 0x2dde04984fb08d6 0x2d2c0028b7f118d 0xccc04982ff0c52)))) (q (q (q (w 0x16ac367864f0d8e 0x138c5bb4b4b88d6 0xccc17f800b15e6 0x100c4684add95ba) (w 0x2da42b5850f0a86 0x5dc0ba854b1926 0x4643dc889d0f92 0x1cdc57687171936)) (q (w 0x2e1c46380cb1716 0x7cc16387b7060e 0x1d5431986bb0832 0x12a459184b3096e) (w 0x1b1c362884510c2 0x2b743e387bb0b56 0x11ac23c824515e6 0x104005801509f6))) (q (q (w 0x9643a941f389c6 0x6f40128021165a 0xaac15a83c10bb6 0x292435b850f0ce6) (w 0x1f2453e854b0a62 0x24c02084fb072e 0x14a43d142c78666 0x1aec18282c6913b)) (q (w 0x11ac25485af0966 0x21a4199809309f6 0x1b1c426862b0cc6 0x285c3628861108a) (w 0x16ac367864f072e 0x300c1bc42c7913a 0xeec29487530f3e 0x13ec35d82ff058e)))))) (q (q (q (q (w 0x16bc36384e3002a 0x16ac362884510c2 0x7cc37e886908d6 0x2e2c4998714858f) (w 0x14a43d880cb0832 0x211443085af0082 0x21a423585ab0d8a 0x23e43a948d18dfa)) (q (w 0x9401081bd04b2 0x19cc35b85db0782 0x237c2598531060a 0xe5c44087c914fa) (w 0x92445488d1113a 0x8b4026805700a6 0x198c02084fb058e 0x2134367862b0c9e))) (q (q (w 0x211443085af0d8e 0xccc23585ab0d8a 0x860f986fd10d2 0x96629487b1170d) (w 0x8446386bb060e 0x138c02084fb0dfa 0x211443085af0d8e 0x11ac0f985ab0d8a)) (q (w 0x1e8405f879e8043 0xc0c12c42c78a52 0x13ec46383d70d76 0x16bc36384e30082) (w 0x16ac362884510c2 0x106212cc2c708d6 0x7dc33883191462 0xb1c12c83dd03e2)))) (q (q (w 0x211443085af0042 0x16ac36386c5109a 0x138c02084fb08d6 0x20b4403402183e6) (w 0x91c3f48b790716 0x312c27d86910256 0x7445c141f18ff6 0x35406587450e4a)) (q (w 0xc1c5c385db118e 0x1aec17e81f10ffa 0x148c41287fb0ce6 0x16bc363804109f6) (w 0x211425484b70ff2 0x11ac2d586c510c2 0x860108c4b048a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93702598165064096694992915),(4,1823994134176776196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,1040455218041397335),(17,84629271732816998652125189),(21,129659803073003585993244677),(22,7674638256168252850309),(28,1613965),(35,13909236889828251312135),(46,59847953106111429574983815),(48,10330424401798990340103),(52,10330361345906179227665),(55,62870046294220767264604295),(73,1491011),(75,1387144422915194916),(79,6862963503626974257287),(84,7563957791726800871560),(90,155033153003543),(92,299612320325443395514253123604),(94,1040457420957458601),(95,127008962437301),(96,9076770979996205965462),(97,8707894651364148945029),(98,3615931166605422510100),(110,999886538988003475),(113,8301958157964865118341),(122,846783026873799639810762268676),(130,14648255077280829923332),(131,14647106643980540108804),(133,5903674260050381250695),(134,106114952658996),(135,4828255632155160073100154185134072239816556584),(137,6641544022998964535348),(153,1031427680908943508),(155,963870386419859607),(157,77379554359460933129224351),(158,7896021713497137275014),(176,4990044759108739292304481195294855),(181,9187491976835109216406),(184,5801467373238579114158704858120206),(189,1441187618913443888),(191,1099008066954502340),(192,1441187618913247257),(193,124830113815955904131424281),(194,105016045478050),(200,968373436022988947),(203,96725429056282854917668884),(206,10330604557878645956628),(207,7181353014),(208,548888),(209,7748474768760792842387),(210,77378373745318368619258013),(211,8227964015537009361036),(212,557121078272726585324201902213),(213,8121073726),(215,552184128711348520985161769100),(229,58035080944075843199729804),(238,6678482549341814923397),(241,9445602263833278390417),(250,218259904036963),(252,216060880781411),(255,12886237208),(256,134155788198051),(260,1153045214564425873),(261,486424497440940057),(262,10773132750418941878276),(263,10773348927599370633253),(264,10773348923201055662084),(266,69822218352271570802712709),(271,99517413433477),(273,1062975419295572101),(275,810742502202318980),(276,1026918033095172228),(277,1026919682631049348),(281,11437445230550093045801),(284,609136020754357694537386868870),(294,819750800968704134),(295,1035923583082487942),(296,1035927981531652230),(298,1072075721353374567144484126761),(299,11806208974138932191257),(301,6235720159176139391109),(305,1787965339506745350),(311,1153058408301519029),(312,136904567169207),(313,1806001728584532012),(315,135255434117283),(317,126454038732824),(318,3911137632875260166174),(319,1040449175492616361),(320,1878038432035807257),(321,126457864577158),(322,824250001945468991),(323,102266259734690),(327,762659319474222659128772468740),(329,20106784481360515390067359236061593616),(333,1153052361793077452),(334,58035080926064193670717588),(335,62870636653088118829883534),(343,1396146124343336982),(345,1153052360450777233),(347,25636356143),(350,9187518980838741319813),(355,8523427178735578038324),(356,131402243891334),(366,1108012517295775942),(368,515041393876433066745964642444),(370,7674633752569565028488),(374,14647012062339038109700),(375,106115355779234),(381,711654507393851417),(393,127008962699471),(394,423386198091161625),(399,26296165957179615255666708),(402,1108012515215138985),(403,103366241058964),(408,1107989974220185750),(415,215426352397781691466688806934),(416,1071983720276615343),(418,8301827550826086908040),(419,104465886920854),(423,846776247090651269),(426,8781690628261239111817),(427,15495544278082228994074),(429,1396146124611641369),(430,1040449723704950919),(431,981889732597473426),(432,1040455773166428295),(433,9076897086833086128283),(434,8781690633207967834281),(435,9039760383413524357277),(437,16711950551),(444,8301904127414055993503),(445,869298643609600157),(449,633895123992782041838490239133),(451,1040435979809628329),(452,8412372896833289904169),(455,1441187618846146591),(460,1441187618040832017),(467,869299743725289634),(468,869299742987010207),(474,9187491977934352736390),(476,860291444891828382),(490,80273342496835),(492,8523413694878892572838),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(503,13691822212),(504,15302434948),(510,3800421137435417001991),(512,8191327264457945718919),(515,391858252256124959),(516,534855084482648918173072826518),(518,846853755896435891037435772948),(522,1396151622304178198),(523,208923114610741),(524,224307486244930),(526,923326993851793540),(528,13691822217),(529,932334193106534532),(530,1116972980930379817),(531,8523409190178344132761),(532,986377388634980484),(533,250083535267882063511752671273),(534,119860593524899),(535,7268809886546642665604),(536,1153052361792815276),(537,1035940627458949294),(543,32040039420953539599851564),(544,124825354434387697194942468),(546,1013431975909269534),(547,1153045214162182304),(548,68010047279112320812572822),(553,1787965337627672585),(554,8781663611061588770958),(555,136354878357556),(556,477426095957229584),(558,9445746397715132317841),(569,2398292919408463626248),(577,3911061037592707383300),(583,609134207144267341509550129302),(586,136904567357623),(596,115465034386566283214381138),(597,8120942654),(598,14363025563),(605,10939588632),(613,69952773377026010453851045877095014422),(615,58337607564905675761115289),(620,9445746394417134690464),(623,1031424932129906845),(633,129757741613220),(635,1008893187613794337),(636,1108012517093662759),(638,15385048473319053369383),(647,130857387475110),(649,1031423831812808851),(650,18135916674775919785852948),(651,1035953269224972318),(662,63475357754257671850197139),(666,1387144423049437204),(667,3210048753788418170905),(668,126457663250575),(669,186923755388948),(671,208913987805229),(672,200118431940652),(676,130307430383788),(680,1648378493358686254),(683,131407076245678),(688,77380070940361938091606176),(692,10330424396850718212115),(694,1071986468787331217),(699,235302065684530),(709,14094442994582252863550),(713,999917878962077875),(726,169328750534692),(727,1720563079983022159),(728,9076811514592278274198),(730,1153058408234393753),(732,17181909208),(733,10330469437794794242065),(735,16846110906),(747,1751936540138848260),(748,1396146123605008409),(750,1121526064957112516),(751,126033542186047456325828627),(752,1842008532686258180),(753,77682671420237203461447816),(754,2398346975800010735636),(755,2629753),(756,32038674262801896899411984),(757,3547445),(758,227055459901495),(759,3318029),(760,968374537145360519),(761,1769972931565568044),(762,15384863813639971684378),(763,3350805),(764,3252503),(767,1823994134646661126),(768,3514649),(769,3547417),(770,3186971),(771,3219739),(774,3514655),(775,3539065),(779,4095654622005490630702),(781,3219749),(782,3252517),(784,3186983),(785,252559716987521837669197955076),(786,3252519),(788,3350823),(790,213862125781058),(791,216061149036610),(792,1783483730447679532),(793,222658218803266),(794,1819512527466643500),(795,1842030525603495980),(796,15033761893),(799,116011228913830),(800,3121461),(802,51177428023221085793878941840464576518),(803,1878056573977665561),(805,1261037035473543190),(807,3547447),(808,8523364128893101547655),(809,8301958157414907936913),(811,549710363957796167558068674705),(812,224307687571522),(817,3547457),(818,544971292261220383),(821,1153035866635477154),(822,1121530463137833176),(823,135802303979668),(824,229254751731762),(825,217710416478274),(826,237501088940082),(827,3187055),(828,12818784366),(830,4021867644608657604652),(831,3449173),(832,3514709),(834,188571747647508),(836,3449175),(837,32040039488514131281322007),(838,3514711),(841,96721961640425071449702448),(842,36059163474342033440765002573530923145),(843,3252585),(844,756685010740740136),(845,1026900988382969956),(846,864771401797632064),(847,963850593599782998),(848,3416421),(849,3449191),(851,819735405523927094),(855,1035908187637710950),(856,1765472083670319150),(858,684627416702812184),(859,299615041109725486158449090604),(860,98966516727829),(861,1032566818118468555812855365682),(862,123155101302916),(863,810728206269186100),(864,657604719426961424),(865,8523265057398753345686),(868,3449209),(869,1022612829911044030164778885151),(872,1026915284316102793),(873,73752887527039391577047177),(875,486424498045157408),(876,1117012568181407864),(880,2398355975300804952081),(881,3137857),(888,711647910324084761),(889,3210048756537197215775),(894,66526292500535),(895,1040455772025577638),(900,15089936610131060293671),(904,1013429776952918153),(910,126459139391609),(911,1040455772025577641),(917,8523427204028507168930),(920,7564052382712339865754),(927,8449153769147004788756),(933,262474118076930293647676858374),(935,15436415097),(942,711649014467035166),(948,186923755429908),(950,7932964725840985636894),(952,3025572305851933556756),(954,125357211312192),(956,1540287703248216083),(958,66526762164255),(959,47832447205407),(960,1013428126947205273),(961,47832447229983),(962,77380403053824401759993951),(964,10330568524683177787400),(966,8781690634858510205062),(967,2398355982999265476630),(968,55314591963024861254811783),(970,1031430430090764457),(971,490282290232081255234661695540),(972,1121523316177870989),(973,122113314174702019414425632),(979,1031423831812767891),(985,12953329694),(990,544971293200973856),(996,210014103412791),(999,609134509375722246812889915525),(1000,22885023806),(1006,1932092070575652884),(1009,1153027620231053345),(1015,208920095055925),(1018,9002835366219214913669),(1020,125354929758238),(1022,125356540370998),(1024,63777589254200074196631684),(1025,8302007728900203405472),(1026,1153048512159940783),(1027,125356406153268),(1029,1116972980930379896),(1034,208914457567291),(1039,32039744322587956282302495),(1043,74357719596934550942761128),(1046,13909304435027240009781),(1049,9076667379610442629270),(1050,1540287703718486098),(1051,210013029589023),(1052,188022797295638),(1053,6383316631413488566420),(1054,423386195876323335),(1055,4021741525127057809414),(1056,1387141674538803225),(1057,1387141674270367769),(1058,3383639),(1059,3383607),(1060,2547993),(1061,247727118711250969),(1062,3416445),(1063,7564052382712138514580),(1064,3210048751038095368212),(1065,26297162157928486757777430),(1066,423372453524684838),(1067,136354743959582),(1068,8302039248048467902494),(1069,11363487112520941248532),(1070,1396149973036736534),(1071,391851654179627039),(1072,3383679),(1073,689133764974657566),(1074,19647332235249081641074710),(1075,9445854489054461485225),(1076,5838921759),(1077,8120573999),(1078,1116981226327506974),(1079,7969754636151019479173),(1080,106113676853272),(1081,6530611309143046676533),(1082,423374103261970480),(1083,3210026235790281318425),(1084,3416405),(1085,47832916811798),(1086,11806208975237504294929),(1087,134702926586022),(1088,210013029670967),(1089,1540282755445891091),(1090,2531449),(1091,544971293200875552),(1092,126459139850361),(1093,391848904930623519),(1094,19647332212727234408218646),(1095,188022327271455),(1096,1878101112252096594),(1097,869296994543542434),(1098,1540287703248683030),(1099,544965795038658580),(1100,1441187618577842208),(1101,1153027620096778400),(1102,105564391546944),(1103,1387138925356941332),(1104,972885831676248197),(1105,136905573990583),(1106,3911061060685136248876),(1107,170981440626743),(1109,1153027619224346784),(1110,1098981675319402643),(1111,855784545856987271),(1112,1098981675453816980),(1113,105015844151461),(1114,3416373),(1115,7969808679346279424133),(1116,1071983718196240553),(1117,855784546259771542),(1118,810736453880905780),(1119,11437373174605322559513),(1120,10805780510),(1121,1099005318041018564),(1122,544971293066657824),(1123,66526292508692),(1124,1026900988382969897),(1125,7969961813278951940243),(1126,1878038432035807252),(1127,1040428282288414855),(1129,1071980420332527792),(1130,968374537145335958),(1131,106114214838408),(1132,2398346975799809458208),(1133,74356907723996135383269511),(1134,114860497680784826222059602),(1135,1396151622304153638),(1136,74357461301979076927676551),(1137,74357940935341591244529842),(1138,4095654622004349780014),(1139,3137879),(1140,136905574113496),(1141,3137847),(1142,3911169165770642538562),(1143,1387141674270367780),(1144,25502916716),(1145,1121496924677243028),(1146,792726454156796037),(1147,1396149973036736550),(1149,74357940741665912788271252),(1150,74357940935341591244529847),(1151,11812544675),(1152,1040457421158785193),(1153,1396151622304178214),(1154,140754200477877),(1155,125354526449688),(1156,1153058410179903542),(1157,9187347844051626074265),(1158,92369178107928),(1159,9445602264932790042685),(1160,188022797295686),(1161,2398355981899552555040),(1162,711652309847171095),(1163,125358687707222),(1164,9445602257235269116061),(1165,140754200477925),(1166,1153058408838643864),(1167,140754200355045),(1168,1153027620096680081),(1169,125357210992681),(1170,9445602263833211363488),(1171,8191322758108935544991),(1172,4503148070659668846165739286274198),(1173,125356405727284),(1174,130855843790957),(1175,125356539945014),(1176,1031427681043259561),(1178,125357211844672),(1179,609138439122577824249869156520),(1180,1261096408027660296),(1181,869298644079460514),(1182,851279847053607069),(1183,756695457309204614),(1184,1098977826827509908),(1185,1387137825643986969),(1186,92919739514929),(1187,92368640614409),(1188,1441187617906565137),(1189,2398324448454548594696),(1190,113260906135695),(1191,1107986124788383891),(1192,9445602263833949544608),(1193,140754200461495),(1194,15302656121),(1195,68009604521225754697244822),(1196,2629913),(1197,19647332181193240051105812),(1198,819741999438700567),(1199,117661570228358),(1200,1396146124611698710),(1201,1540278906014556182),(1202,860288146155643045),(1203,19647258394216945212899336),(1204,40877939517238254298639882952757133456),(1205,9076870067985174937806),(1206,62870636653085369849487502),(1207,7674624745369370738828),(1208,15302098985),(1209,125358687567913),(1210,63475173286816934754680979),(1211,8523260544995784310824),(1212,1121530463137751193),(1213,1121523316177797284),(1214,13909876463648171794452),(1215,113260906021007),(1216,11806208974137992618001),(1217,26297162157932335384018966),(1218,136905708208309),(1219,73751559406503730701631636),(1220,26296424243129542303227924),(1221,8301967165713808564359),(1222,1121520014555783321),(1223,544953148775776264),(1224,210012559908895),(1225,75262384563062547856744601),(1226,26297162157928486757777439),(1227,8523404687681248616600),(1228,1540287703248265241),(1229,1026904284836732952),(1230,136905574113505),(1231,105565935476894),(1232,1121523316177813670),(1233,1121520016703365301),(1234,15436873849),(1235,9150553435095270719608),(1236,8301904131262011048076),(1237,74357239909522245437104278),(1238,77379554359460933263442077),(1239,71939609694262369640063138),(1240,391848904460853265),(1241,972869339471618183),(1242,8302007697010741919892),(1243,98967322140813),(1244,77378373722804218773110941),(1245,9445602263832338890911),(1246,12544812889799420968980),(1247,9445746396066469306528),(1248,972865490711134341),(1249,136905708314840),(1250,136904701681880),(1251,16711950552),(1252,125358687854678),(1253,1107986125592977431),(1254,9445602261084834906272),(1255,1040435979809603759),(1256,7896021699202881994838),(1257,136904701575349),(1258,77378373745326065200660625),(1259,9445746396065931976861),(1260,103366240837765),(1261,1121527164602982598),(1262,6936818032816711508116),(1263,1108012517093875847),(1264,124807187701924),(1265,124806717800596),(1266,1040457422433992870),(1267,1153027619627049120),(1268,1040432131183132807),(1269,1035920283876139038),(1270,1116992773750194263),(1271,549700692145365843257385468049),(1272,74357940782199410422628500),(1273,1031423832416747653),(1274,1107986125795221654),(1275,1040435979809628310),(1276,7932955736241568268438),(1277,767611684168060962188527058950),(1278,8301827554674377588872),(1279,6936718953624775065733),(1280,391858251920302102),(1281,614073573487179781710100971585),(1282,6494006103054195196039),(1283,85772108734599),(1284,1121500773102297223),(1285,1121499673590669476),(1286,1121500773102297238),(1287,140754199961781),(1288,25637543998),(1289,1098981675319574661),(1290,968373436358566035),(1291,1396163717401862163),(1292,1396149973036507155),(1293,9187347844052699832470),(1294,74357461126311749398634631),(1295,119996218070693340481052697),(1296,135802303979684),(1297,20106723535092572172644969162121355286),(1298,69823657410009289765150852),(1299,981897982156210240),(1300,6383334645262242160775),(1301,125356539822121),(1302,1008893737974292612),(1303,1121499673456427156),(1304,25502244924),(1305,9445602263833278414911),(1306,25635987503),(1307,544987237797257241),(1308,1261030437799796741),(1309,1013427574171172950),(1310,175926223003680),(1311,108312969494662),(1312,16711950489),(1313,7932955736241568268447),(1314,896320791733649543),(1315,4021867644609999945772),(1316,4095636594410358423596),(1317,127008761110703),(1318,981902380337037398),(1319,1724914395572043808),(1320,423374103261970464),(1321,19647332235236435579551764),(1322,1445673074249859080),(1323,9150553435095270621214),(1324,1445738495661514760),(1325,633883637795466583818462560413),(1326,136905708019893),(1327,8523395679381877997718),(1328,2398346975800010866710),(1329,74357461319984127709347974),(1330,69823657410009289765077124),(1331,7674633752569565028492),(1332,7895918079571503816727),(1333,1031424932129833108),(1334,3456759802610970293228846808983953707041439748),(1335,69822771817656272775520404),(1336,74356059200793093166407842),(1337,208914457567285),(1338,16711876801),(1339,126457663250599),(1340,549707643026093256057979797638),(1341,495449840583925815),(1342,1711543784623816749),(1343,23019241534),(1344,66526292525078),(1345,9039945045841385169049),(1346,125907840303268),(1347,1153047412648550576),(1348,1153045214564819104),(1349,8191327264458147291289),(1350,131404995559591),(1351,999917878961578119),(1352,207263780839455),(1353,32040039493011133302161452),(1354,972865490711117959),(1355,9187491959239500570760),(1356,1099008066954502308),(1357,1121526065091354820),(1358,52896666541324006669254792),(1359,6752265023136403062824),(1360,9187519006128649724039),(1361,7969961814378463568007),(1362,1031423832416821381),(1363,1950094376940568624),(1364,12617964804669589348377),(1365,8301850071023783952520),(1366,15302156409),(1367,12953329817),(1368,1387141674270367764),(1369,8301904128514842706080),(1370,136904298922177),(1371,1396151622304153622),(1372,136904298733721),(1373,1031424932129874068),(1374,1121520017173315744),(1375,1261043631469543441),(1376,10330469432297236119560),(1377,1121522215726538905),(1378,8523413693229625057414),(1379,3911061060685471866924),(1380,127005338443912),(1381,1040435979809603750),(1382,824242854582845526),(1383,6247244624789531714142148633968646),(1384,75264081897717705106325636),(1385,9150292209824074612856),(1386,252559716987521837668862312452),(1387,136905574064343),(1388,3210048754887929675801),(1389,887308094182588581),(1391,262463237744553761983627837444),(1392,1878054926186635317),(1393,15237433991081979469849),(1394,274853519207743932435632537604),(1395,1071983720276615337),(1396,7895967656007152246870),(1397,74961665921310322167300244),(1398,8301759999029088542744),(1399,864777999537676313),(1400,169880385495071),(1401,1040457420152053892),(1402,1031424932129742981),(1403,47833118138390),(1404,981897982156111924),(1405,1099004218327728277),(1406,130855843766437),(1407,7969961829224420925593),(1408,9445746381771072995481),(1409,123159866687513),(1410,6936791010669057196179),(1411,228704727343159),(1412,11806208974137992667153),(1413,10330933365181262250004),(1414,140754200338615),(1415,140754200305879),(1416,7969754636150751002757),(1417,123159933731020),(1418,1117018066276122710),(1419,999917878961954963),(1420,96768366002309),(1421,9445746393866908999833),(1422,1067448230181314708),(1423,855784545655709831),(1424,4564077015905960722182135312597124),(1426,1040455773166313607),(1427,1648378493358686257),(1428,11437373172956055117849),(1429,1540278906819698713),(1431,73753182891143742128226472),(1432,1013415480079679518),(1433,16644833448),(1434,1108016365720846471),(1435,1035947774888738918),(1436,9076766458802244731033),(1437,10330316306611035054088),(1438,7121231435306550722696),(1439,1261037034399776776),(1440,1013416031178530973),(1441,3468379712770348843016),(1442,11363649245956354154516),(1443,11363505130768278126597),(1444,136904298913985),(1445,1012671525905012041844475101190),(1446,8301904127414525771935),(1447,58337644489923968843964578),(1448,1099004218327802025),(1449,981897982156013608),(1450,77378373722800370482413725),(1451,819754098428919829),(1452,810734804546076693),(1453,32040297805993102333558828),(1454,123157383151637),(1455,702640711069343769),(1456,1540278906819698695),(1457,134152566628500),(1458,1540278906819895303),(1459,1008892638462648454),(1461,1013398437381013534),(1462,860288145685758111),(1463,1396220891536728102),(1464,10330568524684251570196),(1465,815235105438089240),(1466,4503140641507796221498039943200820),(1468,1040432131384615062),(1469,1040440377856041110),(1470,136903627546777),(1472,855784545857036423),(1473,6235720160275651002503),(1474,3210102794234831904775),(1475,477424446085414918),(1476,1008906932516479108),(1477,1842008533156143110),(1478,841831266273895720851660283910),(1479,824254950418931862),(1480,125359358795817),(1481,824246153251979285),(1482,11363685274753373192237),(1483,1013416031312691357),(1484,1720550983878541359),(1485,8301904120816986218653),(1486,1153045214162165920),(1487,9187518997881305768086),(1488,8302007711304795758740),(1489,824248351939559476),(1490,9150409306713055330424),(1491,8707800064226497896581),(1492,9187491944945446731924),(1493,9076897063191639670932),(1494,391858251920302105),(1495,136905574064311),(1496,824244503850426503),(1497,96218610188421),(1498,8523359632990726799383),(1499,75264155684703895750516887),(1500,1116971880478351369),(1501,9150301217023463555192),(1502,1108012517094187174),(1503,9150598490336890331256),(1504,9150598493085333971064),(1505,136905708314817),(1507,6678505071188846551193),(1508,127008962420909),(1509,135805055443108),(1511,9445746381770133381279),(1512,68915413338628502156787877),(1513,210010882039847),(1514,125906699329705),(1515,74357461319977529968500898),(1516,47834057941047),(1517,1261021641035644935),(1518,1261055726097432583),(1519,77379554359468629844836509),(1520,75264155630643656852258966),(1521,982993305351362778986130325510),(1522,423374103127523359),(1523,9076784491345179041942),(1524,8264852961597262929942),(1525,74356280534697629862477956),(1526,1035927981732978822),(1527,77380403053825501271679096),(1528,1261029338288168967),(1529,1153027620096835617),(1530,1121521666641133592),(1531,69822218365786218780942486),(1532,9445602257235134111805),(1533,117661570228367),(1534,3209873094159282372616),(1535,1950091627557322772),(1536,1391626030229389320),(1537,8301791526421677801502),(1538,125359359328377),(1539,9150648017835143397476),(1540,12953395363),(1541,18135842811238431282331656),(1542,136354877866025),(1543,136352327573568),(1544,126456723087424),(1545,73753182891143742128267432),(1546,127001042673703),(1547,8301967182756440096913),(1548,15436873769),(1549,549700692145365843807275499662),(1550,71635791567149200395419796),(1551,1040432130780553366),(1553,1878109350535798804),(1554,74959046177398833338679416),(1555,126456051449897),(1556,125354526957592),(1557,126454038077464),(1558,102762605746325158015156230),(1559,1261043631469527057),(1560,136354743648359),(1561,614083547383473059176660385912),(1562,15436873829),(1563,15436906720),(1564,15436906652),(1565,126459138850857),(1567,77380439897755912190107700),(1568,15302656103),(1569,1026913084621398046),(1570,126458870956153),(1571,125354795540521),(1572,126454307168297),(1573,15302197369),(1574,14027366532),(1575,73753182900152591254454440),(1576,15436906617),(1577,126455917781044),(1578,126456051998774),(1579,9002826355171669549209),(1580,1026900988382969977),(1581,125354527105048),(1582,15302656041),(1583,15302656168),(1584,125355601100824),(1585,135252212474006),(1587,37387782960699731595441529472743964805),(1589,69822218352273219801628804),(1590,15302197404),(1591,1387141674538803220),(1592,62870046294216368882516103),(1593,125357211459648),(1594,1040457421293019302),(1595,1441187618040913952),(1596,9445746397715199418513),(1598,819747495520755752),(1599,117659019452502),(1600,1396146124611698719),(1601,25637544159),(1602,57732960156129128151769221),(1603,114859317089171247850758164),(1605,77380034145971123476807814),(1607,126455918166068),(1608,9076897086833354563739),(1609,1013429776953016372),(1610,9076897086833086054555),(1611,77378373695774924293267613),(1612,1153027618351866013),(1614,118209782268051),(1615,8302039254097393516596),(1616,8302034751047790207121),(1617,3911061060682921426953),(1619,8449626698792509481108),(1620,1720498213561753665),(1621,1720498217320431681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676070,get4 s2676070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc12d80dd0d35 0x2f8a020c5231502 0xe5c3398a1701ba 0x1fa402083f30f2e) (w 0x2ab46258807169a 0x21842d786cf0c9e 0x11ac2d586c5108a 0x10629187fb104a)) (q (w 0x7c606c80d10905 0x2d043fc89910fd1 0x1b144308c4b0082 0x10640385230b56) (w 0x12a444082430ff9 0x12cc02041f39896 0x1fa44c881f31182 0x7c440387451682))) (q (q (w 0x21842d78c4b0042 0x11ac2d586c5108a 0x1062918725104a 0x2a0435d80b7170d) (w 0x148c23588c70816 0x2dc5c58040816f 0x148c41287fb0832 0x218423588450b5e)) (q (w 0x13ec2d586c70d8a 0x2a045da87fc8083 0x211402083fb16ca 0x312c55685ab0d8a) (w 0x1a9a020c46b08f2 0x75c39c825b01ba 0x11e456287570e32 0x2a0407784e10042)))) (q (q (q (w 0x1b14422847b0966 0x7ce23580410b56 0x22740fbc54114e5 0x1cd44948b970512) (w 0x75c3168a4b0d52 0x1ec416387a10ea6 0x16bc0f987150ede 0x213402084e109c6)) (q (w 0x3bc29488610d8e 0x11ac23d84b31502 0x2d842d586c5108a 0x1c23583fb16ca) (w 0x1e2d586c5108a 0x1c07f83fb1501 0x1ec456287da800f 0x231c1eb80b683e7))) (q (q (w 0x218442285af0d8e 0x2de23585ab0d8a 0x2b140498b8b0831 0x7cc05b80d7058e) (w 0x14a427084fb08f2 0x1b1443088450b5e 0x1fb2123c5ab08d6 0x2e2c26a84190baa)) (q (w 0x12cc4c7814b037a 0x4040c18a37081e 0x16bc12386fd1552 0x1c020802108d6) (w 0x180c23c813f094a 0x1b1443088450d9e 0x9a2123c5a90b56 0x26bc27880330ab6))))) (q (q (q (q (w 0x166c480821b15e6 0x44c5ba425989c2 0x36c440801f0966 0x1ee439b8755000a) (w 0x32c0f886290bee 0x96444880b70832 0x1b3c32781a109f6 0x218442285af0a52)) (q (w 0x16ac363846b0d8a 0x44e434833303fe 0x1c5c2f0801f15e5 0xe5c20c882d142e) (w 0x13ec089871b0e52 0x16bc367864f0342 0x11ac3628861108a 0x37434c41138b56))) (q (q (w 0x12cc39a80db003e 0x22040f885f7142e 0x227405b8419072e 0x44c38a87b10ea6) (w 0x193c0d084fb10d2 0x21142d785290d9e 0x16ac23586c510c2 0x2b1412c87b681b7)) (q (w 0x7cc05b81f1058e 0x13ec23c81ff01b6 0x21142d7852909c2 0x16ac23586c510c2) (w 0x2b1405e87b681b7 0x7cc05b81f1058e 0x14a427084fb08f2 0x1b1443088450b5e)))) (q (q (q (w 0x44e06d85ab08d6 0x7c439b8b9b0ea9 0xbd444888ff016e 0x21142d784fb017a) (w 0x1b1c23586c510c2 0x21a419980db0b56 0x10400382470226 0xde43cf41f38042)) (q (w 0x1ec43a980b703e2 0x21a443881f30ede 0x14a42d780db0226 0x1c01084fb08d6) (w 0x16ac3628861108a 0x1aba003c041048e 0x1c9c28981e11706 0x2e2c629801f0e8e))) (q (q (w 0x2dc5a585e10196 0x21a45b280050eca 0x193c62885290e9e 0x1ffc20c86290d9e) (w 0x211443085af1056 0x1c23585ab0d8a 0x5cc35740058a3a 0x2e8405380790d2a)) (q (w 0x2e4c08d8b8f0f22 0xe2c1cd83910526 0x20b453987650196 0x2e5c3f589910e7e) (w 0x21842d7872715da 0x20ac3c986c5108a 0x237462987470ffe 0x1d3c43c800518aa)))))) (q (q (q (q (q (w 0x31442d586c7109a 0x86003851d08d6 0x35c3ee80ff016d 0x315446e8c530042) (w 0x11ac28e882b000a 0x21e43668c510e9e 0x1c2d586c7109a 0x170c14888ee800b)) (q (w 0x213436785eb06ee 0x2bfc35340078d8e 0x602010c3e107c6 0x2e2a020c9910dc6) (w 0x2de0a7814d01fa 0x18c2f08b8b0ad1 0x10e205bc0b700ce 0x8e2048c0910a8e))) (q (q (w 0x36e2d380130252 0x1f9207fc3a70691 0x21c2089c7f1000a 0x1af20f8c13f10d2) (w 0x24da0f9c1170242 0x168c112821b189a 0x166c0bf8a9909c2 0x2ca421f847c8473)) (q (w 0x40442388451552 0x140453f8aa8848f 0x3540a542598a06 0x32c585406580ca) (w 0xa4e26184d484b7 0x27040b3804f1641 0x4743c0849b03ae 0xc1e1ce88748607)))) (q (q (q (w 0xa1a003c0070b55 0x70c3de431996a2 0xc3c18c43d786e6 0x1a1444a43198b22) (w 0x152c3e443dd88d6 0x10fe2cb899c881f 0x98223dc1770961 0x11f610d87951126)) (q (w 0xf62254c5d112a5 0xbd41e843d98486 0x140e4af8a628963 0xb2a2a3c5d11375) (w 0x156124850f00aa 0x1522165c30911a9 0x143a153c2a7086e 0x1b9423f83f3081e))) (q (q (w 0x16a408687b90d0e 0x1a3c2e08aa6886f 0x8342b9847f09da 0xe4c15789fb07ea) (w 0x187c313841904d6 0x3542ff8b8b15aa 0x1f1c49589bd019e 0x16a408687b90f76)) (q (w 0x1f22067c7c30202 0x16a408687b9056a 0x14fc3a5868d0dd2 0x1ee43e38339060a) (w 0x1a3c32785a9021a 0x16a408687b9072e 0x1f0c27d87b70202 0x173c207856e841b))))) (q (q (q (q (w 0x1bdc3e0846705ee 0x1ba41068bf1038a 0x1ee4347868d0c06 0x10dc42685a9021a) (w 0x8363db8101045a 0x1f24375864f019d 0x2d941f9850f0a96 0x4343dc820d08fe)) (q (w 0x1a8443c84fb0b52 0x1edc080822d086e 0xdb41828864819f 0x21144b18338841b) (w 0x1bac3e442af908e 0xcf456c864f09fe 0xe5c080846b04b2 0xfec5c587dc84b3))) (q (q (w 0x33a1c9c64d0832 0xe4c19e822d1342 0x11ac12987bb07e6 0xc5425a83970202) (w 0x1f1c3db82590f8a 0x33e2d4810d0f72 0x10643e483050e11 0x193c3748a7d0672)) (q (w 0x1a3c346865b0daa 0x33c23f82af15b2 0x1eec18a8397096a 0x4343dc87c708d6) (w 0x290438b81010b52 0x173c23c8c3f0f6e 0x149c21f87c2819f 0x323a086c0cf0f3e)))) (q (q (q (w 0x1efa067c10d019e 0x2b5a067c0cf06d6 0x17fc31a410d8b2e 0x103e2cf89c28727) (w 0x1f2a067c0cf0f81 0x1f2a21bc0cf000a 0x25ba23fc0cf100e 0x10dc3e044ed8112)) (q (w 0x11fe271847e886f 0x1afc098840516f5 0x90c17a8c9d1632 0xd4633c83508a93) (w 0x290c18cc5810631 0x6ac1c5839d0eaa 0x13845738bbd0a96 0x15243dc847f0f86))) (q (q (w 0x1efc2d287730486 0x10de06787cb086e 0x33c3e58333058d 0x1e7c29284370f86) (w 0x10de06787cb086e 0x130c2e4839d0ea9 0xcc111447f8966 0xaa601c82a88447)) (q (w 0x10dc22bc0cf08ad 0x1f040f08736886f 0x28f428e8a488a93 0x213453e81c30732) (w 0x110c36786630d8e 0x16ac36288610b92 0x11ea1ccc3970356 0xe643aa811d0b16))))))) (q (q (q (q (q (q (w 0x119c64986f708de 0x1b14430847f09a6 0x1edc1cb87c10b56 0x1cdc06787cb086e) (w 0x11fe00287be8733 0x33c3e587c10732 0x11fa1ccc7b90a92 0x1f0406787cb0936)) (q (w 0x209a1ccc3990a93 0x288a2b4ca490556 0x162e12b80f90382 0x30b22e0c04d04a1) (w 0xcf40a0857501fa 0x1adc15a889911be 0x110c1cb8a191492 0x17de13688e48bb7))) (q (q (w 0x29f42e484430bb6 0x193c43c884d10c2 0x1b3c36386c50cc6 0x1f1c1cb85ab0356) (w 0x10dc3dc87b70f76 0xe6438b80cf0f96 0x1d521ccc45709f6 0x115e3df84c30efa)) (q (w 0x1efa2edc461150d 0x176c64f885910d2 0x201c294879f05ea 0x1f2c3e083990baa) (w 0x17fe21b87b7019e 0x1f04067847f0f95 0x16f45a88bd688ff 0x1cda2dec4e10af6)))) (q (q (q (w 0x16f423785ff08f6 0xbd42ed831315f2 0x168c3e083990baa 0x201c294879f08fe) (w 0x1dcc06787cb18a6 0x176427c81aa8b7b 0x193c2de87550746 0x11fc2d185ab0d9e)) (q (w 0x1f2c629880709c2 0x11fe21b87b7019e 0x19e227cc0fd17b5 0x1422b45bd8a96) (w 0x135425984370f6e 0x33c3e585d50a92 0x1f041cc83bb117a 0x14e2067c47f0e2e))) (q (q (w 0x37c5174399889e 0x148c40b4437861a 0x226c0ef874088af 0x77c1c0874083bf) (w 0x77c2e8845683bf 0x86c574826883bf 0xbd40ef880f0a26 0x199428e86b683bf)) (q (w 0x29f40d5819b147a 0x1b1c42686cf0cc6 0x1b1443085c90972 0x229222bc39d0b56) (w 0xce419e8305056a 0x29f432781ab08ae 0x1b1c42686cf0cc6 0x1b1443085c90972))))) (q (q (q (q (w 0x33a22bc39d0b56 0x198c2c5447f9276 0x17d229cc5ab0d9e 0x27c22a4c305073e) (w 0x210a2edc57f0b0e 0x110c45245ff910a 0x17242e38a350c3f 0x1b543318861077a)) (q (w 0x110c52346278dbe 0x18ae2e485c70c53 0x291c25a80f51071 0x16ac414816b101e) (w 0x233436486890052 0x29cc31586e50dce 0x210418e85750c4e 0x3d640c87fb104a))) (q (q (w 0x17242e3862914e5 0x18f42f588610dbe 0x5ac07a832082d7 0xdea07ac7fb104a) (w 0xc9c06743af875e 0x5540ac8baa864f 0x16842e889cd0b32 0x56664b891882ab)) (q (w 0xf2451781510661 0x16841378309078a 0x9be2ad8c1282a3 0x1d0442581cf0ebd) (w 0x11ea1e2c1bd0fa6 0x23ac41b447b897e 0x2d3c23e455b86b6 0x11440d8447d9262)))) (q (q (q (w 0x8ec43f4451836a 0x18a61038bfe8c4f 0x1d02315c0d7029d 0x145264665800a) (w 0x13402583468cf3 0x1a4600288108d0b 0xddc2e182910641 0x311423e88888d2b)) (q (w 0xe9223ec0cf0f16 0xc821d2c5f30caa 0x307232aca730c82 0x1a6641d84f1054a) (w 0x16743ea85cf1235 0x1ade2ce8a5c8d43 0x157c47f831907b1 0x1afe2708a4b161a))) (q (q (w 0xe2c1258a451541 0xbf41888913147e 0x1b3610180bf019e 0x125237bcbb7173d) (w 0xfb400846bf8d7e 0x1b7420b84f08dfb 0x11dc3b886810406 0x105e1b980d708d6)) (q (w 0x32aa384c44d0769 0xc845ae849d1326 0x1b7c36a85eb10c2 0x33c3f3837314e6) (w 0x29cc36586d48e2f 0x2bc41b9831b0aea 0x1b2c10587208d97 0x19063208a728d97)))))) (q (q (q (q (q (w 0xdcc3658b590ca9 0x35c5fe46cb819e 0x1d643f280fb00da 0x33c36587a30e36) (w 0x1cec59881ca8d97 0x1ae432a4737832a 0x72a32ac0cf06e6 0x1b2c39b865503a2)) (q (w 0xec38b849f0932 0x15140fd8203136e 0x2a6c4bd8ad10a7a 0x292c13880bf0b3a) (w 0x1514627403b89c2 0x230406589930326 0x19fc4c884770ec2 0x292c36a86db10c2))) (q (q (w 0x1c8c23587430f16 0x1f9c1f384170072 0x2fc0678271087e 0x105e01d859709c2) (w 0x12b40de86cd0b29 0x107c427829d0b7e 0x9e43b883ef0196 0x2cbc6278203007e)) (q (w 0x105c539853d09e2 0x165c2ce880d08d6 0x1f9c270874306e6 0xec1f38271087e) (w 0x72a14ec0bf019e 0x105e2788afb0a8a 0xfc14a893f085d 0x1c0c0de841715b6)))) (q (q (q (w 0x19742fe8981029e 0x2d7401c88cd00da 0xa7456183610e46 0x1eac3f383730e86) (w 0x165c01d83e7087e 0x138413880bf019e 0x2b9a01dc6a1138a 0xee350803b0d7e)) (q (w 0x164438f84890ded 0x90c2ce8349068e 0x11ac5d6429d9146 0x10be4078763082f) (w 0x11da256c9ad0e71 0x19122dfcb57125e 0xdd431b465597ba 0x1a0436e8a728cff))) (q (q (w 0x4bc3e784d28d43 0xeac4e746bf8986 0x1b2e01d8c5c8757 0x1944097821518d5) (w 0x60461787610e06 0x2d74323865d0bfa 0x85618b878b0e46 0x327410a8a8312f1)) (q (w 0x2fa210ac3730486 0x1946077811b08d6 0x1043b08c851711 0x15f414e86510e46) (w 0x8545f0880d176e 0xec40c878b06e6 0x1f5436587ab0486 0x15f42c083d8842b))))) (q (q (q (q (w 0x8543f384a914ea 0x8563ea86cb0f56 0x22e445880bb17d5 0xe1c184855f030a) (w 0x1a24240429d96f2 0x264425b83f30dce 0x4a44c3880d14de 0x99c02583e50176)) (q (w 0x3bc3b083d9053a 0xe1c15e8b791712 0x16dc184878b0486 0x17443f3859d0b32) (w 0xec40c8639141e 0x2ee3ea8215019e 0xed420d845b0535 0xec2ce850b042b))) (q (q (w 0x26742be89c70b9e 0x2a2404781a68537 0x23e23d81d10022 0x29cc36a88610b89) (w 0x2a2421c84b30a7a 0x4401a803d08c2 0x11ec0e8808f1246 0x152c2a98971172e)) (q (w 0x15ec2bf81350536 0x29044e3899d0932 0x2c007800d0076 0xd62e78a0f019e) (w 0x23e2e787090429 0x28aa09ac5270ec5 0x135a01ac03b006a 0x20e40de84670966)))) (q (q (q (w 0x180c42281491616 0x35c3b486830cf6 0x219c3d687150f52 0x33c52089c70932) (w 0x3bc2e7803b141e 0xdac09c4035806a 0x2c00680351482 0xd602c808e801b)) (q (w 0xdcc35084eb0ee1 0x24bc0678b570b7e 0x1f5c3e6899d0b32 0x1ce202cc46b0076) (w 0x4dc02c81db02b2 0x2ec2e787770fa6 0x290405d85cf161e 0x149c3a940598176))) (q (q (w 0x23e235842f1402 0x23c49a8b9718d9 0x4944648a9e811f 0x12640778c61011e) (w 0x4dc4b987a8826f 0x2edc13b86ff0496 0x267401a84990afa 0x3402c8a41138e)) (q (w 0x362ce80bb0076 0x171c375862901e9 0x307c49a828906e6 0x16741a5838b1436) (w 0x3ec09a403581ae 0x152c2bf8035011e 0x26742c089e90536 0x12646318be112e6)))))))) (q (q (q (q (q (q (q (w 0x33c2ce800d138e 0xec05d85cf141e 0x2ec01d8a41120e 0x35c3e88768806b) (w 0xd43d487150f5a 0xd2c14d838b0a96 0x12642c08be113d2 0xec4e3899d18c6)) (q (w 0x33c2ce800d1482 0x3605d85cf141e 0x195201ac1c117c9 0x24c3e683731732) (w 0x12b202cc0cf0fb6 0xbd43bb845b04fe 0x15bc2aa84ac811f 0x16417a808f0eee))) (q (q (w 0x198c30185eb10c2 0x1f4c3b486830cf6 0x2d5c29387a106d6 0x3409f803b0fae) (w 0x173c48280bb0b9e 0x1c6201dc59d0176 0x2ec006803b1482 0x154c1ff850e801b)) (q (w 0x1660e881b68077 0xc7c2fd8205048d 0x11ac19980930c96 0x2ef2047c0d70202) (w 0xcc2f140bb847e 0x16744828af31202 0xb6c13040f589c2 0xe341064135847e)))) (q (q (q (w 0x4e624e8a74826f 0x69e3908ab91019 0x2f0c1e983830e85 0x2ae40f885d105ea) (w 0x6de0068c090b3a 0x1c340f3838307a5 0x1c8c2e982f51786 0x69c604859d036e)) (q (w 0x6de2cc899c834f 0x43a106ca410e41 0x19d432e86e51732 0xbfc199809315c2) (w 0x43e1cb837308d6 0x139c272864111dd 0x2c1a087c373021e 0x7e43398ae1096a))) (q (q (w 0x43c29586a50d2e 0x2904394871b021f 0xccc04984fb0b52 0x340db80cf04a6) (w 0x8360d3820d08d6 0x24c27d85a9021d 0x3440e82530666 0x374211410f88d6)) (q (w 0x9fc1928bb30896 0x39462b8b83047e 0x16742cc87431182 0x43c06788690ec2) (w 0x834391880d0fce 0x43e0d381ff001a 0x2df44e984990e45 0x23ac20a41a7821e))))) (q (q (q (q (w 0x124c25980ef0b96 0x23a2106c397091a 0x188a10ac10f0932 0x240c06880d9055a) (w 0x193c46683bd082a 0xfa437586e50cc6 0x13ec286854b0f92 0xe5c12983330126)) (q (w 0x6f42598abc848f 0x91c11688d910aa 0x8542be85970e4a 0x12641b9859d072e) (w 0x33c17f8723021e 0x124210ac00d034e 0x6f4259886f03e6 0xdcc46c88550e86))) (q (q (w 0xbfc2ce850d045a 0x12744bc857f0afa 0x25a0f9c00d072e 0x12cc2e586eb0bd6) (w 0x80c1f0811714ca 0x83428482611632 0x173c0f9854b0abe 0x15f42bf8b25072e)) (q (w 0x85424e89790b72 0x16740d380cf05fe 0xeec0ff810f001a 0x1c6c5a48722812f) (w 0x1f9a0d3c097021e 0x69c04b81f39482 0x43c0d3849d14ea 0x2062087c639012f)))) (q (q (q (w 0x43e2ce810f1786 0x25c48641a7956a 0x43c0d3849f041b 0x24c4768ae0834f) (w 0x174c48f42158666 0x43e08781a717ea 0x170c472826b148d 0x218442685af0f92)) (q (w 0x13ec32d865d108a 0x3427183330126 0x10fc39141a788d6 0x91c1068724848f) (w 0x91e4c280ce841b 0x43c006839703e5 0x98c18e41f3841a 0x2e140e3861502d6))) (q (q (w 0x21a4199809305fe 0x10ec593424b88d6 0x17cc33b850314f6 0x184c308810b03f2) (w 0x13ec3a181c701ca 0x13843b0881d0666 0x33c38181bd1032 0xb5c16982cf0496)) (q (w 0x20640d383bd077e 0x1eac40e81f30b3a 0x43c3f38869012e 0x1274406846b001a) (w 0x25c3d58527041a 0x69e17f82548217 0x9ac167842b0a81 0x110c31988e50d5a)))))) (q (q (q (q (q (w 0x71e2e188810b8e 0xbfc0d386df0dd6 0x13ec0858985019e 0x7cc19980930b3a) (w 0x3404b87ab103a 0x15a2085c10f0fce 0x18da0f9c4fb0a96 0x193c20c88df045e)) (q (w 0x16440f987c90dd6 0x20345178bd905fa 0x33c3a18b7d01ca 0xda41b9837506da) (w 0xccc049859d0216 0x43c3f3881d041a 0x25e00680970f56 0x1b7c3758a31038d))) (q (q (w 0xbfc1998093034e 0x290404b410b86e6 0x16745e14097841a 0x1be0e9806e821f) (w 0x33a085c3970215 0xe5c00641a7945e 0x74e0808a68838f 0x2520f9c9d3019d)) (q (w 0x25605880ad0532 0x2b020fcc4631941 0x6dc067420d81f2 0x25c09f84a3036f) (w 0x5dc3a1424b83e6 0x6ec11c85431626 0xafc160894b0ec2 0x265c2448487045a)))) (q (q (q (w 0x16744ed850d104e 0x138409f800d0666 0x33c07a87ab00da 0x6ee04b81f30932) (w 0x213c0c780cb1271 0x1d843a1893d02ea 0x1e644618603041a 0x238c3e48b130dd6)) (q (w 0xc4c2aa82870616 0x16740dd854b1792 0x1e2c2708599001a 0x33c07a87ab00da) (w 0x1f9c04b81f30932 0x3d60f9824b0932 0x6ee0f9849918bd 0x28640308a3915bd))) (q (q (w 0x193c3018a3d18ee 0xe5c19980930cc6 0x223407c827c80c3 0x17dc52482b50562) (w 0x14fc44087c90886 0xccc04986df0dd6 0x32c617424b872e 0x233c2c887030656)) (q (w 0x22b41a786bd164a 0xefc16683690e86 0x92c33186030782 0xe5c40e847909f6) (w 0x1af410c88f48497 0x1c0c50a82f7119e 0x7040e287430ec2 0x25c00681bb0496))))) (q (q (q (q (w 0x126440c80cf0b32 0x7cc24c87e703e6 0x2c0c04b40f581ea 0x1adc0db80f503e6) (w 0xb4431840f5819e 0xd6c424864a836f 0x229c20a41bb81f2 0x73c2e8815883e7)) (q (w 0xb6c5e881348497 0x2fca09ac275047e 0xa4c3b1425586d2 0xd6c3b1426381f2) (w 0x192c2fd88470526 0x3d4006852704c6 0x79c24c85d3012e 0x2e742238b5284c7))) (q (q (w 0x12640f389bf04c6 0x98e62f8c6d0ba6 0x212a0f1c2f303c5 0x78c381826b837e) (w 0xdec2e881a50ec2 0x2d2460481350e86 0x3d4006831704c6 0x1f22087c10f012e)) (q (w 0x1b944408b990c2e 0x13520d2c6470cba 0x78e1cb878f037a 0x13540de884b1661) (w 0x78e24880ef03c6 0xdcc44086470dc9 0x130c2ad87590ec6 0x173c2bf81e30966)))) (q (q (q (w 0x25c006859d0cda 0x78e087849901ea 0xccc04984fb0349 0x206440e8097001a) (w 0x78c07a87e706e6 0x1b7c53e41a5821e 0x22d42f5816b0cba 0xdcc19980931086)) (q (w 0x20743f3816b872e 0x43c07a8097001a 0x2712087c1a509c6 0x43e0d2810f0932) (w 0x1ea409a82f51359 0x1d043c3831712e6 0x246c08780f50ba6 0x5aa09ac5d30b3a))) (q (q (w 0x25c07a800d1026 0x43c09a87e509c6 0x71c508856e834b 0x1ea42e782f708ce) (w 0x30bc38081a512e6 0x18f432188610c02 0x25c00680d71086 0x3d409a87e506e6)) (q (w 0x43e087880d021e 0x170a09ac5d31235 0x10320d2c377172a 0x15dc30186870d02) (w 0x35c23586750ce2 0x3408082ff0a66 0x71e04b810f01ea 0xe7c1d083770e95))))))) (q (q (q (q (q (q (w 0x190c594833b1086 0x52c03187dd0c9a 0x40417f84fb16e2 0x25c08780f5001a) (w 0x25c07a80d7038e 0x20e425a821480c7 0x211406b846b0a76 0x18c2fe85fb10f2)) (q (w 0x3408080f509f6 0x3608781c7012e 0x1e3a031c3e7190d 0x4b434e4097872e) (w 0x116c5a940f5824e 0x49e25e8b52821f 0x33a0e3c4670de9 0x92c39a41e38702))) (q (q (w 0x96c51742158ede 0x33c17e83811242 0x180c3d087830efe 0x3ec39a868f172e) (w 0x343d7876f1332 0x1ea424f87150ba2 0x96e3d58a750932 0x85612d82150ea5)) (q (w 0xda41c085ff019d 0x98e50980ce84b7 0x19e03380d30295 0xe4a13bc2350679) (w 0x20211bc235046e 0xa0a016c0b1005a 0x2244b680ab009e 0x343da40ab8732)))) (q (q (q (w 0x16ac3da427f8f5e 0xa6e1ca85388527 0x33a14ec7791945 0x283406740e581ca) (w 0xaf65be80ce855b 0x43a179c30d019d 0x79c2ea84451512 0xc361c280ce821f)) (q (w 0x33a109c213019d 0xcb4067431f8652 0x87e10f80ce864b 0x33a194c331019d) (w 0xdfc067432b8656 0xcbe19780ce865b 0x3b2198c34f019d 0x3a406740ed862e))) (q (q (w 0x38607080ce81d3 0x33a06fc0df019d 0x166406740e781ce 0xdfe2cd80ce869f) (w 0x33a10cc219019d 0xc2c06743098612 0xdf61be80ce8617 0x33a10dc21b019d)) (q (w 0x89406742218442 0x89e18b8226844b 0x33a115c3170455 0x282c06743238646) (w 0xe0e47d80ce8703 0x33a1c2c93d019d 0x283c067438d91e6 0xed64f380ce8727))))) (q (q (q (q (w 0x33a1e0c9d9019d 0x27c406743d99282 0x10ae4fa80ce881b 0x33a217c9f3019d) (w 0x278c067443f93c2 0x111e50a80ce888b 0x33a09ec13d019d 0x1b4c067444b8f4e)) (q (w 0x121e50480ce8903 0x33a246c4df019d 0x64406741338266 0x124655280ce8323) (w 0x33a249c5b5019d 0x29ac06744a99576 0x137e28980ce895b 0x33a272c66f019d))) (q (q (w 0x22dc06744e79196 0x140e51080ce89d7 0x33a284caf5019d 0xc5c5ae45139756) (w 0x14ce4fb80ce8a57 0x1ae229cca71019d 0x2dcc067455f862e 0x15de5bc80ce8ad3)) (q (w 0x33a2cccb05019d 0x2acc067459b9262 0x16d65a080ce8b3b 0x33a2dfcb63019d) (w 0x2f2c06745e3978e 0x184645680ce8bef 0x33a30ac317165d 0xe1c067461797aa)))) (q (q (q (w 0x7760ee80ce870f 0x33a1bcc379019d 0x2aac0674623931a 0x72e18b81ca8c53) (w 0x33a31cc9a3019d 0x2f4067464194de 0x194652e80ce817b 0x33a061c0c3019d)) (q (w 0x2fc0674655994e 0x8e611c80ce817f 0x33a165c2cb019d 0x544067466d8fea) (w 0x19be4e880ce82a3 0x33a0efc1df019d 0xc5c13745db8bb6 0xc5e21b80ce84df))) (q (q (w 0x33a0aac155019d 0x15d44a140cf9792 0x1194059443788ee 0x19d64f688168ce3) (w 0x2b3a33bc1e70cc9 0xda408181090886 0x1d7c42e85c70b92 0xbd40ac838b07a6)) (q (w 0xbfc3a085d50962 0x1fcc3c3881303be 0x17ac32787d30cee 0x16ac36288610d9e) (w 0x172415a861e8207 0xf3c1c588f70b8e 0x1fcc40985d505ea 0x1b14430864f0cee)))))) (q (q (q (q (q (w 0x17fc1bb836f06d2 0x16ac36781030e42 0x16d433241038fa6 0x110c13e41038206) (w 0x5662e385c90213 0x31fa081c10318fd 0x19dc3c385d516aa 0xc82081c6650206)) (q (w 0x49434f4205840a 0x148440844b18256 0xdf419745b5801a 0x111427a45ff8616) (w 0x19de1b6867e8c3f 0x1cb233fc84d14e5 0x1ad2341c76b006a 0x16aa010c1ff0042))) (q (q (w 0x22c39d4697905a 0xd42350c19515de 0x2ec245854b0632 0x1dec27089e515ce) (w 0x1f3400687f10b46 0x1f3205dc25312ee 0x294162855b06ca 0x2a405780710592)) (q (w 0x2bbc35082f70e76 0x11843ac84b3037a 0x1fa40068c0e858b 0x289c162884b0176) (w 0x130c3ac84c1097a 0xe8c1c387cc8177 0x12cc25542c58716 0x2ec162800d0fe2)))) (q (q (q (w 0x1fc205dc4c30eb2 0x2ee05d800d113a 0xc92162c5cf0925 0x1d3218cc5790b12) (w 0x1cac40d43518cca 0x11e43c587ab1032 0x14742918529000a 0x2e5a1b2c0050faa)) (q (w 0x1d341c3c8210f3a 0x1e745cb874c8917 0xd9424587de8957 0x118c04682e086cb) (w 0x29420486d900fe 0x126c2d881670182 0x9d4238879d03da 0x202c188883304f2))) (q (q (w 0x65441081230b4e 0x2960f68820811b 0x2a8c13cc49b1041 0x2702046c08d014a) (w 0x294046812304f2 0xb6233802c811b 0xd943ef808d102d 0x29617e8324811b)) (q (w 0x2032123c5a1048d 0x142456642799476 0x5460aa815085c3 0xcaa0aac52904f1) (w 0x3940b4436585e6 0x4cc07287408813 0x10fc57d448b86d2 0x55424587a8887f))))) (q (q (q (q (w 0xe2c457869282ab 0x198c4a283bb077a 0x9e433785ab0d9e 0x137c574821b02aa) (w 0x137c57489448917 0x198c34944df8436 0x55413c860f0776 0x137c10d848b095a)) (q (w 0x137e2f382788917 0x1c0416683451019 0xe5426f8b09077a 0x2c028804b10c6) (w 0x1b3c3278ab680a3 0xc9417e80ef0b56 0x1ea43e980510cde 0xdfc13c81550916))) (q (q (w 0x1fcc409845680a3 0x9e4028822510c6 0x31fa028c2e10fa6 0x20320aac2790916) (w 0x9e40aa87e50206 0xb860ed837882ab 0x74e4ae81d30fa5 0x2ef21a2c1010a29)) (q (w 0x13ec3a743798492 0x115e0ec84d2872b 0x293a245c08b14cd 0x1eaa26fc991073a) (w 0x1b2414945159482 0x29da149c5c90dce 0x75c3c083470892 0x31f41ce81230ea6)))) (q (q (q (w 0x1ea424d82930716 0x14543d587b5000a 0x1eaa149c4fb0e2a 0x11ac41a4449821a) (w 0x16ac3da84490f52 0x159a2f3c6c90d12 0x229429e8949038e 0x1eac2e7839314e6)) (q (w 0x31f41c8854b0a9a 0xadc2e487b50b8a 0x71e3d287b1072a 0x1ed2307c46718f1) (w 0x71a224c4490e9e 0x179c32f86db0dce 0x118409341c78526 0x126c58d84d509b2))) (q (q (w 0x1ed2093c5d503da 0x71c3d182150a3a 0xa4e06b8c2e838f 0xdcc06b80630501) (w 0x17542b34063909a 0x17141ce854b0f46 0x16ac36288610b92 0x1d4c5a9854308c2)) (q (w 0x143d484c3097a 0x6fc31582c68bcf 0x25fc0dc8753106e 0x152c285850d0912) (w 0x251c2e485c50716 0x119c30188610dea 0x135426b86cf0d8a 0x168c27085d50b56))))))))) (q (q (q (q (q (q (q (q (w 0x143d483130bce 0x343da87150f56 0x31f2163c1c70f5e 0x218403185c9017e) (w 0x1b3c36386c50bd6 0x122600687b50b56 0x1e8c16381e70e69 0x1ebc38a87ab0912)) (q (w 0x1afc05142c7838e 0xd840eb8a250372 0x31f43a98a4b0246 0x17242f3838b073a) (w 0x1b1443084e10ede 0x126c18985a30b56 0x143d481270f46 0x71c3d7800d0f6a))) (q (q (w 0x23ba051c7ab058e 0x31f40d541278516 0xd0447e8286838f 0x1d4a0ebc5a309c2) (w 0x163419b847b0746 0x23940d5428b85fa 0x1d4a163c4b90746 0x165425782c700b2)) (q (w 0xaac15f82c10516 0x1cd40eb87a1049a 0x16ac23786cf0c9e 0x1ec42a2854316a6) (w 0x28c25987a50ede 0x1eac00687b509f6 0x8b428583ff166a 0x1662d184e10a1a)))) (q (q (q (w 0x24dc05f8afd0c29 0x13bc278803f189a 0xfe2d184e100b2 0x1e8a02cc49b1515) (w 0x1b1c2f58063172e 0x16438a85ab0d9e 0x1eac05184b30ede 0x343da87350afe)) (q (w 0x1d4a0ebc03f06fe 0x3bc1d181e70372 0x240c4b088f70f46 0xafc16086cf0c9e) (w 0x75c3d0824d0b56 0x8b401f837f0e6a 0x28c2598b350a1a 0x343da85a309c2))) (q (q (w 0x11ec087403f8f56 0x71c1d187a30ea6 0x1eac05184b30f42 0x6ac39a857f0af6) (w 0x343da803f0a96 0x249c5468a42821f 0x1c5406b819d0ea6 0xe2c301810f00b2)) (q (w 0x12cc2d581ab0d9e 0x1eac00687b50146 0x16042bf803f0a96 0x157426a410f86fe) (w 0x75e24d81e109a6 0x15542ea826f14b5 0x18c0ce87a31806 0x17ac0eb871501ae))))) (q (q (q (q (w 0x1b3c363838b0c06 0x1dbc39a85ab0356 0x1ed427080a30966 0xfc2a587ab001a) (w 0x80c21b410f821e 0x35c27784f107ce 0x11fc2b084d6833b 0x1e8c60185550baa)) (q (w 0x6ac0e3838b0746 0x1ed405184b30ede 0xfc2a587ab001a 0x112408780bf0f42) (w 0x1ea400287aa807f 0x9643d7410f807e 0x71e10a87a3001a 0x1eac0e38a410e29))) (q (q (w 0xfc3d4810f0f6a 0x43c28a87b4807f 0x17f445a8062838f 0x8241c986f50526) (w 0x1e840e387150b9e 0x8543d184b3007e 0x28c08787b50f56 0x11442e403f8e6a)) (q (w 0x146413f40a391ee 0xfe01f87ad1896 0x131422e410f8a52 0x1b640068b36838f) (w 0x85625e86d883af 0x23da12cc219064d 0xe84423886117a6 0x1844131880a84df)))) (q (q (q (w 0xca45c78579070a 0x98e5c083090f3a 0xcc433686270709 0x1e741318ba501d2) (w 0x1dc038880a84c7 0x2fc62d427f807e 0x1464393428b84f6 0x147439642c1801a)) (q (w 0x1c4c5cb870c858f 0x1a5c05f43378e46 0x22921a0c1a109f6 0xd0413d43a1902a) (w 0x1c6c1c585230e4a 0x166c01f427b866e 0xd061cb882c866f 0x175a1ffc1011501))) (q (q (w 0x27ea079c0f301fa 0x3cc4b08b3f0086 0x10e14786190c42 0x1b3c32786030bd6) (w 0x143e940f38b56 0x1bf4542428f8faa 0x17ac03144378022 0x18e2d586cf0d8e)) (q (w 0x2c42021c2ff0085 0x3ca224c49b03da 0x2bdc40b40f385fe 0x11ac40f445d8936) (w 0x120c1fe81f48913 0x23bc539867309d2 0xdcc45a884d15c2 0x34406c82ff08d6)))))) (q (q (q (q (q (w 0x1054083867281a3 0x2f6406c80d10c92 0x29cc53e854081a3 0x197436f86a90a76) (w 0x22d42f5862d0d02 0x2f640688ab10c86 0x1c82068c46b06e6 0x77c58a40d982aa)) (q (w 0x41e0aa82790b52 0xf2424985231041 0x77e0738169064e 0x20640ef821918bd) (w 0x1056134803e83bf 0xf2424988210a52 0x77c1128327078e 0x1d0a0efc0e702d2))) (q (q (w 0x77e0ef83c103c6 0x39c193822512a9 0x1e416d8268878f 0x14a440c803f044a) (w 0x20841e3847f0a46 0x3c08381df093a 0x20a41bf84f483bf 0xfc31c85290a4e)) (q (w 0x5a401884450066 0x77c22481ed0936 0x1a6a0efc10701ce 0x148c357803f017a) (w 0x2f6405851d0a52 0x126c0f684e70c72 0xfc225881884d3 0x1af406f85290a46)))) (q (q (q (w 0xf1e08381df04d2 0x124c18b83c909cd 0x1af41e38821093a 0x77e08381df04d2) (w 0x1014247831312a9 0x20840ea89a50b46 0x41c0ef8121057a 0xfc30b881884d3)) (q (w 0x208218bc5290a46 0xcaa1e3c2bd134a 0x11fa1e4c57d0b22 0x14a418b803f1592) (w 0x54134815d078e 0x41c0ef82bd1042 0x57c039810e84d3 0xc5c410410f9042))) (q (q (w 0x1cc59e4317857a 0x11fc19182491666 0xaf400a810f062e 0xaf441089a50242) (w 0x86e10d803e821f 0x41c0ef8269021d 0x175417183d2821f 0x175438884da84d3)) (q (w 0x59c0398a8f097a 0x43c0f6849b0242 0x1e4a083c10703be 0xbcc192410f8976) (w 0x127420741df81be 0xf3418588b285c7 0x37c1b2431787a6 0xd96275870a8647))))) (q (q (q (q (w 0x45e08b81211015 0x11e40ea8bbb15d5 0x133a090cc4b020e 0xc9c0fd821305ea) (w 0x133c18582ee878f 0x4841bf82210656 0x4861e3832703f6 0xf041e3c4a102d1)) (q (w 0x41c23c81d50242 0x11e400286748243 0x69c222c107081f 0x7ec2a381208893) (w 0x11e42504121864e 0x21a43fe444b820e 0xdfc33a84838ff2 0x58c05e8323022a))) (q (q (w 0x41c23c844b152a 0x48619380310242 0xc5e0d385d1062d 0x11e418b8121078d) (w 0xa1a090c327020e 0x8843a7813d06f2 0x128424181650266 0x139408384790cea)) (q (w 0x75419381fb0792 0x4f6184830b0242 0x45405e82591895 0x594410848311b6) (w 0x4f419584a106fe 0x4840ea84e508f2 0x84c03f40bd820e 0x139418488db1066)))) (q (q (q (w 0x1d3a09ec3270062 0x1394099807f13be 0xc409081e90792 0x7542418327017a) (w 0x5740a9813d020e 0x208409081e9017a 0x5440f887d480ff 0x7ec083812100fe)) (q (w 0xc2c224407f864e 0x17542ce82e112a2 0xc9c0fd807f03da 0x2f655c844480ff) (w 0x2f4002879d05c1 0x78c3a181071572 0x14245c840bd80fe 0x14e408a803f0d7a))) (q (q (w 0x20842d082ad090e 0xe9c1d5881b08fa 0x1fc196878b08fe 0x167203fc0bd0612) (w 0x2f403f81ed1746 0x1fe083807f000a 0x2ae4170859d081d 0x7b409f84bb020e)) (q (w 0x4860728742817b 0x2f605e813380fe 0x4ca09ec51d1041 0xfa083c107000a) (w 0x41c3a6407380e6 0x1d1a083c07f01ca 0x1fc0728107001a 0x242c3a1407f817a))))))) (q (q (q (q (q (q (w 0x340878ab90faa 0x13f434340bd827e 0x11ac4478995020f 0x1d0a099c3f905fe) (w 0x206c09987610496 0x4fc006810f1572 0x2c6a05ec07f017a 0x4e413c410f88c2)) (q (w 0xfa05ec5a9017a 0x235c01f413384ca 0x13242638b128273 0x54e2218a4882a3) (w 0x5620aec00d1021 0x16ac362816590c2 0x1d9c3b0875b000a 0x1d0c1c6835083ab))) (q (q (w 0x202a0eec1dd0432 0xbec38641e986ca 0x1d840e0872283e3 0x39c06f801c8443) (w 0x966002875e8497 0x99624f849b06a1 0x70c00e80750ddd 0x2a540b481150e5e)) (q (w 0xd4217dc1bd02c6 0xd3416583178b42 0xbec1258bb11366 0x92e0de830904ca) (w 0xbee38080050e15 0xc2402683170699 0x4fc0ff83030236 0xc5e125898b0776)))) (q (q (q (w 0xc0c18b8a9706a1 0xeec09f81ff1316 0x1433743178496 0x39c06f849b1016) (w 0x46c0af8167152e 0x19bc00286d88647 0x108c01084290c46 0x39c06f815b083a)) (q (w 0x8609f81ff0666 0xc8c01082651741 0xeec0de824b062e 0x312c05f874e8043) (w 0x37c0028ae881bf 0x14b45d0849b0c52 0x46c07283bb0bb6 0x15e41ec40df8042))) (q (q (w 0x1a140268b6d069a 0xc64194424b8612 0x202c10f803116da 0x176c29680df0496) (w 0x7fc08d8ba90c52 0x8407283bb027e 0x267c12e86d081bf 0xca41a6837f0bc6)) (q (w 0x7fc184840d0856 0x20d212ec0e5027e 0x12dc4c8846b11ce 0x5543a7876b105e) (w 0x55624d83090902 0x1ec17d81c310ad 0x126c5d480df0952 0x6f401080e502c6))))) (q (q (q (q (w 0x9742bc85a502aa 0x6f41dd8ba902c6 0x55606f802101ca 0x10a400286230db1) (w 0x1424028841d0846 0x48c1dd813f03fe 0x7a2028c115023e 0x7a60de876b0386)) (q (w 0x962132c0051599 0x99403a82fb0386 0x4540ab862303d2 0x37c0aa8123023e) (w 0x48c00289c882ab 0x6f40aa815f00a2 0x1daa028c02101ca 0x3bc24f805108ba))) (q (q (w 0x37c0aa815f02d2 0x860de802101ca 0x1d94028c5190ec5 0x1dac3ae800d0a12) (w 0x47c08d80ef15ee 0x37e0918279022a 0x39c09181dd1809 0x1af427b80df0a12)) (q (w 0x8408d811f022a 0x10ac2f1874281bf 0x39c0af80310632 0xeec09f81ff037a) (w 0x1af20aac0df0042 0x57c2ed824b0a5a 0x77609f81ff01ca 0x7a61a785a10a25)))) (q (q (q (w 0x6f43b081dd0e85 0x55406f80210776 0x16ac548880c82ab 0x7a412e88210b4e) (w 0x6543a180e502be 0xeec01080df02aa 0x7041458021837a 0xd742f889ea81bf)) (q (w 0xe2c0ea41558612 0x273c28b41d581be 0xe141988c4283bb 0x1d74074842f03ba) (w 0x5540ea83290252 0x1d4418480050ebe 0x169c12c415581be 0xbea06fc0df02aa))) (q (q (w 0x714018803718ce 0x49400287210d3e 0x16a401081bd0256 0xdc45d8394806f) (w 0xf642df838516da 0x15e418484e50632 0x169c06f85a50d22 0x55600284b0806f)) (q (w 0x31c20eac0050d3d 0x6c400b818708c6 0x11ec1a1804d182e 0x61e04c85870b06) (w 0x123401f800512e5 0x61c1a38b6d1452 0xa2c00a81c505f6 0x3a4070815503aa)))))) (q (q (q (q (q (w 0x840de85a7006e 0x62201bc0df0b52 0x55604283c10352 0xca40aa8a670709) (w 0x3a410f808516da 0x13463841878f0e 0xe1404485990d3e 0xca41a6842b16da)) (q (w 0x143c381870962 0x6f417d84670612 0x71401b80df0b52 0x312a0c3c0210516) (w 0x12345f589271002 0x318c1948b6d043e 0x61c09784c3088e 0xde18480df006e))) (q (q (w 0x1c7206fc1c50e45 0x123435e835d0be2 0x318c1948b6d043e 0xc242d3812f088e) (w 0x61e01080370442 0x1af451489e91889 0x2db41c2821f0b32 0x1e2c18483290856)) (q (w 0x30141f986408313 0x3a42178a811112 0xc240c480ef1712 0x10bc336871c8313) (w 0x15e41848b8901d2 0xe142cd41a98b4a 0x6a44448c45171e 0x1e2c40681890b4a)))) (q (q (q (w 0x88406f8703030e 0x281201bc021006e 0x22435e83811166 0xec407480e1070a) (w 0x7a41a6842b16da 0x1e2c41085a1055a 0x88401b81bd0612 0x61e01080df0e06)) (q (w 0xe140188a9d0691 0xcac192808516da 0xd3c2d080e907b2 0x61c3c588211712) (w 0xc2411080df0e06 0x61e01b8021037a 0x4ac11d82bb0059 0x1204056402d8136))) (q (q (w 0x98c074842f010a 0x168423d8ba5177e 0xd2443f863f0b06 0xc241d9809b005a) (w 0x26e0748154805b 0x2e94056c34f175d 0x1e7204dc3850136 0xb6016809b015a)) (q (w 0x26e3b581c10e59 0x6f40c3802d015a 0x30a2016c021006e 0x4942b486b5085e) (w 0x70c393870f0256 0xc2439686ed001a 0x55601680370042 0x10bc0c4c5190e09))))) (q (q (q (q (w 0x34360870701d2 0x1bc4385812b024a 0xc240168155038a 0x12340c4402d806e) (w 0xab43838c6316da 0x1bc4385800d0b42 0x5560168037038a 0x2db401f848d1335)) (q (w 0xd342b4870f0482 0xab40f481c30e4e 0x1cb4376800d0b42 0xeec184815503fe) (w 0x55601680370042 0x173c058891b0451 0x14c120838108ce 0x3a42b48385009a))) (q (q (w 0x16840f4834d0856 0xeec18481ff0e5a 0x61c01b8021037a 0x61a029c155005a) (w 0x22c6384189815a 0x2db44f786851782 0x119c3ce809909da 0x299c04586d88353)) (q (w 0x160c2c3824f08f6 0x14cc1a38c1704c6 0x6c60d484670652 0xe1410f85991015) (w 0x6a40d883b316da 0x7040c4876b0f3a 0x61c016815500a6 0x1992016c1bd006e)))) (q (q (q (w 0x4c1af81b30986 0xa7a01bc0990256 0x1341a68503052a 0xc2401b841f012a) (w 0x545b6812b0016 0xa8c05740378132 0x2642338037052e 0x2db43a181bd16be)) (q (w 0x8401681f1002a 0x7a201bc0210516 0x4ac01b874d140e 0xde010802d03e2) (w 0x2e043a68c49007d 0x4ac4f48037055a 0x8401681f10612 0x14e0978664806f))) (q (q (w 0x14c19485a70cc9 0x25605f8c4680a7 0x843a1805303e1 0x2541274053805a) (w 0x24b41d04095807e 0xba43a384670a9e 0x152c22180950aee 0x213443081ab0b92)) (q (w 0xb2c2d586c70d8a 0xecc1c587490e7a 0x4bc3998b6d0512 0x7c45af80530cca) (w 0xdc010802d0e86 0x1d0a010c0210516 0xb4010874d015a 0x1be4233856e8043)))))))) (q (q (q (q (q (q (w 0x51c2e681bf0a96 0x1a3420886030dd2 0x12dc4cc83dd0d1e 0x2d4409d875703a6) (w 0x165c09a82f50b0a 0x146429087d7007e 0x1f6438c87d301ae 0x3424f84990ba6)) (q (w 0x1f7a016c38b0eee 0x202a016c02d051e 0x130421640378a3e 0x342124053897a) (w 0x2b628e86ae812b 0xf7c095c20107dd 0x744d4869c826b 0x3b4466806306d2))) (q (q (w 0xdfc363803901ae 0xf9c09f81350b56 0x136a01cc10d1016 0x126c2ea81ed189a) (w 0xf7c01c871303fe 0x155c2b3403987e2 0x3428c86ae80c7 0x1e742cb812a826b)) (q (w 0xf7c01c869f000a 0x4d434d403987e2 0xe601c86bc8257 0x54209ac12f0961) (w 0x37c38141478986 0x546092852c81bf 0x3fa0aac1d9038d 0x11c406d40ff8612)))) (q (q (q (w 0x1562aa805481b7 0x187a0c3c52f0cf9 0x14c4472418986fe 0x6fe2978a468363) (w 0xfa0e3c3b112d1 0xba401f41d385ce 0x766175803e83ab 0xfa0eec213007d)) (q (w 0xbd401f41e985b6 0x80617b803e83e3 0xfa109c2df007d 0x1e401f407b80f6) (w 0x1de03b803e80f3 0xfa038c071007d 0x8ec01f42198432 0x8ee11e803e8453))) (q (q (w 0xfa11ec23f007d 0x90c01f423f848a 0x85e10b803e8487 0xfa10ec21d007d) (w 0x98401f42418482 0x92e12f803e848b 0x93201fc267007d 0x94c127424d84a6)) (q (w 0x89e1298226849f 0x162a040c2530101 0x86c27a4253872e 0x180c033425986fe) (w 0x16ac07780f30d9e 0x1abc12c85a3092e 0x1ad4353851d0a52 0x1af40a38781124e))))) (q (q (q (q (w 0xf8401c83e507aa 0x1d74271841d07c6 0x4d45b6834a81e7 0xc6c47782fd0d4e) (w 0xdcc2e186df0bd6 0x9642d985d10d3a 0x14f42cf875d08f2 0x13d410185dd0542)) (q (w 0xf94079880b0b2e 0x3cc0eb85210072 0x3ce2118429083a 0x177427a82a1044d) (w 0xe8c0d541358b2e 0x142c121854b0d4e 0x2b41f285a30a22 0x2b629480f307c2))) (q (q (w 0x108c214810d1625 0x2b6056880b083a 0x3ce0fd81fd0489 0x3ca113c2590d35) (w 0x3ce09f81ff03e2 0xf9401c8523044d 0x2b462c41ff8a52 0x10a421186bd0cf2)) (q (w 0x3ce29480f3083a 0x3cc405849f0d79 0x97609a8388844f 0x202c2dc85cf0d79) (w 0xda079c22701e6 0xe428d869b026a 0x254357403787ca 0x82403e4037806e)))) (q (q (q (w 0x1af412585d500a6 0x35c4be869d03e2 0x13cc00e854303fa 0xdc01c80ad03f6) (w 0x202c2d580f30d6a 0x2b40fd84f50b2e 0x316400ec3e50072 0x202c00e812a806f)) (q (w 0x90c1a3401d806e 0x14e0f883d0806f 0x2560e289490f35 0x9c4056c5190d35) (w 0x14da095c00d0d5e 0x4ac353885104aa 0x1a7c0f885d107f2 0x3cc35a80d7003a))) (q (q (w 0x1a7a095c00d0d5e 0x1ad41b9801d10ee 0x246c05640f381e6 0x173c07986a70b42) (w 0x1abc095869d0d7a 0x1435e40f3801a 0x1aba00ec01d0d3e 0x202c00680f304ba)) (q (w 0x761f28039003a 0x3ce00685210d5d 0xe407982590159 0x34357801d07ca) (w 0x740ff40399016 0x28d42f440ad8072 0x27f2095c53f01e7 0x7ee100813583ca)))))) (q (q (q (q (w 0x90c1254085810a 0x327405641fd8402 0x7fa113c03103ff 0x169c59c41ff80f2) (w 0x75403b80b284ab 0x8043384087810e 0x764109828684bb 0x856260821484bf)) (q (w 0x150c0f885d50ae1 0x124057426188c2 0xbc04040498166 0x99603980ac84c7) (w 0x16b418e80250421 0x186c2f9836f0602 0x99e1ce882c804b 0x68a145c07b02cd))) (q (q (w 0x90c09c417982f2 0x68e40c85251112 0x95401f830f04bd 0xa56073842e84ab) (w 0x39e0738219064d 0x93a0ffc24303fd 0x4a464e834b057e 0x3461a42978622)) (q (w 0xa8624a8819053f 0xd3c10d85f70b6d 0xaee006881b1882 0x58c0b3807316cd) (w 0x2d9c03c816882cf 0x1d840b38119145a 0xbfc37987431182 0x1f9c15087d50576)))) (q (q (q (w 0x3440d83f9017a 0x10545f6813282cf 0x464516821d02d3 0x1a343748ca90236) (w 0x55c28c88951032 0x1f9c006881b01de 0x4660b3846b017a 0xd1c1a68965007d)) (q (w 0xa860ec841482af 0x2f43f384070ec1 0x11ac006881b07f2 0x94403982a08577) (w 0x912128c275001a 0x94612882db83b2 0x1d0c278858f02a1 0xa7c40c85970a8a))) (w 0x90435e82a102b6 0xaec0b3825105b6 0x2a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15100485719),(3,66524144902189),(4,1823994134176776196),(6,2040039),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496821),(16,100609676443681),(17,84629271732816998652125189),(18,973113962077579355246471512104),(21,129659803073003585993244677),(22,557138609800210980628679016501),(26,423374103127515161),(27,1040435979809374248),(28,80273342496888),(29,127008023109798),(31,96768164429864),(32,391848905735921689),(33,422001315939128672971753954379101433438212),(35,13909236889828251312135),(36,7674638256168252833927),(40,125354929610782),(41,1153027620230922280),(42,1040435979339817095),(44,8302034750498168823961),(46,59847953106111429574983815),(48,1072088112953683557489525915673),(49,9445795941709147390126),(50,1261030437330010117),(51,1261037034399776773),(52,10330361345906179227665),(55,7674561691126296838279),(56,79723788034088),(57,84121834545192),(59,79723788017704),(60,84121834528808),(61,84122371432488),(63,12953264180),(64,684622468900487209),(66,8301741978034516303912),(67,7674624745369370665000),(70,9150454339408713138207),(71,3911101587034133045273),(72,936861435589664925),(73,1491011),(74,122113314174702019414269969),(75,292764215905878038),(77,9150296712871999447073),(79,6862963503626974257287),(81,1396149973036736519),(82,1098968478964416563),(84,7563957791726800871560),(85,69520577224711166858862737),(86,9798992004),(90,155033153003543),(91,15090697696477651927065),(92,299612320325443395514253123604),(93,69823768121998931426541593),(94,16711688345),(95,127008962437172),(96,9076770979996205965462),(97,8707894651364148551732),(98,3615931166605422510100),(103,127008962355252),(104,262469584900340222257155973144),(108,1031441968183803928),(109,8486502191234995904659),(110,999886538988003475),(111,1008889889078911009),(112,86321663205428),(113,8301958157964865118341),(114,86321931657268),(115,846760851511083048),(116,86321663090740),(118,684629066775560245),(121,115456326744176431984869392),(122,7932964730244871258176),(127,74356059173765447081541684),(129,1013427576855535702),(130,14648255077280829923332),(131,12654930350410039730215),(132,4095654618156595953694),(133,459402899811115049),(134,136904567431383),(135,9445746393866707673241),(137,1117016417008877632),(139,9150553418602596302968),(140,9187487439146661371944),(144,123155571187764),(147,11363464595622852960301),(149,7748821335065055745813200689758224),(153,91270472073256),(154,8301827553025110147208),(155,292766415063351318),(156,106114013265960),(157,77379554359460933129224351),(158,16644833383),(163,122609976574111),(168,616561845793329920097439637544),(169,4095636603756207259692),(170,1153045213557809297),(171,74355690162318929860558888),(172,14093789901158028394526),(174,136903559790678),(176,4990044759108739292304481195294855),(178,15237488033728020594718),(180,8486322019207656554536),(181,3911160139326981316633),(184,5801467373238579114158704858120206),(188,7748474770410060284051),(189,1441187618913443888),(191,1099008066954502340),(192,1441187618913247257),(193,124830113815955904131424281),(194,105016045478050),(195,490947338857463852),(196,1031432077814431796),(200,968358592548855860),(203,96725429056282854917668884),(206,841892323005242996769425891353),(207,7181353014),(208,548888),(209,8412724210043240644729),(210,1711537186748645421),(211,1121499673254854708),(212,41210631864627630963868935834536304760),(213,8121073726),(215,552184128711348520985161769100),(216,499955638966173742),(219,119687567144357779625836561),(221,247727119315230745),(223,490947340199804972),(227,4989982850318530796942535959953552),(229,58034785742125818446970933),(233,106114751766568),(234,97318390079528),(235,981897982155620454),(236,11879686184),(238,95118829191208),(239,1098968479300739124),(241,106115556941876),(244,106114751782952),(248,12953460776),(249,495431696830078998),(250,218259904036963),(251,14021164861263565987884),(252,8302034751047588880529),(253,8301741978034784763944),(254,8523220010955307024424),(255,69823399006939383589814312),(256,11879456808),(258,11363464594522804396052),(260,1153045214564425873),(261,486424497440940057),(262,10330469445491778330632),(263,10773348927599370633253),(264,10773348923201055662084),(265,11879702568),(266,9150598493086072537208),(267,125905692565544),(268,90718635196456),(269,125905154768936),(270,125905155432488),(271,95118292983860),(272,1008893188150665249),(273,1062975417751773317),(274,125905155432500),(275,7932924201697455186054),(276,100617059360808),(277,1026915284114505781),(281,11437445230550093045801),(283,2150190453584585946951140925186069),(284,71939794170730649237241908),(285,96218475716648),(286,127005338427432),(287,127004801294376),(288,100616522227752),(289,127005875298344),(290,96768164659240),(291,136903694671924),(293,792724804889280552),(294,819750800901324841),(295,1035923583015108649),(297,792318199059693735407624904729),(298,64986515060303904690470952),(299,11806208974138932191257),(300,1031448572635545640),(301,7121294479101243351065),(302,7563885725885284810792),(303,102266460979240),(304,1031448023484866600),(305,684629066171596841),(306,689131016531509288),(307,13909304435027239936031),(308,1013416031648342176),(309,247727118644092945),(311,227052842557487),(312,136904567169207),(313,1806001728584532012),(315,11437445230550092996630),(316,117658012811350),(317,860288144343244824),(318,3911137632875260166174),(319,9150242665829321605160),(320,1878038432035807257),(321,126457864577158),(322,824250001945468991),(323,102266259734690),(325,7969714099905612619816),(327,117659958976566),(329,1261043633348616209),(330,1031422181471461428),(331,74357424376948135702872105),(333,36573917050359472185401369),(334,846783027205841030941262422025),(335,16711942245),(336,95118762770472),(339,15906668685),(340,8707750515283405938852),(342,1121500773102043188),(343,15237402456538739040278),(345,1153052360450777233),(347,25636356143),(349,1121519463122018391),(350,136903627317300),(352,136899399032856),(354,1121520016703037492),(355,136349643235352),(356,131402243891334),(357,968374536339898420),(366,1108012517295775942),(368,1013416029903380532),(369,136904567349401),(370,7674633752569565028488),(374,14647012062339038109700),(375,106115355779234),(377,12013690932),(385,8302003220349753483417),(387,423374103127654431),(388,12282388532),(389,12550823988),(390,103915459944500),(393,127008962699471),(394,423386198091161625),(399,1098981675118133300),(402,1098976176620339252),(403,103365100077108),(404,1107989974219931700),(406,106115557072948),(407,9002857882567748780084),(411,1031427681042202664),(415,215426352397781691466688806934),(416,13909304435027239952437),(418,26296350433634148407255060),(419,104465886920854),(423,16712114228),(424,136354543091868),(426,8781690628261239111817),(427,15495544278082228994074),(429,1396146124611641369),(430,1040449723704950919),(432,1040455773166428295),(433,9076897086833086128283),(435,9039760383413524357277),(437,16711950551),(445,869298643609600157),(446,103916399468596),(447,16443547700),(449,74357940741653817556369460),(450,851275997957562420),(451,1116998822742171768),(455,1441187618846146591),(457,140754199961652),(460,15436669071),(466,262462633466165444101101944862),(467,869299743725289634),(468,869299742987010207),(471,7121303503895436451997),(474,1153027619090071604),(476,860291444891828382),(482,64684652612338761372966937),(491,4464404833901908058129),(494,463918594938552340),(503,13691822212),(504,15302434948),(510,3800421137435417001991),(511,544983388365709337),(512,8191327264457945718919),(515,391858252256124959),(516,7969714102104837128244),(519,1117016414861115479),(522,96768030212136),(523,47833118138393),(524,224307486244930),(528,13691822217),(531,8523409190178344132761),(533,1107986125392363572),(535,1031422181135917108),(536,1153052361792815276),(537,1035940627458949294),(539,1031444175261040773),(543,9003042535650029117492),(544,124825354434387697194942468),(547,968361341596360756),(552,7637807818416556556438),(553,1787965337627672585),(554,8781663611061588770958),(555,8302034751047790223505),(556,477426095957229584),(569,2398292919408463626248),(573,9224385467181551575197),(575,869298643609600052),(580,3911101593082252402719),(581,62871706573248844392538257),(582,1031424931592904756),(584,1031422181739896884),(586,136904567357623),(597,1117016415599517816),(598,1031424930988851252),(613,69952773377026010453851045877095014422),(620,9445746394417134690464),(623,391848905735929887),(626,135802303709236),(627,7969961801733610037300),(630,7674624745370176069774),(633,129757741613220),(636,1261038133911388167),(641,135802303840308),(644,1031424930250530868),(647,130857387475110),(661,123155503292437),(666,1387144423049437204),(667,3210048753788418170905),(671,208913987805229),(672,200118431940652),(676,1878034033922203674),(680,1648378493358686254),(685,423368605099614233),(687,85772107948053),(692,684629065969598488),(694,1071986468787331217),(713,999917878962077875),(716,6936691930377273630772),(727,1720563079983022159),(728,9076811514592278274198),(730,136903559659561),(733,10330469437794794242065),(734,16040583289),(736,1035927981531652233),(748,1396146123605008409),(751,126033542186047456325828627),(752,1842008532686258180),(753,6420205617060791918644),(754,2398346975800010735636),(757,3547445),(758,227055459901495),(759,3318029),(761,1769972931565568044),(762,15384863813639971684378),(763,135805055303732),(764,3252503),(767,9002853371271070253108),(768,3514649),(769,3547417),(770,3186971),(771,3219739),(774,3514655),(775,1153045214564442257),(782,3252517),(786,3252519),(788,8301741982433502363700),(789,1261037034869563400),(791,216061149036610),(792,1783483730447679532),(793,222658218803266),(794,1819512527466643500),(795,1842030525603495980),(802,51177428023221085793878941840464576518),(803,1878056573977665561),(805,1261037035473543190),(807,3547447),(808,136905708019764),(809,8301958157414907936913),(810,8449626697142906290228),(811,549710363957796167558068674705),(812,224307687571522),(817,3547457),(821,1153035866635477154),(825,217710416478274),(826,1117010367547162744),(827,1842030526073380910),(831,229255422681141),(833,74959230671847421416841276),(834,104465886683271),(836,3449175),(837,32040039488514131281322007),(838,3514711),(842,1711537186748604436),(844,604183958513146043694744551572),(849,3449191),(856,1765472083670319150),(861,1032566818118468555812855365682),(862,123155101302916),(865,8523265057398753345686),(875,486424498045157408),(876,1117012568181407864),(880,2398355975300804952081),(881,3137857),(920,7564052382712339865754),(933,262474118076930293647676858374),(948,186923755429908),(950,7932964725840985636894),(954,125357211312192),(960,1013428126947205273),(961,47832447229983),(962,77380403053824401759993951),(964,10330568524683177787400),(966,8781690634858510205062),(985,12953329694),(996,210014103412791),(1006,1932092070575652884),(1009,1153027620231053345),(1015,208920095055925),(1020,125354929758238),(1022,125356540370998),(1025,8302007728900203405472),(1026,1153048512159940783),(1034,208914457567291),(1046,13909304435027240009781),(1050,1540287703718486098),(1051,210013029589023),(1052,188022797295638),(1054,423386195876323335),(1055,4021741525127057809414),(1057,1387141674270367769),(1058,3383639),(1059,3383607),(1062,3416445),(1065,26297162157928486757777430),(1069,11363487112520941248532),(1071,391851654179627039),(1072,3383679),(1076,5838921759),(1077,8120573999),(1078,1116981226327506974),(1081,6530611309143046676533),(1083,3210026235790281318425),(1084,3416405),(1085,47832916811798),(1086,11806208975237504294929),(1087,134702926586022),(1088,210013029670967),(1089,1540282755445891091),(1091,544971293200875552),(1093,391848904930623519),(1095,188022327271455),(1098,1540287703248683030),(1099,544965795038658580),(1100,1441187618577842208),(1103,1387138925356941332),(1104,972885831676248197),(1106,3911061060685136248876),(1109,1153027619224346784),(1114,3416373),(1119,11437373174605322559513),(1120,10805780510),(1121,1099005318041018564),(1122,544971293066657824),(1126,1878038432035807252),(1129,1071980420332527792),(1132,2398346975799809458208),(1135,1396151622304153638),(1136,74357461301979076927676551),(1137,74357940935341591244529842),(1144,25502916716),(1147,1396149973036736550),(1156,1153058410179903542),(1159,9445602264932790042685),(1160,188022797295686),(1162,711652309847171095),(1163,125358687707222),(1164,9445602257235269116061),(1165,140754200477925),(1166,1153058408838643864),(1170,9445602263833211363488),(1171,8191322758108935544991),(1172,4503148070659668846165739286274198),(1188,1441187617906565137),(1189,2398324448454548594696),(1190,113260906135695),(1191,1107986124788383891),(1194,15302656121),(1195,68009604521225754697244822),(1196,2629913),(1197,19647332181193240051105812),(1199,117661570228358),(1200,1396146124611698710),(1203,19647258394216945212899336),(1205,9076870067985174937806),(1206,62870636653085369849487502),(1210,63475173286816934754680979),(1211,8523260544995784310824),(1215,113260906021007),(1216,11806208974137992618001),(1217,26297162157932335384018966),(1220,26296424243129542303227924),(1224,210012559908895),(1225,75262384563062547856744601),(1235,9150553435095270719608),(1237,74357239909522245437104278),(1238,77379554359460933263442077),(1240,391848904460853265),(1241,972869339471618183),(1242,8302007697010741919892),(1244,77378373722804218773110941),(1247,9445746396066469306528),(1249,136905708314840),(1252,125358687854678),(1253,1107986125592977431),(1258,77378373745326065200660625),(1259,9445746396065931976861),(1262,6936818032816711508116),(1266,1040457422433992870),(1268,1040432131183132807),(1271,549700692145365843257385468049),(1276,7932955736241568268438),(1277,767611684168060962188527058950),(1279,6936718953624775065733),(1281,614073573487179781710100971585),(1283,85772108734599),(1291,1396163717401862163),(1292,1396149973036507155),(1294,74357461126311749398634631),(1295,119996218070693340481052697),(1298,69823657410009289765150852),(1304,25502244924),(1305,9445602263833278414911),(1310,175926223003680),(1312,16711950489),(1313,7932955736241568268447),(1316,4095636594410358423596),(1317,127008761110703),(1320,423374103261970464),(1321,19647332235236435579551764),(1322,1445673074249859080),(1323,9150553435095270621214),(1324,1445738495661514760),(1325,633883637795466583818462560413),(1327,8523395679381877997718),(1328,2398346975800010866710),(1331,7674633752569565028492),(1334,3456759802610970293228846808983953707041439748),(1337,208914457567285),(1338,16711876801),(1340,549707643026093256057979797638),(1341,495449840583925815),(1342,1711543784623816749),(1348,1153045214564819104),(1353,32040039493011133302161452),(1354,972865490711117959),(1356,1099008066954502308),(1367,12953329817),(1368,1387141674270367764),(1375,1261043631469543441),(1379,3911061060685471866924),(1381,1040435979809603750),(1383,6247244624789531714142148633968646),(1385,9150292209824074612856),(1386,252559716987521837668862312452),(1387,136905574064343),(1388,3210048754887929675801),(1392,1878054926186635317),(1393,15237433991081979469849),(1394,274853519207743932435632537604),(1405,1099004218327728277),(1408,9445746381771072995481),(1414,140754200338615),(1419,999917878961954963),(1422,1067448230181314708),(1423,855784545655709831),(1428,11437373172956055117849),(1429,1540278906819698713),(1434,1108016365720846471),(1437,10330316306611035054088),(1439,1261037034399776776),(1441,3468379712770348843016),(1442,11363649245956354154516),(1443,11363505130768278126597),(1453,32040297805993102333558828),(1461,1013398437381013534),(1462,860288145685758111),(1463,1396220891536728102),(1476,1008906932516479108),(1477,1842008533156143110),(1478,841831266273895720851660283910),(1483,1013416031312691357),(1484,1720550983878541359),(1490,9150409306713055330424),(1491,8707800064226497896581),(1494,391858251920302105),(1500,1116971880478351369),(1501,9150301217023463555192),(1502,1108012517094187174),(1504,9150598493085333971064),(1505,136905708314817),(1511,9445746381770133381279),(1519,77379554359468629844836509),(1523,9076784491345179041942),(1527,77380403053825501271679096),(1528,1261029338288168967),(1530,1121521666641133592),(1531,69822218365786218780942486),(1532,9445602257235134111805),(1533,117661570228367),(1536,1391626030229389320),(1539,9150648017835143397476),(1541,18135842811238431282331656),(1542,136354877866025),(1544,126456723087424),(1546,127001042673703),(1548,15436873769),(1549,549700692145365843807275499662),(1551,1040432130780553366),(1553,1878109350535798804),(1554,74959046177398833338679416),(1555,126456051449897),(1556,125354526957592),(1557,126454038077464),(1559,1261043631469527057),(1560,136354743648359),(1561,614083547383473059176660385912),(1563,15436906720),(1564,15436906652),(1565,126459138850857),(1568,15302656103),(1576,15436906617),(1581,125354527105048),(1591,1387141674538803220),(1593,125357211459648),(1594,1040457421293019302),(1595,1441187618040913952),(1600,1396146124611698719),(1601,25637544159),(1605,77380034145971123476807814),(1608,9076897086833354563739),(1610,9076897086833086054555),(1612,1153027618351866013),(1614,118209782268051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbcc143823b0071 0x1e2c09083250616 0x264a0adc34f0b52 0xe5c06841678452) (w 0x20743fb815b04a3 0x1f5405e87e7027e 0x1e2c15d815102ce 0xe4039813282b7)) (q (w 0x56c2d4834f03be 0x1fdc439824485b7 0x2f43f3800d1036 0xd1a16dc2db02b6) (w 0x56c16d87d516da 0xaec08c878b02a2 0x56e10b8c4082a3 0x1e2c3ea834716da))) (q (q (w 0xe216dc00d1036 0x6e40b98175013e 0xe2c0684039836a 0x211448884b30072) (w 0xc6c3a188c10c7a 0x1e2c3fb837305fe 0x1f9c2d4813f103a 0x3440d83f9017a)) (q (w 0x86c6204039832a 0x3440d815b0072 0x54410182bb0232 0xb6c0ad81668073) (w 0xaec0a880390faa 0x464006881b0f16 0x206c10e8c408073 0x101a04fc039001a)))) (q (q (q (w 0x11ac006881b07f2 0xa840b3813281a3 0x1f9c3c580d10ec2 0x27c01c8079017a) (w 0x2c03c809f02d2 0x206c290800d0072 0xe609e800b801a 0x4ca04fc21b0959)) (q (w 0x45435e81a3043a 0x90c0058821023e 0x1d8205ec0391036 0x16ac133882d050a) (w 0x34640d82430fee 0x46c1c5887b0ec1 0xc241a6834901de 0xe440d82430b4a))) (q (q (w 0x1b0c0e9803e8233 0x206c121878b017a 0xe408c80d10fce 0x253a05ec00b1042) (w 0x1cc03c80ad022a 0x206c2d28243017a 0x2c41085290072 0xdbc50b8ace817b)) (q (w 0x2772068c2ff073e 0xa1c1b487431182 0x18dc32a82ab1732 0x1aec20c82fd060a) (w 0x1f9c1cb8a7d0242 0x20743c587f700fe 0x1b3c33188690ec2 0x206c27084e3109a))))) (q (q (q (q (w 0x11ac2d786c70072 0x16ac362884510c2 0x2c41080bd0faa 0x2b840688b5a8233) (w 0x464003826f008e 0x1fdc271846b0b5e 0x17ac3278039103a 0x218442286c70d9e)) (q (w 0x2f43ea85ab0d8a 0x20844aa800b1042 0x90c01f400b8016 0xa4013889e8073) (w 0xa61b78c6e804f 0x4ca023c24318e9 0x61412240bd82ae 0x300419040d18692))) (q (q (w 0x11fc11480fe8233 0x77420a40ff865a 0x48611d804d050e 0x2b209ec23d1779) (w 0x4600880170036 0xf4a00bc21b09e5 0x79c544401b83da 0x55e0f38a5a82a3)) (q (w 0x42090c1210489 0xe640d9415b88b6 0x26fc087801082cf 0x322a087c1ed09b2) (w 0x13842aa823d00aa 0x10c202ac1f102ae 0x11fc2aa813d09c2 0x68e0f883b507a6)))) (q (q (q (w 0x1e34287804f007d 0x19ac2c28555047a 0xf441e981a308fe 0x1e400e404f83e2) (w 0x68e188801d80e6 0x4c612081310595 0x1aaa0dac00b1019 0x2b2101c2110c3a)) (q (w 0x48420a823b80f2 0x3942f185ff0426 0xa1610d837f03be 0x42101c20303ed) (w 0xc142fa42a1813a 0x18ec30385f302da 0x61c33f416d85b2 0x78420442bb8052))) (q (q (w 0x3c00a80ac85b7 0x17c20a400f8032 0x4cc02d8168802b 0xf440f48bde8033) (w 0x1014164405b83ce 0xb7e4a6850d0a22 0x2f2173c1b50e45 0xd84121812303fe)) (q (w 0x1ac59d41ff89c2 0xc2c19242e98df2 0xdfc09e8afb050e 0x3c27080cf0436) (w 0xbd6185831e85d7 0x73404481d50165 0x84c11e803e8167 0x1c4096805c807f)))))) (q (q (q (q (q (w 0xcba02ec405047e 0x238a0eac0e913fe 0x61c2e1423f8616 0xbee50f863085ef) (w 0x972180c21b0495 0xbb44b0425d8116 0x2ae0558926862f 0x90c12a8c9d0039)) (q (w 0x2a415080b084ab 0x117c00842a1839a 0xa8610080a90542 0x7fa18cc12f0e1d) (w 0x1d5c3fc87650b46 0x132460d431b8a3a 0x4bc22f809d09da 0x7da18fc00f039a))) (q (q (w 0x48c18c41f7968a 0xc8e0e682a08633 0x13ca12ac00f04a9 0x7642a282170552) (w 0xa1c187834a8553 0xc1a187c00f16da 0x874125430786e6 0xbc407681ca8657)) (q (w 0x299c21c843307da 0x442a184650116 0x2602076c31f039a 0xcc6149832d92b2) (w 0x1d841108a550301 0xcb619685ba8687 0x18a1a4c51b02d5 0x1194045854314ce)))) (q (q (q (w 0x4c14b4063839a 0x249a009c59f001a 0x11bc263817702ce 0x734097801301da) (w 0x1f543818343001a 0xdcc1dd8349065a 0x14ac006881b103a 0x1c8c293881900da)) (q (w 0x22c0d7834a8027 0x4406d831108ca 0x4bc2cf800d01da 0x195a076c31f039a) (w 0x73423784c70156 0x24418740ab801e 0x22c03b8a6707e2 0x4415080ed08ca))) (q (q (w 0x8040e6831f0156 0x246097859f001a 0x65c055c3eb0405 0x146446680ed8cc2) (w 0x17f430088b5109a 0x37c03582931816 0xdcc1dd80910e06 0x1c8c295800d1036)) (q (w 0xe5c0b2863c8123 0x65404887d50a6a 0x14ac3fb881d08f2 0x23345a385e08123) (w 0x3dc0788659116a 0x60452984b90cba 0x884105839d006a 0x1fdc1b980910ec2))))) (q (q (q (q (w 0x4e00987230a56 0x3440d82e31881 0x11d429a40138026 0x1bac37285eb15c2) (w 0x4e1b58012806b 0x4e009836b0e85 0x26409a82230101 0x13b417880890a8a)) (q (w 0x1c2c3ef84670cae 0x149c198882902d6 0x20c441084c303a2 0x3c00983730e5a) (w 0x1ab442d81f68123 0x197431988b5109a 0x1dac34181810972 0x35c40488310122))) (q (q (w 0x24600983730e5a 0x2cc04380710159 0x3c18f865701b6 0x137401a815881b7) (w 0x36a01ac16b072e 0x36e0e884c308ce 0x2134140864701d9 0x302c2fe8601116a)) (q (w 0x1c2c5dc81c50526 0x1f7a06fc37301ae 0x11e441780db006a 0x37c0ca88091062) (w 0x4c39680911042 0x172c21e8458806b 0xa0433486e50826 0xfa460340db86e6)))) (q (q (q (w 0x15ac2a580db07ce 0x290c0c7838b054a 0x2b41f9831102e6 0x22452f822700be) (w 0x195c12180b3010e 0x130c4048831025e 0x1741008467014e 0x20840e880df006a)) (q (w 0x3c04880130e5a 0x191c3728158806b 0xd43ef816b072e 0x20244188479032a) (w 0xd600983730e5a 0xc841488647037d 0x60425c865d116a 0xd43b586830416))) (q (q (w 0xdcc39680d71012 0x200c18140358026 0x3c0f0849b0f02 0x1c2c0e18a5080bb) (w 0x2461668306810f 0x22c04880491865 0xe7408b80870ed6 0x12cc10a80e308c2)) (q (w 0x7841b9805d0ed6 0x8cc08540918936 0x16432d87df108e 0x1c2c1ce846f10fa) (w 0x116c23084670db2 0x1743b5809109a6 0x972048c49b03c2 0x8541ce808700f6))))))) (q (q (q (q (q (q (w 0xdcc3b581e10966 0x11425c883e80f7 0x236404b86d714a2 0x1643ef82ff0bca) (w 0x1c2c1ce846f0386 0x116c23084670db2 0xdcc048807b09a6 0x1dac0f0849b1012)) (q (w 0x4c410803500ba 0x1160f5828a806b 0x4e00980350e99 0x4c3f38bc3186d) (w 0xd1a01ac59f001a 0xddc10240598452 0xd601a882080bb 0x53203dc00f1931))) (q (q (w 0x2382043c45305da 0x3c5cb40918b46 0x9ac48c876a81b7 0x82438580db0fbe) (w 0xd42ea872d0e9a 0x3c00987f103e2 0x36c2ad87de81bf 0x12cc261876b0e9a)) (q (w 0x4c3f8872d01be 0x2e5c3ef40df806a 0x175403d876b0376 0x37c3a6800f0e5a) (w 0x37e01a80130fe2 0x3c4dc81d3074d 0xd41b580de81db 0x3c603c811681bf)))) (q (q (q (w 0x3de24d85d5021d 0x4c3f880df1042 0x4c52080348027 0x9041a6401381be) (w 0xdbc1bb8630806b 0x43e007828681bf 0x24620a6c00f0751 0x3c1c24167801e)) (q (w 0x606007847e82d7 0x4ea0c7c00f06f5 0x3c4ea413b801e 0x6ee00782ee835f) (w 0x109a0dfc00f1359 0x3c1d341c3801e 0x7de0078b6c83d7 0x2fda101c00f1251))) (q (q (w 0x3c4f74205801e 0x88e0078a248417 0xc0a0c2c00f0309 0x3c1d74233801e) (w 0x9ae00782e084bb 0x152140c00f0509 0x3c02d4055801e 0x55e007815680b7)) (q (w 0x97a027c00f009d 0x3c090425f801e 0x3fe00780fe8243 0x15b2007c00f01a1) (w 0xa9402480af0592 0xf441d681eb0546 0x175423381ef035e 0x1ee2ea807a8093))))) (q (q (q (q (w 0x13d2068c08d0ed5 0x15fc2c788a1043a 0x10040608b17015a 0x126c09185a70982) (w 0x74c0a683cc8183 0x16a0d7c167039e 0x1082076c1e701da 0x85c20a84f30866)) (q (w 0x74e13a81d90a8a 0x7ae12285c10829 0x42a0f7c2c10e49 0x2f0422b410b8a42) (w 0x1384121850c843b 0x17540f88bf8850b 0x21b40478b291086 0x1f7432686431042))) (q (q (w 0x35c3f888310fbe 0xa1e00988170e5a 0x17ec42287851071 0x21b42ea80530c96) (w 0x205c14383ad1042 0x1cb400981950fe2 0x73c0c783ca850f 0x5d422881c68517)) (q (w 0x73c1d682f90376 0x175429080528377 0x654417882110da 0xa1c08087df075a) (w 0x4c3f888170e5a 0x1d340dd8156839f 0x138452588210baa 0x169401b85271052)))) (q (q (q (w 0x4043ef83ad039e 0x4c40b828701de 0x55a01bc7f10e5a 0x1daa0abc5d5100a) (w 0x205c1fc803710be 0x12ac3ef41bb8026 0x1fc4410882f0376 0x9b415c81708377)) (q (w 0x41430486b30aa2 0x1bac03388830b9a 0x193c2fd860d0d1a 0xd6c1fa8ae30c9a) (w 0x12dc07d885f0746 0x1f40258a1c820b 0xe402482450062 0x4143ef85a50486))) (q (q (w 0x205c0f881bb09f6 0xdc3b5872d0026 0x412018c7f11042 0xdc3b587df0a42) (w 0xc43968013102e 0xc41c387f08063 0xecc02c40318e9a 0x1f7c0808096806f)) (q (w 0xc43968013102e 0x196414686368073 0x1cb2025c3c30093 0x2e6402540598c56) (w 0x218433085c3147a 0x17f42fd8601109a 0x20c440484b500b2 0xc41b98013102e)))))) (q (q (q (q (q (w 0xb945d282028097 0x2ee404284670166 0x1cb401c804b00be 0x20843a681d10966) (w 0x3340d2816c8073 0x262415888b5109a 0xe5c53081f30c92 0xdcc17f8101117e)) (q (w 0x41606b872c80b3 0x19641488b990c6d 0x19fc43086610052 0x17f42fd8601116a) (w 0x4661b9814b0232 0x4c0b6c4a509a5 0x119c3a681d10966 0xe40e2870b1042))) (q (q (w 0x137a01cc0310e5a 0xe40b8c76b0136 0xc41b98013102e 0x5dc5d386d88073) (w 0x20458e818b0066 0x22404e813504c6 0x6a4040c2f112da 0x41408c80ef0416)) (q (w 0x1c2c233810b0fbe 0x1d340e8804b038a 0x205c4188809096a 0x1b425988210026) (w 0x5c401880390e5a 0xc41b98013102e 0x65c32281868073 0x180445a867f0cc2)))) (q (q (q (w 0x35c1b9814f0bfa 0x20f4528839b0722 0xdcc41888090097 0x205c018872d0072) (w 0x9fc042409d8026 0x5b2082c125174a 0xa44055410b83a2 0x19fc46686470642)) (q (w 0x2ae1b988b5109a 0x16bc08cc1b10b89 0x1a1c3728b99106a 0x32c05541258cba) (w 0x6b40c5846b024a 0x42c5e0808b015e 0x71438584670402 0x4c40b8809013a))) (q (q (w 0xe401883730e5a 0x5c4410874d03a2 0xc41b98013102e 0x12e1b9804a813b) (w 0xc8415b82070575 0x17ec45a886100ba 0x20202ec3730bfa 0x93a040c46703a2)) (q (w 0x307c1a38bc10916 0x6a404081f70416 0x52a040c46703a2 0x20407780d700ba) (w 0x1d3402581c50e16 0x10418a876b0fbe 0x4c40b88311012 0xe41b988210e5a))))) (q (q (q (q (w 0x82a025c031013a 0xc8c0598105097e 0xc543b587df0e9a 0xdcc00988170082) (w 0x1b402f80390062 0x1cb40258bb908ce 0x90c10240319042 0x11b40b785de8073)) (q (w 0x9cc31a860b0012 0x6bc0f4818e8013 0xeb4068404b82ce 0xd340d180bc80bb) (w 0x3092040c5a50486 0x12c207407580ea 0x205c3f885d50e9a 0x2eea025c8210026))) (q (q (w 0x2024128409d80f2 0xc409f88171062 0x12e3ef804b0026 0x7b42ea805d00a5) (w 0x12c19988210062 0x92c10b8c3080a7 0x9041a381f703b2 0x23043a6815f15a6)) (q (w 0x14c3f884070ed6 0x20441783f908d6 0x4c40b80310096 0x1fc4018804b1406) (w 0x4c40b846b00a6 0x7dc34c8c3080bb 0x161c2bf858f0696 0x1d340b98ad30192)))) (q (q (q (w 0x1fc4203876b1182 0xc44039846b00a6 0x454040882f07f2 0xc4025805d003a) (w 0x1fc200ec013102e 0x2024207825100f6 0x1d34018813f1062 0x4c40b87df1042)) (q (w 0xbf40fa80c48097 0x32c56989e90ce6 0x11ac01888311012 0x20bc009881706e6) (w 0x23424487f080a7 0xccc01888311012 0x17600988170096 0x4d203dcc0d0039))) (q (q (w 0x82c03a808905e2 0x64a03ac11b01ba 0x15ac4ab8299030a 0x138c16e854500a6) (w 0x1d3406d87f103c2 0xc408d85a509f6 0x116c21d841b0096 0x80c03d85531042)) (q (w 0x78403d84e11496 0xc408d88210e9a 0x1b8c2e340538096 0x25fc63a408d877a) (w 0x2341c581b917f6 0x1384029896b0a96 0x16941b985271052 0x1dac08d82d700f6)))))))) (q (q (q (q (q (q (q (w 0x78440b870b1362 0x1d3406d87f10026 0x12c0188821003a 0x1b9442682f680a7) (w 0x2342e2839b0722 0x25ac087854b0512 0x149c41484e11496 0xdcc25984c5038e)) (q (w 0x46c16b807b0b4a 0x205c38589b10ed6 0x36c3f8801303c2 0xc4410801d0e9a) (w 0x13b200ec0530096 0x2b4c32981cb035a 0x1d45e0808b00de 0x12c06d805d0ed6))) (q (q (w 0x119c018874d03c2 0x1c8200ec821003a 0x174c02d403184f2 0x7400985b48097) (w 0x25c0e2805880a7 0x16608083730082 0x2f3c09d827503d5 0x18f4423835b0ebe)) (q (w 0x174400683331086 0x29d409f84a303e2 0x16e009801d0fca 0x16c1b483c507a5) (w 0x1f940f885d10fa6 0x245a02dc01d0026 0x20443f2805b04e2 0x16e00e8013001a)))) (q (q (q (w 0x8041048c830add 0x1b94149870108ce 0x35c05587410bfa 0x4c02d880d0b9e) (w 0x1f8a029c053003a 0x16e4c483450716 0x16c1b487b307a5 0x1ce202dc0d70f06)) (q (w 0x29d4251802d0096 0x7402d8013027e 0x30e2016c05303e2 0x3401680ed04e2) (w 0x4c09f8a750946 0x8d4004402d803a 0x1a1c1f5836f06ee 0x22541ee853710a6))) (q (q (w 0xff408080d707f2 0x1fac3f0846b05fe 0x1f343f6801d001a 0x14c3e6878300a6) (w 0x246c3ba4009805a 0xb43f580090b42 0x1f9a004c01d001a 0x7400485cf0ba2)) (q (w 0x1f5440e80588013 0x12e029802d8012 0xa7202cc37310ed 0x1a1c372814f0b5e) (w 0x35c23580ab0bfa 0x12cc30786f880b7 0x2ac02d8125038a 0x1643ec87db0eae))))) (q (q (q (q (w 0x11ac00e800d0082 0x24029837301ae 0x522020c04b0126 0x19742fe83bf1396) (w 0xdcc06b80ab0097 0x16842d985810012 0x14202cc01d0082 0x12cc104405181f6)) (q (w 0x1d1c383812500b7 0x183c382405d8ffe 0x20d4259851900a2 0x2ac343805d112a) (w 0xdcc06b846b001a 0x14c0e285a11236 0x240208059123a 0x106009801d027e))) (q (q (w 0x14c02085cf0059 0x1604025402d803a 0x128c06b80ab0b6e 0x1042e7813f0026) (w 0xdcc00e802d0b42 0x1164209404b8012 0x22542d783e90286 0x19a434386e51032)) (q (w 0x11ac06b80ab092a 0x71402983f90946 0x20743fb800d1036 0x12c009802d027e) (w 0x2400e80410b9e 0x20ac04787d88013 0x2400e800d00a6 0x1faa016c0090a42)))) (q (q (q (w 0x740068c3b04e2 0x24290802d0012 0x18c4eb8010805b 0x1c1c2e7815508ce) (w 0x206c61d87470eca 0x11ac5d6801d001a 0x35c0168373065a 0x24290800900a6)) (q (w 0x240068c2a8013 0x41c19f402d803a 0x245417f83a3111e 0x9c409d87190e1e) (w 0xfe42e7846b03a6 0x7c4018800d0e4e 0x4c1738a410e36 0x1c9c6148009003a))) (q (q (w 0x3400982e71482 0x942020c009003a 0xb9c52087290342 0x240188041003a) (w 0x2c3438c40418026 0xb9c52085cf0082 0x30a400e80130012 0xb9c0068a410e4e)) (q (w 0xb400e80130012 0x24173801d1482 0x1d2c18b40098026 0x4e19980930c62) (w 0x2200ec5a50509 0xddc009402d8a3a 0x180c3278ab109f2 0x14a400440138bd6)))))) (q (q (q (q (q (w 0x12e06b80aa8083 0x89c1b0859106b9 0x90c0f88139048a 0x14e033844080a3) (w 0x67202cc5230011 0x4f4087854306ce 0x1384154838b028e 0x7c40c88f70446)) (q (w 0x13e400980590e96 0x129c06b825b0052 0x1d0c3f387610b46 0xd6c137881d101a) (w 0x1b142d480070682 0x1b3c2f586030c9e 0x242d586c710f2 0x4e3ea881b0126))) (q (q (w 0xe41448523030d 0xe445398761025e 0x1f9c416839d0736 0x1fdc40d880d00a2) (w 0x16ac363884d0026 0x4e00485290012 0x1661e7874b16dd 0x35c12d802909f2)) (q (w 0x2dac02ec5d503e2 0x17ac30187470fd6 0x1b3c327835b000e 0x242d586c504de) (w 0x974154814c80c7 0xda402c406780aa 0x7c43d9802909f2 0x1cec2af88430baa)))) (q (q (q (w 0xd6c00385eb0c06 0x1b1413786cf0c9e 0x17202cc0090b56 0x193c00385eb0c06) (w 0x16ac362826f0d9e 0x24453c405d8012 0x43c053846902ea 0xaa407a81c908ee)) (q (w 0x7c0118027027a 0x10c18984e106d2 0x1d643f480d71086 0x1645b5805d0176) (w 0x168c29180250c26 0x17ac36388790c06 0x1b3c327835b000e 0xd0403186c504de))) (q (q (w 0x7e00980090b56 0x24011c1030fc9 0x7c43d98a32804f 0x1d2412d81ab0baa) (w 0x9c00f85310fde 0x1b3c327834106b6 0x242d586c7109a 0x19c3fe401f8026)) (q (w 0x243e685d50e72 0x1b1c02587570fb2 0x55a021c0090b56 0x1662ea856f0b7a) (w 0x1ce402c846705d1 0x1b3c30181f101ae 0x1f3202cc0090b56 0x1f64021805904ce))))) (q (q (q (q (w 0x242d58093003e 0x1443a3401f8026 0x308c279404381b6 0xaa410b854506d2) (w 0x1db43ac803918e6 0xccc00485ab0d8e 0x1384115405981ae 0x7f4058808905be)) (q (w 0x8040f28085026a 0x17c03586fb08ce 0xccc4bb803b0b4e 0x6640cd85c88077) (w 0x65401d8b3f029e 0x1fac06b873b00b2 0x1b3c30180270086 0x242d586c510c2))) (q (q (w 0x1b1a009c01f0026 0x7e00485ab0096 0x4e00485290026 0x207402984b5158d) (w 0x193c00381011652 0x16ac36286cf0c06 0x24c00987d50012 0x3ec25b8052804f)) (q (w 0x16ac36786030d8a 0x1c563403b8012 0x7c448740438012 0x10c3f78a310baa) (w 0x2b5425a8bf1037a 0x3344b080530716 0x404594826f01a6 0x1b3c301864f0172)))) (q (q (q (w 0x16ac36286c7109a 0x54c2e440438012 0x1a5401483a50356 0x1b1c42686cf0bd6) (w 0x242d586c510c2 0x9c021828e8097 0x4c23c80090126 0xaac1458742804f)) (q (w 0x35c0254043875a 0x7c419987610086 0xea021c81d0fce 0x1b144228b2b07b6) (w 0x10c01dc0090b56 0x1cba021c0270026 0x1d1c1218245179e 0x44c2ea81f101b6))) (q (q (w 0x242d480270086 0x14a4009803b08f2 0x14a400f40138012 0x56a009c0090026) (w 0x1474009401f88c2 0x320408840138012 0xc00089fb0e96 0x17e430e86250422)) (q (w 0x2ac4014826f01be 0x1b3c362864f0bd6 0x2439485ab112e 0x6009871905fe) (w 0x1c6c02880090a46 0xe00987270e42 0x1c6400180070011 0x1c84393871b00a2))))))) (q (q (q (q (q (q (w 0xc644fc40038026 0x9ec18e839d05fa 0x240d08373105a 0x412186cf0bd6) (w 0x2400185230b56 0x600987270e42 0x1b1c2f5884d0d29 0x2400085ab0d9e)) (q (w 0x17241a981528003 0xaa41c5810f0356 0x14ac0c785d500aa 0x1b14430826f0abe) (w 0x14438c80010b56 0x1c9c2d184e1027a 0x316c00980090e42 0x1c009871b0012))) (q (q (w 0x1c9c38d80510e32 0x600980090e42 0xe1b8812702f5 0x9e38783190071) (w 0xe6c1c8818714e5 0x213429181a1105a 0x2400085ab0d8e 0x99c01340298026)) (q (w 0xa414480030e32 0x16ac36786630bd6 0x68400487210002 0x1c8a000c0130e4e) (w 0x240008013000a 0x2429480090a3a 0x70463b82fa8003 0x4e0f888d28007)))) (q (q (q (w 0x400482551391 0x257a013c00918a2 0x7fc2268081023e 0x42d2801d008e) (w 0x1d941ce83d6803b 0x441308c110466 0x169c02285b10e0e 0x2044091849b0182)) (q (w 0x24013801d1036 0xd042d5401d8002 0x31ca014c023004f 0x4fc0d080f7004e) (w 0x7400487fd0002 0x244aa80091392 0x4fc0d080268073 0x1f4a013c0090002))) (q (q (w 0x68400481b50052 0xa600e8001027e 0x20b41ce81c30635 0x409f81a10b56) (w 0xee400d403b8012 0x70c0f885d51602 0x401d87cd0037 0x9425c86b08077)) (q (w 0x9bc1d188370b8e 0x1b143ac85eb10c2 0x16ac00381c30d9e 0x4f400d80270fda) (w 0xec00080090b46 0x168c27084e3027a 0x28c3a588f68037 0xf2c087838b06a6))))) (q (q (q (q (w 0x1d0c557818f0552 0x193c13787e703e2 0x4f436786c50682 0x20743ea85ab000e) (w 0x409f81a10036 0xa42d1803909c2 0x1faa003c01d0012 0x6842d5834101ee)) (q (w 0x1f640048001027e 0x74003881b1022 0x4002800a800f 0x6c2000c009000e) (w 0xb40004007856a 0xd2c11483b68003 0xc442388c9d02f2 0x10400040098b4e))) (q (q (w 0x362005c23f0003 0x32c052401b8002 0x17c11687890676 0xdfc0f88415048a) (w 0x7600081010436 0x17c5dc82010601 0x61434240258002 0x9e12082450266)) (q (w 0x5ac1be82130241 0x3461340298002 0x2b403c8168805b 0xee21f83268073) (w 0x410d837f03c6 0x10e2b284148083 0x116000837d05e9 0x2b407480330311)))) (q (q (q (w 0x11412f8121082a 0x410d837f088e 0x17442cf891c808f 0xea025c0010ca2) (w 0x410d800106fe 0x14e00082bc8077 0xc9202ac0010619 0x410f40598002)) (q (w 0x18e000832880bb 0xc9a033c001065d 0x4179406b8002 0x1d6000834e80df) (w 0xc2203dc00106fd 0x418540818002 0x236000820e8117 0xab2047c0010449))) (q (q (w 0x41c140918002 0x28e000816a812f 0xe4a052c0010301 0x421540ab8002) (w 0x2c6000842e815f 0x1232059c001088d 0x40d340b98002 0x2f600081908177)) (q (w 0x1392060c0010921 0x427340c58002 0x33600085028193 0x15a2068c0010a11) (w 0x42cc40d38002 0x36600085f681af 0x30a06dc0010c51 0x405f40c38002)))))) (q (q (q (q (q (w 0x37e0008238817f 0x91a076c0010595 0x432840f58002 0x33e00080ce81ef) (w 0x392070c00101c1 0x40f140e58002 0x3a600080e881f7 0x17fa081c00104d5)) (q (w 0x416241058002 0x42e0008258820f 0x1fa088c0010435 0x410c407f8002) (w 0x860008020822b 0x77a08dc00103b9 0x4140411f8002 0x48e00083368243))) (q (q (w 0x39a04fc001013d 0x416d40e78002 0x13e000804e824b 0x4c200bc001002d) (w 0x407f41278002 0x4c6000829481ff 0x75209ac00105d5 0x163c4d540018002)) (q (w 0x126c4d980d915f6 0x1cc09980570032 0x44403d811f0072 0x1643a18a4106a2) (w 0x1cc20a825f0116 0x1ec090811f0072 0xb1a00cc11109f6 0x64391807b15ae)))) (q (q (q (w 0x173c06c891a8073 0x1c84002872d00af 0x44400c87230072 0xaac08740198a42) (w 0x4452480398016 0x37c29e8543102a 0x220453e854b0886 0x198c42688610356)) (q (w 0xe5c36786c70d8a 0x168c41087e70b56 0x1384067807f0626 0x206c39182e7001a) (w 0x1d1a099c01900f6 0x44409080d9026a 0x88c04784368273 0x126c08e84c317ce))) (q (q (w 0x4e208ec5a30626 0x4d209cc0190a52 0x325209ac5a30a52 0x40c680ad018e) (w 0x101408780a30116 0x138403d89e5177a 0x582000c5a3019e 0x22e2d180ad022e)) (q (w 0x8544df856309a5 0x23c0718a99086e 0x78408e849b00f6 0x3252047c10d0626) (w 0x22c03780bd08e2 0x1d340f080e5011e 0x126c41784e10b46 0xd42037c07b021a))))) (q (q (q (q (w 0x2b2045ca410242 0x161c0728bbb12ea 0x100c22a408f8b12 0x28626285530142) (w 0x57c2aa824906a9 0x64c5dd808f0146 0x150c46184350186 0x20bc270807b03ae)) (q (w 0x11ec07281e11482 0x23a05ec5830b0e 0x162405e80a10262 0x632047ca41105e) (w 0x155408780a31922 0x33c270807b12d6 0x6e40778982817b 0x113c116824d057e))) (q (q (w 0xb74050850d07e6 0x23c05e8553098a 0x11ac0f080e5081e 0x20bc045839709c2) (w 0xc41a8806f1482 0x4cc520801900de 0x4e452087f10272 0x2292037c13300fe)) (q (w 0x110c40a80110072 0x29f4440853d0a86 0x198c426886101be 0x1b3c36386c50a96) (w 0x1ec1cb85ab0356 0xc4c06784e10126 0x249412640398b46 0x1c82045c50d166a)))) (q (q (q (w 0x343968005026a 0x4cc00c806f0e4e 0x220408487c88033 0x218440e80930536) (w 0x6423c85ab0d8a 0x23e020874280df 0x1be03787e70a3e 0x7427f87c90fcd)) (q (w 0x1bc406851f07fe 0x218436786030c9e 0x1be00c85ab0d8a 0xe43f38529011d) (w 0xe6037881b103a 0x60c3f385290039 0x1bc40d8039101a 0x1b3c362864f0c06))) (q (q (w 0x12200ec0190b56 0x1b5c02f89670972 0xaac07c813714a2 0x28c3b0822102d2) (w 0x4fc04980470052 0xda41cb8111103a 0x1f9c006803b0e86 0x206c290859f01ee)) (q (w 0x6400e8821001a 0x8b41fc8ad88053 0x11412f8397048a 0x3440d807b0222) (w 0x3440d87430a42 0xe402587e68073 0x744108029101a 0x56200ec019027e))))))))) (q (q (q (q (q (q (q (w 0x198c430853104a6 0x16ac36786c50356 0x29f2014c3970126 0xb643728039909a) (w 0x95c04a83bd02b2 0x18cc20c863b0cee 0xe5c2a7854d0c5e 0x176411a84ca8077)) (q (w 0x1161cb80f90382 0x2bec29e88f100cd 0x1ec2c2858909e2 0x2d430286a88093) (w 0x20542a4804b8a82 0xaa033c84d06da 0x18741f58083011a 0x18c453685ef185e))) (q (q (w 0xcd40338635046e 0xae11a83971432 0xce40a58305046d 0x138c11680250056) (w 0x2e32012c831072e 0x15d428383f70816 0xcf446f80fd0ae6 0x1a8c53e8045004a)) (q (w 0x193c3018879109a 0x1bac37286e70dd2 0x20c4049803b0b8e 0x6423c8029072e) (w 0x1762012c01d021a 0x21842e381590a02 0x24c012865b108e 0x11e40148831072e)))) (q (q (q (w 0x9600e810d0032 0x205419c804b06ad 0x75a015c30506da 0x2a6408785430016) (w 0x33c18985a3027a 0x44403d882f09c2 0x6401280290077 0x9600e810d08f2)) (q (w 0x1014022c0e90159 0x92000c9e50002 0x1484012404b8a52 0x229425c85ec80cf) (w 0x8bc16985fb00df 0x252c239820d026e 0xe4030408381f2 0x56437586e50cc6))) (q (q (w 0x5fa01cc3970106 0x2b41f38b350ab2 0xbf42ba80c108ee 0x8b419e88df0282) (w 0x4307864f10f2 0x2cc38586eb0dca 0x26c0e281590986 0x1ec01c81bd0382)) (q (w 0x20c41cb84790126 0x4fc3a685a309c2 0x19c417810d00da 0x74012810d0096) (w 0x1401440018032 0x15a012c019003a 0xac54940298222 0x196c36a864f14fa))))) (q (q (q (q (w 0xabc3478689046a 0xe5c1fc889515b2 0xc54434846b0202 0xcc11e832a8057) (w 0x4141f7825f021e 0x2a640858afb0a86 0xac41784e1019e 0xa441888170e9a)) (q (w 0x24c03d84e30222 0x6400e8001004a 0x119c0fc821c8067 0x1b8418a870b0966) (w 0x12943a681010cea 0xe61cb813f102e 0xc543a3805b0e0d 0x148440881010dc2))) (q (q (w 0xcc01c800d0b9e 0x740008025072e 0xb0c12240018032 0x4e0f8801303d6) (w 0x960d5853102b1 0x1762019c1030e75 0x6ac0128443000e 0x1043ac40078b92)) (q (w 0x11c01940258e5e 0x147400383a3004a 0x218432784790126 0x42d586cf0d8a) (w 0x2c2003c019003a 0x1f42688593005e 0x13445584670506 0x10540f582150026)))) (q (q (q (w 0x7c413084fb048a 0x1c3f8803b0baa 0x400c813f0222 0x2b92003c01d021a) (w 0x2864118822f0972 0x176441b80650b8e 0x180c32780f90746 0x16ac36288610d9e)) (q (w 0x9629480068027 0xd8a019c521000d 0x54426d8731090a 0x2c0eb84611186) (w 0x79c0458555021e 0x13842ea807b01f6 0x20bc2d18313019e 0x1c019874d021a))) (q (q (w 0x43401280010fe2 0x140114007803a 0x44c29080288017 0xa402083508047) (w 0x1c0118521004b 0x44a011c01d0002 0xaca019c7eb001a 0x1734385854b08ce)) (q (w 0x1a342fd86e900d2 0xe8c25b8b2b15c6 0x1daa01cc1010baa 0xd440f3803917de) (w 0x4fc40b84a508d6 0x32c05d40398baa 0x1d1c25b80fb1686 0x162403681010eca)))))) (q (q (q (q (q (w 0x3407b88110206 0x8c01980250072 0x7400080070016 0x9f408c40018032) (w 0x2e03b8084800f 0x1f54086851d0fbd 0x41408740198002 0x1384067813d15f6)) (q (w 0x1ce402480190fb2 0x1b1c426807b0222 0x1f5408687df0b56 0xe3c00140198002) (w 0x198c1ce81c114fa 0x1b1c42686cf0c06 0x14a400c40038b56 0x43ea810d0fbe))) (q (q (w 0x1f7c01680288033 0x43ea8019051e 0x128c06c89c28003 0x3e423940198222) (w 0x8e0ae8816803b 0x78409280f102c5 0x2b2012c49b01ca 0x44403d80d1023e)) (q (w 0x44401380d30002 0xb6000809f0246 0xb343018015029d 0x4442d588c50d9e) (w 0x27c065812306d2 0x5601680010042 0x10c00b40399042 0x4a4075803d005e)))) (q (q (q (w 0x74c08783590122 0x8a405180390156 0x44405f8081001e 0xb409f809f0246) (w 0x1d3200bc0010b4e 0x44400782290146 0x409185a70102 0x3e00a8017021a)) (q (w 0x3c410813f0031 0x2b200ac02d002a 0x27c04080c101c2 0x9c1a880178002) (w 0x5400081230222 0x3e00a8029001e 0x7c405282290489 0x49c00b873a802b))) (q (q (w 0x409185a701fe 0x543f34017801e 0x3c00081230222 0xa400a81128033) (w 0x3c00081230222 0x295a007c019002e 0x561c5834b073a 0x3a00bc49901e9)) (q (w 0x148400740198a52 0x405f882f004f 0x2fc60c40198032 0x281a014c00f0002) (w 0x2bc0fb824f0172 0x6400b8028805b 0x20ac45240178002 0xdb416783f907ea))))) (q (q (q (q (w 0x137c445840706ea 0x3c0d08021017e 0x400b801b08d6 0x67c00188168037) (w 0x6c00b80010666 0x105c00b87f3001e 0x173c40640038036 0x5c00085a11236)) (q (w 0xe00d84170006 0x2441a6802d012d 0x3c05f808100f6 0x1d0a007c0010b42) (w 0x1d840078b890182 0x20448d85cf036a 0x642d08003002e 0x9c3f540038002))) (q (q (w 0xe00080bf0006 0x400182710031 0x6cc0bb83228003 0x734096809900e2) (w 0x208400089548007 0x5e08a8058801f 0xd2c056805d03ed 0x169c040812f0166)) (q (w 0x20400a4019824e 0x38402240158b4e 0x8e28c80228037 0x2c7a013c00103dd) (w 0xa7c00740298482 0x8ea007c0011032 0x39409280c9152a 0x3c24d874503c2)))) (q (q (q (w 0x41c41485290002 0x4407800f0e4a 0x221c345833c805b 0x1b3c327886b056a) (w 0x1f244408443072e 0x1c2d586c510c2 0x20943fd829b0a3a 0x21843e488810886)) (q (w 0x401685ab0d8a 0x13c0f38744800f 0x175441187fb0026 0x13a009c001001e) (w 0x4c3b181db0a52 0x208c00387e90baa 0x4016800f0a3a 0x4e1b58828800f))) (q (q (w 0x4407800f000e 0x221c53e80f2800f 0x2b2c077838b157e 0x204412824301da) (w 0x2134301851d1046 0x28f436288610d8e 0xb42d586cf0cc6 0x1c3eb8021101e)) (q (w 0x142010c5290002 0x1f5c01087e90a52 0x1474411880f000e 0x3c40780130002) (w 0x1400740078002 0x2fd40074005800e 0x1fec01540138002 0x4c0068823104a))))))) (q (q (q (q (q (w 0x400380051052 0x1c05587d6800f 0x14414800f0b9e 0x14840f840078002) (w 0x1d140f380fb07a6 0x3c2e780070fd2 0x14414800d1046 0x1e29180058002)) (q (w 0x14c00780250e99 0x8629380048027 0x3944da40138026 0x4c1b5872c804b) (w 0x4e00780070062 0xe00580030159 0x79c07d8269037d 0x3ca015c1f10baa))) (q (q (w 0x294c2fd837510c2 0x632016c95b0292 0x28c087801102fa 0x2242b585550aa6) (w 0x119c0fd80a9054e 0x4600081e50402 0x17ec42688610255 0x1410684730bfa)) (q (w 0x5942fd402f81f2 0xe5c1998093029e 0x2cc26180028063 0xe637581588007) (w 0xee19980930c9e 0x6c4d380090159 0x29640574009824e 0x2ee41b480a3077e)))) (q (q (q (w 0x2408a800b00d6 0x49c3f880150036 0x2600785a70056 0x17ec16a82d100dd) (w 0x1c2c5dc8abf003a 0x2e07c88091062 0xb402f80cb0021 0x20bc00580a7005e)) (q (w 0x3c41880050a32 0x1f7c07c81370746 0x26c3b580050a4e 0x2e009813f000e) (w 0x22008c5270055 0x4fc04d800b0a4e 0x1400887f10026 0x6da004c007001e))) (q (q (w 0x28f444c8949010e 0xe40e286630c06 0x7140188a1901aa 0x1c2c5dc83970076) (w 0x149c00c80030fbe 0x443f88009032a 0x20c40028013001e 0x1c3a680071012)) (q (w 0x14011800f06d6 0x2740124003800e 0x35c1324009824a 0x2e0738bbb01b6) (w 0x1cc26680dd0159 0x155401f843100f2 0xd32000c0010426 0x20bc07785a50486))))) (q (q (q (q (w 0x103c04085191072 0x12dc4c886e70d12 0x1fc4002800f0ed6 0x46001872d00fe) (w 0x2c05180550001 0x1464417874d0012 0x3c003872d0022 0x30542e34001800a)) (q (w 0x211c43082af067a 0xcf428285c68013 0x2e4238861055e 0x4628084ff15b1) (w 0x1bac549864f04ed 0x14fc00887c914f6 0x40426e800b0daa 0xc542358005072e))) (q (q (w 0xfec209400b8006 0x2afc0a28b8b08b2 0x10641f480b70ed2 0x242fd86670cf6) (w 0xc5425a800b105e 0x20c40028101072e 0x400180071012 0x18c08a8ba48013)) (q (w 0xa400d80c500d6 0x2e9443f80168023 0x6c05180370452 0x4604080290022) (w 0x1ac5d280350035 0x46c02a805d019a 0x1f7c040801103ee 0x2eb43a6876b0012)))) (q (q (q (w 0xc000800708d6 0x1fc4015874c8003 0x8400780070002 0x3c52080268003) (w 0x146448440078002 0x1d92008c0750013 0xc43487670016 0x1fac01587468017)) (q (w 0x14008800b0a32 0x173c0558093001a 0x2e0078001000e 0xc00283150011) (w 0x7c26b400980ea 0x14643a381d108f6 0x3c2e7800d000a 0x161c2c180090966))) (q (w 0x1c2e780750b66 0x6005800f0002 0x40c00085190065 0xc23c80050016) (w 0x21001e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z875 65) 85),Z1809,Z3437⟩,⟨(R Z191 u100 100),(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3713⟩,⟨Z522,(R u57 Z1242 57),(R u52 Z2601 52),Z3908⟩,⟨(R Z668 u69 69),Z1538,(R u121 Z2934 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,(R u101 Z1892 101),Z3498⟩,⟨Z344,(R u85 Z1109 85),(R (R Z2270 u100 100) u106 106),Z3776⟩,⟨Z547,(R (R Z1314 u28 28) u58 58),(R u52 (R u36 Z2657 36) 52),Z3930⟩,⟨Z745,(R u63 Z1571 63),(R u121 Z3029 121),Z4018⟩⟩,⟨⟨Z88,Z970,(R u37 Z1970 37),Z3566⟩,⟨(R u65 Z443 65),(R u85 Z1167 85),Z2413,Z3841⟩,⟨Z566,Z1384,(R (R Z2776 u38 38) u56 56),(R Z3951 u14 14)⟩,⟨Z783,(R (R Z1631 u28 28) u64 64),(R u62 (R u46 Z3178 46) 62),(R Z4041 u48 48)⟩⟩,⟨⟨Z149,(R (R Z1037 u92 92) u116 116),(R u120 Z2051 120),Z3618⟩,⟨Z491,Z1216,(R u121 Z2516 121),Z3880⟩,⟨Z613,(R u85 Z1488 85),(R u120 Z2895 120),(R Z3972 u48 48)⟩,⟨Z816,(R u101 (R u65 Z1698 65) 101),Z3327,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,(R Z1814 u100 100),Z3445⟩,⟨Z287,Z1076,Z2205,Z3719⟩,⟨Z529,(R u121 Z1265 121),Z2639,Z3913⟩,⟨Z718,(R Z1550 u126 126),(R u121 Z2938 121),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4145,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u101 Z1898 101),Z3506⟩,⟨Z359,Z1128,(R u101 Z2313 101),Z3810⟩,⟨Z554,(R Z1336 u92 92),(R u52 (R u36 Z2667 36) 52),Z3934⟩,⟨Z761,Z1582,Z3052,Z4024⟩⟩,⟨⟨(R u65 Z115 65),Z981,(R u101 Z1988 101),Z3574⟩,⟨Z455,(R u85 Z1171 85),Z2426,Z3860⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1389 u92 92),(R Z2804 u126 126),(R Z3955 u14 14)⟩,⟨(R (R Z801 u14 14) u48 48),Z1648,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4045⟩⟩,⟨⟨Z158,(R (R Z1041 u92 92) u116 116),Z2064,Z3653⟩,⟨Z502,Z1220,Z2548,Z3885⟩,⟨(R Z617 u92 92),Z1500,(R u120 (R Z2907 u116 116) 120),Z3976⟩,⟨Z820,(R u42 (R u36 Z1726 36) 42),Z3336,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R u52 (R u36 Z1834 36) 52),Z3469⟩,⟨Z293,(R u21 Z1083 21),Z2219,Z3752⟩,⟨Z534,(R u121 Z1277 121),(R Z2644 u116 116),Z3920⟩,⟨(R Z722 u110 110),(R u63 Z1557 63),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,(R u101 Z1934 101),Z3521⟩,⟨Z404,(R u21 Z1133 21),(R Z2325 u110 110),Z3820⟩,⟨Z558,(R Z1340 u92 92),(R u37 (R u21 Z2716 21) 37),(R Z3941 u14 14)⟩,⟨Z771,Z1591,(R Z3099 u116 116),Z4028⟩⟩,⟨⟨(R u65 Z125 65),Z988,(R u101 Z1999 101),Z3591⟩,⟨(R u42 Z469 42),Z1190,Z2479,Z3866⟩,⟨Z592,Z1393,(R Z2829 u56 56),Z3962⟩,⟨Z807,(R Z1657 u92 92),(R u120 Z3308 120),Z4052⟩⟩,⟨⟨Z173,(R u21 Z1057 21),(R u121 Z2106 121),Z3663⟩,⟨Z513,(R u120 Z1224 120),(R Z2589 u116 116),Z3897⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z1511,(R u120 (R Z2911 u116 116) 120),Z3983⟩,⟨Z830,(R (R Z1762 u100 100) u106 106),Z3384,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4133 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z923,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3488⟩,⟨Z331,(R u85 Z1105 85),Z2255,Z3767⟩,⟨Z543,Z1294,(R u52 (R u36 Z2650 36) 52),Z3924⟩,⟨Z730,Z1561,(R u121 Z2976 121),Z4008⟩⟩,⟨⟨(R u65 Z68 65),Z959,(R Z1957 u110 110),Z3545⟩,⟨Z429,(R u21 Z1145 21),(R u63 Z2402 63),Z3830⟩,⟨Z562,(R (R Z1364 u28 28) u59 59),(R u101 (R u85 Z2745 85) 101),(R Z3945 u14 14)⟩,⟨Z775,(R Z1605 u127 127),(R (R Z3103 u92 92) u116 116),Z4035⟩⟩,⟨⟨(R u65 Z129 65),(R Z1010 u28 28),(R (R (R Z2035 u38 38) u48 48) u56 56),Z3613⟩,⟨(R u42 Z479 42),(R Z1205 u56 56),Z2486,Z3875⟩,⟨Z604,(R u85 Z1475 85),(R u120 Z2887 120),Z3966⟩,⟨Z812,(R u37 (R u1 Z1672 1) 37),Z3318,Z4058⟩⟩,⟨⟨Z181,(R u85 Z1062 85),Z2170,Z3689⟩,⟨Z518,(R u120 Z1228 120),(R Z2593 u116 116),Z3902⟩,⟨Z650,Z1527,(R u121 Z2930 121),Z3987⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1773 36),Z3425,(R Z4086 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,Z1810,Z3439⟩,⟨(R (R (R Z271 u5 5) u14 14) u38 38),(R u85 Z1069 85),(R Z2196 u59 59),Z3715⟩,⟨Z524,(R u57 Z1245 57),(R u52 Z2604 52),(R Z3909 u48 48)⟩,⟨(R Z669 u69 69),Z1540,(R u121 Z2935 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,Z928,(R u101 Z1894 101),Z3500⟩,⟨(R Z349 u69 69),(R u85 Z1110 85),(R (R Z2271 u100 100) u106 106),Z3787⟩,⟨Z548,Z1331,(R u52 (R u36 Z2661 36) 52),(R Z3931 u48 48)⟩,⟨Z747,(R u63 Z1572 63),(R u121 Z3039 121),Z4019⟩⟩,⟨⟨(R u1 Z91 1),Z971,(R u37 Z1972 37),Z3569⟩,⟨(R u65 Z447 65),(R u85 Z1168 85),Z2415,Z3854⟩,⟨Z570,Z1385,(R u120 Z2791 120),(R (R Z3952 u14 14) u48 48)⟩,⟨Z785,(R (R Z1632 u28 28) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨(R u36 Z150 36),(R Z1038 u116 116),Z2052,Z3619⟩,⟨Z496,(R u120 Z1217 120),Z2541,Z3881⟩,⟨(R Z614 u92 92),(R u85 Z1490 85),(R u120 Z2899 120),Z3973⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),Z3328,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u52 (R u36 Z1821 36) 52),Z3446⟩,⟨Z288,(R u21 Z1077 21),Z2214,Z3721⟩,⟨Z530,(R u121 Z1268 121),(R Z2641 u116 116),Z3915⟩,⟨(R Z719 u110 110),Z1553,(R u121 Z2940 121),(R Z4000 u48 48)⟩⟩,⟨⟨⟨Z61,Z4148,Z61,Z61⟩,Z934,(R u101 Z1901 101),Z3515⟩,⟨Z400,Z1129,(R u101 Z2317 101),Z3813⟩,⟨Z555,(R Z1337 u92 92),(R (R u52 Z2669 52) u56 56),Z3935⟩,⟨Z763,Z1584,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4025 u48 48)⟩⟩,⟨⟨(R u65 Z116 65),Z982,(R u101 Z1995 101),Z3575⟩,⟨Z459,Z1180,(R Z2432 u127 127),Z3861⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1390 u92 92),Z2806,(R Z3956 u14 14)⟩,⟨Z804,(R Z1653 u92 92),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4047⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1044 21),(R u57 (R u42 Z2067 42) 57),Z3656⟩,⟨(R Z507 u106 106),(R u120 Z1221 120),(R u52 Z2554 52),Z3886⟩,⟨Z618,Z1501,(R u120 (R Z2908 u116 116) 120),Z3978⟩,⟨Z821,(R u42 (R u36 Z1727 36) 42),Z3339,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R (R u36 Z1840 36) u44 44),Z3470⟩,⟨(R Z296 u69 69),(R u21 Z1085 21),Z2220,Z3756⟩,⟨Z539,(R u121 Z1280 121),(R Z2645 u116 116),Z3921⟩,⟨(R Z723 u110 110),Z1558,(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4157,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u101 Z1937 101),Z3522⟩,⟨Z405,(R u21 Z1140 21),Z2382,Z3821⟩,⟨Z559,Z1341,(R u37 (R u21 Z2719 21) 37),(R Z3942 u14 14)⟩,⟨Z772,Z1596,(R (R Z3100 u92 92) u116 116),Z4029⟩⟩,⟨⟨(R u65 Z126 65),Z989,(R u101 Z2000 101),Z3593⟩,⟨Z473,Z1193,(R Z2483 u110 110),Z3868⟩,⟨Z596,Z1447,(R u120 Z2838 120),Z3963⟩,⟨Z808,(R Z1658 u92 92),Z3309,Z4055⟩⟩,⟨⟨Z175,(R u21 (R Z1059 u5 5) 21),(R Z2112 u106 106),Z3665⟩,⟨Z515,Z1225,(R Z2590 u116 116),Z3899⟩,⟨Z645,(R u62 Z1513 62),(R u57 Z2927 57),Z3984⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z3403,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4134 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,(R u101 Z1889 101),Z3489⟩,⟨Z334,(R u85 Z1106 85),Z2256,Z3769⟩,⟨Z544,(R (R Z1310 u28 28) u58 58),(R u52 Z2651 52),Z3925⟩,⟨Z731,(R u63 Z1562 63),(R u121 Z2981 121),Z4011⟩⟩,⟨⟨(R u65 Z69 65),Z967,Z1958,Z3546⟩,⟨(R u65 Z434 65),(R u85 Z1156 85),(R (R Z2404 u45 45) u48 48),Z3833⟩,⟨Z563,(R (R Z1365 u28 28) u59 59),(R u101 (R u85 Z2746 85) 101),(R Z3946 u14 14)⟩,⟨Z776,Z1606,(R (R Z3104 u92 92) u116 116),Z4036⟩⟩,⟨⟨(R u65 Z130 65),Z1016,(R u120 Z2045 120),Z3614⟩,⟨(R Z480 u14 14),Z1213,(R Z2487 u110 110),Z3876⟩,⟨Z606,(R u85 Z1481 85),(R u120 Z2889 120),Z3967⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),Z3321,Z4059⟩⟩,⟨⟨Z184,(R u85 Z1064 85),(R (R Z2191 u44 44) u59 59),Z3707⟩,⟨Z519,Z1229,Z2594,Z3903⟩,⟨Z651,Z1529,(R u121 Z2931 121),Z3988⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1774 36),Z3432,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,Z894,Z1811,Z3441⟩,⟨Z284,(R u85 Z1073 85),Z2197,Z3716⟩,⟨Z525,(R u57 Z1248 57),Z2613,Z3910⟩,⟨(R Z670 u69 69),Z1543,(R u121 Z2936 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R u101 Z1895 101),Z3501⟩,⟨(R Z352 u69 69),(R u85 Z1111 85),(R (R Z2273 u100 100) u106 106),Z3794⟩,⟨Z550,Z1334,(R u52 Z2662 52),Z3932⟩,⟨Z750,Z1574,(R u121 Z3040 121),Z4020⟩⟩,⟨⟨(R u1 Z102 1),Z972,(R u101 Z1985 101),Z3570⟩,⟨(R u65 Z449 65),(R u85 Z1169 85),Z2417,Z3858⟩,⟨Z576,Z1387,(R u120 Z2792 120),(R Z3953 u14 14)⟩,⟨Z794,Z1642,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4043⟩⟩,⟨⟨Z155,(R (R Z1039 u92 92) u116 116),(R u120 Z2053 120),Z3620⟩,⟨Z497,(R u120 Z1218 120),(R u52 Z2542 52),Z3882⟩,⟨(R Z615 u92 92),(R u85 Z1493 85),(R u120 Z2900 120),Z3974⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z3331,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4124 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R u36 Z1822 36),Z3465⟩,⟨Z289,(R u21 Z1080 21),Z2217,Z3722⟩,⟨Z531,(R u121 Z1271 121),(R Z2642 u116 116),(R Z3918 u14 14)⟩,⟨(R Z720 u110 110),Z1554,(R u121 Z2941 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4149,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,(R u101 (R Z1904 u69 69) 101),Z3517⟩,⟨Z401,(R u21 Z1130 21),(R u101 Z2320 101),Z3816⟩,⟨Z556,(R Z1338 u92 92),Z2700,Z3937⟩,⟨Z765,Z1585,Z3084,Z4026⟩⟩,⟨⟨(R u65 Z117 65),Z983,(R u101 Z1996 101),Z3578⟩,⟨Z462,Z1182,Z2467,Z3863⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1391 u92 92),(R u63 Z2823 63),(R Z3958 u14 14)⟩,⟨Z805,(R Z1655 u92 92),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4050⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1050 21),(R u57 Z2080 57),Z3658⟩,⟨(R Z509 u106 106),Z1222,(R Z2566 u58 58),Z3895⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R u62 Z1504 62),(R u120 Z2909 120),Z3981⟩,⟨Z822,Z1757,Z3341,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,(R u37 Z1878 37),Z3471⟩,⟨(R Z298 u69 69),(R u85 Z1103 85),Z2221,Z3757⟩,⟨Z541,Z1282,Z2646,Z3922⟩,⟨Z724,Z1559,(R u121 Z2945 121),Z4006⟩⟩,⟨⟨(R u65 Z66 65),Z954,(R u101 Z1938 101),Z3524⟩,⟨(R u1 Z417 1),(R u21 Z1142 21),(R u63 Z2399 63),Z3823⟩,⟨Z560,Z1355,(R u101 (R u85 Z2736 85) 101),(R Z3943 u14 14)⟩,⟨Z773,(R Z1601 u127 127),(R Z3101 u92 92),Z4031⟩⟩,⟨⟨(R u65 Z127 65),Z990,Z2009,Z3608⟩,⟨(R u42 Z474 42),Z1196,(R Z2484 u110 110),Z3873⟩,⟨Z598,(R u21 Z1449 21),(R u120 Z2839 120),Z3964⟩,⟨Z809,Z1659,(R u120 Z3310 120),(R Z4056 u48 48)⟩⟩,⟨⟨Z178,(R u85 Z1060 85),(R u46 (R u42 Z2124 42) 46),Z3668⟩,⟨Z516,(R u120 Z1226 120),(R Z2591 u116 116),Z3900⟩,⟨Z647,(R u62 Z1515 62),(R u57 Z2928 57),Z3985⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),Z3408,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4135 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z925,(R u101 Z1890 101),Z3491⟩,⟨Z335,(R u85 Z1107 85),Z2259,Z3773⟩,⟨Z545,(R (R Z1311 u28 28) u58 58),(R u52 (R u36 Z2655 36) 52),Z3926⟩,⟨Z734,(R u63 Z1563 63),(R u121 Z3027 121),Z4012⟩⟩,⟨⟨(R u65 Z70 65),Z968,(R u37 Z1960 37),Z3563⟩,⟨(R u65 Z437 65),(R u85 Z1157 85),Z2409,Z3835⟩,⟨Z564,(R (R Z1366 u28 28) u59 59),Z2753,(R Z3947 u14 14)⟩,⟨Z777,(R (R Z1628 u28 28) u64 64),(R u121 Z3150 121),Z4037⟩⟩,⟨⟨Z139,Z1018,Z2046,Z3615⟩,⟨Z486,Z1214,(R u57 Z2490 57),Z3878⟩,⟨Z609,(R u85 Z1482 85),(R u120 Z2893 120),Z3968⟩,⟨Z814,(R u37 (R u1 Z1678 1) 37),Z3322,Z4060⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1065 85),(R (R Z2193 u44 44) u59 59),Z3708⟩,⟨Z520,Z1235,(R u52 Z2598 52),Z3904⟩,⟨Z654,Z1532,(R u121 Z2932 121),Z3989⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z3433,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,Z898,(R Z1813 u100 100),Z3443⟩,⟨Z285,(R u85 (R Z1075 u69 69) 85),Z2201,Z3718⟩,⟨Z528,(R u57 Z1251 57),(R Z2620 u59 59),Z3911⟩,⟨Z702,(R Z1548 u126 126),(R u121 Z2937 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,Z930,(R u101 Z1896 101),Z3505⟩,⟨Z353,(R u85 Z1112 85),(R (R Z2275 u100 100) u106 106),Z3795⟩,⟨Z551,(R Z1335 u92 92),(R u52 (R u36 Z2663 36) 52),Z3933⟩,⟨Z757,Z1580,(R u121 Z3041 121),Z4021⟩⟩,⟨⟨(R u1 Z104 1),Z980,(R u101 Z1986 101),Z3572⟩,⟨(R u65 Z450 65),(R u85 Z1170 85),Z2421,Z3859⟩,⟨(R Z587 u44 44),(R Z1388 u92 92),(R u120 Z2795 120),(R Z3954 u14 14)⟩,⟨(R (R Z799 u14 14) u48 48),Z1646,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4044⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1040 u92 92) u116 116),(R u120 Z2057 120),Z3652⟩,⟨Z499,Z1219,(R u52 Z2545 52),Z3883⟩,⟨(R Z616 u92 92),Z1496,(R u120 (R Z2906 u116 116) 120),Z3975⟩,⟨Z819,Z1712,Z3333,(R Z4070 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4125,(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R u52 (R u36 Z1828 36) 52),Z3467⟩,⟨Z291,(R u21 Z1081 21),Z2218,Z3724⟩,⟨Z532,(R u121 Z1274 121),(R Z2643 u116 116),Z3919⟩,⟨(R Z721 u110 110),Z1556,(R u121 Z2942 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,(R u101 Z1932 101),Z3519⟩,⟨Z403,(R u21 Z1131 21),(R u101 Z2322 101),Z3818⟩,⟨Z557,Z1339,(R u37 (R u21 Z2710 21) 37),(R Z3940 u14 14)⟩,⟨Z770,Z1587,Z3090,Z4027⟩⟩,⟨⟨(R u65 Z118 65),Z985,(R u101 Z1997 101),Z3579⟩,⟨(R u42 Z463 42),Z1187,Z2468,Z3864⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1392 u92 92),(R u63 Z2824 63),Z3961⟩,⟨Z806,Z1656,(R u120 Z3307 120),Z4051⟩⟩,⟨⟨Z172,(R u21 Z1052 21),(R u121 Z2102 121),Z3661⟩,⟨Z512,(R u120 Z1223 120),(R Z2588 u116 116),(R Z3896 u14 14)⟩,⟨(R (R (R Z642 u5 5) u14 14) u45 45),(R u62 Z1507 62),(R u120 (R Z2910 u116 116) 120),Z3982⟩,⟨Z823,(R (R Z1760 u100 100) u106 106),Z3378,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,Z922,(R u37 Z1880 37),Z3475⟩,⟨(R Z323 u5 5),(R u85 Z1104 85),Z2222,Z3763⟩,⟨Z542,Z1288,(R u52 Z2649 52),Z3923⟩,⟨Z727,(R u63 Z1560 63),(R u121 Z2974 121),Z4007⟩⟩,⟨⟨(R u65 Z67 65),Z956,(R u101 Z1941 101),Z3525⟩,⟨(R u1 Z420 1),(R u21 Z1144 21),(R u63 Z2401 63),Z3825⟩,⟨Z561,(R (R Z1363 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),(R Z3944 u14 14)⟩,⟨Z774,(R Z1603 u127 127),(R (R Z3102 u92 92) u116 116),Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z995,Z2011,Z3612⟩,⟨(R u42 Z475 42),Z1199,(R Z2485 u110 110),Z3874⟩,⟨Z600,(R Z1470 u61 61),(R Z2858 u127 127),Z3965⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),Z3317,Z4057⟩⟩,⟨⟨Z179,(R u85 Z1061 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3670⟩,⟨Z517,(R u120 Z1227 120),Z2592,Z3901⟩,⟨Z648,(R u62 Z1518 62),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3986⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),Z3420,(R Z4085 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4136 u48 48),Z35,Z35⟩,Z926,(R u101 Z1891 101),Z3495⟩,⟨Z343,(R u85 Z1108 85),Z2268,Z3774⟩,⟨Z546,(R (R Z1312 u28 28) u58 58),(R u52 Z2656 52),Z3927⟩,⟨Z743,(R u63 Z1566 63),(R u121 Z3028 121),Z4017⟩⟩,⟨⟨(R u65 Z71 65),Z969,(R u37 Z1969 37),Z3564⟩,⟨(R u65 Z441 65),(R u85 Z1166 85),Z2412,Z3840⟩,⟨Z565,(R Z1367 u59 59),(R u62 Z2771 62),(R Z3948 u14 14)⟩,⟨Z782,(R (R Z1629 u28 28) u64 64),(R (R Z3155 u126 126) u127 127),Z4040⟩⟩,⟨⟨Z141,(R Z1036 u92 92),(R u120 Z2047 120),Z3616⟩,⟨Z488,(R u120 Z1215 120),Z2511,Z3879⟩,⟨(R Z612 u92 92),(R u85 Z1487 85),(R u120 Z2894 120),Z3971⟩,⟨Z815,(R u101 (R u65 Z1692 65) 101),Z3325,Z4062⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3710⟩,⟨Z521,(R u57 Z1239 57),(R u52 Z2600 52),Z3905⟩,⟨(R Z666 u69 69),Z1537,(R u121 Z2933 121),Z3990⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z3434,Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
