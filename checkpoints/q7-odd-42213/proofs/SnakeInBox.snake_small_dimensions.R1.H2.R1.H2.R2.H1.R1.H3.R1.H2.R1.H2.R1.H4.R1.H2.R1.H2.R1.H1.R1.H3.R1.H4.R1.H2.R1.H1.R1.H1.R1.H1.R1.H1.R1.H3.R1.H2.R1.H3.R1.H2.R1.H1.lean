import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 139103322218701)) (node (node (lf 2751602697) (lf 3408231) (lf 2751602697) (lf 2751602697)) (lf 55528894341157) (lf 175926223028284) (lf 7449927751)) (node (node (lf 12013723795) (lf 10469269532) (lf 12013723795) (lf 12013723795)) (lf 1532067) (lf 1794243) (lf 1007667)) (node (node (lf 118209782145159) (lf 117659019165736) (lf 118209782145159) (lf 118209782145159)) (lf 11879653521) (lf 14564237461) (lf 17249018049))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 105014032031895) (lf 16912449643) (lf 105014032031895) (lf 105014032031895)) (lf 103916399665309) (lf 53332689936415)) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 1368103) (lf 1597507) (lf 827433)) (node (node (lf 10268876947) (lf 10603487262) (lf 10268876947) (lf 10268876947)) (lf 11611185293) (lf 15906480325) (lf 16712130743)) (node (node (lf 119307280507017) (lf 12080472116) (lf 119307280507017) (lf 119307280507017)) (lf 6863008549520194945170) (lf 8191327264458147414166) (lf 3457285))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (lf 123705863954585) (lf 9298010295745849426076) (lf 1008928926708973774)) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (lf 127005338427527) (lf 5839118407) (lf 16980484325)) (node (node (lf 17044108140563) (lf 11275624488) (lf 17044108140563) (lf 17044108140563)) (lf 7449468943) (lf 14027448463) (lf 16980599003)) (node (node (lf 87421711769747) (lf 13087801408) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973036711974) (lf 1794139) (lf 3227927))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624773784) (lf 96111964126363120197550110) (lf 9445746397715736690848)) (node (node (lf 6493974569610265067656) (lf 10939990040) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92919873962120) (lf 5436399625) (lf 16040911023)) (node (node (lf 84023517546408279781031942) (lf 15302156388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 14027432081) (lf 1153060609606910140)) (node (node (lf 51131384569877) (lf 15436636262) (lf 51131384569877) (lf 51131384569877)) (lf 4228341787) (lf 68725718605853) (lf 3359007)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244337) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 14832738461)) (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (lf 95119098552453) (lf 106115691421873) (lf 13208364209366475784230)) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (lf 3288703013) (lf 6241787981) (lf 2023651)) (node (node (lf 1253401) (lf 11275165736) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 118761350267028) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3277117) (lf 2483134469) (lf 2483134469)) (lf 7010483411371519295630) (lf 106115557138589) (lf 6376087583)) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 811075) (lf 909419)) (node (node (lf 86321931657349) (lf 100066161770526) (lf 86321931657349) (lf 86321931657349)) (lf 15906218125) (lf 8707854109071898083468) (lf 1117028512710705334)) (node (node (lf 7969714099905612644488) (lf 105565330604086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 3178765))) (node (node (node (lf 1543577607) (lf 3539273) (lf 1543577607) (lf 1543577607)) (lf 88521223381137) (lf 4362592315) (lf 1585320401457348688)) (node (node (lf 96217938911367) (lf 105562780467216) (lf 96217938911367) (lf 96217938911367)) (lf 8486285992611741450374) (lf 6912794631) (lf 16980484269)) (node (node (lf 30238650343447) (lf 12215148598) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 16040845519) (lf 2072701)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 8255135771) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (lf 303139) (lf 106115691372703) (lf 15504023779)) (node (node (lf 7674638256168252850312) (lf 105563317338136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 368675) (lf 1477224662940811272) (lf 16040960209)) (node (node (lf 87421443301511) (lf 1925155) (lf 87421443301511) (lf 87421443301511)) (lf 11879702697) (lf 6107619411) (lf 210014909087838)) (node (node (lf 88521223397525) (lf 2031683) (lf 88521223397525) (lf 88521223397525)) (lf 12685107379) (lf 68725718491165) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 10551960965571011592206) (lf 16644866148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 33538661785629) (lf 1826911)) (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130181) (lf 141300197728433) (lf 1108016365720846502)) (node (node (lf 15944596496389) (lf 117658213859356) (lf 15944596496389) (lf 15944596496389)) (lf 7315234853) (lf 7315497029) (lf 2056403)) (node (node (lf 153933305790484) (lf 100067638165556) (lf 153933305790484) (lf 153933305790484)) (lf 3691405331) (lf 47834326425623) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (lf 8191210140627843072142) (lf 139101174472861) (lf 105784551419033653416149022)) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (lf 100617059377319) (lf 1859779) (lf 1958123)) (node (node (lf 10268876933) (lf 117658348077086) (lf 10268876933) (lf 10268876933)) (lf 4228259887) (lf 7449747535) (lf 16712122584)) (node (node (lf 972865490711117960) (lf 123157516910646) (lf 972865490711117960) (lf 972865490711117960)) (lf 103915996995749) (lf 136904298930391) (lf 3293455))) (node (node (node (lf 2617434119) (lf 3260747) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 35738356146207) (lf 193520556802128)) (node (node (lf 927837190414786694) (lf 123154966773776) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288670245) (lf 127008023109831) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 1597475) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 1712209) (lf 14020088513050138345532)) (node (node (lf 120409073901723) (lf 138551351017536) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 14832853147) (lf 3244315))) (node (node (node (lf 1677795335) (lf 3375457) (lf 1677795335) (lf 1677795335)) (lf 1351843) (lf 864796144299327662) (lf 130307497435301)) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 876603) (lf 12175328519692063703106) (lf 15906513073)) (node (node (lf 118207768879239) (lf 2031779) (lf 118207768879239) (lf 118207768879239)) (lf 106114751766697) (lf 1728659) (lf 1720442135247568958)) (node (node (lf 121506572230797) (lf 123159664394326) (lf 121506572230797) (lf 121506572230797)) (lf 16845889723) (lf 139103322218715) (lf 3326247)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 16644882534) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 95509714816837451367415836) (lf 53332690001999)) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (lf 125906229436549) (lf 1153027620231151776) (lf 9076870067985174806694)) (node (node (lf 10182728842672787832836) (lf 10469859356) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12685025453) (lf 14832771277) (lf 1728691)) (node (node (lf 88520954929301) (lf 117659824472116) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 1540282755446259734) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (lf 106113677910173) (lf 139100905906333) (lf 123710025162911)) (node (node (lf 9961448981879765196806) (lf 83572547584016) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 127005875314855) (lf 13758931077) (lf 68726792429645)) (node (node (lf 12147990677) (lf 10604077086) (lf 12147990677) (lf 12147990677)) (lf 3154436111) (lf 100949364644900102929432590) (lf 8389615707)) (node (node (lf 50029859676187) (lf 15772074038) (lf 50029859676187) (lf 50029859676187)) (lf 99517749035156) (lf 15101272217) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (lf 123708011454617) (lf 4228341791) (lf 9445746397716005191888)) (node (node (lf 10035389073414974177288) (lf 138548129792016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 97318121808009) (lf 963883583311200390) (lf 7449927727)) (node (node (lf 47832447049751) (lf 14362632278) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 15101206735) (lf 141304224653533)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (lf 1107989974220062870) (lf 9224371956933029675162) (lf 3391773))) (node (node (node (lf 1677795333) (lf 3490145) (lf 1677795333) (lf 1677795333)) (lf 1351717) (lf 860289795624386718) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 15771828248) (lf 10403094675) (lf 10403094675)) (lf 1925293) (lf 1925325) (lf 1153052362329948336)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 12953460909) (lf 14564352197) (lf 17249050849)) (node (node (lf 121506840682637) (lf 15772336214) (lf 121506840682637) (lf 121506840682637)) (lf 1548349) (lf 139103053766813) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 8117414157133615939724) (lf 15033262176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860085) (lf 123709890863261)) (node (node (lf 2751668233) (lf 3342697) (lf 2751668233) (lf 2751668233)) (lf 55528894275589) (lf 1441187619047702576) (lf 6912794663)) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (lf 1925307) (lf 1925339) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 123156577386536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460881) (lf 14832672917) (lf 141303956119745))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 122606218076311) (lf 16913358972) (lf 122606218076311) (lf 122606218076311)) (lf 139100906021045) (lf 6510338079)) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 30239724216359) (lf 565315) (lf 197918938923048)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 13758931085) (lf 16577781975)) (node (node (lf 119307817394325) (lf 15772057652) (lf 119307817394325) (lf 119307817394325)) (lf 1482805) (lf 9076798002144061571222) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677910161) (lf 1564735) (lf 1008928926708908190)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 127005875298439) (lf 6912860231) (lf 15906676941)) (node (node (lf 30238247673875) (lf 12080021539) (lf 30238247673875) (lf 30238247673875)) (lf 91277957943850287122137102) (lf 14966972615) (lf 16980598971)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973036711958) (lf 6376104027) (lf 3277079))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624773776) (lf 106115691405495) (lf 9445746396616225063072)) (node (node (lf 7674566190327676371080) (lf 92369177608216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768366002312) (lf 581641) (lf 16040714415)) (node (node (lf 87421443301523) (lf 15435874339) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 15101206673) (lf 1153060609606779068)) (node (node (lf 10478020865789331144716) (lf 876611) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8254873627) (lf 68725987057741) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 34636696870935) (lf 126459138850916) (lf 34636696870935) (lf 34636696870935)) (lf 35738221912093) (lf 16980353181)) (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (lf 125905692598437) (lf 106115691421857) (lf 127008828350631)) (node (node (lf 15944596496403) (lf 105563585773596) (lf 15944596496403) (lf 15944596496403)) (lf 4094042157) (lf 7315529805) (lf 2023635)) (node (node (lf 13745439023113) (lf 15771959336) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 120960373522580) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (lf 8191075032088930599054) (lf 139101174472885) (lf 6376054863)) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (lf 56628540137479) (lf 1614019) (lf 876643)) (node (node (lf 99516339658901) (lf 105563719991326) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488437388) (lf 1695823) (lf 140754200477912)) (node (node (lf 972865490711134356) (lf 12214362166) (lf 972865490711134356) (lf 972865490711134356)) (lf 1387137825643986964) (lf 15101272279) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (lf 106113677893785) (lf 35738356211759) (lf 193520556818524)) (node (node (lf 113810124955783) (lf 9664225296) (lf 113810124955783) (lf 113810124955783)) (lf 8486322024707295297670) (lf 56630687948871) (lf 15906480301)) (node (node (lf 47830836387863) (lf 12885426211) (lf 47830836387863) (lf 47830836387863)) (lf 11745419407) (lf 14966972559) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 12885778496) (lf 120409073885339) (lf 120409073885339)) (lf 105015642841255) (lf 104576584825608357357961242) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 319523) (lf 106115691307167) (lf 8634112179769926238370)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 483373) (lf 647245) (lf 17248936113)) (node (node (lf 100615985504407) (lf 1335403) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783057) (lf 5839151123) (lf 210014909087806)) (node (node (lf 88521223397517) (lf 2031811) (lf 88521223397517) (lf 88521223397517)) (lf 12685107355) (lf 12839366271999406604316) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 138553766936676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 68723570810925) (lf 53332690034775)) (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (lf 99517413499013) (lf 141300197728417) (lf 1071983720075411622)) (node (node (lf 29139004497941) (lf 123155772080156) (lf 29139004497941) (lf 29139004497941)) (lf 7315365933) (lf 7315628109) (lf 2056371)) (node (node (lf 1261021641035644936) (lf 105565196386356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 92484965266054652776169490) (lf 1540282755446358086) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (lf 8191210140077751713934) (lf 103915996946589) (lf 123710025195735)) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (lf 96218610196615) (lf 1613893) (lf 1925347)) (node (node (lf 12147957909) (lf 123155906297886) (lf 12147957909) (lf 12147957909)) (lf 3288719375) (lf 7449731143) (lf 17181909208)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 123709622509721) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3293515) (lf 4764917767) (lf 4764917767)) (lf 123708011454621) (lf 4362592303) (lf 141302345490649)) (node (node (lf 927837191354310790) (lf 125353990062096) (lf 927837191354310790) (lf 927837191354310790)) (lf 10920688686960707141640) (lf 118211393151111) (lf 9298226494919463764140)) (node (node (lf 47830836371475) (lf 1335363) (lf 47830836371475) (lf 47830836371475)) (lf 16040452239) (lf 6510223439) (lf 1711436585126035516)) (node (node (lf 981886983952629915) (lf 14362001475) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107989974220161190) (lf 16846151899) (lf 3277083))) (node (node (node (lf 2751537159) (lf 3408225) (lf 2751537159) (lf 2751537159)) (lf 1368227) (lf 864796144299327646) (lf 129757741859012)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318609442) (lf 1695949) (lf 140753462198480)) (node (node (lf 118209782161559) (lf 16912449571) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 14698602707) (lf 17249050873)) (node (node (lf 88521223348365) (lf 125358687682646) (lf 88521223348365) (lf 88521223348365)) (lf 12550824091) (lf 123709890977949) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 138553901154406) (lf 105014166282395) (lf 105014166282395)) (lf 106115557187765) (lf 6510338135)) (node (node (lf 24740152582149) (lf 3449251) (lf 24740152582149) (lf 24740152582149)) (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 843877)) (node (node (lf 10182836931262867980292) (lf 15771861020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686285) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 84122774184073) (lf 123157382692916) (lf 84122774184073) (lf 84122774184073)) (lf 12550856883) (lf 122610110881991) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (lf 123705863954589) (lf 7084401006900703232156) (lf 123710025097375)) (node (node (lf 9961593105863934074886) (lf 85771570872336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 127004935774343) (lf 15369543813) (lf 68726792429613)) (node (node (lf 12147925125) (lf 16644292638) (lf 12147925125) (lf 12147925125)) (lf 7449468967) (lf 14027448519) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 16644489270) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 16711884953) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 4228309039) (lf 8302034753247350751392)) (node (node (lf 10035389090457605750792) (lf 85772107743256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 792726454291169416) (lf 1035941177349128326) (lf 7449731119)) (node (node (lf 47832446984199) (lf 15033172003) (lf 47832446984199) (lf 47832446984199)) (lf 35737416622097) (lf 123709085573265) (lf 141304224522429)) (node (node (lf 51129237069845) (lf 15301640259) (lf 51129237069845) (lf 51129237069845)) (lf 9076653868811560468630) (lf 1810525) (lf 3440925))) (node (node (node (lf 2751537157) (lf 3514795) (lf 2751537157) (lf 2751537157)) (lf 29140078370853) (lf 1581121) (lf 129757741613220)) (node (node (lf 12013707411) (lf 16644243480) (lf 12013707411) (lf 12013707411)) (lf 1433763) (lf 1695939) (lf 140753461969072)) (node (node (lf 100615985488007) (lf 105564391079976) (lf 100615985488007) (lf 100615985488007)) (lf 11879686289) (lf 14161584277) (lf 17249050817)) (node (node (lf 121508719763613) (lf 16644751446) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026805) (lf 15101305037) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 8117414155484147122316) (lf 15772418144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738221977645) (lf 139103322218653)) (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (lf 88255274378863047984037892) (lf 175926223028272) (lf 61029808365607)) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 1666398938913718322)) (node (node (lf 7896026202252887867526) (lf 125355600674856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7084346957107568115856) (lf 120960776290500) (lf 17248821441))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 122606218076303) (lf 16913465468) (lf 122606218076303) (lf 122606218076303)) (lf 139100906021021) (lf 6376087639)) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 30239321546759) (lf 581699) (lf 1925227)) (node (node (lf 10537312403) (lf 92369580261406) (lf 10537312403) (lf 10537312403)) (lf 12684992653) (lf 15906611405) (lf 16577781943)) (node (node (lf 119307817394313) (lf 16644472884) (lf 119307817394313) (lf 119307817394313)) (lf 11363464594523139899412) (lf 9076770979996205891734) (lf 3547567))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (lf 123705863954577) (lf 35738356244535) (lf 1004422578034032798)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (lf 6715398561535624495238) (lf 6912925767) (lf 15906676909)) (node (node (lf 47830433718291) (lf 12080930868) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 16040714439) (lf 16846119099)) (node (node (lf 120407194837147) (lf 123158187999296) (lf 120407194837147) (lf 120407194837147)) (lf 1396146124410372118) (lf 6241869907) (lf 3326231))) (node (node (node (lf 11208417415) (lf 3178845) (lf 11208417415) (lf 11208417415)) (lf 8265006124671490523280) (lf 106115691405471) (lf 6913040483)) (node (node (lf 7674638247921714299016) (lf 98966247473176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768365985928) (lf 565257) (lf 1076488969238724782)) (node (node (lf 100615582834835) (lf 15436374118) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 1008921229322190992) (lf 1139548160517701820)) (node (node (lf 10478164998020038606868) (lf 1925187) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1204357) (lf 1204357)) (node (lf 52228882915351) (lf 15301697636) (lf 52228882915351) (lf 52228882915351)) (lf 68723839311917) (lf 139103053652125)) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 99517145063557) (lf 141300197744801) (lf 131407143297191)) (node (node (lf 29138736029715) (lf 10469531676) (lf 29138736029715) (lf 29138736029715)) (lf 3288702989) (lf 5436448781) (lf 2023603)) (node (node (lf 1261021641035644936) (lf 16644374568) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3557187603) (lf 120960776175764) (lf 3195139))) (node (node (node (lf 4630683653) (lf 3326271) (lf 4630683653) (lf 4630683653)) (lf 8191210140627843104918) (lf 106115557073053) (lf 6376054815)) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (lf 88859811084653856798556166) (lf 1630403) (lf 1007723)) (node (node (lf 10537345173) (lf 10603749406) (lf 10537345173) (lf 10537345173)) (lf 1433647) (lf 5436465223) (lf 17181909238)) (node (node (lf 972861642219094152) (lf 13087719478) (lf 972861642219094152) (lf 972861642219094152)) (lf 11363464594523139899412) (lf 16711885015) (lf 3211535))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (lf 123705863938201) (lf 35738356211743) (lf 1585320401457348688)) (node (node (lf 113811198828687) (lf 13087408144) (lf 113811198828687) (lf 113811198828687)) (lf 1384489) (lf 47834057990151) (lf 139104127590605)) (node (node (lf 30238247673863) (lf 12886237248) (lf 30238247673863) (lf 30238247673863)) (lf 16040452263) (lf 16040714383) (lf 1711436586065690684)) (node (node (lf 102815008776339) (lf 15772155968) (lf 102815008776339) (lf 102815008776339)) (lf 105015642841239) (lf 14967087323) (lf 3490073))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 417827) (lf 105015911309471) (lf 1876069)) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (lf 385059) (lf 647235) (lf 17248919761)) (node (node (lf 118208171548823) (lf 1925283) (lf 118208171548823) (lf 118208171548823)) (lf 12953460911) (lf 1761491) (lf 210014908956734)) (node (node (lf 121506840682651) (lf 16912449603) (lf 121506840682651) (lf 121506840682651)) (lf 16845873339) (lf 12839492372788972978204) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 15435915366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 68723570810909) (lf 6510338139)) (node (node (lf 756683911430455428) (lf 3359091) (lf 756683911430455428) (lf 756683911430455428)) (lf 125906229502117) (lf 869299194305052832) (lf 1108012517094375590)) (node (node (lf 29138736029701) (lf 125354795368476) (lf 29138736029701) (lf 29138736029701)) (lf 7315234829) (lf 7315496973) (lf 1859795)) (node (node (lf 153933305790472) (lf 12080144436) (lf 153933305790472) (lf 153933305790472)) (lf 12282405043) (lf 1540282755446358038) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (lf 88521357631641) (lf 139100905971885) (lf 123710025195679)) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (lf 127005338443943) (lf 11953940561512599404548) (lf 2056427)) (node (node (lf 99516339626117) (lf 125354929586206) (lf 99516339626117) (lf 99516339626117)) (lf 7449485359) (lf 7449862223) (lf 2056315)) (node (node (lf 17044376608787) (lf 126456051843126) (lf 17044376608787) (lf 17044376608787)) (lf 103366241173668) (lf 136903762043033) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3342667) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 4362592287) (lf 123710025113761)) (node (node (lf 44533509398537) (lf 126453501706256) (lf 44533509398537) (lf 44533509398537)) (lf 97318121824421) (lf 127007486173319) (lf 1957999)) (node (node (lf 47832446984211) (lf 1597603) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715618958) (lf 6510223437) (lf 141304224768221)) (node (node (lf 981886983818403986) (lf 14362894422) (lf 981886983818403986) (lf 981886983818403986)) (lf 1107989974220161174) (lf 14967070875) (lf 3293467))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (lf 1466531) (lf 864796144299262110) (lf 129757741858980)) (node (node (lf 5570224147) (lf 126454038577176) (lf 5570224147) (lf 5570224147)) (lf 1433773) (lf 1679555) (lf 140753462198448)) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 14430134419) (lf 141304224751841)) (node (node (lf 103914654638229) (lf 126458199326806) (lf 103914654638229) (lf 103914654638229)) (lf 16845856923) (lf 16980353243) (lf 3522857)))) (node (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 122606352326807) (lf 2031723) (lf 122606352326807) (lf 122606352326807)) (lf 106115557187741) (lf 53332690001951)) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412490009117514285188) (lf 1153027620231053472) (lf 6913040425)) (node (node (lf 86321931657363) (lf 16644276252) (lf 86321931657363) (lf 86321931657363)) (lf 15906250925) (lf 14027432077) (lf 16712130791)) (node (node (lf 88520954929289) (lf 125356405981236) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 119311441649815) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (lf 88521357598865) (lf 9298023808194401697964) (lf 122610245099679)) (node (node (lf 9961593105864873598982) (lf 86871082516496) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 100617059360903) (lf 1026932878448541828) (lf 68726792233005)) (node (node (lf 6641530511650192507012) (lf 138549069316126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243471) (lf 14966989007) (lf 1007707)) (node (node (lf 10404369013426366930962) (lf 138550679928886) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103366241058964) (lf 136904298930329) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 4228309023) (lf 9445746397716005191840)) (node (node (lf 10035389090457605734408) (lf 86871619387416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 96768366002340) (lf 1035945575395639430) (lf 13503516619794991923246)) (node (node (lf 84022336846697872777953286) (lf 15033720928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 14027448465) (lf 139104127525053)) (node (node (lf 51131384569883) (lf 15302418532) (lf 51131384569883) (lf 51131384569883)) (lf 4228358203) (lf 68725987057755) (lf 3490077))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (lf 29139809902597) (lf 1441187619047702576) (lf 1892455)) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (lf 1532079) (lf 1794255) (lf 140753327751344)) (node (node (lf 118208171532423) (lf 11274838056) (lf 118208171532423) (lf 118208171532423)) (lf 106114751733905) (lf 14832836805) (lf 141304224555201)) (node (node (lf 6936696433977169445004) (lf 138552827412566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026781) (lf 16980386013) (lf 3260715))))) (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 8117414157133615890572) (lf 16644833376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977629) (lf 16980353229)) (node (node (lf 92918464454791) (lf 3309933) (lf 92918464454791) (lf 92918464454791)) (lf 99517413531813) (lf 175926223011888) (lf 61029808136231)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1417261) (lf 1679437) (lf 2056439)) (node (node (lf 7896026205551422750854) (lf 126455112319016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 120960776290452) (lf 1157563659344150720))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (lf 122608365592727) (lf 106115557138605) (lf 52232909938719)) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (lf 56628540153895) (lf 680003) (lf 893035)) (node (node (lf 12147925139) (lf 98966650126366) (lf 12147925139) (lf 12147925139)) (lf 15906349229) (lf 15906480269) (lf 16577650871)) (node (node (lf 720660063086346376) (lf 138550545711156) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387141674136125476) (lf 9076798002144061472918) (lf 3383707))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (lf 123708011454623) (lf 35738356244511) (lf 1843297)) (node (node (lf 113810124972175) (lf 100065222246416) (lf 113810124972175) (lf 113810124972175)) (lf 8486322024707362447522) (lf 5839052807) (lf 16980484301)) (node (node (lf 17044108140551) (lf 12214255651) (lf 17044108140551) (lf 17044108140551)) (lf 12819243183) (lf 13893165199) (lf 1135045110511911098)) (node (node (lf 102814874558611) (lf 125357211287616) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973036613654) (lf 6241869851) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (lf 1335331) (lf 106115691372719) (lf 106993846205060452603936802)) (node (node (lf 7674638256168252850316) (lf 100065759117336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 385069) (lf 663561) (lf 17248936173)) (node (node (lf 118207768879251) (lf 876579) (lf 118207768879251) (lf 118207768879251)) (lf 97318524493969) (lf 1728595) (lf 1153060608667254972)) (node (node (lf 10478164998020038557708) (lf 1597547) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12819341499) (lf 68725987057693) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 1335429) (lf 1335429)) (node (lf 34636696838159) (lf 15772450916) (lf 34636696838159) (lf 34636696838159)) (lf 68723839311901) (lf 9298167940976811278492)) (node (node (lf 92919001325701) (lf 3309935) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 106115557105825) (lf 1108016365720846534)) (node (node (lf 29139004465171) (lf 13087506460) (lf 29139004465171) (lf 29139004465171)) (lf 7315267629) (lf 6241755205) (lf 2056419)) (node (node (lf 1261021641035644936) (lf 138549740404776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959873587) (lf 1761367) (lf 3219847))) (node (node (node (lf 78582687194285503361908741) (lf 3350935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8191210140627843104910) (lf 139101174472877) (lf 6375989279)) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (lf 88859811120685952352403462) (lf 1728707) (lf 1941739)) (node (node (lf 99516071190661) (lf 13087522846) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 6376005711) (lf 140754200477912)) (node (node (lf 972865490711134344) (lf 117659958689846) (lf 972865490711134344) (lf 972865490711134344)) (lf 1387141674136010772) (lf 14564384921) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (lf 106113677893777) (lf 4362592311) (lf 193520556818512)) (node (node (lf 783713206245908614) (lf 117657408552976) (lf 783713206245908614) (lf 783713206245908614)) (lf 26940786663461) (lf 56630687883271) (lf 139104127590573)) (node (node (lf 47830433718279) (lf 548899) (lf 47830433718279) (lf 47830433718279)) (lf 12819226767) (lf 8781650092566125265038) (lf 1711436586065559612)) (node (node (lf 120407194820755) (lf 16644571200) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 16846135515) (lf 3522841))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 22541666164743) (lf 22541666164743)) (lf 811043) (lf 105015642808479) (lf 130307497681093)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 483375) (lf 745551) (lf 17248919729)) (node (node (lf 100615582834823) (lf 2031651) (lf 100615582834823) (lf 100615582834823)) (lf 11879702673) (lf 1794259) (lf 210014103650366)) (node (node (lf 103914386186381) (lf 16913031292) (lf 103914386186381) (lf 103914386186381)) (lf 12819325083) (lf 15101305051) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 15772467302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 68723570745373) (lf 53332690034719)) (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (lf 125905692565637) (lf 1153027620231151792) (lf 1108016365720617126)) (node (node (lf 29139004465157) (lf 126454307012636) (lf 29139004465157) (lf 29139004465157)) (lf 11879686309) (lf 14027432133) (lf 1859763)) (node (node (lf 153933305774088) (lf 13087703092) (lf 153933305774088) (lf 153933305774088)) (lf 12550840499) (lf 1540278906820018198) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3473729) (lf 13221568645) (lf 13221568645)) (lf 88521357631633) (lf 139100905971869) (lf 123710025162959)) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (lf 100616656707719) (lf 15369609413) (lf 1941613)) (node (node (lf 10537312389) (lf 126454441230366) (lf 10537312389) (lf 10537312389)) (lf 4228243495) (lf 7449731087) (lf 1024123)) (node (node (lf 32437673631771) (lf 12214689846) (lf 32437673631771) (lf 32437673631771)) (lf 103366241173652) (lf 16711950553) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 4228341815) (lf 141302345441489)) (node (node (lf 10035244958226898321416) (lf 16644177936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 92919941079177) (lf 127008023044231) (lf 7449927759)) (node (node (lf 47830836371463) (lf 14362001443) (lf 47830836371463) (lf 47830836371463)) (lf 1450033) (lf 6510223377) (lf 139105067180221)) (node (node (lf 981886983952621714) (lf 15033172035) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107986125593821334) (lf 16846119067) (lf 3326235))) (node (node (node (lf 22541666164741) (lf 3473761) (lf 22541666164741) (lf 22541666164741)) (lf 1859747) (lf 864796144030826654) (lf 125909249589412)) (node (node (lf 10134659219) (lf 10201423896) (lf 10134659219) (lf 10134659219)) (lf 1532077) (lf 1794253) (lf 130857723101360)) (node (node (lf 118208171532435) (lf 98967321215016) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766673) (lf 14698569875) (lf 141304224751809)) (node (node (lf 121506840682645) (lf 14362173526) (lf 121506840682645) (lf 121506840682645)) (lf 9224227824150620029082) (lf 14832853149) (lf 3162411)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 122608365609119) (lf 2031851) (lf 122608365609119) (lf 122608365609119)) (lf 139101174472891) (lf 6510338127)) (node (node (lf 9887797121271134789636) (lf 3219847) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8412526040113556504708) (lf 1153027620096835744) (lf 843817)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 12684992677) (lf 14832738501) (lf 16712130775)) (node (node (lf 119307817394327) (lf 126455917625396) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 9076798002144061571270) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 106113677910169) (lf 9298023808194401632412) (lf 122609976598687)) (node (node (lf 87420906365063) (lf 9663963152) (lf 87420906365063) (lf 87420906365063)) (lf 127005875364007) (lf 1630279) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 11274616867) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 16040730831) (lf 1007675)) (node (node (lf 10404369013426501148690) (lf 12885450816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1499191) (lf 1117015867454570648) (lf 3211543))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (lf 8264866511433774596240) (lf 4228243487) (lf 9445746397716005126304)) (node (node (lf 97317584773261) (lf 10200834072) (lf 97317584773261) (lf 97317584773261)) (lf 792726454291169416) (lf 663623) (lf 16040911055)) (node (node (lf 84023517438318590189256710) (lf 15301640227) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605713) (lf 15101206733) (lf 1153060609606910172)) (node (node (lf 33537050976269) (lf 15435874371) (lf 33537050976269) (lf 33537050976269)) (lf 4094124083) (lf 53332555816989) (lf 3522845))) (node (node (node (lf 1677860873) (lf 3309923) (lf 1677860873) (lf 1677860873)) (lf 55528894308389) (lf 1441187619047702576) (lf 7449927779)) (node (node (lf 10403111059) (lf 86871887822876) (lf 10403111059) (lf 10403111059)) (lf 1925295) (lf 1925327) (lf 1007699)) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (lf 12953460905) (lf 14832836757) (lf 17249018081)) (node (node (lf 8117288054694580748428) (lf 125359358771296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311931) (lf 15101304989) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x164a513c44d0901 0x18642c94a29898a 0x56c0044a2b8996 0x182c48e4a2d82aa) (w 0x28be1fc84070eca 0xf461e8870d07b1 0xf663e5889b10e9 0x10cc1de4a318c96)) (q (w 0xf52519c1350526 0xa341de4a35872a 0x1cdc3b64a37826a 0x1db251dc45d1473) (w 0x21642cc4a3d8dfe 0x65451fc7c70f4e 0x2ba521c61d1483 0x18742cc4a458a46))) (q (q (w 0x29264578858948f 0x1f1c525c8af1035 0xe240c883c3149b 0x28ee3118a3a949f) (w 0x21cc528c8a51145 0x192c52ac74b14a7 0x1ae635c85e314af 0x2966291851f0409)) (q (w 0xbcc22d82a30781 0x1e4c3f387fb050a 0x243c487910f16 0x1c3438b86908fcf) (w 0x29760a8819094b7 0x141405880c301c9 0x1b0401f84bc8187 0x1d043af85850b0e)))) (q (q (q (w 0xfac0eb4a5f8ade 0x1f1a530c1ff040e 0x29962ca8a639492 0x299e3b687010785) (w 0x1e7c3d188b31042 0x1652534c85d10be 0x1c442c34a6b8e06 0xf0a537c75f14db)) (q (w 0x29ce0ac8a718712 0x228453ac8af1159 0x29e63a7876d14ef 0x169a53dc7370c5a) (w 0xea22d0c5a10e16 0x1c0c20385a78226 0xe741cd81d494fb 0x291e0a58a4694ff))) (q (q (w 0x2a063d388ad0edd 0x6ba541c7070ebd 0x11ac1824a858482 0x8fc0d7446588ca) (w 0x1f6645287d8950f 0x273a544c1330b0d 0x2a2e503893b048e 0x1f6e40a889b0fb5)) (q (w 0x2a363d388ad0ee1 0x2132547c8a51065 0x8fc4994a91913e 0x21c2549c1af04b2) (w 0x2a5e4568a95915e 0x22543824a998c9e 0x22b43b648958f4e 0x205254dc8310f4e))))) (q (q (q (q (w 0x2a4c4e24a9d9136 0x964120892a9527 0x2042549c1af1526 0x1b043394a9f9496) (w 0x2a5654a88589543 0x2a044384aa38b26 0x2a9643d88789503 0x2aa63278aa79072)) (q (w 0x2a3c4094aab8906 0x17241f181be955b 0x172639383d487c7 0x1da2557c7370ed1) (w 0x2a643b64ab18dfe 0x2ad645288729567 0xc1255bc7370ed5 0x9c4143828f141e))) (q (q (w 0x2aee38f87309573 0x1cdc55ec44f0ed9 0x2b064578830957f 0x22b43d388310909) (w 0x1efe3df815c9587 0x8a2562ca4b1061 0xa1c1824ac7846a 0x2b2e09989069593)) (q (w 0xeda566c61b0c99 0x2b463988acf8e1a 0xf02569c3710609 0x121219cc33d0672) (w 0xdfc24f4ad5889e 0xe961c483a495af 0x25da56cc7010ed1 0x1c843984adb8266)))) (q (q (q (w 0x2b7e360876695bb 0x193a570c7130ec1 0x1e8c3ee4ae39546 0x1ffc43788528fbb) (w 0x1cba572c2f309e2 0x1c843974ae78e3e 0x49c1cc83b695d3 0x2bb6093801c95d7)) (q (w 0x1d8a577c44307a9 0x1e6c4004af18856 0x15b42c3480185e6 0x2bd651e859295e7) (w 0xc1257bc4370ec5 0x22643e04af98e86 0x2b2e0968aca8f83 0x249257dc60b0b0d))) (q (q (w 0xe541db4afd846a 0x1f163cd87c495ff 0x204a580c3170609 0x27ac00e4b03914a) (w 0x1b1c3b349eb92e2 0x1a5a583c60d160b 0xf42584c2b90e4a 0x2b044564b0b8562)) (q (w 0x2c3e561876e961b 0x2c4612682351265 0x2c4e138827305c1 0x1cca58ac24d0351) (w 0x18e42d04b178eea 0x2c6e39e876c9633 0xf5a58ec6c10de5 0x1db258fc70b0e32)))))) (q (q (q (q (q (w 0x180432c4b218e02 0x1ffe3ff82f29647 0x1bf2592c5450dc9 0x1652593c6c906ea) (w 0x21644568b29947a 0x4ac0d84b2b8f4e 0x24bc00e4b2d8496 0x179c0f3492f9246)) (q (w 0x2cc639383d6965f 0x2cce13982751292 0x127a59ac37f05c5 0x120259bc24b0862) (w 0x2a744534b39958a 0x10543a783a9153b 0x1cdc59dc1130bce 0x2cfe54e874e967b))) (q (q (w 0x1202576c13b15d9 0x1e744198b41889e 0xe241d48b439026 0x2d1e2f3874e968b) (w 0x1d325a4c7370e9d 0xe9a5a5c6b70e6e 0x29dc3a64b4d9686 0x2d4636986f6969f)) (q (w 0xf0253cc73714f1 0x20443d3881b089e 0x20c42404b53874e 0xd241a2849496ab) (w 0x113c59c83c096af 0x228a5acc3891673 0x2d6e2408a8f951e 0x19025aec1290361)))) (q (q (q (w 0x8a42a18b5f8baa 0x1d1438d4b618462 0x179c59f83a696c7 0x164a5b2c737082a) (w 0x1e9c42c8b678c36 0x13c4548888896d3 0x2db62298b6b8dba 0x1e8c459885f15e9)) (q (w 0xf0440f88210f3e 0x21723d1c44f0c36 0x2dbe4598af59136 0x1c043818abd0b26) (w 0x1cc23d1c61b0f46 0x11542424b718e3a 0x2dd644d884496e7 0x207e459889b103d))) (q (q (w 0x23725bbc76d0782 0x22643c84b7982b2 0x1c6a5bdc0090ff6 0x10d41824b7d8e8e) (w 0x2e063d188e696ff 0x108c5bf4b838572 0x13c42ee864a96ff 0x1b74444878f109a)) (q (w 0x22cc51c876908a6 0x186c47588f710ea 0x114c36e4b858e6e 0x2e1e39b8a390ed2) (w 0x8c4119823714fd 0x11b45be4b8987aa 0x55c46e8b890796 0x23e4516800911ce))))) (q (q (q (q (w 0x28b609f88eb11be 0x1d2a5bec6b70e99 0x143c28887a71142 0x213c5c384f1115a) (w 0x1e443c787931112 0x15a407a8a2d0f1a 0x1cdc47588f70ace 0x143c324451191fa)) (q (w 0x1e9c3cf8871170a 0x2e2e30d885910ba 0x21d43cf87f305a5 0x41a3f9c3610c9e) (w 0x49c1cc80b103d6 0x25c14d80e901ca 0x22e4288801f003a 0x9e42b3813f0fe6))) (q (q (w 0x164c2cc86c50dde 0x13945c586730cee 0x9cc25f84ad0966 0x23f430d80690542) (w 0x7ae47186a111e6 0x21d45c285e30c91 0x2a645c344e58c36 0x243c6878f1112)) (q (w 0x144407a85928a23 0x13a42cc807300f6 0x13943cf884510ba 0x23dc46f84bf03d6) (w 0x238c47e861b11d6 0xf541f8874680e7 0x745c0839d0e36 0x1e4c3c88a2d003e)))) (q (q (q (w 0x15ac09f84f1109e 0x164c2cc85670ad2 0x2e1445c879f10ba 0x12fc03985550aae) (w 0x23dc47c82a104e6 0x14ac27e84f311d6 0x13642a1853b0a8e 0x23bc30d8069095a)) (q (w 0x1dcc4748b8311fa 0x1cb4150867d0f02 0x1a2c5b885ad11de 0x1922039c71d097e) (w 0x294c3a740f594aa 0xee2272c65103d7 0xe241d345119592 0x1fce451874c8f1f))) (q (q (w 0xb92516c3950771 0x17e42ec4a55811a 0xe5c1824ac9838a 0x2e0e1c483c09703) (w 0x2e1621284390609 0x2aca5c5ca970ed9 0x1e62559c4550c46 0xe6408347998f36)) (q (w 0x19d437782e48f37 0xc7c1824b8d851e 0x28d41dc83b708da 0x48c00e4b8f872a) (w 0x2e4e1cd871a9723 0x22d45cacaa50c91 0x2e6651d8623172f 0x217a14bc2970ced))))))) (q (q (q (q (q (q (w 0x2e6e410885f90f6 0x2e0a5cec39b0609 0x2ad44094b9f889e 0x2e8613c83aa956b) (w 0x1cb25d1c6a111e5 0x118c24c4ba58e3a 0x2ea635088e2974f 0x192c5d5caa70901)) (q (w 0x2a8e551864a975b 0x1d3a5d7c3f90935 0x2ab42404bb196b6 0x192a5dac3a91767) (w 0x2a543254bb783d6 0x2eee2d6872a9773 0x1d325decb9b0b31 0x10242438bbf951e))) (q (q (w 0xe242048b389783 0x2f165cd83c49787 0x2f1e0a883890b32 0x52c5214bc98c36) (w 0x1fce3ce87f29487 0x25dc49380831485 0x2f3611b822c9797 0x11923e7c7a50f9d)) (q (w 0x8e424f849d085a 0x2f4609f8194979f 0x1e4c5e9c7910011 0x2f56127849e8f27) (w 0x125a5ebc6a1138d 0x1bca5ecc349068a 0x28c40cb4bdb8aca 0x25dc350899c9463)))) (q (q (q (w 0x1bec28d86d297bb 0xbdc3a34bdf8dea 0x2f8e0e1822c97c3 0x24c25f2c07d0329) (w 0x2d8a5f3c61b0c46 0x20044484be98ae6 0x2fb635b86f697d7 0x4fc0c84bef8aa2)) (q (w 0x2fce2a886f697e3 0xf525fac0831209 0x2fde13982bf173a 0x1c6a5fcc3950769) (w 0xc145fb839b07e2 0x1fd25fdc2bf04e6 0x1e9441147f58f4a 0x2ff61cc801c9047))) (q (q (w 0xc1251bc3b7146e 0x1e044bd4bff856a 0x300e0e182029803 0xbca3d2c7a51031) (w 0xa545fc4b7b96f6 0x1fee3fd82f2980b 0xc12603c84f09e1 0x10841824c098836)) (q (w 0x28de51b84338866 0xef41db828d17f9 0x1c4c1f6851097fb 0x7142ec45118d6a) (w 0x204c45287c89817 0x303e01e83b6981b 0xeda608c035012d 0x1dcc3964c13863e))))) (q (q (q (q (w 0x305e3bb872c982b 0x211a60cc03305c9 0x4141d048479126 0xe863808abc820b) (w 0x121260dc0a1040d 0x1fc4614c1d906a 0xf643284c1f8106 0x1b3c33a4c21832e)) (q (w 0xf1c52681949847 0x1e2c3c48008949b 0xedc01e8b908f13 0x1e2e1ca843317f2) (w 0x2d9a5c8c1030e35 0x2f244de4c25897e 0xe245e28596984f 0x4fc2cc4c2982a2))) (q (q (w 0x4fc2218a349857 0x9cc15f878a985b 0x9cc51b82c48f17 0x1e744518b48946f) (w 0x30c65a08833185f 0x1f2a619c14d0329 0x30de41a8c359136 0xf1a61cc39b07ed)) (q (w 0x186c5514c3b889a 0x30fe0a58928987b 0x2faa620c4ad09b1 0x1db419f86dd0892) (w 0x1e40cb4beb8ed2 0x121c56088589887 0x16646168a3c9583 0x186c42c88ad16ce)))) (q (q (q (w 0x4242ed8586985b 0x311e1838bfa988b 0x26a44c98bc91385 0x312e3b98ba49893) (w 0xe642c580370039 0xc641dc82e50e32 0x31365768bfd050e 0x1c6c14685710039)) (q (w 0x31345c08aed0772 0x13f427f8a370c1e 0x14442d684d909e6 0xae415a8bfd0e62) (w 0x1a4576868b0e3a 0x30f251bc4ad04e6 0xc141f6871b0ace 0xedc482831f0bce))) (q (q (w 0xb141ca878b145a 0x9cc38e84bf095a 0x1e2e4c5868b00d2 0x1e7c4598abd1801) (w 0x2d9c39b861b10ba 0x1d1c25f871b0ace 0x2e064bc898b131e 0x24944bd84930461)) (q (w 0x1e7c4598a3b157a 0x1cdc30d859910ba 0x12fc5c08399030a 0x150c2a384fd131e) (w 0x25e40a884ad09b2 0x21c432541859302 0x16642ed8bb89703 0x74020861b0b16)))))) (q (q (q (q (q (w 0xedc1de87190732 0xafc4bc8151030a 0x26043c582fd0692 0x1c7425f87310b5a) (w 0x1a457680730d16 0x263c5d284ad04e6 0x6166258647146e 0x2d443c5c4bb0ced)) (q (w 0x2bb41dc8399003a 0x12b426c853b09e6 0x7414c8b5097fb 0x13cc38d857116a3) (w 0xec425684d90a76 0xbd417f834517fa 0x1a4346868b1896 0x165a5fec71d04e6))) (q (q (w 0x1d1c5fe4c018e06 0x136427e82fd1896 0x2ff603482ff095a 0x2ff4626c5ad0e61) (w 0x1c746264bfd8e3a 0xef41cc8b50989f 0x9cc576868d076e 0x2ff41a282f51896)) (q (w 0x313c26c853b09e6 0x2d4603482ff095a 0x2ff62438c370329 0x314e4e18c518106) (w 0x1f1c62ac0830329 0xd5c6298c2d0f4e 0x7414c86d30dee 0x1c6c51a8571027e)))) (q (q (q (w 0xc1420d83ed07ce 0x136427984ff0a76 0xedc18f85ad07f2 0xb141ca8a2d0e62) (w 0x2bb451b818516a2 0x191c38e84bf095a 0x1a2c346806904e6 0x192a0c2cc4b00e6)) (q (w 0x179c5c04a378c36 0x2d4608a819695db 0x193c3a6835717dd 0x20c443888a1090e) (w 0x1e9c40d83c49703 0x2fbe61389fc9037 0x802613c0691881 0x1e044e14c2d8382))) (q (q (w 0x313c5f78bc91786 0x12fc15080731896 0x1d1c082871a9793 0x151c2a182330386) (w 0x2cec4848c2709fa 0x159c381813f0886 0x2d9c2cc8a391252 0x1e9c42c88ad148e)) (q (w 0x1e0462484091702 0x2f244dc89af0c36 0x12fc6278bef0e6e 0x1a3415082730e3a) (w 0x61462580730d16 0x2f2605280e6820b 0x2fbe1d487010e9d 0x31263ce88131146))))) (q (q (q (q (w 0x314e2cc8a950c9d 0x315e0f287d90f91 0x179c59d87031879 0x1b143394c598e6e) (w 0x159c4e384b317f6 0x21142c986a109d2 0x21d43d3879f10b2 0x273438e864f10e2)) (q (w 0x39a422c2b912f6 0x740548c5b86f6 0x8ac23681c1060a 0x155c46482371712) (w 0x2904495813f108a 0x151c29d85431486 0x12b426c808309fa 0x1a4139871d097e))) (q (q (w 0x273415f80730d16 0x186c08282b912f6 0x12fc62c890b1386 0x31343c089c300e6) (w 0x1e044e848458e3a 0x211662588451713 0x162c35084bb1425 0x29fc00e81ed03d2)) (q (w 0x2d841198719073a 0x316632384ad07aa 0x7435082971425 0xc1438d85710af2) (w 0x31641e5846d0e8e 0x1a413984ad0e62 0x12ec2c642979446 0x290409f82968797)))) (q (q (q (w 0x20c521861b127a 0x12fc27e85470a86 0x1cc15f868b0e3a 0x27f408282b9131e) (w 0x1a425684d91896 0x2fea14bc71d189a 0x2f8638886b517c2 0x1adc5fdc3570ded)) (q (w 0x228c41a874d090e 0x1f243e5879d0f3e 0x1c745f0813f0322 0x13f439a84090d16) (w 0xa5c6278c270a76 0x1cc6258105108a 0x81447f4c598d1a 0x20d45fd848698bb))) (q (q (w 0x8023e5c7cb0f3e 0xe145fa820501be 0x1d1c17b83f507da 0x1adc3e581950dee) (w 0x11ec3a7874d0bb6 0x37e09f87350d6a 0xe1622a80831249 0x1bdc3a382f70da5)) (q (w 0x2fee25d87cb8d6a 0x3943818597119d 0x19dc13c8039074e 0x176c32880d50f96) (w 0x5d400e8bfb0b16 0x121c0368357070a 0x21cc40a81950902 0x1e7c42c87c91066)))))))) (q (q (q (q (q (q (q (w 0x228c45387a70f3a 0x12b409f80df1142 0x37e3888409097e 0x12ec1fa81070039) (w 0x1c4435a87cb0e8e 0x37c5f043858e26 0x151c29d8c590212 0x1c7461384f309fa)) (q (w 0x1a2c346806904e6 0x41415f82b91896 0x313c422829700e6 0x11543118a3881bf) (w 0x311c5f5479d9262 0x159c49c8921027e 0x186c5b38a470b32 0x216445687370f3a))) (q (q (w 0x13fc345867d097e 0x2d2c37b479d8a56 0x20c4450848706ae 0x1a343ce87a70f3f) (w 0x1e7a3cec53b0812 0x20c0cb479f8812 0x8c23e5c1130f4f 0x20c11b8195027e)) (q (w 0x162a40ac8cf1222 0x176c453c3a90212 0x2d9c32587030ace 0x228c45288730c36) (w 0x24e6455883d1032 0xd843e588150f39 0x13442a385430e3a 0x22943e4810500e6)))) (q (q (q (w 0x1bdc35b874d1146 0x1024346853b06ae 0x24e44c082970e6e 0xd5c37b86b70e9a) (w 0x102424084870886 0x1cdc3cf88af10b2 0x12fc346853b09a2 0x1aec5f5479d852e)) (q (w 0x24fc4c089850c36 0x229a3e5c6a70e6e 0x27ca40ac7030ace 0x20545b388a78d42) (w 0x1adc2ed86730f96 0x204c451874d0e9e 0x1cdc3ce8833114a 0x1e7c4578859115a))) (q (q (w 0x1a3434584bf0cfa 0x1024268853b0a56 0x186c4c0479d852e 0xec07288d28f3f) (w 0x15c400e84bb006e 0xe141d383870e36 0x65c09f810905a2 0xd8404186a1032a)) (q (w 0x22ac41e88190f3e 0xd5c37b86b70ea6 0x1f2443984870c96 0x12b438e82731066) (w 0x312c346868b00d2 0x151c29d84fd09e6 0xa5c204807309a2 0xa5c2048c2f0f3a))))) (q (q (q (q (w 0x15c41ce871a85a3 0x5140a78bd2870b 0x186c4278a411132 0x276c50689f309e2) (w 0x1f2e04186a112be 0x22bc44488ad170d 0x1cdc4268b81113e 0x25f44c4879f09e2)) (q (w 0x7425d801f0f96 0x178c2ee80df070a 0x10243ce82d10bce 0x19f41398105052e) (w 0x1a425684bf0e3a 0x1344295868d0d16 0x15a461e40df80e6 0x22d45f542978bba))) (q (q (w 0x21e45db887b081a 0xb4630d87370c96 0x494345c1c1020d 0x742b8839d0f3b) (w 0x22643c88009003e 0x178c48384f1109e 0x53c14b82d10bce 0x2644520813f028a)) (q (w 0x2f2c04187a30c36 0x250c4ca89a112ee 0xa8406f8999134e 0x12b425f867d04e6) (w 0x614625807300d2 0x264a039c4d10a56 0x61403988450f02 0x1e043d1899280e7)))) (q (q (q (w 0xae408289991322 0x61425f82a100e6 0xae44bd407389a2 0x1cc39640df9352) (w 0x103c61840738e3a 0x12b462684d8820b 0x1ce38e806900e6 0x1d420c2c871146d)) (q (w 0x205c5f742d18e6e 0x16ec39844d99152 0x1cc23c8c71d0ea3 0x1e4403947cb8b6a) (w 0x204e3b986fa80e7 0x263a40ac1c50401 0x8d40d548198d42 0x213e5d983a6908b))) (q (q (w 0x168a42cc415176d 0xfcc38d48798ada 0x155432443f387ea 0x13c4548886c9133) (w 0xfae1f5843c90db 0x121a451c34b01a1 0x109c60448ad86c2 0x24e618f843e91a7)) (q (w 0xea2548c5bb0e55 0x2b141e34a9f953e 0x16f43984b4b890a 0x2e1e2b685889703) (w 0x1db25d9c40f090d 0xf525e5c62d08aa 0x146c37a4bd382d6 0x18b42cc4be18df6)))))) (q (q (q (q (q (w 0xdac4694bef898a 0x2b9a5fdc49d0932 0xc5c1da4ae78b62 0x302618e87610e26) (w 0x298e5f78a63031d 0x2b92617c0c501d1 0x1cba0dcc1b70372 0x1dfc3964c3d8b6e)) (q (w 0x11d262cc71d188f 0x1a5262fc2f505ee 0x60a630c71d0cd2 0x167a631c00d0016) (w 0x303c5fc4c658c6e 0x18cc2cf4c0f872a 0x5e44f54c678ae6 0x226c4598a3898d3))) (q (q (w 0x288c469485d90ba 0x10b4182489b8856 0xa741da441d883a 0xf5a635c2f7072e) (w 0x2b92636c06700d2 0x1a42637c6d70db2 0x16c0d74c718cd2 0x127c233841c98e7)) (q (w 0x10745d34c75893a 0x31d41bc836d060a 0x127c1bc8464974f 0x15643304c778932) (w 0x31ee0b98b3298f3 0x31f62ac86370cc1 0x6e263fc6030cc5 0x2d45bd41b9816a)))) (q (q (q (w 0x85c0db81b50166 0x12fc34c40b38426 0x6bc01981aa836b 0x32063bf8732836f) (w 0xee41db83e71271 0x11941a2849c9273 0x1192641c42711a6 0x321624c849f06ee)) (q (w 0xdac643c0c506a9 0x109c4698c8308ca 0x1c4c1db4c83990a 0x119c1bc83049913) (w 0x322e24c849f08c6 0xc12646c2bf07a5 0x16ac43c4c8f88c6 0x324e0e182009923))) (q (q (w 0x2c0264ac6c10ec1 0x17434a4b01868e 0xef41cb8b00992f 0x162264cc49f076e) (w 0x1c5c1da4c9b8266 0x327e38b83b8993b 0x2c2650c56d1935 0x1e640044ca38a4e)) (q (w 0x32961b688d28f33 0x234a653c2c307ad 0x32a624f849d08ce 0x11d2655c0c50461) (w 0x115453d4cad87ce 0x32c617e843e995f 0xf4a659c2990771 0xd241eb4cb5869a))))) (q (q (q (q (w 0x1bea65bc395146a 0x1c1c3b04cb98ab2 0x1d0c65b83049977 0x1c946464cbd8e0e) (w 0x33063928a34997f 0x32b651a8cb71959 0x61a609cc130771 0x20ea661c00d0016)) (q (w 0x22dc241883b907a 0x331e2b180ea998b 0x1652664c039040d 0x332e3168bcb16de) (w 0xedc65b8b8f1959 0xc8c3b34cad872a 0x333e3c18ae8999b 0x1272668c0fd0e35))) (q (q (w 0xf4a669c24708ca 0xefc63d4cd580ca 0x335e2fe858698f7 0x3366217841f0609) (w 0x110266dc6991431 0x1a3a66ec2f505fa 0xdc2c44cdf8cd2 0x338e23483d099c3)) (q (w 0x115439b8cc51795 0x1f9641e87e4998b 0x6aa5a7cb4f1471 0x1cdc5e54ce582d6) (w 0x286c207891699cf 0x339c22a8ac299d3 0x32a46528c8a9587 0x109c1bc849e994b)))) (q (q (q (w 0x1d7c38786789953 0x1c4c357876099d7 0x10ac24c83b71932 0x24dc0ac89b49933) (w 0xe541cc818699db 0x291601d8a4499df 0xb1a451c0611145 0x1ad43a342c784e6)) (q (w 0x1b9635886e48e8f 0x19aa26dc4ad09b5 0x12ac25e466b8962 0xb1613982c4897b) (w 0xb22165c2730595 0x12b426e42c984e6 0x1b4e35786d289bb 0xa6a14ec2710539))) (q (q (w 0x9c414f429b84e2 0x2c963588b24853f 0x2eea678c7211469 0x1c843964bbb8e3e) (w 0x313638f8c4c99e7 0x2c02650c5af1941 0x1a9c35f4b0184e2 0xabe13582ae8d7f)) (q (w 0xe4a156c26b0559 0x128c25a439384da 0x12d635486dc8947 0xa12333c6ab0ccd) (w 0x1c845e9428584d2 0x2f4e0a58bee8dbb 0x30225f7c1591875 0x1c945fb4c09886a))))))) (q (q (q (q (q (q (w 0x31ae1808c6a97ef 0x297a642c2431909 0x179c42c4a5f8a02 0x31be3548c6e90b3) (w 0x2e3a641c2431905 0x5c0614b8f996e 0x1f9e13487e68187 0x223cbc7970011)) (q (w 0x1e54004478d8f1a 0xbe3d0802e8013 0xbca3cac7f705e5 0x1ff417947a18ff2) (w 0xd0e401834285e7 0xf921c9c80f0725 0x209c1f247f7904a 0x1fe642584f087cb))) (q (q (w 0x13c23fec84d09e1 0x214c278480390a2 0x13c642a84f0901f 0x172a29cc8570a71) (w 0x21fc33345cb90c6 0x1c1644b87048ccf 0x1fda3f0c8af0fc1 0x229438247f7914a)) (q (w 0x1ed644987b48e0b 0xd0a017c893005d 0x224c29c43439126 0x1f3643d87cc8a73) (w 0x172a3f1c87b0fc5 0x20f43ef45cb90f6 0x1ede41e87b68fbf 0x1e521f2c83d07c9)))) (q (q (q (w 0x22743fc4795913a 0x1e3644f878c8ff3 0x1ff23d0c89f0f41 0x223400447fd913e) (w 0xbce44682f28013 0x1ec2401c88d1005 0x21bc3ea47b190de 0x209643788688fab)) (q (w 0x203a3cbc86f0f2d 0x20bc416480f90de 0x1ece41787b2904f 0x1f5a3f5c82f0fd5) (w 0x20bc3f847d7905e 0x1ef641787bc8fe3 0x72406c82f1019 0x12bc00e44fb89f6))) (q (q (w 0x12ae255801c895f 0x72416c9510039 0x128400e482f93ce 0x12b6256801c8943) (w 0x72258c4b10039 0x140400e44f589ea 0x20f64bf801c8a03 0x72425c9dd0039)) (q (w 0x27bc00e484d9382 0x214e4ea801c90a3 0x7242ac9ad0039 0x23b400e485793c2) (w 0x21a64ec801c90c7 0x72437c9970039 0x243c00e487b919a 0x6e00d8504803b))))) (q (q (q (q (w 0x141243fc9550a09 0x5c28240118022 0x14164b6887e802f 0x20b2335c2770cd5) (w 0x25ac417482d84ce 0x12864a984a0905f 0x199a258c2770961 0x250441e466784de)) (q (w 0x212e4b0884a907b 0x2142426c94d1099 0x2564429485192ea 0x21564a4885490a7) (w 0x218a42bc96510ad 0x2574434486391c2 0x21be4a2886e90d3 0x7243dc8c110f5))) (q (q (w 0x2fdc1e8401d9206 0x223627b8a5e90ff 0x11f2061c00b0185 0x11f62268a73158a) (w 0x224e1c6838b16f5 0x225e1d783a904fa 0xee460980350539 0x5c00d89ea913b)) (q (w 0x12aa44fca1f0022 0x27aa452c16f02ca 0xf0a457c16f02ca 0x1a52460c44d02b2) (w 0x23b615c88cd8e4a 0x240e45b88230785 0x1bf43a183750875 0x243e36087670ebe)))) (q (q (q (w 0x19d41cb86c5087d 0xa3c64f83bd0772 0x25561cc83b892a3 0x4c441e496b851e) (w 0x13144cf496d8242 0x15ac263879292ff 0x23024cbc5950b32 0xa341dc49ad8712)) (q (w 0x241a4eac3951383 0x19624ecc409081e 0x15c425549dd8ab2 0x279e2c68a8913c3) (w 0x2dc10981b9042d 0x101c23e41b9842e 0xe2454f8a7288fb 0x297e15c869093df))) (q (q (w 0x323a5bdc60b0ecd 0x127c24c836b06ee 0x323e233849c97ef 0x33d61a3834f01c1) (w 0xe5c67bc03d0769 0xd1c1828c6b98d6 0x326424f84991812 0x33e630885a89813)) (q (w 0x1d9c3b1831d15f1 0x2be62158c08863b 0xedc01e83230539 0x1d9c3b18713076a) (w 0xe5c63583b69813 0xddc1b5830498d7 0x33f60a1879299f7 0x6ea58dc6151635)))))) (q (q (q (q (q (w 0x1c442d241bb81e6 0x3406088819699ff 0x1d0431e85731591 0x15d40bb81069593) (w 0x48c0e083991a07 0x58400487c29a0b 0x342654b864a9a0f 0x50c685c3910785)) (q (w 0x343e30a864a9a1b 0x1d8a688c7030785 0xbcc4144d138e86 0x243dd42f38832) (w 0x20a62ef8d0e8833 0x242a687c1490329 0x161a68ac8c9046e 0x18f444f4d178276))) (q (q (w 0x42c3cb4d198c7e 0x5c00d884c9a37 0x1c041e04d1d8022 0x116622c876c9a3f) (w 0xf0a67ec14d19f9 0x1f941094d218292 0x29d45334d23916e 0x299e43e88711046)) (q (w 0x1a9c356874d1441 0x148c01d84bc9a4b 0x349e09c82070b16 0x1d3a694c6ad0e95) (w 0x5f44f54d2b8e76 0x6046344d2d82ee 0xcc419a876a98d3 0xcc419a876e9a5f)))) (q (q (q (w 0x34ce0bf85a49a63 0xcc41978d1f1a5d 0x34d63ca88049a3f 0x13c2643c46f190d) (w 0xd345bf47c58f8a 0x13c269bc2730d62 0xcbc1e3480d901a 0x1a9c6944d398662)) (q (w 0x34ee18587529a53 0x46a695c3ff1a55 0x1e4c40444198832 0x34f62a98c069013) (w 0x1d8a69fc42b17f1 0x1da26a0c3bb0e26 0x1db26a1c6ad0d52 0x351e2248d458e7e))) (q (q (w 0x35261988333042d 0x1da26a5c56d0b15 0x187c3278d4d8a62 0x354622484809a9f) (w 0x12aa6a9c0ed0831 0x111c2404d558082 0x1b2414e4d5787fe 0x30ce0378c329ab3)) (q (w 0x34ea6adc6230c95 0x12cc6a54d3b861e 0x357e3e681909abb 0x21426b0c7271469) (w 0x25d444d4d638276 0x8e40eb489b8856 0x15b409c858a9acb 0x35a6221876c9acf))))) (q (q (q (q (w 0xf6a6aac2711aa9 0x273468e4d6b82fe 0x35b644584b49a3b 0x1daa6b7c61f0ed9) (w 0x147c3074d718e7e 0x15740734d738b12 0x13442a74d75818e 0x18fc063855d0dbe)) (q (w 0x203c44386be9aef 0x35ee44884b49af3 0x35426bec3d90329 0xd743ff4d5187fe) (w 0xafc3484d7f86b2 0x5c4294d818dc2 0x360e4fc801b0022 0x125a6c2c467092d))) (q (q (w 0x103c48e4d8788d2 0x362e3508a109b13 0x36363938c690b45 0x12026c7c83b0901) (w 0x22dc3b64d919536 0x351e6a38ae49b27 0x365661a88350901 0x227a6cbcc37032d)) (q (w 0x1d922fcc60d0bf2 0x34642d04d998e86 0xe841e14d9b9a5a 0x20c41d0ca4b14ea) (w 0x4e457f4d9d890a 0x1d0444f4d9f8852 0xe0c121849a9b43 0x369636a87689b47)))) (q (q (q (w 0x1a54347834d0609 0x1d8c364870f0e86 0x1b7c44f4da78ece 0xfe422184969b53) (w 0x36b640f8a3a9b57 0x161c2c4851f0979 0x36c600681271b5f 0x1574307823701c5)) (q (w 0x2d226d9c4fd018e 0x1d0c3b04b5b96b6 0x36de3b98bba9b6b 0x1a5a684cd091471) (w 0x365c2424db98dc2 0x2dfc36487609b77 0x1a844d94dbd860a 0x37066268d8a9b7f))) (q (q (w 0x188c6e1c737176d 0x371e00b8d549b8b 0x147c6e4c0110979 0x2ec26e5c5870b12) (w 0x12025d8c5e7081e 0x18544074bbf977e 0x18546034dcd8c3e 0x16b42c34dcf8c3e)) (q (w 0x30d40c64dd18ada 0x2fec1a888d29ba7 0x320e1218c851906 0xc126eac5e70c95) (w 0xed26ebc37906da 0x1cb26ecc27504e2 0xf643274ddb8f02 0x4ec00e4ddd832e))))))))) (q (q (q (q (q (q (q (q (w 0x10a41de4ddf8272 0x20c452583c29bc3 0x379609384ac9bc7 0x377a547ca8f090d) (w 0x113c1d04ddf824e 0x1a3c1a682c48743 0x30d460e4de78d2a 0x19ae359866a983b)) (q (w 0x27226cec44f1b39 0xeda6f4c9c70d3a 0x15d42574cf799ee 0x192c54b87689bd7) (w 0x37be05382069bdb 0xeda646c46f1919 0x229a6f8c1390866 0x2fc07048a79b82))) (q (q (w 0x37ce54b8a389b83 0xed26fac1491261 0x1c343b08cf71ab2 0x20341b14d598e0e) (w 0x52422683c29bef 0x37ee29084bc9bf3 0x37f60a4844d042d 0xf0269acd3506c5)) (q (w 0xf126ffc44b0552 0x1fec3cb8cfd0556 0x2344264e018ffe 0xc40734e03810e) (w 0x28cc3694e0581d2 0x121a703c521097a 0x18843274e0986be 0x383615883d29c17)))) (q (q (q (w 0x1d3261dc1491875 0x1e043994e0f8812 0x384e2ab864e9c23 0x39c07480310161) (w 0x38563ba872a8063 0x11ce23982fd08ed 0x20f223bc77d1931 0x1d7a64cc16302d2)) (q (w 0x1c8470a4e178ef2 0x17f42c64e198b7a 0x3876360875e9c37 0x107c66c8dd7191d) (w 0x1c946534e1f9916 0x29ee2ed8a7a994f 0x3102710c1730355 0x17426d4e238a76))) (q (q (w 0x325e02d8c969c4b 0x1652713c6c30df9 0x38ae4388e299492 0x6b2529ca530c99) (w 0x1652716c3d700b6 0x38ac3254e2f8dfe 0x38c60b985a29c57 0x188c719c73710b1)) (q (w 0x179c20a8a789c6b 0x38de37f8bb694f3 0x6c270fc77b1c3d 0x3141144e398116) (w 0x1cbe3b9872e9c77 0x2c7e0b98b1f0b49 0x136a71ec4c518a5 0x16942d18e3f8a86))))) (q (q (q (q (w 0x390e3cf8dc29c83 0x39160d580590361 0x1040d884930779 0x1bfc7154e47806e) (w 0x304c14e4e49976e 0x15bc2c54e4b8772 0x393e52d83d29c9b 0x394636282950ce9)) (q (w 0x394e34780730d21 0x13c272ac6690ce9 0x22c0d34e578f7a 0x19a43394e598252) (w 0x32d61a88cb49cb7 0x39760ba817b1079 0x20f272fc56d0b49 0x3182730c13b024e))) (q (q (w 0x33546784e638586 0x38a266ac3950e42 0x193c55988710dfe 0x399626285989c53) (w 0x192a733c0650591 0x176c39a8e699716 0x19a47294e6b8ec2 0x53c3cc4e6d8e3a)) (q (w 0x301c2788997028a 0x1b045418c149cdf 0x39ce2d58af29ce3 0xb2273ac4631601) (w 0x39d45fc4e77868a 0x333e2db8cce9ceb 0x397a73cc5fd0ecd 0x88c0ff4e7b8302)))) (q (q (q (w 0x15a4715421d843a 0x39fe2ee86131cfb 0x103469dcd3b090d 0x3a0e0a885969d03) (w 0xea2742c6690e35 0x113c1e14e878712 0x357e6af88169d13 0xfc2c34e8b8752)) (q (w 0x11741094e8d8b0a 0x28ec31188b70fca 0xb8c1be88ca9d1f 0x3552465c06d00fe) (w 0x3a461de83b70732 0x162a749c1130321 0x113c5344e959d22 0x12947414e978c36))) (q (q (w 0x1ddc5784e99894e 0x3a761a982309d37 0x2d0274fc5b91511 0x158c32f4ea1880e) (w 0x103c5a44ea38ef2 0x2763d4809c9d4b 0xef23d4c0cd0461 0x1c8c2d24ea7851e)) (q (w 0x3aae191829a9d53 0x6aa756c4310ecd 0x10c43b14eaf847e 0x3ace338858a9d63) (w 0x1ea275ac4bb0b15 0x182c3b247a98c76 0x3ae621787609d6f 0x1cca75dc7070e59)))))) (q (q (q (q (q (w 0x150c2d24ebd8b76 0x16b42d14ebf8b46 0x299c3254ec18e3e 0x792761c44d0292) (w 0x335a3edc3a90fb6 0xe246904ec58b6e 0x3b1e38e872a9a43 0x3b262c3851f0b11)) (q (w 0x1bda6b9cd730b0d 0x1c2c3984ecb8dc2 0x3b3e62689d29d9b 0x1212768cde30901) (w 0x16f46404ed386c2 0x16f43c187329dab 0x3b5e5d289de8b7b 0x1cca690c45d1a41))) (q (q (w 0x3b6e3bf8ed98b6e 0x163276cc7831db1 0x19c2d14edd8bf6 0x134c2d04edf8b3e) (w 0x15b42d68ede9dc3 0x1f8c4104ee38e3e 0x37e422682131dcb 0x5f42d44df98292)) (q (w 0x16c43bf872a9dcf 0x1b0433a4ee98e3e 0x3bb603285a49dd7 0x1e044f68abf137d) (w 0x2d9c42f88b50ee6 0x3bbe25384a50c36 0x1c2c3954ef193a6 0x12f2762cec51de7)))) (q (q (q (w 0x65277ac6c10d8e 0xa9c3d14ef780fe 0x129c2528b669df3 0x3bf630d8abe9df7) (w 0x16a277fc08905c5 0x4b457d44d389a6 0x3c0e2b685af1e03 0x1d8a782c4650929)) (q (w 0x139c6294f078e22 0x1c1c3888ede9e13 0x84c77283c29e17 0x3c3e20784809e1b) (w 0x3c4612984290401 0x47c1cc8575020d 0x15c42c34f1382ce 0xb741a4849c9e2b))) (q (q (w 0x1b046da4f1786d2 0x3b860b88ee09b6b 0x19a433b4f198c6e 0x3c763be8af09e37) (w 0x161478fc7110ebd 0x2e02790c5170a36 0x9643304b818e3e 0x3a261c48e889e47)) (q (w 0x1ccc4f44f2582a2 0x3b7a793c9e90efe 0x16dc7934f298ae6 0x10241d34f2793d2) (w 0x3cb654c876e9e57 0x275c4d58abb1de1 0x3bc62dd87331e4e 0x19dc797c5810771))))) (q (q (q (q (w 0x1a6c4ed8f31851e 0x1c3438e873313be 0x2902799c72d0e12 0x186c74b89bf1196) (w 0x12942538c290542 0x3bbc74c8f33132a 0x26ac0a88f2713ae 0x3aa465cef111d6)) (q (w 0x3a662b08c29814e 0x232c4be869f1dad 0x3c9c4eb89ab1dde 0x14fc37a48cb9d9e) (w 0x253c69a49ab8dfa 0x232c4f449e393c6 0x34d637186f49197 0x2bca767c4db0b3d))) (q (q (w 0x168a76bc1330b5e 0xe741eb4eef8ae6 0x38b60b78e2c9de3 0xf6a793c77915bd) (w 0x1c843a84f338e4e 0x190a79bc9e91e6b 0x17f42c24f398b9a 0x3cf615c83d69e77)) (q (w 0x6b279fc1330771 0x2c7a7a0c037007e 0x2c7e393805b00ba 0x164a7a1c4f70c85) (w 0x3d1625384a50c3a 0x21e27a3c71707ad 0xe1c1d448798e4e 0x3cde79b88ca9e93)))) (q (q (q (w 0x3d2e147811f0771 0x41a7a6c3210535 0x19d27a7c5770392 0x3d4e3348f518d8a) (w 0x19da7aac28f1459 0x10242404f578b02 0x3d6e53583c49eb3 0x16842d184d71bd5)) (q (w 0xd945694deb8e46 0x1b841b486f495a7 0xb8a7aec767170a 0xf4a7afc2b506d2) (w 0x1c8c6204f618e4a 0x13c27b1c6910d26 0x2e4a7b2c5130b86 0x116c5724b938e4a))) (q (q (w 0x10414d4f6788ae 0x3dae339831f1ed3 0x2b7c3af870f0cea 0x3bda7b6c7730d82) (w 0x23b27b7c9a902a2 0x4e41dc4f718cd2 0x1dec3b34f73872a 0x2e146cc4f758862)) (q (w 0x6c4314d99860a 0x3dde47c8011002e 0x1e6e2b881270f35 0xf0a0eac3ef03a9) (w 0x2924525815114d6 0xc9c1f383049ef3 0x3d927bdc7630ebe 0xea43a6802b0f32))))))) (q (q (q (q (q (q (w 0xea27bec3a70e9e 0x75411548939126 0x1cdc20a8b4683ab 0x3dfe209874e968f) (w 0x3e06227861b1651 0x2084411885f116e 0x258c26287a29f07 0x256a3d1c26b0e3a)) (q (w 0x3caa7c2c7a30b6e 0x32b27c3c26904da 0x3e26390896904ce 0x339a04fc515013d) (w 0x229c49f451594ea 0x5e44168cb3051a 0xe5451689570302 0x305e3908c169f17))) (q (q (w 0x654084813f1f11 0x110c6784f89832e 0x16642c9813f147a 0x29d443e864f09be) (w 0x3e243e387cf1492 0x3e3623d861b0106 0x6446a78e570235 0x217c3e78871116a)) (q (w 0x178c2f388611492 0x1c0018e2b0b2a 0x1cdc30d8967129e 0x145c37b40039cfe) (w 0xda47038007897a 0x1047c6893f1eaa 0xfe45db85db0b16 0x4e47b98cb5076e)))) (q (q (q (w 0xe544b482671be2 0x25cc39b861b0e42 0x179c2078bb69c0f 0x159c70389011caf) (w 0xe8c4b987370006 0x1c8460a40038c36 0x103c6f889009c0f 0x28e445b883b0902)) (q (w 0x4fc6788cb70886 0x99c70389730006 0x186c390839512d2 0xedc07b882c8007) (w 0xc4534f8d981e 0x3e3e2db8e148007 0x20b433583f119a1 0xa1c15b82b9060a))) (q (q (w 0x1c841ca896904ce 0xe001895a99a3 0x20c26cacd950321 0x240420784810a2a) (w 0x248470389730272 0x255c66a844302f6 0x4ec41645158302 0x145607b85151f23)) (q (w 0xc1408183ed1725 0xa6433482bf105a 0x257c4b18cd507a6 0x1204350869f0886) (w 0x20c0ca87cd1072 0x304c390896904ce 0x28b41ca83b707f2 0x3e225c9c13f0a2a))))) (q (q (q (q (w 0x20d41718c3500da 0x110c1f384811602 0x1c841ca896907a6 0x2e427c4c3f908f6) (w 0xae441685110cd6 0xa347c480650562 0x99c5c9893f1eaa 0x145451683b70e42)) (q (w 0x1a6c4af4511872a 0x25a446982bf12c6 0x1314521451584ce 0x1e0c4ad8b918106) (w 0x20b40ba89210e5a 0x1c847c585150532 0x234c15f896300ca 0x99c288894b12d2))) (q (q (w 0x3dc7c84515945a 0x1947c680650a2a 0x2a946ea4515872a 0x28e409c88b51202) (w 0x333c4ad4b938c5a 0x20b40c089571726 0x248460783b701ee 0x110c233846911a6)) (q (w 0x25a4133851507a6 0x381c4b98721072a 0xb8a28ac5111296 0x335402c80651cea) (w 0x303c1db80f7105a 0x38325c9c39512d2 0x24fc5c988d308ce 0x99c288894b0a2a)))) (q (q (q (w 0x1446390839512d2 0x33c421981271271 0x99c65b896911a6 0x1c841ca85111c0e) (w 0x145460c882c8a2b 0x10cc49c83d7056e 0xc6470388d3072a 0x33c41f38305063e)) (q (w 0x1c842888cb704ce 0x1a7c4b1451592d2 0x4ec41682c31727 0x24e428a893f024e) (w 0x25a413388d30866 0xe541eb8cb71c0e 0x14562888cf10e42 0x256a60cc28f19a1))) (q (q (w 0x195e2a886571566 0x333e03e83611b75 0x7ce07481f301c9 0x256c53a86230ed9) (w 0xd5c242877f1062 0x16c030865703e6 0x333c45f8123105a 0x306449f87310e5a)) (q (w 0x42460783b507ae 0x110c1ca8515076e 0x248470389730e6e 0x32dc133830508da) (w 0x144467889690e42 0x2a942f38d5a80c3 0x12043bf883912b6 0x24840308901081e)))))) (q (q (q (q (q (w 0x99c14a830508da 0x25cc221872d12d2 0xe5428a83b51c0e 0x14446788721196e) (w 0x1843bf800280c3 0xf5c60c893f0e5a 0x14541db8c0f076a 0x33c43908cb7072a)) (q (w 0x1e044a540038a22 0xe679800300c3 0x237a0f9c5bb1935 0x1692001c0031e6a) (w 0x4ec4e0426782e6 0xa3401982e08a23 0x195e15f8c708a2b 0x1652001c00312dd))) (q (q (w 0x2c7c0d7482d9562 0x27063608e5492d3 0x255a558c7190771 0x2b9c399872d1f0a) (w 0x30660a883c4981f 0x31c638e869b12c5 0x2e4a5e2cbc50b29 0x1daa5c9c72d0e3a)) (q (w 0x33462278ccf903e 0x127267cc4bf19f1 0x1dfc6074dbb84b2 0xc4a38ed91296) (w 0x9b41358c18981f 0x1d443868f3e9833 0x1cdc30d87689c1b 0x5447c18c189ceb)))) (q (q (q (w 0x31c4798895e9eab 0x1cb438687090e66 0x2e4e3c08b93127e 0xc4a387a30ea1) (w 0x31344ab8c0f12b6 0x237a3d1cb931296 0x2e4c4a587a31eaa 0x31344ab8c0f12b6)) (q (w 0xe4b78003128e 0x36e23d1c5570ca1 0x4fc2d44b93856a 0x1a4c29d8f62981f) (w 0x36e611f8f0498e3 0x1a44782c5451881 0x3d562dd8e109e63 0x2c0c7c3894b12de))) (q (q (w 0x384a7b1c0031286 0x18747c1c07f1afa 0x93c49088bf0296 0x1c846ed48bf8472) (w 0xc7c389429243 0x3e14490894a9f0b 0x127a7c4c96f1606 0x22fe3c0837f117e)) (q (w 0x25bc45f8ed912b5 0x22fc62a893e917f 0x3e2e3c08ec6917f 0x208448087cd117d) (w 0xe9c1e2811307f2 0x3e244a381510756 0x3d8c46f8f851296 0x250c134826d04d6))))) (q (q (q (q (w 0x13a245fcb030006 0x12cc260862b1a9a 0x258c4428e5b0ff2 0x1a8434f895f0d7e) (w 0x259c4a782e90106 0x1d342e285130d6e 0x9b439b8b49112a 0x1024458884304de)) (q (w 0x3e1c3d288ab1022 0x9b60018943117e 0x1b5415c84431c9d 0x9b44a545c58902) (w 0x258c38e872d0f02 0x251a136c96f0d3e 0x102460c8e750b8a 0xc4a187811296))) (q (q (w 0x22fc458881d1066 0x256c396826d127e 0x25bc38e87310b6e 0x121c2f18df68b8b) (w 0x10243258e130ad2 0x252c36b861b16ce 0x1cb42db878112b6 0x253c17682e90e62)) (q (w 0x1314001894312ce 0x17144b184c50d12 0x9b460c89470e42 0x2074419826f04d6) (w 0x22fc440887310b6 0x2e7c030426d92de 0x1d443998721128e 0x25bc13688df0b76)))) (q (q (q (w 0x250c13588bf103a 0x19a479840618006 0x9b615c87251ee2 0x30644a585bd11bd) (w 0xebc4088a4b173e 0x161c4a383f90212 0x1c1c38587210ec6 0x1dd42db85fd187a)) (q (w 0xc4a1826904d6 0x2f1a134c06112e6 0x258c46f861b098a 0x1c8438e85bb128e) (w 0x250c135872d0e66 0xe134895b0006 0x3db4360857d1cb5 0x9ae388858a84d3))) (q (q (w 0x1844b987730005 0x1860e681068007 0x1202137c53d0cc5 0x14242f642e988aa) (w 0xe001896e85db 0x353c29686ff16cd 0x171639286568b7b 0x255a32bc5510c9d)) (q (w 0x2112001c003189a 0x14fc372468982da 0x25ba421c6f50dfa 0x157c37e40038006) (w 0x158c33048458d8e 0x335a45fc2571103 0x2c1a46fc56d0b56 0x148c25e49018862)))))))) (q (q (q (q (q (q (q (w 0x250e36a8bf2927f 0x251e0d7848d07a1 0x199a475cf3711d5 0x15b476046678952) (w 0x24063bd89009297 0x32324a7c71d1ca5 0x146479049578e4a 0x257e38e8e8492b7)) (q (w 0x39c24b1c7271cf5 0x1a9c7b249678ee6 0x22362fa888c92df 0x391a4b9c13313cd) (w 0x13cc6d949e7807e 0x306630d8e2897e7 0x1a4e34987090d2d 0x36c234bc3991e95))) (q (q (w 0x16dc58b4c8d8ae2 0x147c2918202962f 0x36c61438d3e9a9b 0x346e00181111a35) (w 0x1d9c6a087111d65 0x4e421b860b0ec6 0x371e00d8dc69b67 0x1c442c580411bf5)) (q (w 0x10dc57b8d410ece 0xeaa57bc60b0272 0x1c1c60a4d418506 0x38a6335871a9bef) (w 0x12f4723c5210ecd 0x181c2fa8d1c9c9f 0x1b8436f8b7f1b4e 0x29247ad82a10d26)))) (q (q (q (w 0x12fc3e3871d1496 0x1a7c52081951392 0x186c4e6894d0106 0x270c0a88b17138a) (w 0x1dcc67989a91776 0x292c5248f5a9ca7 0x23a4729897a9ce3 0x39ee34d89c69ca7)) (q (w 0x39ea759c2e5051e 0x3acc701812712d6 0x1f3c7b788c90702 0x2724262859910c2) (w 0x544729872d0e3a 0x2eec4e289c30c36 0x1dcc67989a9162e 0x394e3b98ebd11d2))) (q (q (w 0x13142b581450b2d 0xd8c4f188089d67 0xf7c1e048098006 0x22425749e387ba) (w 0x9c438c8035113a 0x3b060a88192913b 0x3c8636484350ecd 0x165a79bc1450b29)) (q (w 0x4ec6f24f4b898a 0x38e60978e389bcb 0x3d6e2dc82590361 0xb927b1c5e71b89) (w 0xef40478f65891e 0x12727b6c133051a 0x186c4fd4f6f86fe 0x3dbc24882e49f0b))))) (q (q (q (q (w 0x12241724f6f851a 0x3db414683bd1ede 0x162a244c133011e 0x14042558f6d8c1e) (w 0x1941704f6f89ea 0x9d438c83991ede 0x3e1e214842b0772 0x173c7c4c4bd0b15)) (q (w 0x106c215874709ee 0x3e461bf8efe9f1b 0x1ca47144f9380ca 0x2472394c89b1ebe) (w 0x3e34394893b1ec6 0x3e4c7b7816502c6 0x10a421583f90b5e 0x6847c383b104e2))) (q (q (w 0x1ca609984890b76 0x1ca42b88f93095d 0x12240998f8704e2 0x287c56947298342) (w 0x1c647b7806505b6 0x1a5c14783b904ea 0x122409981a10e52 0x10a420d842b0b76)) (q (w 0x2247b281a68e53 0x9d438c889b9ede 0x4cc34b828f0772 0x1ca4214842b0912) (w 0x1c641cc889a9ec7 0x122409983b904ea 0x287a44dc4290856 0x155c5cc4f658b76)))) (q (q (q (w 0x3e1e1598efe9733 0x3e1c7b74f8d895e 0x10a42158f8d1f0f 0x12247b28ad311a6) (w 0x1ca444d82710836 0x17447c44f8d8266 0x15c43cd81d309ee 0x69c11f8f8d1f27)) (q (w 0x10a420d84890266 0x3dba7c6cf630e52 0x22761388133113a 0x3a727b6c4bd1ed9) (w 0x146474ec6f70c82 0x3a72292c4f30a4a 0x14942c585210a2e 0x73c2328f6d09e6))) (q (q (w 0x22742b8879b1f26 0x2b4c7c681a50112 0x226c1388f6511a6 0x106c21487291ec6) (w 0x122409984270856 0x24417145258b5e 0x235c5cc8a248e53 0x162c2ed893b1376)) (q (w 0xedc38c8ea7097a 0x1dec2dd813315fe 0x226c77f84f49137 0xe646ec8b570e52) (w 0x1ca61bf8133076e 0x1dec394824b1f0d 0xc141cc87190912 0x3d946dc83b7072e)))))) (q (q (q (q (q (w 0x4cc1de828706fe 0x1662394c5251bb2 0x694171489b952a 0xc143948ad717b2) (w 0xe5c143837f1eca 0x14941db8dd9077a 0x117459441a58266 0xb6a292c1590c5a)) (q (w 0x69450347298566 0x58c43441a58b76 0x3bfc44e4a9582d2 0x10a4215848905c6) (w 0xb640d8489d851e 0x323444e4b99891e 0x4cc0d28b99051e 0x2b4c3948304913b))) (q (q (w 0x35cc7b785030112 0x10a413a87190732 0xee4213842b0836 0x6942448133077a) (w 0x32342578f6e8a07 0xa3c13884890856 0xb5c0d68065165a 0x1ca60d281330a06)) (q (w 0xedc7488ca119dd 0x6b411f80650e52 0x69409982d70362 0x3e4425542d78a06) (w 0xedc38c83990b12 0x9c40d284890266 0xb5c44e82d70a06 0x9bc32e41a58a06)))) (q (q (q (w 0x157c301865e84df 0x12262d58f3a85af 0x113c1c48de308fd 0xf04028815e8a07) (w 0x25ac646415f8786 0x1742d043c1824e 0x18943b4472980b2 0x18b4416489d8e7a)) (q (w 0x189c2ca496b8296 0x1c542c546278296 0x2e660a58194965b 0x378e32785090c95) (w 0x2ca5f5c00317d5 0xc63740b38006 0x225e001889698df 0x223c4c0030f11))) (q (q (w 0xc3c640098006 0x1e6600187988f1b 0x1e5a3c9c0030f25 0xc3ff47978006) (w 0x6e600181b88fff 0x1fea400c0031001 0xc3ca47fb8006 0x1e8600187a08f2b)) (q (w 0x341a4cbc003132d 0xc6a34d078006 0x2b960018ae49a8f 0xbca6bfc0031afd) (w 0xc20c42f38006 0x354e0018d528833 0x380267ec00319f9 0xc7374e018006))))) (q (q (q (q (w 0x3a760018f669cdf 0x3df2449c0031125 0x154c57240038006 0x23ec2d789fa9d4f) (w 0x16b42dd88ee9dff 0x26d277fceff1ec7 0x317c14f4f658e3a 0x188c5908bb49ecf)) (q (w 0x378c2784f6d88aa 0x1e5c3f782ac9edf 0x219e40188668fdf 0x13c3cc4f7d85da) (w 0x76c0878213042a 0x13c10a4f87822e 0x3e1c176404f8426 0x14c427887f910ca))) (q (q (w 0x1aa4325864f1bc6 0x20e455288310fc2 0x1dbc24089e905db 0x11543118b1b1472) (w 0x176c6e84f879eda 0x2a947a2864b13a6 0x20c441c82ed1492 0x3db40848f870902)) (q (w 0x11543b78a391636 0x19a452f42ed8c46 0x3d162ab88d894bf 0xbb46c7cd8f116d) (w 0x1e5c3f442ed88aa 0x16c470a47e9850a 0x4400b88689c2b 0x13c27b6ca050036)))) (q (q (q (w 0x11146bf4f878f32 0x2e0a7c6c481090e 0xaa436c845b199e 0x1c9c0bc85a2999f) (w 0x147c7234f918aea 0x3e4e13f83aa9c8f 0x3e56171803505b9 0x3e5e1948327040d)) (q (w 0x1a4c5ffc27317fd 0x1c2c0b983d49f33 0x5cc43c4f9b8e32 0x1fe443285ea90f3) (w 0x37ac26d85a090cb 0xea401587e89f3b 0x28c07047e9874e 0x1efa7cfc08b19f6))) (q (q (w 0xbf421d47bf8f1a 0x135c34a4fa185ea 0x301a7d1c7230576 0x2e727d2c6190c26) (w 0x1c841e883d50562 0x2b165628a26973b 0x3cf27d3c44d0786 0x5441e14f3d8e4a)) (q (w 0x1c9452f4fa98712 0x3eae02e8c4094bf 0xedc74887191935 0x1a3a64dc1331c8a) (w 0x35547d6c69100d2 0x1acc3588fac9f5f 0x3b9e26b8ee69f63 0x6c27d9c17307ad))))))) (q (q (q (q (q (q (w 0x2e0a7dac1af01ee 0xe0c5ed4fb7854e 0x1abc27f84f90d62 0x13e63c087330b6e) (w 0x1c7c771856d1d9d 0xf4c73383d497b7 0x3b3e0988f5a9ccf 0x6c27dcc7cd1d25)) (q (w 0x96c3314fbb8262 0x1e0e3c18ae69f7b 0x1662573c1511ce1 0x12fc6154fbf82a2) (w 0x1c9434c8fc187b6 0x288c75b891a9f87 0x13e627c8a1e9237 0x3a0a7e2c2790ce9))) (q (q (w 0x19ca7e3c3c50e06 0x1c127b4c6751ed2 0x6cc1164fc98ad6 0x31ce0328c729f97) (w 0x3f360b381210359 0x36727e7c173035d 0x16626cec61b02a2 0x19d27e8c61b1d2e)) (q (w 0xc0c17f8a0f1572 0x287a17fc6b30d5e 0x281435986b1129e 0x3f4e6888e829573) (w 0x1a3c39885b11881 0x1ac450f871d1f62 0x13fe55c86b309fe 0x3a32244c56d0911)))) (q (q (q (w 0x246a2d8c5fd0ada 0x1ad41fc84070812 0xe541e9491b8d5e 0x3ec60b681a69573) (w 0x287a7eac33f15c9 0x1a6c50b4fd78b6e 0x3f6e50784ff1fb3 0x3f761fd84051001)) (q (w 0x268c2cc891b1581 0xf4c1e88395027e 0x2b0627c89cd06ae 0x292453a8a3d1451) (w 0x110c24288311fbf 0x36744dc87211582 0x27e447c861b098a 0x3f5c50285ad0b76))) (q (q (w 0x285c27c89cd06ae 0x11fa560ca1f09fe 0x1dfc5024aad955a 0x31344fc8d9d1faf) (w 0xd5c56e89b90e66 0x13e450f8ac1139a 0x1d6c0fd843e9fc3 0x2a2416c81b1076e)) (q (w 0xc0c17c8e0d0266 0x1c34385873309f2 0x18ac00142f98ea2 0x27943528737157e) (w 0x1dcc51140038712 0x29d45818a510006 0x20c4419815502b6 0x268c48d847f0a06))))) (q (q (q (q (w 0x27e44dc844f05f2 0x27341ab8c4d15ba 0x3f8447c873309f2 0x285a001ca1f1582) (w 0x262c27f82f98d3e 0x103457240038006 0xf6a27cc3ff0607 0x2902352c443027e)) (q (w 0x1c341da491b8296 0x1a60348eec93cb 0x1acc35782d50ce9 0x262a001cfdb0006) (w 0xe27f800305f2 0xb5635986af0ce9 0x1abc35880030de9 0x1f2e38f87ca89ff))) (q (q (w 0x1dba560c78109fd 0x113c74b8a6b1206 0x13fa776c61b02a2 0x176c5ca4fdb8ee6) (w 0x1c2c55f8587116a 0x3cd43a881331372 0x154451189cd0b76 0xc5608fdb0dee)) (q (w 0x27e430d86af0d62 0x9e416e4b958f96 0xa9c3d2898b074e 0xe245e188b70542) (w 0x3f862048003157e 0x186c7f08f351371 0x2b044e687cb13f2 0x253c50b8fdb1446)))) (q (q (q (w 0x2e544d186b30d62 0x3d2a5cac4ff1fae 0x253c7ec4fe19492 0x1acc35885b7140a) (w 0xbe27f1c7311fb3 0x1ac42db8a05129e 0x3f8c17f898b0d66 0x2ad41d342f98e62)) (q (w 0x186c1c385510c9e 0x28144fc871b0dee 0x1ad42db8c4d0af2 0x288c20480030d62) (w 0x19cc56089cd1fb6 0xb5413c86af0d66 0xbe44d18fd9141e 0x1a1c5bb40038e62))) (q (q (w 0x186c74b8fd114d6 0xb560a8844f1dda 0x285c4dc89f91fae 0xc38e87210e3e) (w 0x2b044e684ff0e6e 0x2e5447c8fdb1446 0xbe62ee8c6e8007 0x183a17fc279075d)) (q (w 0x13fe2c28589025a 0x121a357c12d0355 0x29ac48146b19b2e 0x2afc35aca690d67) (w 0x6ba47cc44f02a2 0x9fc1d34903810a 0x268e03184da9317 0xea24dcc07919f9)))))) (q (q (q (q (q (w 0x186c7df49cd87f2 0x28160868f8693f3 0x1da2507c38b074d 0x196a50bc61f0dae) (w 0x288e2ff86390b56 0x13142b486250b25 0x22163ca88849583 0x1e725cac7971afd)) (q (w 0x1e762b8839d02ea 0x1e4038878d100d 0x11246b8480786c6 0x1fec15287929ae3) (w 0x3f5e2b587929f7f 0x3f660a2814f0f31 0x3f6e39d84030e99 0x1fda7f1c0671881))) (q (q (w 0x12c7e34fe58716 0x1fb27e3c151009a 0x1ffa7f3c2ad0f42 0x16327f4c4530892) (w 0x4dc1e54feb806e 0x3fbe01d82069fdb 0xe9a7f8c5630df1 0x29ac4604ff38612)) (q (w 0x1e4a460c61d02b2 0x4c40d64ff582b6 0x2e0c16783a69fef 0x20ec41187a508fe) (w 0x57c00487c2859f 0x1abe12586ae82bf 0x2aba001c003143d 0x1f0e31585930a66)))) (q (q (q (w 0x302250fc6bb0e99 0x24ca7fcc42b0efa 0x1daa7fdc23904a6 0x383c4e54ffd889e) (w 0xe4e3cb83929fff 0x40062028281075d 0x32f250fc40d143d 0xb0c34a4cbd8006)) (q (w 0x1cd46b483d4a007 0x9cc18250058e0e 0xf541eb846308ce 0x1aac44a50078006) (w 0x10141d748958d5a 0x1cfc22c500984f6 0x402e39e84f088b3 0x1f9a6a2c4571a89))) (q (q (w 0x1f9e13f838904f6 0x199a806c0bf00d5 0x199e26084c5101e 0x1fea507c403141d) (w 0x2f2807c44708a2 0xbfc6755011867a 0x404e3608adf07f2 0x3d3280ac24111fd)) (q (w 0x9cc1e94f4d8072 0x10441d7501784ea 0xe343cc501984f6 0x40760b78850a037) (w 0x342a80fc70f0ce5 0x7842404d0b82aa 0xc160018304a043 0x1192061c0030185))))) (q (q (q (q (w 0xc43f44658006 0x2e3e0018b8e90ff 0x2f7a5e7c003179d 0xc5c24bdf8006) (w 0x10ce0018432970b 0x1072469c00311a5 0xc63a441d8006 0x31de0018c7698eb)) (q (w 0x2c02652c0031949 0xc6454b018006 0x32160018c849917 0x3362669c00319a5) (w 0xc5bf4cd98006 0x32b60018cac96ff 0x425fdc00317f5 0xc57c40118006))) (q (q (w 0x2fde0018bf695f3 0x33ea18ec0030639 0xc00b4cfb8006 0x6e001801a802f) (w 0x36f26d3c0031b4d 0xc6e54dbd8006 0x37260018dc89b97 0x320a6f8c0031be1)) (q (w 0xc6eb4c838006 0x387e0018e1e9baf 0x3dea5d3c003174d 0xc5694f7b8006) (w 0x3d760018f5c95a7 0x36e26ccc0031b31 0xc6e34db98006 0x2e760018b9c9b8f)))) (q (q (q (w 0x3e7a7ccc0031f31 0xc5ff4f9f8006 0x23ac07687be8007 0x2ffe0b188508f7f) (w 0x21ba811c7851949 0x5ec1e850258022 0x4400d8854a04f 0xdbc3708c86a053)) (q (w 0x6c4284c87857e 0x6c00b8856a057 0x8e445d502d8022 0x220268acd150486) (w 0x91c47f488184b6 0x40927fdcffb1226 0x3d42812c01b002e 0x4fc0d54f518516))) (q (q (w 0xa2c362867aa05f 0x4400d883ca063 0x2b5e2158ad6a067 0x127c24c846315a5) (w 0x33645698c8ea06b 0x8c2647d035083e 0x32e0b480cb03aa 0xe9a021c0a10085)) (q (w 0x5c81541d58e02 0xc2423f502b8022 0x1ffa3f4c3a70fd2 0x241281bc3fb080a) (w 0x7543a75039881e 0x40ee263859683ab 0x40f613a82710771 0x2c4658890151225)))))))))) (q (q (q (q (q (q (w 0x405611a823d1175 0x405447f82491179 0x2bf657e8904917b 0x3c6a80ac38105c5) (w 0x3fc100503f851e 0x410e06280e0a083 0x41161b483750609 0xc12823c14b1d25)) (q (w 0x81c10080a50386 0xa3c5fc5049970a 0x11bc2368304a097 0x6c00b801ca09b) (w 0xc7c3b3504f8022 0x407680e89bca0a3 0x414e2028281074d 0x40ca82ac39d1e79))) (q (q (w 0x5c8145033802e 0x415e2318304a053 0xab282cc3951e79 0xae47b0505b866e) (w 0x417e38b83d2a0bb 0x25d256bc77d15ad 0x409a830c2711a7e 0x32245785063856e)) (q (w 0x119c82b4c898856 0x5d40bd8868a0af 0x419e2378b0aa0cb 0xe9a834c6e90d25) (w 0x156432f506b8622 0x1e145d3506d8ef2 0x41345f18304a0df 0x34be697847e97c7)))) (q (q (q (w 0x41c613a8f3d12c9 0x407e70e86c1203d 0x41ce7ca829f05b9 0x107283acdd70935) (w 0x31d681a8c7506ca 0x40d60b582410355 0x27aa5c7c16b171d 0x1a5283bc17b02ea)) (q (w 0x401c65650799e62 0x3e5283dc3951826 0x3eac171507d86d2 0xd442a2830506ea) (w 0x1c5c1e88a5b11da 0x1c841eb907f8736 0x420e1458c22a103 0x27aa842c07f11ad))) (q (q (w 0x1a42843c16302d2 0x17cc44f50898dc2 0x423631d889ea117 0x41b2847c69b1431) (w 0x1b8c37c50918c76 0x425602d89eaa127 0x125284bc7791c39 0x58c42a5099849e)) (q (w 0x2240b48a84a137 0x23c0448850950b 0x4ac21983bca13b 0x42863b98732a13f) (w 0xef41cb82870609 0x429621990a3876e 0x3a6e3bb8ebb1d35 0x1daa75dc00b053d))))) (q (q (q (q (w 0x1a4c50c50a78676 0x307660e8194a153 0x422a63ac25318e9 0xc844508b8c06) (w 0x1c3c3a18003860a 0xae483f8f3ca157 0x34be2298d2e9e7b 0x2ffa83fc0710325)) (q (w 0x1b543494bff82d2 0x42be15c9080a15b 0x42c641d87a50fd1 0x2e72859c2b920f1) (w 0x5a484d4b9da09a 0x42d630e864aa137 0x80285bcc6d0959 0x221435f42218442))) (q (q (w 0x42e62ac889e910b 0x3bf2807c793201d 0xf6a53bcb4914ee 0xd3c24e50bb88de) (w 0x42fe2af8662a17b 0x1202859c7212165 0x7140ff50c19b2e 0x9c413982dca187)) (q (w 0x133c2658f86a18b 0x42b625f90aca18f 0x227a864c62d1275 0x227a865c5f10c02) (w 0x310434c50cd8a7e 0x425c3878eeaa19f 0x434e1b2831ca1a3 0x1c5c1cd90890609)))) (q (q (q (w 0x4356392904d07b6 0x1d042ac855f1b8d 0x425c868890f203e 0x2ebe2218bae921f) (w 0xdfc3649057092d 0x8660de82189b8f 0x369e5c98b851b4d 0x38286bc14b0321)) (q (w 0x9c477550d9846e 0x1f9e13e87e6a1b7 0x310286ec3470639 0x3c146f350df80c6) (w 0x12fc1508c609e0b 0x438e1fc83aea1c3 0x35663bb842b1ab1 0x2f661e98bd91ccd))) (q (q (w 0xeaa44bd019112d 0x30340c950198fce 0x439e7298992a1cb 0x227a874c0c90609) (w 0x56449d50eb8a56 0x1960328694a1db 0xae4171819d1e79 0x2b4c17150efa18a)) (q (w 0x52c49d50f19626 0x36c66d89056a1e7 0x41d2802c7132009 0x434c24d50f588ca) (w 0x43de1bf90c4a1a7 0xeba839c2b120e5 0x1a7c50c50f9981a 0x36d66da8dd6a1f7)))))) (q (q (q (q (w 0x41141f483e71ec1 0x43fe36386fca1fb 0xc12880c6d51bd9 0x36043b391038d92) (w 0x44163b1870f0e86 0x3102617c36f185d 0x424434990d502f6 0x441e5c2823b057e)) (q (w 0x227a5b4c4bf16d1 0x80410381c5015a 0x442e1a286f4a213 0x442a886c6e30de5) (w 0x2c34590434d869a 0x113c59c84812217 0x3da418b8674a21f 0x444e15090aca223))) (q (q (w 0x1db43b4844918dd 0x3be62628ef8a22b 0x1c3c3a18d810609 0x10e43709106a22f) (w 0x1a7c5005107970a 0x446e8268230a233 0x6a288ec69b130d 0x1c3c7b4511f82d6)) (q (w 0x448e31d8658a243 0x2b92892d04d10fd 0x44a62959127865a 0x1836366860d0ebd) (w 0x1d7a895c80f1fd1 0x1bc0ca5121a242 0x44b60418ddc80df 0x10ea897c38b15c9)))) (q (q (q (w 0xafc85d513187ce 0x1ac604186b0a177 0x308e36790511845 0x1f1a358c4070d61) (w 0x9ec1d350519ef2 0x306e0948c1aa267 0x42ea885d10b1769 0x17540eb50bb8e4a)) (q (w 0x113c55683a883af 0x2144f551358712 0x3241a990cea26f 0x1c7c70a5139819a) (w 0x21e62d788789c2b 0x426a2d8c5ab0b61 0x1de4422509b82d6 0x3f362d78fcc908b))) (q (q (w 0x436a511c23b1445 0x1c946c050db84ee 0x189e2b486269b03 0x41ba5edc5ad17b5) (w 0x40f4852506f84a6 0x428e6ec90a2a14b 0x199a7cfc00f1f3d 0x4c06544a98952)) (q (w 0x199e25290c68197 0x44e26e3c77b1b8d 0x40f465650c78696 0x2fae6a18bea995b) (w 0x19c474a800b1bf5 0x1c4c3b287190b16 0x4e41de860b076e 0xe95886e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,74357461319977529968500898),(3,8781713153955353460868),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,128450877253388956818538501),(24,515044718053547161499015979150),(33,59243416400319521383055493),(39,10551960982613777399815),(48,63475505413779753958277267),(50,9076838540037124710535),(52,9076770979996205637767),(55,1261030437330010119),(57,1121523314164293729),(78,14315015698960621871108),(79,9887945740058838016004),(89,389300641935207681905832873525591345864708),(97,4422080338314117699579800034803847),(101,549711271537550549223010934919),(111,8523260544995784310824),(122,37783433354953239219109968),(130,563000535318716445),(175,421964425521710937570674693505602948218884),(194,226505905635415),(210,1008912431551160473),(218,9076870067985174544455),(219,972865490711134341),(220,389300641935232441916208542080267184160785),(221,10404368998033204142103),(234,114859316620739711664037924),(235,1004404982089474194),(245,1589839396126556220),(249,1121511769090990233),(268,389329884951174371177438964367626783047694),(270,67405731727066671241920652),(272,544751350430150354575589302420),(307,74356907868128918665355417),(308,76473745609631425224933544),(309,138003474841748),(310,8523427204028507168902),(311,9445746396616225054880),(322,10773348923201055662084),(331,563003285842878534),(333,810742502202318980),(334,1026915284316102788),(335,1026919682631049348),(342,10847144907794660253702),(343,10847144912193109417990),(354,819750800968704134),(355,1035927981531660455),(356,1035923583082487942),(357,1035927981531652230),(359,1072075721353374567144484126761),(360,1711436585126035516),(362,36876037964422370969444377),(363,9445746397714998100125),(372,175926223011871),(374,436884902009806879),(377,307041168527758110209454997532),(380,2535576054278599099717986134999084),(383,1387199398966370324),(385,20771337592410081520240230993746149422),(386,102266259734690),(398,77380587498732848208527522),(412,1396146124410445839),(417,128452426897000134244352014),(422,140753327480999),(450,1126035161940942995),(457,163425616602537183589726994436),(464,1860038327513047062),(466,11363464595622852853780),(480,118759403888787),(485,1031445275443626117),(488,104465886920854),(492,2892057),(497,1270082716897075218),(498,130870721258093759498174490),(501,9298023808193998979227),(505,1108009767241474203),(524,19949194611137382822494212),(526,869298643609600157),(537,851279847053607069),(556,210013029621791),(562,869299742987010207),(569,105565935550622),(571,76472859994752709356159124),(574,26296534901074886576562205),(580,139103322169540),(592,80273342496835),(593,1459221259950268420),(596,32040224014508262012059719),(597,887298196832829572),(598,896305396087570564),(599,950348591616016516),(600,124804368744580),(602,1648378493358686254),(606,125358017388676),(617,74357129229057803783684231),(620,15790975927630359339028),(621,126457663250566),(622,126458200121478),(626,4612235510914415722556),(632,15053020595190753755202),(634,923326993851793540),(636,2535563670948496279326200072478766),(637,932334193106534532),(639,623989487689483386902231416985),(640,986377388634980484),(641,2398346975800010866710),(642,119860593524899),(648,99517749076101),(650,815244452427899013),(658,1720563079982800927),(668,128452427041132916653998094),(720,999917878962077846),(723,11363464594523139842073),(728,139103322169477),(734,115465403821309382422569039),(738,1071983720276615343),(740,968378385771675798),(741,129661795582611912733114394),(764,1139547059999326365),(774,9445872513899338244253),(787,1540281106178498585),(811,193528073035870),(819,262474421489161483201370275844),(821,15436906723),(836,7969961801184122708116),(837,63475173286816934754680979),(841,130857387475110),(843,1031423831812808851),(850,9076622340864583655447),(855,972883632921452694),(856,19647000139804861349961748),(857,115767265224433358701256726),(858,14130629346659406372886),(860,4612235513113774637133),(863,1639370194458083372),(873,1135037413527748780),(878,9187334333253817720985),(882,131407076245678),(898,1878068121400131634),(916,999917878961578119),(919,139104933036248),(931,138555311210682),(936,16712122521),(961,136904298913985),(964,1751936540138848260),(965,125909249327237),(966,1769950938648330244),(967,1387141674270367780),(968,16711999641),(969,1787965337157812228),(970,1751958533056086060),(971,1823994134176776196),(972,1842008532686258180),(973,99516138307731),(974,100615985537171),(975,963862685744357416),(976,1769972931565568044),(977,193520556802065),(978,3547445),(979,153934379556884),(980,68009715161149554038136982),(984,3318031),(985,3350799),(986,3481873),(987,3547409),(990,3350805),(991,16321605477540953281576964),(992,3252503),(993,14094852772111974023247),(994,10293760624173689438274),(997,16711868569),(998,3514649),(999,3547417),(1002,3318043),(1003,3350811),(1004,3416349),(1005,27807507699143586152136724),(1006,3514653),(1007,3547421),(1008,3383583),(1009,3514655),(1010,3547423),(1011,51509734935509093791522631834990166022),(1012,3568538476257635046128936893837132156448686086),(1013,3350821),(1015,252559716987521837668862312452),(1016,3350823),(1017,1878069772278399036),(1018,3547433),(1019,126035017979635242799349786),(1020,14352044320389790793794),(1021,1783483730447679532),(1022,14499618272979467206722),(1023,1819512527466643500),(1024,1842030525603495980),(1025,14794766178158820032578),(1027,1338760365869130634451910846971913),(1028,1176501089039917271056484411686916),(1030,11252991316006586122306),(1031,14942340130748496445506),(1033,1139547610896007344),(1034,66499000599473590939918484),(1036,138549740404837),(1037,1860016886029533206),(1039,3137847),(1041,3547447),(1042,3318109),(1043,3350847),(1044,193520556793885),(1046,14094852763866106617878),(1047,80273342496875),(1053,3547457),(1054,756685010740740136),(1057,1153051262415405230),(1058,139103322087600),(1059,3481929),(1061,1026900988382969956),(1062,864771401797632064),(1063,2398355985748044693540),(1064,1134987379439861884),(1065,963850593599782998),(1066,819735405523927094),(1067,1035908187637710950),(1068,4612235510914549719069),(1070,188574633541694),(1071,3514711),(1073,684627416702812184),(1074,262472305979671133941301526556),(1075,12876304794493026664514),(1076,1008886589873487968),(1078,12950091770787864870978),(1079,810728206269186100),(1084,122060220588185),(1085,657604719426961424),(1087,1040435979809554582),(1088,9445746397715736567953),(1090,32947139744644019507281964),(1094,140754468692184),(1097,51177427936563469212387987540404125700),(1098,227056332455986),(1099,51177427936563469212387985891740778502),(1100,1585320401457348685),(1101,1589822351347335190),(1102,210014103625815),(1103,136354073264332),(1105,113260906021007),(1106,7268841412844082880644),(1107,15301525545),(1110,1441187618913329169),(1111,1116993323170717828),(1118,725163654659670032),(1119,9445746397715736240273),(1120,103374594995273491332653087),(1125,1491011),(1126,1040455772025577638),(1129,869298644079460514),(1135,139103322169492),(1141,548888),(1142,1040455772025577641),(1148,4612109404625479065625),(1152,139101979811997),(1153,7969714099905612619911),(1159,5192923325414011229617768054988956),(1165,3468379737509964488712),(1168,16711688375),(1175,711649014467035166),(1180,76169411045732989051043988),(1183,125357547167876),(1185,129754184147025),(1187,636366469308212113727013699720),(1189,136904097587350),(1191,1121527164602957921),(1192,76170776109298042581254292),(1194,99516809379987),(1195,1040432131183337631),(1197,1153060607324987597),(1199,9224493560170953719986),(1201,972895730301067399),(1203,139104932896988),(1204,65289927183388373549236359),(1205,14094852763865636397081),(1206,756688860038086696),(1207,15053034108739421585474),(1209,66498889887485050399801476),(1215,1035926876180766772),(1221,11363649245956354228265),(1227,119998505593084561080893444),(1233,126457663250575),(1237,140753327743152),(1238,11437373174605322559519),(1244,14647012062339038109705),(1248,139103724937380),(1254,1387212592636117012),(1258,824258248953725061),(1260,810733703222796349),(1262,9445746397716005191887),(1264,950367834143244420),(1265,1396149423549374502),(1266,135802303979684),(1267,77681453790995008613195909),(1269,136349240836228),(1271,26296424243129542303277076),(1276,12618009843414642122777),(1282,17614096554156082120614521895129235460),(1287,1387177408666705956),(1291,1720442134777831503),(1295,14020088513049668362285),(1297,1013428127618293917),(1299,1441187618913443871),(1300,1540287703718486098),(1301,12618036870511105556559),(1302,100617461989524),(1303,76473782579684604398510133),(1304,3579091739243838603272),(1305,99517413433477),(1306,1107989974220185750),(1307,193520556802135),(1308,210015110283326),(1309,1720443783642275871),(1310,210013029818430),(1311,1265563178176659478),(1312,3468379737509561810952),(1313,3579060201952221798408),(1314,108313439240333),(1315,12618009843414641926169),(1316,3383639),(1317,3383607),(1318,2287643984011888607240),(1319,2287643992258225815572),(1320,3416445),(1321,1715924790651093072),(1322,792726454156796037),(1323,4612235516962065334364),(1324,7564052382712138514580),(1325,130857387319462),(1326,1261055728110739476),(1327,1071983720276615337),(1328,544759509646406076895413289100),(1329,31133049728170860531056648),(1330,1265563178176757782),(1331,1589822349669490710),(1332,1544786353395785750),(1333,1540282755446104086),(1334,138003475005588),(1335,9445872506202152960148),(1336,1396149973036736534),(1337,11437373172956055117855),(1338,3383679),(1339,37782510945686460199043127),(1340,4612122919272450531357),(1341,8154023878365960175647),(1342,11363568183911840456729),(1343,981885336094474395),(1344,194071185047614),(1345,1153060609405583580),(1346,8302007703608214364295),(1347,7969862721992052097160),(1348,990910679371653273),(1349,1116981224716894238),(1350,1860053723696054334),(1351,209461327659056),(1352,140754200477849),(1353,65287639638491247896166430),(1354,8264857501485405077600),(1355,3137889),(1356,210562987049040),(1357,176479804309566),(1358,3121461),(1359,1400652473018236948),(1360,139103590695108),(1361,3579091739247999860806),(1362,3514721),(1363,2892097),(1364,176478126587984),(1365,29319919473864323361112112),(1366,1391648023146627120),(1367,210015110414430),(1368,116010624778388),(1369,549492486222389279),(1370,2892085),(1371,210015110414398),(1372,1107989974220185766),(1373,16711876823),(1374,1720442134173589559),(1375,1720443783441031223),(1376,188023401308247),(1377,562997786539589663),(1378,1400655222267109407),(1379,57429843203460139597349006),(1380,1139531116677685405),(1381,84122639171612),(1382,1585320401323090000),(1383,135802303979668),(1384,1121515067089002644),(1385,869296994543542434),(1386,175926222970928),(1387,9335065917328211648672),(1388,210014103650355),(1389,756688860037414952),(1390,16711876791),(1391,1153060608197492924),(1392,1153060608666992819),(1393,3579091736498885230662),(1394,262470492037476332793191841836),(1395,15237433991081509568537),(1396,140754200232119),(1397,12617949331),(1398,1855551772463710237),(1399,1107986125593690175),(1400,9445872513898734166197),(1401,120960776331412),(1402,3449175),(1403,1153060608130064541),(1404,633901773084789917900367741088),(1405,1139529467074683028),(1406,6198831172421740118044),(1407,103366375415956),(1408,105015844151461),(1409,3416373),(1410,1153060607593390268),(1411,1153060606586618013),(1412,1071983718196240553),(1413,855784546259771542),(1414,3137857),(1415,495447640419844144),(1416,725163659088871452),(1417,11342733448),(1418,68010047053911997807755400),(1419,16980582625),(1420,8302007728899599098006),(1421,210013231210558),(1422,1153060608801546448),(1423,7969961814377993674887),(1424,210013029646387),(1425,77380587521269540660576461),(1426,131407076188334),(1427,1153060606787821737),(1428,14094852755069543628822),(1429,1860038328989499414),(1430,124809335308436),(1431,85838345315539249942134796),(1432,968374537145335958),(1433,118208439959606),(1434,106114214838408),(1435,9445872482559699689625),(1436,292766964819312678),(1437,37783433305389451108917273),(1438,4612122896731656658969),(1439,1391681012522254396),(1440,175926223011895),(1441,169878909059127),(1442,292766964819337236),(1443,1711436584387518493),(1444,208915598639164),(1445,2398355982998929981462),(1446,2398346975800010883108),(1447,4612235516961863745596),(1448,1261037034399662085),(1449,19647258425753689154437156),(1450,226503757905980),(1451,869298093920936096),(1452,292766964819337254),(1453,563000535318773820),(1454,7969714102104837128325),(1455,1008928926440472731),(1456,554661822473859659052858130574),(1457,9076816018191502762162),(1458,4612122896731656716317),(1459,1540284404713799750),(1460,1860096054021251154),(1461,274854729019115366590001463342),(1462,2251609940124593083105291987853375),(1463,3137879),(1464,16711999704),(1465,175926222913567),(1466,3449161),(1467,4501428926438655279142),(1468,5829855722268025618455),(1469,1153060608666992797),(1470,1711498158918287420),(1471,1139514621721690274),(1472,136904298913945),(1473,1396149973036736550),(1474,1139514621251829917),(1475,118761685811348),(1476,1157563659410440256),(1477,194071990353982),(1478,9482657902458339401864),(1479,74355690229871275607793812),(1480,3800466176179530096665),(1481,1108012515215138985),(1482,2150098845719447346883892655210500),(1483,1724931989905834064),(1484,1261055726500126728),(1485,2810167),(1486,75262384554053699334561942),(1487,1396151622304178214),(1488,1387199398496583700),(1489,125354526449688),(1490,17181909223),(1491,9445602261083559821469),(1492,92369178107928),(1493,194068164886588),(1494,3579091739246523301948),(1495,9445602257235134111805),(1496,4612235510912603635741),(1497,1441220604597764125),(1498,2398355985748044693524),(1499,4612235510914550038588),(1500,188572754493532),(1501,17181909207),(1502,1400671166997774358),(1503,4612235516959917588540),(1504,4612235516959917514800),(1505,562985691240636454),(1506,28412966863738020437475350),(1507,28412966809694825110355993),(1508,62870636653085369849487502),(1509,1720442133703827487),(1510,67102393467518591576490129),(1511,9445602257235269116061),(1512,153941761531912),(1513,1540287703248265241),(1514,9445602263833278390417),(1515,125357210992681),(1516,5192905994554511962466671706652840),(1517,1121522765952377038),(1518,125356406538292),(1519,9445868003702573760684),(1520,140753461944496),(1521,4503148070659668846165739286274198),(1522,1261030437330010129),(1523,117658348167263),(1524,9076816018191838306482),(1525,115456917238169915588354092),(1526,130855843790957),(1527,11437373174605322436639),(1528,153941761531924),(1529,623989487800123290906336002184),(1530,756690501184462857),(1531,77378373745326065200660625),(1532,103366375415972),(1533,77378373754332164943773841),(1534,2398346971949840908296),(1535,9297875169613139968124),(1536,1540278906014556182),(1537,66497856896837421320347788),(1538,1031427681043259565),(1539,14610298737421724516418),(1540,77380587534779238151790760),(1541,75566055071195379098968221),(1542,2531609),(1543,9076798001593970114583),(1544,756695457309204614),(1545,99517749108884),(1546,16980582646),(1547,139104932602039),(1548,3579060207452061687830),(1549,66497856775238581711151237),(1550,2398355979149095649288),(1551,92368640614409),(1552,3579082725447514095624),(1553,9445872502354264948909),(1554,1540340480477945938),(1555,117661570228391),(1556,62871706577752443885592712),(1557,1540314091997552710),(1558,66497856775239681491239059),(1559,7674633752569565028488),(1560,563000535318757431),(1561,1261038134985170951),(1562,3449113),(1563,2629913),(1564,9224227824150620070042),(1565,11437274089914821238809),(1566,140754200477921),(1567,6715326459403781218327),(1568,117661570228358),(1569,153933305774085),(1570,118761349423125),(1571,16712122593),(1572,15385147558008749203476),(1573,16980582631),(1574,2040023),(1575,16711999703),(1576,2398346971950914674710),(1577,3579091736498750930966),(1578,153934379556886),(1579,10367484533577781297172),(1580,16711999713),(1581,7674624745369370738828),(1582,544750442628953971534915158044),(1583,105565935476894),(1584,1121523316177813670),(1585,963857191877664901),(1586,74357239914028594649227462),(1587,9076811514592278274246),(1588,1117010917370028164),(1589,1026924081684324520),(1590,1107994922022486151),(1591,33551491928950896100589612),(1592,8781690634858510205062),(1593,972869339471618183),(1594,77379554359464781218594973),(1595,9445602263832338890911),(1596,9445746397715736682656),(1597,118209782243481),(1598,9445746394417134690464),(1599,77379554463061318959366301),(1600,16711950552),(1601,9445602259984048185489),(1602,9445602263832338882705),(1603,1040432130981879953),(1604,9445872497404247711892),(1605,9445602263833748193440),(1606,125358822563987),(1607,77380587377132908953485472),(1608,1108009218291196054),(1609,66497856896837421320347796),(1610,1153060609606852796),(1611,1108012517093875847),(1612,6198822165229935296552),(1613,972880885753053337),(1614,124807187701924),(1615,124806717800596),(1616,118210654806169),(1617,1067447680156934276),(1618,9445602261084834906272),(1619,1040432131183132807),(1620,1153027619627049120),(1621,67102393539577835217404049),(1622,9076662876011016405140),(1623,4612100397426224365599),(1624,9298023808193663434908),(1625,1031423832416747653),(1626,1108016912255041711),(1627,1107986125795221654),(1628,1153052361591742640),(1629,1153060609405583548),(1630,76473819180408546650243222),(1631,1040435979809603759),(1632,1040435979809628310),(1633,963870386419851397),(1634,4612077867333123964959),(1635,8301827554674377588872),(1636,66497856797758229383905413),(1637,4501397412237050896406),(1638,9445872497403912102053),(1639,549495783079452719),(1640,1400686561704026167),(1641,77379554359460933129224351),(1642,1121500773102297223),(1643,1139534415280095380),(1644,1139516821281816738),(1645,74962477686172243348209766),(1646,1135011022027219100),(1647,1108016365720871110),(1648,972892978166177925),(1649,869295344537821334),(1650,7969817686545936883860),(1651,1720443782971269151),(1652,9298194926832661831741),(1653,77380587570812985120686244),(1654,8486322015906839584791),(1655,7896021713497137275014),(1656,1121500773102297238),(1657,17181909175),(1658,7047444454062500708488),(1659,103366241173637),(1660,9076766473643772076103),(1661,869296994543485073),(1662,14647012062339038109700),(1663,9261373529272213880982),(1664,1261023840260128773),(1665,7932901679850289528979),(1666,968373436358566035),(1667,212945636025492529259076435972),(1668,563003286044246078),(1669,1396163717401862163),(1670,1396149973036507155),(1671,1261038134314082312),(1672,1396161518378606614),(1673,1153060607593251003),(1674,725166955476254736),(1675,990910679371653253),(1676,1117015317564457119),(1677,14942159953224739758086),(1678,981897982156210240),(1679,1720545485649223727),(1680,1396146124611641369),(1681,14130629332913430413334),(1682,208924121587772),(1683,68916889231285583149793437),(1684,208915598762076),(1685,1711436584052072507),(1686,1117010915759415428),(1687,14094753691269427855407),(1688,210013029539887),(1689,74356907868128918665355423),(1690,1153051260871901359),(1691,1139542110049312935),(1692,1396146124343336982),(1693,114859759342597481028878381),(1694,119687567288490562035482690),(1695,1139516820879220900),(1696,11363649242107861958661),(1697,25636462686),(1698,210013029621815),(1699,63472786966907651102848931733105393708),(1700,10551960975468025602070),(1701,120960709066900),(1702,7564052382712339865754),(1703,1720568579890094159),(1704,175930249584699),(1705,19949194611138482535448580),(1706,108312969494662),(1707,1441220604597854239),(1708,76473745681688467896443048),(1709,193520556802079),(1710,120960708673605),(1711,169876224393236),(1712,968378385771700374),(1713,9297974246605583335548),(1714,65893578449967793822720146),(1715,990910128676315293),(1716,210019539697758),(1717,74356870862035935812698271),(1718,1783486482179801134),(1719,1720442134375030846),(1720,210014103412795),(1721,76170591758970140002320532),(1722,7637744768021773295756),(1723,1040449725315408017),(1724,269902968788186869195566759980),(1725,1837529677708247086),(1726,194065480204296),(1727,14905446628855839596585),(1728,127008761110703),(1729,981902380337037398),(1730,9445602263833748308143),(1731,9445602263833748308127),(1732,1116978477883990077),(1733,16644866089),(1734,74961592143371466979074180),(1735,210560839303228),(1736,549490835948290108),(1737,237502699651134),(1738,2398355985746165415956),(1739,176473294143496),(1740,76473265944715673285705885),(1741,74961370777932934717628548),(1742,3579060199205053530137),(1743,106115154485405),(1744,1139548711078707404),(1745,9445602264933595340945),(1746,210022760923230),(1747,5192923330552167323912124358738077),(1748,1117024114731335884),(1749,1153027619290603581),(1750,1400688210098970655),(1751,1026939476390346884),(1752,76471679394125893476884642),(1753,1153060608197173405),(1754,77380587539267994372153506),(1755,16980582615),(1756,58337607564905675761115289),(1757,9445746381771072995481),(1758,77380587633839737786450082),(1759,125356539822121),(1760,53198639737299335484866695),(1761,563003286044246076),(1762,563003285909766175),(1763,76473302716614328085455010),(1764,1026940575633998021),(1765,8412697201091672653972),(1766,14942340134597927993410),(1767,14610298741271156064322),(1768,136903963369620),(1769,1896029188494884872),(1770,1585335794821480477),(1771,106115355779234),(1772,12617949347),(1773,16712122561),(1774,3579091732646768836616),(1775,99515802632220),(1776,869294244891959444),(1777,193520556818509),(1778,896315842521899142),(1779,74357461319984127709347974),(1780,1035953271506206761),(1781,69823657410009289765077124),(1782,549499634189058140),(1783,66498484090639526938181777),(1784,815249400767201437),(1785,194072191680574),(1786,7895918079571503816727),(1787,16980599033),(1788,28412155085398837223964697),(1789,130307430326404),(1790,86441664383096057816621070),(1791,11437445232199360462895),(1792,3456759802610970293228846808983953707041439748),(1793,7084310912915574169664),(1794,7674638256168252850309),(1795,16980582583),(1796,1441187618913361937),(1797,1585320400517718047),(1798,136901345706137),(1799,14020088513050138124341),(1800,16711876801),(1801,193520556818449),(1802,139104932864215),(1803,1139548160517742812),(1804,1139547610023387289),(1805,1139534415279980692),(1806,1153060609606852828),(1807,1139516820879065248),(1808,7969961814378463568020),(1809,117661771554950),(1810,126457663250569),(1811,1153047412648550576),(1812,9224480048822248685746),(1813,3579091739247999860758),(1814,74356907723996135383269511),(1815,1540298698834763798),(1816,74357129233564152391721113),(1817,563003286043926557),(1818,563003283292282909),(1819,4612122919274464043068),(1820,7969808679346279424133),(1821,57430433512784046031290513),(1822,3800466180030908203030),(1823,126458804101254),(1824,74357424381469331744276614),(1825,64683730018394713165889576),(1826,972865490711117959),(1827,1153060606586691772),(1828,37782510954696409709248534),(1829,8412530547011919970436),(1830,120960977502356),(1831,77380587534779238755827844),(1832,125909249466541),(1833,1139547607808778304),(1834,129757876101284),(1835,4612235510914549817373),(1836,5903665252851260727429),(1837,129757876101316),(1838,6752265023136403062824),(1839,1108004270018969750),(1840,815243901531111464),(1841,9187519006128649724039),(1842,1540287703718486038),(1843,74357424264358147099312296),(1844,549492487162134590),(1845,633901773380063927712812351550),(1846,1121527164602982497),(1847,56826646987983072070380302455355416580),(1848,15237433991081509568534),(1849,123709823836308),(1850,1720443784515035223),(1851,1035925232349929606),(1852,1153060608667295932),(1853,125357211312192),(1854,3579091739248268337174),(1855,563003285842878486),(1856,14020966716625669070893),(1857,12617964804669589348377),(1858,9224480049372071608498),(1859,1387141674270367764),(1860,1396151622304178198),(1861,2213848007114865426452),(1862,120960776290437),(1863,4612122897829893193750),(1864,887312492832915590),(1865,1261037034668236822),(1866,16980025501),(1867,12654903331561725681686),(1868,7563957791726800871560),(1869,1139547609687924917),(1870,262470492037476332793527459884),(1871,1013430876531761305),(1872,1441187618577883165),(1873,9335065933273747423377),(1874,1711436584052072477),(1875,2150175605558518084890695901233196),(1876,8523368657784919343254),(1877,1067452079008948356),(1878,9445872506202152771741),(1879,7969862721992052097172),(1880,9445872513898734166173),(1881,1540287703248216083),(1882,1031445275040972933),(1883,1139548160517439645),(1884,9445872513899807908013),(1885,1026919682631049351),(1886,17181909145),(1887,9076770979996205965462),(1888,10330568524683177787400),(1889,29319919527907518419558425),(1890,9445872513349314085012),(1891,140754200355032),(1892,118761350340756),(1893,1062976519612530863),(1894,16711876819),(1895,1013416029299212421),(1896,2398355985748178911254),(1897,1441187619047546897),(1898,16711950489),(1899,120960708944025),(1900,16711950529),(1901,2040033),(1902,1013428677173084308),(1903,9076798002144061571207),(1904,8191327264457945718919),(1905,136904097587335),(1906,2547999),(1907,74357461301979076927676551),(1908,16711950551),(1909,139103590695076),(1910,4058720593213074628633),(1911,9076798003793396162710),(1912,1107986124788383891),(1913,140754200232147),(1914,139104127328388),(1915,153933305790481),(1916,3800466176181140906025),(1917,188022998622275),(1918,14093875475599671697463),(1919,14563328024),(1920,1139529467074683033),(1921,139102650605721),(1922,609138741169542762573115752582),(1923,1153060607593439420),(1924,3579091736498079449097),(1925,1130525566757953671),(1926,28412044404934394966654998),(1927,1441220604597878813),(1928,68010194790009567702106260),(1929,968373436022988947),(1930,120960775782547),(1931,9445602256685983105184),(1932,8302007728900203028615),(1933,127008962543780),(1934,9335178524913699397813),(1935,1153060608667254995),(1936,1153060607593193645),(1937,77379554490087314971697305),(1938,11437373174605322559513),(1939,1139536614907412668),(1940,9076798003793396162695),(1941,11363757335096190189604),(1942,495449291633590334),(1943,977389433182896292),(1944,74357461319992924943204486),(1945,7932955736241568268438),(1946,16711606425),(1947,12617996332616565071891),(1948,1008928926910234782),(1949,1139534415280095428),(1950,8523359632990726799510),(1951,99517749035161),(1952,972885831676248197),(1953,1008928925903593630),(1954,1134986279256858705),(1955,1108010315185176726),(1956,1387207095547764756),(1957,1540287703248683030),(1958,98967322140813),(1959,8080475631340185878675),(1960,125909249401001),(1961,127008962355364),(1962,16711688345),(1963,1031448574045749397),(1964,1441220604597878837),(1965,1013416029299310728),(1966,633901773380108981306104496285),(1967,127005338443912),(1968,1040435979809603750),(1969,136903760986136),(1970,1121532109115932726),(1971,68915856128044663374594180),(1972,8707894651362471149736),(1973,71335072983966311997833381),(1974,1008926177124515936),(1975,1010265461440143036158426333250),(1976,1040457421293019305),(1977,100617461989533),(1978,1139540462862344349),(1979,981897982155882520),(1980,15237433991081979469849),(1981,77380587633858430155210914),(1982,2515281262251981717995589676318748),(1983,14020088513049064284205),(1984,115465033783040500491018262),(1985,436900842579345425),(1986,136353803935839),(1987,262470492037476332790507159556),(1988,8412706204991989383300),(1989,136904701575361),(1990,122113314174702019414515753),(1991,139104933036257),(1992,999917878961954963),(1993,11363649242107862130708),(1994,96768366002309),(1995,8744747577974843482260),(1996,8781690619463803961513),(1997,968389931113570457),(1998,549710667369995814319500083332),(1999,477901076598062975933941399685),(2000,864795044384989340),(2001,1040455773166313607),(2002,119687567288493311217205314),(2003,2398346975799809400854),(2004,11437373172956055117849),(2005,117661570228361),(2006,1108016365720846471),(2007,74357719596934551949320338),(2008,7932820615056929751176),(2009,9076766458802244731033),(2010,972865490711109768),(2011,11437445230550093045801),(2012,1932073379146440726),(2013,972865490711019653),(2014,77379554481080115716956305),(2015,17613609726801645310645872814238875652),(2016,6937193211099269804917620864696407),(2017,56829324605287432133439569433671221335),(2018,129757741858853),(2019,103374594950219900188172295),(2020,15385134050510213890067),(2021,8191210140627843072027),(2022,118207768846472),(2023,7969961814378463568008),(2024,3579060201954503745558),(2025,846844681832268996679970267158),(2026,2251609936497372893390938420232236),(2027,14647106653327127003140),(2028,15089828501747556081668),(2029,1711436585125765173),(2030,15089914069593136472110),(2031,1860043277261791294),(2032,1860043276791988246),(2033,117661570228375),(2034,126035017979635242799374362),(2035,262474118076930293647676858374),(2036,1819512527936544812),(2037,990910675210543237),(2038,1031445275443699845),(2039,66498188942734347585355909),(2040,9445804952208077619345),(2041,11363464594523140005933),(2042,119989097627488584571437060),(2043,972861642218995845),(2044,76472970819353782246613160),(2045,869283245211238428),(2046,1720442135247331383),(2047,114855036976131106944147509),(2048,11363649248705133256724),(2049,9076838540037124972679),(2050,1720513058646966366),(2051,9076667379610442629270),(2052,11363487112520941248532),(2053,15053097165180512075842),(2054,59847953106111429574983815),(2055,2150098845719631791801134055735300),(2056,9961593115210722435078),(2057,762648444787333532176175505428),(2058,92919873806472),(2059,135252682399907),(2060,3457034751261902909926668778704163414525231110),(2061,15089733919010300411908),(2062,76167972019532010070442038),(2063,1153060608197492932),(2064,11806335077677747380245),(2065,8301904128514842706080),(2066,981897982156111924),(2067,855784545655709831),(2068,981897982156128310),(2069,1135026966690889852),(2070,1035947774888738918),(2071,972865490711117847),(2072,125907236135081),(2073,981897982156013608),(2074,8302007711304795758740),(2075,14905446628856040955950),(2076,6198808639032118452264),(2077,1540278906819624967),(2078,12148039828),(2079,1040457421158785193),(2080,66497856775238581576958099),(2081,53199193144132843315757192),(2082,102266461036706),(2083,10330568523584068886553),(2084,5131994375935408803559223275454609),(2085,1031427681043259561),(2086,860288145685758111),(2087,981897982155915292),(2088,10367493555622657843225),(2089,11363649248705133297709),(2090,1040432130579153043),(2091,869299743725289634),(2092,1040432131384615062),(2093,10847144917140509089798),(2094,1040435979809603753),(2095,1108010315655078054),(2096,869295345544487036),(2097,855784545857036423),(2098,8264965591174996852832),(2099,824254950418931862),(2100,1067480119307190438),(2101,11363685274753373192237),(2102,9335065933273747808416),(2103,1013416031312691357),(2104,824251651481321574),(2105,68915524037109542349537449),(2106,77378373754336014845100192),(2107,1116993323573371012),(2108,9076838540038198575238),(2109,9076622342513583374484),(2110,96218610188421),(2111,1261021641035644935),(2112,616563962926232836933973983382),(2113,1139536614974136489),(2114,136349105725449),(2115,1116980129031184516),(2116,1108012517094187174),(2117,1117016417478754461),(2118,9150598493086273863839),(2119,16644882533),(2120,9335065932173363380383),(2121,9445795929614452129967),(2122,1116984526607818884),(2123,1139548160047980764),(2124,7121298999746992775313),(2125,716156463525953590),(2126,9297920205609078169724),(2127,6678505071188846551193),(2128,16980582616),(2129,846776247426293908),(2130,815247201408360596),(2131,1720442132025958439),(2132,1117023562760503398),(2133,76473819464162810965336226),(2134,127004733988935),(2135,75264155630643656852258966),(2136,589385676195812714953657517110199597547526),(2137,75264155684703895750516870),(2138,1585320401323089951),(2139,74356280534697629862477956),(2140,1117016417277452492),(2141,8523220018653901873302),(2142,9445602257236141539471),(2143,9445746396616225038496),(2144,2398355985746165399560),(2145,66499000473372251483439244),(2146,11812544675),(2147,74357461319992923332534415),(2148,136350045823063),(2149,1139547060267884750),(2150,1117024113858846924),(2151,609138438938087858917432672390),(2152,1139536614907412644),(2153,5192923322692747408753946417971360),(2154,69822218365786218780942486),(2155,1261055726500126740),(2156,53198602834803988945272968),(2157,16980418723),(2158,77380587498734498214191266),(2159,117661570228367),(2160,1121523316176773159),(2161,1387212592636002324),(2162,1391626030229389320),(2163,1139547607807819828),(2164,6862963503626974257287),(2165,136354073247823),(2166,1116979574845399063),(2167,69823362113463882702135449),(2168,869296994006646920),(2169,1116979574845153303),(2170,633883637721724642420386431135),(2171,12953395363),(2172,1265544484197007380),(2173,16644882473),(2174,69822439776260746980409506),(2175,1153060606788083888),(2176,1076427387661172828),(2177,1139541010336301218),(2178,633901773749043862781570769058),(2179,42041521160455924511008502899075702941),(2180,5030582337589516297595698359279764),(2181,97019765304727913332383764),(2182,1153051260939264175),(2183,423374103127711782),(2184,8707894651362471190696),(2185,127001042673703),(2186,7748182557097831983063236356874284),(2187,76473819464162811703558306),(2188,126458870366249),(2189,549700692145365843807275499662),(2190,126455112310824),(2191,65288746488184314952581256),(2192,633901773380099974107588034728),(2193,77379554481080115717071007),(2194,8523220015354494574742),(2195,433311053604868139712348897324),(2196,512560070679870683213390626860),(2197,262470492037476332793661743148),(2198,3579091732647842619412),(2199,2150158270771006118239079124811820),(2200,7084410015749225414812),(2201,11363464594523139973161),(2202,2398346975800010866708),(2203,9150274191577006022788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e7a57bcdb315ed 0x1aac2544db384aa 0x32e27e80ca8953 0x3b02355cc6d1cc5) (w 0x1a7c4da4ec18106 0x44e634d88f29f3f 0x1a7c47a513b91ea 0x1d9c3a19102a27b)) (q (w 0x44fe5c291038ec6 0x267a8a0c07f032d 0x309447651439896 0x1c1c38983da984b) (w 0x423631a908ca28b 0x3dc479e85451fc5 0x1e9c4c64f3d94be 0x3dc6350898c8f4f))) (q (q (w 0x32ae8268cab17c5 0x1f1a7f1c69b1421 0x9f41d5481b9036 0x442e8858480a28f) (w 0x280203ec07d1839 0x1a845054c1d8d36 0x452e34d8984a293 0x35fc169514d930e)) (q (w 0x2f9411b88d685a7 0x21842ed87cf040e 0x28428a7c5951c56 0x22c0d451519ee2) (w 0x45562ad865ea2a7 0x455e11d908d0cbd 0x652665c14b1995 0x292c5248c351f8e)))) (q (q (q (w 0x3b1a7e3c831106a 0x1a6c4ce51598ee6 0x1c2438b83d4a2b7 0x19a47b58e54a2bb) (w 0x7460e885d89ed7 0x1b541ed84430edd 0x4fc34a86930e2e 0x29d45b38595097e)) (q (w 0x457e30d87251492 0x436c36086051eb9 0x344c18251618ef2 0x3eac7cc4d1396fe) (w 0x3d7e17e86e11ebe 0x458e86b814b14c9 0x186c27184e715c5 0x2b8e26f864e89c7))) (q (q (w 0x1f3c524887d16ce 0x186c27181970f8e 0x12fc5248c2a89c7 0x1a4c221881107b6) (w 0xafc88583a90e2e 0x44fc1fc8d810dc2 0x30ae392860b220a 0x1e940cb8a7d17e9)) (q (w 0x353c5b64bf58f9e 0x378c6a18a3d0ed2 0x2fd45b6c87d116e 0x1bfc25385691856) (w 0x19f45ee84e30e06 0x1bfc5b644e38c36 0x1dcc8a84b6d894e 0x1a844ff44e389c6))))) (q (q (q (q (w 0x438a615c98317eb 0x1f24882827f1606 0x1e9c2fe898d1422 0x1e9e6158725187a) (w 0x1e9c4d28c3d1335 0x441c88247a78e4a 0x438e3bc8a069857 0x138e27187a70ee6)) (q (w 0x138c4a086a112c1 0x138c5d188e289c7 0x1e9e62589ba89c7 0x29940c844e389c6) (w 0xeaa8b3c13f22cb 0x357e1c681451abe 0x45928b4cd4f17d5 0x1a2a8b2c56b028a))) (q (q (w 0x28fc0c8468b8ae2 0xebc1418892947f 0x3fa42404893a002 0x9a61349158a003) (w 0x1dbc6f185532255 0x29d430d889d225a 0x65c3e7887d0f8e 0x9a4271489d8106)) (q (w 0x22744a1912ca257 0x19a436091110c36 0x2c0c80489e9143a 0x227604181970f92) (w 0x250e3608f6b1e4d 0x44ac44e8a070bfa 0x181c819489d89c6 0x9a44c6512b8bea)))) (q (q (q (w 0x269244ec4e3113a 0x2276271889d04d2 0x138c44e826911f5 0x1dde3bb8ba489c7) (w 0x2bea44ec7410709 0x2f5a8b5c1250ae2 0x266a8b6c4e30eee 0xf640c8516f962e)) (q (w 0x18740a5864f22e3 0x45d63bb897aa2e7 0x138c8ba826922d9 0x3ab63058eaca2db) (w 0x1bd444684b71b51 0x1b042df86732222 0x26342c78d8b0cd2 0xf42c64da98c8e))) (q (q (w 0x273c3bd8da8a223 0x362a271d16d09c6 0x36a62fe898d1286 0xc7624d836b0639) (w 0x45b42718da9140d 0x8c40628cd889c7 0x2e1436487649b53 0x9cc1eb516da24a)) (q (w 0x16f4327517584ea 0x45de1c383da8b7b 0x1e5a7eac5331fa9 0x45d4892517980f2) (w 0x4dc103517b8e4a 0x31c118517d8142 0x29fc114517f8c76 0x8c429e80e8a303)))))) (q (q (q (q (q (w 0x437424f5183818e 0x110c8bb50dd8932 0x101c5d683a922ef 0x33cc4e7891d0c36) (w 0x42028c2c2b90e4a 0x1202589c2b91626 0x273c51783a922ee 0x1f3c0cb806d1626)) (q (w 0x2c4e15c87251076 0xae433e90712101 0x28de43e8a36a0e3 0x46143aa87591626) (w 0x182c2ed858f027e 0x6443e78a368eab 0x23b23aac5db0eaa 0xa7a3acd0b300ce))) (q (q (w 0x28de16e8f950646 0x1e5c14186c11421 0x1b24182832d206e 0xe6c3b283ab0752) (w 0x1c941ed9145070e 0x273c4b889e9143a 0xcac3818ba09627 0x227c57a80ad184a)) (q (w 0x1a443b685451166 0x1c3c39a874111da 0x41142038765123a 0x11b430d910b0d92) (w 0x24ec5898443209a 0x4fc0a58145029e 0x273c4b882b90e4a 0x2c4e2b48b6c815b)))) (q (q (q (w 0x273c5b6c61b0b2a 0x6443e387cf1492 0x19f43aa8e07015a 0x181c44f40ad89c6) (w 0x110c88547558bea 0x1c0c8b383db1743 0xc12612c3a9070e 0x3d841f39081868e)) (q (w 0x1d6418c871704ee 0x42ce15c907105ba 0xae4392861b1849 0xebc13c90b3139e) (w 0x138c2c780ad07f2 0x186c51e915e815b 0x1d6438b83d30886 0xae4392858f20e2))) (q (q (w 0x2c4c8af4c2594ea 0x186c4e782b90cfa 0x2b440887a5184a 0x381c50340ad89c6) (w 0x381c4d240ad815a 0x1b5441640ad815a 0x21c43498a4914ea 0x186c629864f097e)) (q (w 0x1f3c5248b6c9627 0x2b43d34b6d8f8e 0x1e9e3ba8cf2815b 0x1d7c42285591b41) (w 0x43541938375164e 0x25c415c8725220a 0x24ec09f85fd0f4e 0x40ea593c7a70296))))) (q (q (q (q (w 0x2c0c524889314fa 0x1f243e384531422 0x6446ca890f123a 0x163c88283f9220e) (w 0x25c44f48a1d0e4a 0x2c9c4d289cf0bfa 0xfe41744b278f4e 0x1d8c39a8bca984b)) (q (w 0x20e46128da18bfa 0x435c3e387cd14ea 0x40ec593893aa077 0x442a3d3c7a7139e) (w 0x31043494b2788aa 0x365e0368d96a077 0x1e9a859c03b04d5 0x1c747c747a78ef2))) (q (q (w 0x2b43d389bb220f 0x2b4c7ca40ad89c6 0x338c1e990770736 0x25c415c872508d2) (w 0xdfc6e386fc8f4f 0x25c415c8b130aa2 0x21c1364ad3982e 0x123c12f90f120e6)) (q (w 0x10c4217841f19b2 0x25c415c8c8f15a6 0x163c60b87a7140e 0x1e9c49d814b0ef6) (w 0x41cc66c426d982e 0x44141bf8f3d085e 0x25c43be85fd0e4a 0x9b62c7826d182e)))) (q (q (q (w 0x2b413687771375 0x1a9424040ad89c6 0x9b62038f490322 0x123e33482910f15) (w 0x1b543498a5b1f81 0x1bfc51e87690886 0x2924392861b22be 0x12b447644e394ea)) (q (w 0x102c3ff46a58962 0x10443ff47a787fa 0x145c25e44118802 0x243e8b0890e95a7) (w 0xea260bc2b909c5 0x1c5c7b04ce38716 0x12fc36a84430d32 0x16542cc882d147a))) (q (q (w 0x3cf63928a4914ea 0x28f436a81b50b25 0x381c47d41b58ede 0x1fba056c0ad11ce) (w 0x444c4164f498ad6 0x43c64fc8e711f83 0x2b2616c1251859 0x441c4e7515f94ba)) (q (w 0x457c3e38a4b1d12 0x3d228afc0ad02a2 0x3de4738859508b6 0x5441df88cb1492) (w 0x27e4856882c9e93 0x3a2415089c50c36 0x292c5248a75078a 0x5448af8a5d0f8e))))))) (q (q (q (q (q (q (w 0x121a856c0ad0712 0x457e20283af0612 0x5445248a7521e1 0x208c6c950f18c36) (w 0x2a2c4e690d29b27 0x29d47d485250886 0x1f1c5818a4b1492 0x11ec1c48a5d0f92)) (q (w 0x2e942fe89710c8e 0x43c43e345258efa 0x281c8b3ca5d21a7 0x2b485687770a4a) (w 0x266c86981908a4b 0x14944d2871d1f1e 0x3b02292c0ad02a2 0x1dde4c688210f9a))) (q (q (w 0x1274869c41f1bad 0x110c22e8a8b21ba 0x191c23d87771f52 0x1dde4b885fd0efa) (w 0x115c2ca856b2031 0xa941df88cb0c36 0x3ea4152c389078a 0x1f1c5818a4b1492)) (q (w 0x3b0450e81510f92 0x14944c68777140e 0x441c3bbd0ad015a 0x42b68b38982a033) (w 0xa92134c26913fd 0x3ea4134861b1a86 0x292c5248a751f26 0x3b043e487c71606)))) (q (q (q (w 0xe242928151215a 0x2b680c8777015a 0x2b44d2867d2285 0x1542cc40ad91f6) (w 0x1dcc5d280ac80ab 0x308c89040ad815a 0xad489f890884d3 0x1a4a292c2730572)) (q (w 0x1bc437482df1f56 0x211216fc65f20da 0x31046e48015208a 0x1a4434a858b0dbe) (w 0x1c3c38887430e82 0x24ea378c5fd0e0e 0x31023bbc91d0476 0x41a483682df1d76))) (q (q (w 0xc9c3bb82df8cbe 0x149437887630ebe 0x184408981090b1e 0x1dde33685fd0c5a) (w 0x245449a87251855 0x163c48789b312c2 0x17f431680ad0226 0x388a3bbc0ad0eee)) (q (w 0x1b8486a86fb02f6 0x369c89f843906d2 0x182c15c8725220a 0x25744898933121f) (w 0x163c31687771362 0x3f0a3bbc0ad0226 0x1c3c38987351b4a 0x1cd45248a751ad2))))) (q (q (q (q (w 0x14144879028926b 0x8ec84882df0c6a 0x1d7c36387630872 0x163c49d85fd0de2) (w 0x1b5425f8f9885bf 0x292453a896b0b32 0xba44e7490f8296 0x109416f890f1062)) (q (w 0x1bc43b183f90872 0x24748b0858f0bfa 0x44c08485fd0a4a 0xb7e3bb8a07015a) (w 0x255a212c2451d45 0x44fc15f86e114b6 0x24744dd89711276 0x17f405681130c5a))) (q (q (w 0x5c00d84aa8a4b 0x1bc625d84b70a0a 0x52c5cc8f3d0f8d 0xb0c1e847779276) (w 0x6c257858a921f 0x141400b80111b92 0x308e15f913e92d7 0x424438b817b219d)) (q (w 0x1c9411d895722f6 0x1ddc37082bf05ea 0x263489f82bf0106 0x17f42c789bb12e2) (w 0x2b40898525123a 0x28da16fc2df140e 0x10e48bd452586d2 0x24d479e8763027e)))) (q (q (q (w 0x28de1398c228eef 0x1dde79e877721e5 0x296c7b083470df5 0x1ddc438864f0aa2) (w 0x182c51b913f0dc2 0x44c4dd8971123a 0xb7e16f861b015a 0xd1e25284a70b25)) (q (w 0x20b44cb85331ad9 0x19c1e844a78b32 0x1c42638a408eef 0x308e87182de946f) (w 0x1a445c286e70ec9 0x30ae38887152112 0x182c61585bf15f5 0x1c9415c8971123a))) (q (q (w 0x4244dd86470b1e 0xec8a74c2b8226 0x45b45c2813f20ee 0x2e626a1c97112ae) (w 0x350c49d814b14ca 0x20c38887190ace 0x163c2df858d0b0e 0x24744c6860b0c8e)) (q (w 0x26ec30d81130212 0x2b416f8c231856 0x299612990dc85bf 0x3e5c52290570639) (w 0x16fa18ec431040e 0x162c57d831d04a6 0x182c75687630e22 0x26ec4b8891d0862)))))) (q (q (q (q (q (w 0x2b408981090b1e 0x1edc43e431d85be 0x1dec18e4c2381ba 0x53c03742df85be) (w 0xc760a78a3680df 0x28f249ac2bf1269 0x129c4168595067e 0xb7e16f89a4894f)) (q (w 0x182c3a0856f1815 0x3d7415a8524946f 0x14963bc9161227e 0x455a615c1511f01) (w 0x24ec3a08d43a172 0xfe46d08763160e 0x250c508827f074e 0x281c3bc8525131a))) (q (q (w 0x2c0c42f88b71856 0x3a2440e88211046 0x25c448e89cf0c16 0x26940a883890226) (w 0x299216fc2df015a 0x3fba292c4310efa 0x161c2df8dfb04a6 0x2b7c3b187110b16)) (q (w 0x2474218860b1d5a 0x4242c781130ef6 0x3d22056c2df015a 0x29240a88e7100aa) (w 0x2b605689a480ab 0x3a2474b881f1651 0x129a16fc61b089e 0x2b2253ca4914ea)))) (q (q (q (w 0x11246bf40ad9896 0x26424a1c4870902 0x15bc3784a6599e6 0x30fe0a88c3e960f) (w 0x12f401d803701c5 0x35b62b485949ad3 0x1ee408c4da18c4a 0x265a3dcc8eb0f12)) (q (w 0x23ea0abc79302ae 0x8c3dc40ad815a 0x369e11b90489b4b 0x378c32788291a79) (w 0x116c1518b829a7b 0x2b662580ac9b93 0xec01b911f14c1 0x388e0b2905494c3))) (q (q (w 0x135434c854d00d5 0x48409888689d47 0x3d2605f80e29d77 0x141400b80110d49) (w 0x198c137888d0abe 0x388c3bc85b90bfa 0x441487e90ee9c47 0x1de42fe82b91c46)) (q (w 0x12ac79d4e238e4a 0x4400d8505095e 0x9bc446855f002e 0x1de42dc85fd0cc6) (w 0x26344c58a109ebb 0x26ec39a8e23212e 0x2c0c5398bcb1642 0x20c44198a4b14ea))))) (q (q (q (q (w 0x115431684070902 0x25c44e7893b123a 0x90412c85fd0b1e 0x388e0568f5d049a) (w 0x21fa6bdc8011af5 0x1b2487a487fa0ae 0x3e063b187670e86 0x388e4d28e23140d)) (q (w 0x388a7c9c4bd1e75 0x262a711c0ad0f22 0xe244c54aad955a 0x127c1a48cd89f2f) (w 0x2c0c53e4f99893a 0x44c82391630f92 0x3f0e29e86f89f57 0x3fbe0c88c0d1d0d))) (q (q (w 0x3a2a80cc37f092d 0x40a61c481510226 0x2c0c5248a6b0751 0x3a4c823c7c90f8e) (w 0x2842824c14b0226 0x411c0c850558d3a 0x182c11c8f80a08f 0x41a60ac85989f03)) (q (w 0x5647d48fb91041 0x5645de8a729f73 0x2d7c1184bbd88ba 0x2d7e06291830452) (w 0x23065258a491181 0x41b617a82f708f1 0x37e2856c00d1bf5 0x23721c8c39101de)))) (q (q (q (w 0x162a867c15902a2 0x4400b84af027a 0x1b3437885050036 0x3ee622e8fb88d9b) (w 0x3de2871c70316cd 0x2c0c5258a49054a 0x3d92152c7c90f8e 0x43e40cb4f658e42)) (q (w 0x43ce203811321df 0x19ca758c60b1d61 0x43d636089670afa 0x1bc287cc5bb2141) (w 0x407e70e901f0e82 0x15f437887411c39 0x1b047368e5b0dbe 0xa9476050fda2b2))) (q (q (w 0x1cb2152c1510c36 0x1c2487a4d599ab2 0x394c3998d59182a 0x394e12c8f5c9ab3) (w 0x4122882c7110b09 0x152437c511f8c5a 0x33646eb9092a287 0x3364881441f883e)) (q (w 0x17d43038f6ca207 0x411469a83049edb 0x1b0438787432106 0xbd41bf90729a6b) (w 0x9d421583b4a0e7 0x18b45de508384e2 0x1ba6374865e977b 0x153a8a7ca4917a5)))))))) (q (q (q (q (q (q (q (w 0x3a347c944dd89ba 0x34d480f4f938bfa 0x16e412c826e9a6b 0x4566385858aa03f) (w 0x3ea28b0c0f70279 0x35941024a9f953e 0x3de43e38b989acb 0x458e2dd8ae89f53)) (q (w 0x43ca8b3ce9d0785 0x1314500516d84fe 0x11f61b0847ca2ef 0x3e3a891c5592245) (w 0x3e3e2fe8e1d0e0e 0x3cea762c5b71d89 0x17f437886cd1e3e 0x3c7e28284ae8d9b))) (q (q (w 0x3fb4388860d002e 0x1bc43668f3b22d6 0x414486b460d8bfa 0x1c0c7a546cd889a) (w 0x3ea63168fa89e77 0x12fc7e95051889e 0x1f1c3498a4b1492 0x54452681950542)) (q (w 0x45ee7908d129fa7 0x8c28c2c62d1235 0x10c47c0518780c6 0x462612a8e1e9f03) (w 0x19427c6c7a71f19 0x12128c5c5550bca 0x3e34225918d86b2 0x29a43598b288897)))) (q (q (q (w 0x4632359c45d02b2 0x10ac8904f8d88a6 0x44863608adf085e 0x463607383250061) (w 0x2e2e32584431715 0x33ae67583b30b15 0x1d8a8c7c36f0609 0x37644a25105a20a)) (q (w 0x1ace31686b29bb3 0x55a5c7c133171d 0x17b20a9c99702a6 0x2140d3415790ce) (w 0x464603b8fd890cf 0x2d42680c0771a01 0x29242de519380ee 0xdbc76545bd94ea))) (q (q (w 0x22cc57a8b669d97 0x186c3278d4f0a5a 0x102c1ae84868a5b 0x1da419f84b4a32b) (w 0x466637f8a3d232f 0x2d7a8cdc4110751 0x117c3b7436f86de 0x467e01587b8a33b)) (q (w 0x1e627fac1551fe9 0x16628d0c115021a 0x462c7d2864f09c2 0x468e011810b0f26) (w 0x1348d1856b0831 0x6442ca85990046 0x1e5a026c347032a 0x1dec80c51a396a2))))) (q (q (q (q (w 0x19ca6d8c42b1b62 0x121a28dc51b0a2e 0x29246154ff39fe6 0x1aa4026501994ea) (w 0x3bb45338a690f8e 0x54430d844f21e2 0x39c43418598809b 0x44c13651a59492)) (q (w 0x18b437f8a2884db 0x2f2e53a8a491796 0x1e9a8d3c2450cbd 0x5ec1ed51a99a36) (w 0x46b66888f4aa357 0x218a8d7c4070901 0x133c2cc51b18276 0x15ac79b51b3829e))) (q (q (w 0x17f469a90968ad7 0x3cde3bc8d35a1b6 0x1a4261cc4631871 0x344a613c68f184e) (w 0x1e5a666cb7f199a 0x1d92621cd1b1886 0xb0c8d54d138a42 0xc0417e917aa1b7)) (q (w 0x420e841894ca357 0x2ae615c87251571 0x1ee28dacc430ffd 0x19c41dd51b781da) (w 0x1dcc3bd89cea373 0x39ee73d89c8a377 0xb7a8dec69f12ed 0x1e5440251bf82a2)))) (q (q (q (w 0x1a7c8a4479586c6 0x3af44714805a29a 0x154c6a3514d931a 0xb5474b8e2ea383) (w 0x2b92717c61b02a2 0x2db40ca51c38892 0x321e6438da696db 0x2db28e2c7a70901)) (q (w 0x36fa5b6cba30106 0x19f45b68ba302a2 0x25e25b6c77319e6 0x2db41d1914d009a) (w 0x1c7454880ad19e6 0x45ea026c773100a 0x3f4c36f86e11eda 0x23c44d88083089e))) (q (q (w 0x33cc026895d1306 0x201438e8a91015a 0x2b2026d1510ee6 0x1a844c14b6d9522) (w 0x453622789789edb 0x1c743b98d5916d9 0x1364029151009a 0x13602691071009)) (q (w 0x45425b6c707222d 0xfec1d3404d809a 0x1fbc3f682830f42 0xf0c0ad9053055a) (w 0x208c3d28b831a16 0x94432f4d598712 0x441e2048bbea0a7 0x2682659c13b1965)))))) (q (q (q (q (q (w 0x2c343b54fff9ffe 0x454665a86f8a22f 0x324266fc6df19bd 0x115488351c782fe) (w 0x47266268a1ca20f 0x27da87ec77321f9 0x179c61851c9a392 0xa8c7df51cb881e)) (q (w 0x473635b8e0e9f7f 0x1e4c60385e10f71 0x1dfc50447b991d6 0x18d42f7865aa39f) (w 0x169431f84daa3a3 0x31b462051d38b46 0x1a541eb86df0b3a 0x33f41e24c6d8d22))) (q (q (w 0xe2408681151f7e 0x475e20d8dd6a3ab 0x47666548c7719a6 0x27d48edc69b13e5) (w 0x477e0248196a3bb 0x2232238c35108e1 0x1d9a8f0c77d0b56 0x479636491e3885e)) (q (w 0x1df48f08cf313f5 0x479e58b891ca3c3 0x23ea8f4cb171275 0x45bc4d251eb962e) (w 0x47a431691eb2092 0x191c3b183f923ce 0x1df43a085f115e2 0x41268f08259048e)))) (q (q (q (w 0x387a8b7cb1713f5 0x41268248b1712e2 0x41228f0ce5311f5 0x41263be87411d62) (w 0x201257ccc8f15f1 0x323c402caf9015a 0x415c24c4af98efa 0x47a669f842b052a)) (q (w 0x1df457c85fd1c39 0x323c3ab826895f3 0x17f43be91e90e1e 0x201457c85fd1e4e) (w 0x25c2134c77d191e 0x41cc8814757962e 0x20162fe877d1b62 0x3c7469f89351999))) (q (q (w 0x1f1c2628a191c46 0x1df403f8ef71482 0x52c12d88d70bfa 0x11ec545862d11f6) (w 0x1d5c1348b170c8e 0x415c6da849684d3 0x34fc215877d052a 0x3fe23abc74920c2)) (q (w 0x39e23abc7570bfa 0x401c21784891bf6 0x343be872702f2 0x24d6134916f073a) (w 0x16ac2d8813d19ad 0x14944fd8af98ada 0x9a449a85fd162e 0x9bc28245258eae))))) (q (q (q (q (w 0x17f421882531c8e 0x25642d5848915f2 0x1494282c77d0032 0x149682482690eae) (w 0x14943be85fd2241 0x14943be8d348a4b 0x14944ac88048eaf 0x36c23abc75704d2)) (q (w 0x6a402c74920c2 0xf5431b848b1c8e 0x2be41ce81791f22 0x20142828c75191e) (w 0x1d5c39385ab0912 0x149413490490efa 0x122e2a286f884d3 0xc8633a83211ed1))) (q (q (w 0x4782133c72704cd 0x9a61348e190312 0x1c8c2cf87150d31 0x14ec00b84da8a0b) (w 0x1a663838cfe8a4b 0x1d5e0c081790955 0x64249ac16d1d5d 0x1e64011c1950046)) (q (w 0x20d45258c351a1a 0x3b945f74c759062 0x1064023804b1bfa 0x1f1c1c88023032a) (w 0x54430e88c10d9a 0x12e12d80e8808f 0x1722366c42f08c9 0x17ec2c245c988d2)))) (q (q (q (w 0x104c8994bef8de2 0xa6464f878a991f 0x7360e6843e999b 0x39ca67fc5dd09e1) (w 0x5e40834d358272 0x167a69fc575073a 0xeda6d8c4ad095e 0xe8c1fc840f1596)) (q (w 0x386620382ec9bfb 0x2e9a64bcf47192d 0x10241764ba78f02 0x15547be8aa29c8f) (w 0x306458d8a3d0aa6 0x217c45a845519ce 0x375a51ec61d0b32 0xdd48264c198736))) (q (q (w 0x18ac4b74e739f2a 0x1c048e6867a9d5f 0x10241d783a904f2 0x2a7e1c48a9e9dcb) (w 0x2c0c5248a7d1e95 0x44c0c887c90f8e 0x3da636986f69e8f 0xee43ad83e71602)) (q (w 0x29242cc8999076e 0x317c5f3864b10e2 0x3fe67368f610bb6 0x2e92824c8a71301) (w 0x14ec09f84bf1ff2 0x12f42c580730202 0x13cc00685451cda 0x40c07b80671882))))))) (q (q (q (q (q (q (w 0x3b1a039c17508f6 0x3aac3394ec78efe 0x426c23a4eab8cee 0x2154390901722ea) (w 0xbec00a800f0032 0x9d479f44758602 0x1c7483c4ff984e2 0x9dc139869b12ca)) (q (w 0x405e00a8971189a 0x5438e8f3118c1 0x1fa2630c27704e6 0x2e7c6858fb70556) (w 0x22ac41d88230f4a 0x113c39b83890e9a 0x1024630885708ea 0x19d435b86c112ea))) (q (q (w 0x9dc138901712c2 0x31344ac884d12a6 0x544b88ff910de 0x11d64708019001e) (w 0x9dc139801520f1 0x254e28988648fd3 0x19d2318c86d0c61 0x1692436c27704e2)) (q (w 0x1c9c0b988791c7e 0x12f24b0c5af0ada 0x1b0433c4c619d92 0x2b9233cc27704e2) (w 0x14ec26d4d0b8aaa 0x25142158dd89c7f 0x25041bf82dc9bb3 0x11d413982710d3e)))) (q (q (q (w 0x3ede6e68fe89e63 0x26e60c889b9032d 0x115442a8d6b1245 0x3c13a8019089e) (w 0x248e2218273002a 0xeea80bc4c10b31 0x3d62830c9451bbe 0x17fc2c650738886)) (q (w 0x10242079060a0f3 0x9c400a827507f2 0x41862f7865c84eb 0x17fc69a509b8c66) (w 0x16cc0b68b189a6b 0x195e30886569633 0x44ce1c484091da1 0x127a8e6c5ad0b11))) (q (q (w 0x16128f0c4991602 0x17fc2c251e98b56 0x179c6ef858aa3db 0x1d4405651ef8bb6) (w 0x16ec27f51f18e3a 0x41e62dc907889ff 0x32e31d82410195 0x3ef28f9c6331dbd)) (q (w 0x344a7dec7850ac6 0xeda689c70f0a3e 0x23c42951f58266 0x4343c651f78112) (w 0x47e62a286f68f1b 0x7565818a5103a9 0x47ee086827f1abd 0x7ce2dd8c6103e5))))) (q (q (q (q (w 0x2902630c5e915c9 0x19428fec6190982 0x337a8ffc5550bc6 0xc8c421520189a2) (w 0x444218bc2f5062e 0x150407048438082 0x19ca888c24f01d6 0x18f477752038d86)) (q (w 0x4816204884e9ddf 0x481e30c855318a5 0x1c4155881b0329 0x127418f84649037) (w 0x48261218c8506fa 0xc128e6c56d2399 0x425a803d0070736 0x150c378520b8bfa))) (q (q (w 0x15b46f585a50b9a 0x15242d0520d8e46 0x1946f3520f8a8a 0x17dc888801080cb) (w 0x17dc00852118c12 0x134463252138c12 0x17ec85f4c658e46 0x44c20a83aea17f)) (q (w 0x3efe2018fbea42b 0xfae0ff83eb040d 0x161a90bc63d0de1 0x12ec02152198bee) (w 0x41e60969078a437 0x48762b881270b0d 0x487e1858309075d 0x48861c481131769)))) (q (q (q (w 0x1ee455f85350ed5 0xac087805114ea 0x2ed476885e91062 0x2ce46188481240a) (w 0x113c91087370712 0x1a6c50d5221881e 0x2782912ca132447 0x39140d88587006e)) (q (w 0x278612685ff20f2 0x183a913c1670b49 0x370a914c4f309fa 0x14648124dc38c36) (w 0x3152915c5cd0a7a 0x161a1ecc64f07b2 0x2b2e2ed85e71596 0x264422186dd124d))) (q (q (w 0x1cdc55e876d19ce 0x2af625b8edc8dbb 0x34a76ec69f133d 0x11545ad522d86a6) (w 0x48c61f38478a45f 0x2b0a919c40f245d 0xd441824ac386c2 0x1c2487a915aa46b)) (q (w 0x47c44cf90a1182a 0x36dc4cc51f1934e 0x1b924d3c9a723e2 0x158487f51f19aea) (w 0x48de2d68998a1ff 0x37ac0be81771b61 0x37ae005813c9b63 0x409291cd1611b5d)))))) (q (q (q (q (q (w 0x48d291dc5590abe 0xf9c37e86fb064e 0x471e39391c6a46b 0x41a291ecbb913f1) (w 0x22cc4cc8af512fe 0x2e943968a3b0e3e 0x41a631189a714ca 0x26424b1c4d712c5)) (q (w 0x7ac324523f82fe 0x490620e849a83d7 0x1caa60ccc19092d 0x38444d2472b8f02) (w 0x456e8ad899ea487 0x2f3c4388dd5120d 0x544493861b234a 0x41a44cc88e5133e))) (q (q (w 0x16b42dd8ba514ca 0x490c4d3894506fe 0x370a834c9a50f02 0x2e9476e51a587f2) (w 0x269483489770f02 0x1ad635a8a38a0d3 0x1072117c1c5045d 0x8e4921cc7706da)) (q (w 0x54435a5245979e 0x3b644cd52478c36 0x1d1a76cc9a520d2 0x41a61f9871b0bae) (w 0x36d61b68cd91b69 0x41a0fec1c303f9 0x174c38d439f873e 0x492607b80fb0b46)))) (q (q (q (w 0x173c90681010e35 0x15b492485870b12 0x4802080c6690e46 0x1b0c72d45cf8e46) (w 0x45c432852018de2 0x4060068100a2e3 0x48360bf87270b51 0x1e4a2a6c54d2459)) (q (w 0x167a916c07900e2 0x38c2924c56d0b5e 0x17bc91d4e318e4e 0x49263919248a477) (w 0x269291dd23b1335 0x37cc326524b9776 0x27626f9c62308aa 0x49362ed8b490bee))) (q (q (w 0x1d406c8027032d 0x21cc528924c80eb 0x492c4cc861b0c9a 0x264c91d85db0aa2) (w 0x492e4d289a71db2 0x186c36e870d0e59 0x21c453a88e5134e 0x269491d8ed91326)) (q (w 0x48ec2ed8551159a 0x167e2b6859e8dbb 0x16ec36e89990e3e 0x14ec4d2922b11ca) (w 0x1b7628c924b204a 0x167e38f85ad0b3d 0x176c328901910e1 0x167c4cc86dd0aa2))))) (q (q (q (q (w 0x264c91590250a76 0x146491d924b1db2 0x1b764d28a65134a 0x44945ee86c51cb5) (w 0x2e644938991128a 0x4fc76e89770106 0x21f43e7897718aa 0xa442584a658ca2)) (q (w 0x19cc33d906302ea 0x40c4376904d173a 0x291c493869b133a 0x26444a2899f12fe) (w 0x299432888711492 0x269491d86dd0afa 0x299460b85510bb6 0x194443889910afa))) (q (q (w 0x1b7691d85510bb6 0x2b72376ca2b15c9 0x1b764c889a50dba 0x264436e8f3511c9) (w 0x2e5c77e46dd934a 0x48ec2a885db0c36 0x3b644c989a5134e 0x14ec2cf46dd8dba)) (q (w 0x30c491f8926933b 0x17dc4a589d91be6 0x3b644c989a70bb6 0x48ec4ce90250aa2) (w 0x26644d285192456 0x1dec6da46dd8dba 0x90c062918c933b 0x188c3274a6586d6)))) (q (q (q (w 0x2e662798f42972f 0x19226dad1970ed9 0x19726f9c61f0aa6 0x3aa2330c6610dba) (w 0x5e41eb46dd89ae 0x3fc2754c727073a 0x301a76ec3830f0a 0x186c36b8a291fae)) (q (w 0x33860988ce09e87 0x2b927ebc1311fd5 0x37ec70b46178c2e 0x2c560968b149fd7) (w 0x12b27f8cabb1349 0x167c771894b01ee 0x40663c290be8b3f 0x37aa605c5f71815))) (q (q (w 0x33f46034deb8026 0x418e2fb90c2a04b 0x340a861cdcf1a79 0x2fc0734d03839e) (w 0x10343d38f7ca24b 0x10746015197901e 0x2692601c36b19f6 0x352a7f8cff10b5a)) (q (w 0x1144181522b8976 0xc0e6ab8485090e 0x16b4746859f1ba1 0x94432d459f8ada) (w 0x382e2a98e0a9aaf 0x3b4a91dd22d180d 0x3bfc2c3523f889e 0x1e3608a878ca497))))))))) (q (q (q (q (q (q (q (q (w 0x16f2926c16d150d 0xc6484045bd8c36 0x1454516431987ce 0x8a228ac28d0572) (w 0xe6c0e183db1146 0x23bc0898910a103 0x13cc29d8f68a49f 0x37c41b48b931ebe)) (q (w 0x1c74626894f0e2e 0x5040a3900e9ed3 0x5040a38792a01f 0x15de2bb8b62a4a3) (w 0xafc2e2835107b5 0xf9c1db45c58e4a 0x40c6604b63872a 0x310207ec0fd16c6))) (q (q (w 0x3dc6604b6382f2 0x1c6c1f683f115fe 0xe54334872501fa 0xfb609383ba81fb) (w 0xc1414a8675064e 0x641ca8669057e 0x3dc1eb4cc181fa 0x494e3928cc1072a)) (q (w 0xa5433a83270775 0xc145b185c4a4ab 0x1a442a2925324aa 0x6407e8cc1119a) (w 0xe5433487250026 0x25d413889c08027 0x1b9c67989ea81fb 0x1bc490180168b8b)))) (q (q (q (w 0xf6c1f8871b0ade 0xe543468c4100ce 0x19a46c08e51060a 0x1a3636f87250fd2) (w 0x2336161829913d5 0x2d8e33b878b0955 0x2d8c3738cf31199 0x4c34686950586)) (q (w 0x19cc39287e90cd2 0x1a541618b631aaa 0x1fa400986690d1a 0xa645b1468d8e4a) (w 0x1a4434782c3095a 0x1c943f480130cd2 0x1714347468d8d1a 0xa646aa84ad0ce6))) (q (q (w 0x1c94334801316c6 0x1b9c67989708027 0x4c139886d0d22 0x400a009c7250cd2) (w 0x4c2e2c72509ae 0x436a009c6690d1a 0x234c602468d8e4a 0x60465348cda0ae)) (q (w 0x3016378867296c7 0x13ea3a3c2fd0e8d 0x2c02660c1210262 0x49c8d84b018736) (w 0x2ece1b08bb2a007 0x1d4c198850b15c9 0x3a0469584870902 0x34ae08981968ea7))))) (q (q (q (q (w 0x1902368c6d123c5 0x1e4a740c4f309ee 0x219a86dcd0100de 0x158c829486782d2) (w 0x193c2ee8ea6a0a7 0xf12753cde30c96 0x2aba82dc3c320b6 0x227a8d8ca39067e)) (q (w 0x471a8f1c5ef0bf6 0x4cc80151c78c72 0x36ce17b8db2a007 0x45fa60dc2491835) (w 0x1dd4762517f848a 0x333609d8ccc8eeb 0x47ca2e4c17f0b91 0x16dc8f64ec58ae6))) (q (q (w 0x47ce2ba9226a3db 0x2c526b5c7271ad5 0x15bc6054b158b72 0x233623388cc9817) (w 0x3e62881c77b2205 0x1dec7c04f9984e6 0x42ae38390aa9f03 0x486a904c2712411)) (q (w 0x1c8c6d8521b826e 0x489e18c92349b63 0x35ea4b4c16f12d1 0x40f483d4d7b8d52) (w 0x32ae11b8caaa07b 0x448220fc77b083d 0x1e148ec507b8ef6 0x7ce09981f2a243)))) (q (q (q (w 0x300a8ecc4c1240d 0xd1c4cb4c03849e 0x1f61b0807c932f 0x357a7afc2f51ebd) (w 0xd1c0a94d5f821a 0xd1e675876682a7 0x2982284c5091ef9 0x1c94636403f807e)) (q (w 0x206e0a6881a94c3 0x81a3a9cd290ea5 0x31b67a683eb063e 0x1d1420e81cb1871) (w 0x33ae3538ffe9873 0x3822694c39d1e9d 0x22542784e09881a 0x5140a88fd90726))) (q (q (w 0x1ab41788e0f029e 0xbc67ec84f10d4e 0xe4e3928b932149 0x36d22a7c5590a9d) (w 0x402c44884f10c4a 0x225617a8cb08d5b 0x12b4257826710a9 0x1ce42e1874e84cf)) (q (w 0x339c58682e89963 0x3df682b83d29e9f 0xf0a2d3c4150b4d 0xef21efc3df07ba) (w 0x135466f4fff825e 0x1c743349203002e 0x80e0528202a017 0x3ff2903c7791cf1)))))) (q (q (q (q (q (w 0x3c526c7c44f1b1e 0x2a6c1744f15824a 0x18dc4ee4a9b88aa 0x494e7a88304a46b) (w 0x494a585d15d1616 0x3ada929c7170736 0xe6c5855255970a 0x18d48304b0b87aa)) (q (w 0x495e34f8a1aa0c3 0x27f292cc7291f39 0x17cc2ec525b989a 0x1a1c41645f3838a) (w 0x4fc0368194a4bb 0x49861e0909ca4bf 0x298291fc83b247d 0x21f42de4a618572))) (q (q (w 0x379a931c7c70f9e 0x1e0463b4de79882 0x40760b2901ca4cb 0xa340f949d593aa) (w 0x25443a88e0d0e16 0x26f24a8cedb034a 0x254451249d593aa 0x49a65678750a4cf)) (q (w 0x16ec75e81ab0926 0x40744de526b944a 0x49b67aa8a24a03b 0x49be045808510a1) (w 0x289c1fc8ad11449 0x11341e38a4b1062 0x286c5b88a2495a3 0x4fc56882a724e3)))) (q (q (q (w 0x499c4c78bff127a 0x3a7a568d01d03b2 0x28925ffc56f0bde 0x6c2939ca091db6) (w 0x49c2930c13324c2 0x4986930898f0d3e 0x23641fc8aeb24dd 0x496a937ced30902)) (q (w 0x289493788311182 0x263c49e9273089a 0x49aa460c133035a 0x23044e8526b8266) (w 0x42740d648c1a4d6 0x289284ec1330782 0x49ac656926f8e42 0x4cc84e88c1137a))) (q (q (w 0x399c3c88a249183 0x1c2c9368939112a 0x3554421858903f6 0x5940b78cf71e7e) (w 0x26f44ea901d072a 0x275693088c10266 0x35cc2e6879117b5 0x5c474881fb2452)) (q (w 0x4cc76b8ca10ada 0x498446092730c8e 0x23641b08b4a83f7 0x247c50d8249054e) (w 0x7ec6618ad116e2 0x4cc4e8844d144a 0x4984460813f127a 0x49b44c789d5077e))))) (q (q (q (q (w 0x9247a28e3c93ab 0x286c4fe861d12a2 0x27545128b7103f6 0x4cc49e88c1027e) (w 0x40420fdd26124e6 0x3b4c22580db0f62 0x131c43e883b0f6e 0x47641b08c530c9e)) (q (w 0x28847a2861b0102 0x49cc46c89d1123e 0x26f409f823d0412 0x27f4933898f02d6) (w 0x8fc11a813302da 0x2ac206dd26103f6 0x112e0998ce1006a 0x28945b88ef91435))) (q (q (w 0x263c11f89d124e6 0x7ec11a813324ce 0x49bc5c747b1a4c2 0x7ec4ba87b1137a) (w 0x6b47a092588f63 0x48a465080db12ea 0x191c2b68d730b9a 0x7ec11a813324e6)) (q (w 0x1ec44fe8ed724c2 0x36c2dd8a2481b7 0x7ee41d8ed281b7 0x2cc23d8c23d10cd) (w 0x182c6b34867872a 0x25465f3864a9183 0x65a4bac0831461 0x1b4a4eac1912322)))) (q (q (q (w 0x46c2293c3290a4e 0x136c6334a318c36 0x2cc630d88f895a3 0x2d2e1ff838f1da1) (w 0xf0a5c7c1511f8d 0xf0e5258a491802 0x13c25edc4b90b19 0x30c45c78c750bd2)) (q (w 0x8ec48389d90902 0x18ac31289270cc2 0x113c47c86b30c22 0x16dc679899102a2) (w 0x264c4d389951342 0x1dfc76a88e51db2 0x27661bd918e8cc3 0x2662600c23b18fd))) (q (q (w 0x39a2330c6611fe2 0x22da63fc4550c46 0x7ec43e4d73a47e 0x38f639b8c7e83f7) (w 0x2b74733cb311321 0x266c7f88999134e 0x3b4e76c89930cc2 0x351a7a2c5e3101d)) (q (w 0x29d47c68a1f0f86 0x21c441d8a511492 0x1f0e39b887d10e6 0x10341ae8a8f143d) (w 0x3e345868a30951f 0x20e455285bc9f8f 0x35cc77e501d9062 0x113c5658e689ae7))))))) (q (q (q (q (q (q (w 0x264438587370c36 0x19844cd8add0e62 0x266476c8993134e 0x3b4e76988e51fe2) (w 0x226e30e889b2169 0xb4a7f8c5bb1da5 0x3f1c6a8802b055e 0x43f88b3113aa)) (q (w 0x25dc3ac90ae855f 0x301c737922d055e 0x193c2a984f1101e 0x1fd457a8aa50ad6) (w 0x17742f1883b0f9e 0x37b445b88b3116a 0x26444a786d51cea 0x266439b8b310c36))) (q (q (w 0x269c4ca89a1128a 0x264c330899b11ca 0x3b4c2d6867d1db2 0x2bd426f8598855f) (w 0x186c5898a391166 0x42bc82e813f0886 0x19844cd89450572 0x399c5ee8999134e)) (q (w 0x266c47289a71332 0x16b476c89930cc2 0x3b4c15787170cd2 0xb4e8ad82af9fe2) (w 0x179c437879d120d 0xf5c25d8e69056e 0x2c2c92990310886 0x266c4a29067173a)))) (q (q (q (w 0x137e4d387370cc2 0xa44462838114a9 0x5d4629886f0aae 0x186c26f813f02f6) (w 0x28f226fc6611336 0x249c0a58c7f0bce 0xb544c891bd09be 0x26544d0897f0e6e)) (q (w 0x266c7f888e5134e 0x267c76c89930cc2 0x3b4c91b82d3055e 0x3fc416a88e4855f) (w 0x26444cf89990e6e 0xabc390871d0e3e 0x266c76c8993134e 0x316a157c9a50cc2))) (q (q (w 0x154c32742d3814a 0x4a6094915285ab 0x3be05d80ef0421 0x137e2cc80230ccd) (w 0x178c324850b0e95 0x19863bd90748a17 0x2daa3fac14b0b31 0xca4651486f8bba)) (q (w 0xb2e02d82ca8653 0x19a43a28f510005 0x23960a6907e918b 0x268a483c5ff1aad) (w 0x1d141fb49278a8e 0xe6408f83b687ef 0x3a428e80b0928b 0xdae17a836b19ea))))) (q (q (q (q (w 0x1e0424c91d70939 0x26746358dd68a3b 0x30224bbc37f0856 0x1de458e497f95be) (w 0x234e46982ae9323 0x32e24c9c26b1d61 0xdb43308d8306a2 0x45ec8d586c70e82)) (q (w 0x25642fe8e791e3a 0x10ac15746618856 0x26660938d62932b 0x426a4cdc6691ca1) (w 0x115c3fb499f8b56 0xf621c7c73f071e 0x3d5c1de47f78c3a 0x1de459149a1993a))) (q (q (w 0x26963858cac9347 0x269e20e8c032085 0x3a5c30d8a6b1da1 0x20562fb881493ab) (w 0x8dc0f78e3b0839 0x1dac29a8d7883df 0x11ac20e4a3d9472 0xef61de82ae94ab)) (q (w 0xc4c0ef8027013d 0x27e9008d1c804f 0x1b720efc5fb17b5 0xe5479f431382e2) (w 0x67c0d1903c8dbb 0x67e3908781194a 0x28d20d1d243179d 0x123424983b70332)))) (q (q (q (w 0x12363908ae9072a 0x28d62158977093d 0x2d3a343c68713f1 0x30346954ae98e6e) (w 0x33f46e74b0b8b4e 0x2c765dd89809627 0x2c8e6478a9d1efd 0x34825a7cdad1a41)) (q (w 0x39a25cec7c71496 0x2f3e30d8e2b0dfe 0xd0a2f9c6350be5 0xce436c82a91a3e) (w 0x17fc32e42a988b6 0x208c688433984a6 0x2f767488b868687 0xb261648e772085))) (q (q (w 0x3026116854b0451 0x2f6262dc38d1f91 0x1641e84bd99832 0xe0c0254c1980b6) (w 0x31ae20a911e8097 0xaba64ecd9f055d 0x10ac4bf4ca39b7a 0x3592215c77b100a)) (q (w 0x175c1fa858b215a 0xd521fac2050e22 0x324a15ec2bd0182 0x8e41b68dd7083a) (w 0x201622f8ae48baf 0x1c2c2b881832079 0x324e06d88fc92ff 0xbe2149c2931ffd)))))) (q (q (q (q (q (w 0x20ac23042f98bc6 0x16043394ca58f42 0x1dfc4d8894f0dce 0x32e65d28b710cd2) (w 0x43f467ac5b71361 0x19c1184d1196e2 0x33d667a8b709aaf 0x3caa6b1c71d1bb5)) (q (w 0x231474282af070e 0x1e942bc8279051e 0x22dc3398675180a 0x1c7473a86df0dce) (w 0x1b5468889bd1292 0x26bc3348cf5129e 0x358c4d48b710b5a 0x281608a8a04918b))) (q (q (w 0x1e9457a90e3074d 0x359673a88b71166 0x31b2462c8c51749 0x19d42ed88c7046e) (w 0x32e43a788ad1252 0x26a42048e470dce 0x20ec39b88c512f2 0x29445a38909116e)) (q (w 0x253c36a8e751162 0x34444de82af0cd2 0x23165d2878119ea 0x2dc446285ad135d) (w 0x1b5430d8dec918b 0x26bc3348cf5129e 0x34444de8737189e 0xc141cb83b69973)))) (q (q (q (w 0x4e43708e510866 0x252465c85e71212 0x33d44a78d11137a 0x2002462c8c50cd2) (w 0x1ab48048d711f1a 0x15545818a751072 0x1f243e387cd24c6 0x186c0418197225a)) (q (w 0x3e3481b89429973 0x2a946f186ac9287 0x20c441c901d14ea 0x4343cb87991286) (w 0x186c18e8cb9022a 0x28844f685ad13fa 0x32e42e289fc99eb 0x161c78a81091aaa))) (q (q (w 0x247c602856f0bee 0x19f40418cf521e6 0x28844f686df0daa 0x1b9c339867504f2) (w 0xabc334894f174a 0x298265cc98f0026 0x32e456e8cf5a4a6 0x360407e8f3511fa)) (q (w 0x431467a40fd8cd2 0x19a46c08cf30dd6 0xb0c3bb8e629973 0x48146aa84430eef) (w 0x4c1578387073a 0x1c743554cf584f2 0x395c2be8c5c8d57 0x3dc0ba80ff17ce))))) (q (q (q (q (w 0x445c7ac40ff82f2 0x12ac07f83d50886 0x1cdc7238cf50d56 0x19d47b583210082) (w 0x1b5438e86e70ce6 0xabc334894f1972 0x15dc00d40ff8026 0x3fe07f8ba48aef)) (q (w 0x1c7407f85ad0fd1 0x23f207ecadd01fa 0x1d6483840ff9e6a 0x1d6639b8bc08d57) (w 0x3f646290fd01f9 0x24aa5e0ccb915b9 0x317668a8c550296 0x80405283f30609))) (q (q (w 0x45f47558581040e 0xfe45be8f6a9973 0x17dc4648c5d1972 0x2944552890b1c26) (w 0x22c445a88590f9e 0x270c73a861b116e 0x253436a871d0b5a 0x1b7c04f856f12f6)) (q (w 0x274439b82af129e 0x23a45b8866921fa 0x2f040098d811e6a 0x248407e8669129e) (w 0x307c0cb409f918a 0x2df63808e0e81fb 0x12aa62ecedb1411 0xe6c1f982c3020e)))) (q (q (q (w 0x32e66c0830521aa 0x814434821b0eed 0x43cc489879d18da 0x19d47b5832104f2) (w 0x12ec8328cb90d8a 0x1c742c0857d0af2 0x24cc4c1808312ba 0x102447886691e9e)) (q (w 0x31742d689f1138a 0xabc4908f351c0e 0x484a10dc5b70026 0x234411b83eb17e6) (w 0x22ac489883b115a 0xf401a8e0f21e6 0x1adc36282791e9a 0x86c72d8f1b1d56))) (q (q (w 0x1cdc7a780831266 0x271447889f10812 0x3cd42db85ad1306 0x19a44908013055e) (w 0x441a10dce0718ba 0x2a7470743218e6e 0x231410d8b708af3 0x2f0452f409f813e)) (q (w 0x192a04fc8c5013e 0x1674355421b9502 0xf4c1e8871711da 0x167656e82b90e3a) (w 0x436a355cbb90b31 0x103440047778ad6 0x23b65be83a8918b 0x106252fc2e91249)))))))) (q (q (q (q (q (q (q (w 0x8c0c886ff1cae 0x15ac43e87cf1c56 0x2a0632588711492 0x3d3a5bec467197d) (w 0x47646034bb987f2 0x2f06086818b245a 0x31b6268863f0b51 0x32e63118aa916e5)) (q (w 0x409a3fbc14b0fed 0x27c5fa4cbf88d2 0x24cc739906499eb 0x42bc4f8859d1e9e) (w 0xae44ae8409189a 0x33d44c18e0718ba 0x24844e24cf59362 0x42da67ac9b119ea))) (q (q (w 0xc645848aff01ee 0x416455c83950dd6 0x22cc57a85988dd7 0xe4c673862d097e) (w 0x3dc0bc893913e2 0x1bac17180590962 0x419409f893314c2 0xae455c851520b2)) (q (w 0x312c8e7839512ba 0x1e044e2871d0e62 0x27c4ff8f6d19e6 0x3de4d88cf5055e) (w 0xb5c30180ab0439 0x8762f9823b0022 0x14b207bcc5901ed 0x27c6df452d8f86)))) (q (q (q (w 0x1c743a888e68f87 0x224c55a8ea69613 0x102488584530892 0x3fa480e8f58956b) (w 0x4343cc879709e2 0x1cdc35c8ab5022a 0x370c2ee861b063a 0x353c5b54ab58812)) (q (w 0x22a453a8aa51cea 0x2ad41738a1f1142 0x186c6e186b90bba 0x232c2048c4d135e) (w 0x21ba67ac737136e 0x28c42de864b0d72 0x29d439b861b1cea 0x16f64548aa51142))) (q (q (w 0xbd4437c6e11ed1 0x2424688c139214a 0x31344d7861b1cae 0x19f439b8cf5055e) (w 0x27c4d987491292 0x3dc58487c312f2 0x287a3e1cd631352 0x3fa255acab50b7a)) (q (w 0x203c3d2848122be 0x33d603f8ddc9613 0x1c743e18c151379 0x360631189748f87) (w 0x360e43988b122d1 0x2b9408a84cd0f2d 0x283c1d78ceb0ffe 0x17746c18b0314a2))))) (q (q (q (q (w 0x2edc5478fc70d72 0x186c39b840923f6 0x129625282af04fe 0x35ec38184ed0a59) (w 0x360c5818a0f1316 0x359454786b90d52 0x17747e3827f094a 0xabc39b8409176e)) (q (w 0x2c3473a44a58c36 0x3f1c4078b6b1286 0x3b48d18942899b 0x47f480e9263225a) (w 0x178c2ee84cd0aa6 0x2edc18e89db141a 0x1cdc1578409094a 0x2f5a252c0830c36))) (q (q (w 0x133604f8ba50f02 0x13b636f84d10d25 0x32b4725895718c5 0x14b61ca81391be2) (w 0x3d9a4abc33f1af5 0x380c5c981751be2 0x405425f82dd1f2a 0x232448585990702)) (q (w 0x22cc7098dd515ea 0x305c30d8a3910e2 0x270c22183cd027e 0x1c74626859d215e) (w 0x1dcc4e8894d013e 0x13344bd80df01ee 0x37e3e18ba50f02 0x2b745b184b114c1)))) (q (q (q (w 0xae475483950a2a 0x313482443cd8f86 0xe4c49c44cd813e 0x164352812700e6) (w 0xf344ac86eb05c6 0xe5428a8ab920b2 0x1dcc07b871d055e 0x1f0c15c8ba50f02)) (q (w 0x167473986a480e7 0x42bc498817502f6 0x31343e182b912b2 0x37c07b80731c8e) (w 0x2e943b9925b099a 0x236492f901480e7 0x42bc3e388711c26 0x1fa430d82b9182e))) (q (q (w 0x1cc2c780ff0e3a 0x3dc5d287730f86 0x1dcc04f8a131032 0x2ad44c24393974a) (w 0x41ca1e6c7371312 0x3dc60b859d1062 0xe4c03980df0f86 0x13344be83cc899b)) (q (w 0x1e0404f867d094a 0xe8c1c980df174a 0x238a1e6c0f700e6 0x3cd45d144a58f22) (w 0x133425287c3013e 0xa1c43743cd879a 0x27c2968f731be2 0x2e943c0877301ee)))))) (q (q (q (q (q (w 0x1c743e183950fd2 0x32b46538dde894b 0x2b8c2cc44cd872a 0x22cc45a8af5154a) (w 0x133409f91d917d6 0x245448c85bd143e 0x1cdc30d867d121a 0xabc3c884a51cae)) (q (w 0x186c1c98737079a 0x27c38e80730b1e 0x2e943c087c301ee 0x2c3451c407381be) (w 0x186c06fcf59013f 0xe4e2048dc281ef 0x1b4a1e6c2b52111 0xe641f644a5864e))) (q (q (w 0x13361f08ae487db 0x6a40948085095d 0x14563098d6c8253 0x19d2296c9e7055d) (w 0x16b42c2459d8dce 0x4e46f045bd8ada 0x2a9426c46a5855e 0x1b9e80b8e6e8da7)) (q (w 0x1bae008921317b5 0x1f3452888391a75 0x2d2a206c40d0f92 0xac7fa47c3888a) (w 0x232c9028ed1176a 0x20662048389077e 0x24362ee873903d5 0x236a48cc28f1341)))) (q (q (q (w 0x186c39b8e571a22 0x358c4748c151926 0x23bc470871d0cda 0x2dc42db88f1189a) (w 0x39b4147859c91c3 0x2384479859d8cd2 0x2dc42db88f1174a 0x11fc1978d5891c3)) (q (w 0x1440aa883b2162 0x3bf45e182df116e 0x23f43c088e9089e 0x238415780ad0712) (w 0x2dc447785b711e2 0x232c33e8c4d174a 0x23dc1668073077e 0x1c74204875100a3))) (q (q (w 0xad438b908888ff 0x236c09c90a5076e 0x1d4402883f9081e 0x14638e847f055e) (w 0x11fe5d2877311f9 0x146028871d0ea2 0x23865d2878111d1 0x14638e80510ea2)) (q (w 0x3ff24f3c40f14ed 0x90c1184a6194ea 0x2a3e0288ba894ef 0xb3a55acc5911e1) (w 0x2ab435f42cf8712 0x2dac44382e706b2 0x170c2898535101e 0xd663a68abf0ed6))))) (q (q (q (q (w 0xd6235fc7911569 0x22ac45b8b491a4a 0xefc4658737059e 0xaba167c4090712) (w 0x104c7df435997ba 0x39a23b5c3bf1196 0x2382443c62308ba 0x15bc90c48e18f22)) (q (w 0x22e411b88dc955b 0x236a55acd730d66 0x113c39b8ab51762 0x2ae69008f76956b) (w 0x2ad435988dd102a 0x10cc36f88e30272 0x113c39b8bb111b6 0x11ec23a805100e6))) (q (q (w 0x1afc73686e111c2 0x23cc22782cf055e 0x19f447188ef151e 0x23843a4805100e6) (w 0x2b8e22782ce956b 0xaba55ac7911569 0x113c0394b4b876e 0x1d245714ba391c2)) (q (w 0x2ad43e58a8e95c7 0x2e963e58ab4951f 0xc141cb8be91571 0x173c1578e510dc2) (w 0x23cc16786691cda 0x1c7433e8ba511c6 0x1cc028847b08ea 0x2ad447086bf0e92)))) (q (q (q (w 0x1d92028ca8f1746 0x17d42b78e850762 0x14423f42cf8e82 0x1344f940518f22) (w 0x11fe30589108763 0x3c7a35fc1511be9 0x41448947918022 0x2f3a470cc5d138a)) (q (w 0x40e44c74a8f889e 0x6168788184956b 0x263a55cc6d51b1d 0x402a5d1c97b1662) (w 0x46e25d2c6df0de2 0x2ac22bdc7190af6 0x2ac668b813b1086 0x2c255acab512f5))) (q (q (w 0x2c607480e30636 0x1ca071c3a10f8d 0x544547431b91c2 0x2f63d680bc91c3) (w 0x2bd41e390e11d05 0x3ff445b88b31046 0x1cc0288151089e 0x2a3c1a188b6951f)) (q (w 0x1440a8844f1ffa 0x29321a1c73700e6 0xd0c5fa4a4d981e 0xd0c36a8fd28687) (w 0x27144c18083089e 0x1cc02885ad13e2 0x3cba1a1cb710b6e 0x40fc147800307d2))))))) (q (q (q (q (q (w 0xe334899b1232 0x13c42408b8f18e9 0x10cc18d89130bd2 0xabc1df88cb07f2) (w 0x1d240a88a0312ba 0x23e4312862b089e 0x27c40398051138a 0xc6e5b885b70b5a)) (q (w 0x244c7d6840f1571 0x428c09d813910d2 0x27141e6831b15d6 0x2dc42db873700e6) (w 0x36521e6c71d055e 0x42409c8913081e 0x14ec25286f687d3 0xda43708f5f09e6))) (q (q (w 0xfa41db831b1726 0x113c00183cd0e2e 0xabc38e87490686 0x27c40a889c512ba) (w 0x16dc03980510b5a 0x312c62e431b96e2 0x27c218dcd630636 0x31545d143438b5a)) (q (w 0x43c403943cd8f8e 0x3a541e6831b00a2 0x1cc0a88d63055e 0x21ba1e6c31b00a2) (w 0x42943f482f50006 0x163c74a81390e3a 0xf341578b710636 0xe5c1f983f68007)))) (q (q (q (w 0x2e9421983050ade 0x266c7368f050dc2 0x16b44ac90490cd2 0xabc03983bf0e3a) (w 0xe001831b16e2 0x270a1e6ce95055d 0xfa66b18b710b5a 0x305417a82fb10dd)) (q (w 0xc6c00182af0e3a 0xfde09c90a485f7 0xbee00182af05f6 0xabc396859d0635) (w 0xc17d84a58e3a 0xbee09c82ae8007 0x1c5c13b8c131ed1 0x305418d894f05f6))) (q (q (w 0x9de25282af0e3a 0xabc13b86e107ed 0xfde52c920284ef 0x15dc252c0170f21) (w 0x42411b80fc8aef 0x15dc90183f71a9a 0x1c74334895f0ade 0x1cc1df847300a2)) (q (w 0xabc1cb8d6304ee 0xc1f783f107ce 0xfbe2d6904881fb 0x3ff445b87cf01fa) (w 0x2dc436a86df08e2 0xc13b8073077e 0x3f639b83e91ac6 0x2dc407e8e6d07dd))))) (q (q (q (q (w 0x27f207ec31b04ee 0x3a5407e8b710b5a 0x31544c740fd855e 0x491c7bc8e950f8e) (w 0x9dc07e81510c36 0x14403980030886 0x39f2001c31b055e 0x270a07ec6130bbe)) (q (w 0x9de4fe89112396 0x3f4448585e713a1 0x21c40ca864f09c2 0x43c430d81850f8e) (w 0x30542d6827702a2 0x358c0018b7100e6 0xe38e831b00a2 0x9de3e390210321))) (q (q (w 0x19a4005848f1bcd 0x2d446068d408637 0x1b6c79643e980f2 0x20843e6819287df) (w 0xfa608a83e887e3 0x50c08a827f0fdd 0x113c7688bb5109e 0xfde1c483bf1196)) (q (w 0x1174238ca67172d 0x12aa239c1490c46 0x161474685d901f2 0x1cdc6688e88891f) (w 0x1f4c1f18b3a89c3 0x50c0a680210012 0x64459781e50292 0x205c3e687dd032e)))) (q (q (q (w 0x232c2d384150bce 0x44c0398389077e 0x2712004c0510006 0x3b1c5018f8b2442) (w 0x312c62e800300e6 0xf8c2db834287c7 0x312c00489fc8687 0x642004cc4f0686)) (q (w 0x1e040d14343973a 0x43491641a38472 0x2c347ac43e3832a 0x15de39b844f1ffa) (w 0x2efc90286b71f89 0x1b542bb459d8812 0x27f462c89f11cda 0x1cc0018c4b189e))) (q (q (w 0x17646b189c28bb3 0x5341fb45d9989e 0x2f0c2278ed10676 0xfde1c484090aee) (w 0x24c41fb81a31385 0x1cc001867d169e 0x24444ac8c4b13fa 0x14462c89f10012)) (w 0x2662785d913e6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16711999540),(3,8781713153955353460868),(4,16711999574),(8,119860593524869),(9,127008962437301),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,153933305790469),(19,1207024627612819469),(23,128450877253388956818538501),(24,515044718053547161499015979150),(31,36558191984228425889136407141772574853),(33,59243416400319521383055493),(35,1967609153070722035388248335024153),(37,8301971688004395319432),(38,139103523110999),(39,10551960982613777399815),(40,16711999512),(42,1022569303526504009374862876676),(48,63475505413779753958277267),(50,74357461319984127709347991),(52,9076770979996205637767),(55,1261055727171215367),(57,16711999542),(58,84634842762101855451463685),(62,2398355975300804952081),(78,14315015698960621871108),(79,176480005636158),(86,1139537711398584407),(88,515044717463179285298995593348),(89,389300641935207681905832873525591345864708),(94,14462598659850004193286),(97,4422080338314117699579800034803847),(101,8301967165713808564359),(109,138550613057660),(111,563001634830401589),(113,1265563176700141590),(119,389327891109150978405987316355696630562822),(122,37783433354953239219109968),(123,4612122915424361234485),(126,436899197472710678),(127,1135044007576961048),(128,69823915677937673893593235),(130,563000535318716445),(148,35893435875760034625076810092987433105),(169,14648255077280829923332),(171,307041169708493860410606764060),(175,421964425521710937570674693505602948218884),(194,8522832661801041584153),(207,75263639027234001615339673),(209,1121502420960272541),(210,1008912431551160473),(218,7748727293939270622022410609287230),(219,972865490711134341),(220,389300641935232441916208542080267184160785),(221,10404368998033204142103),(230,623979815212817127169307402387),(232,75566055071195379099197599),(234,15385147558008749203492),(235,1004404982089474194),(239,1013428677172691077),(245,37783433305411993916276796),(247,3914975527847423274356054047203469),(249,9187505484883266052228),(253,1589806406750773265),(254,56826413324834500674486412),(257,66497856833787026402918545),(268,389329884951174371177438964367626783047694),(269,495449291633688638),(270,42540367024654714735253421508955111557),(272,544751350430150354575589302420),(279,67103463518288104782012558),(307,534855082711522775972787028022),(308,139103321989303),(309,138003474841748),(310,53175367506875337320618076055888175129),(311,9445746396616225054880),(314,89618586804285),(315,1020159309868109682623417360406),(322,10773348923201055662084),(329,846776247359053957),(331,563003285842878534),(333,810742502202318980),(334,1026915284316102788),(335,1026919682631049348),(338,262472607989607468980878123028),(340,128462463042699176935047215),(342,10847144907794660253702),(343,1474612),(350,71938096854073946101915783),(354,819750800968704134),(355,1035927981531660455),(356,4665370207171640728446653743300742),(357,1035927981531652233),(359,626472017524212379006811938981),(360,1711436585126035516),(361,7674624745370176069774),(362,193520556818511),(363,9445746397714998100125),(367,3579060199205053571094),(372,175926223011871),(374,436884902009806879),(376,37729248325347791434723999827214144285145443786756),(377,307041168527758110209454997532),(380,309518561313305554164122075180),(381,10537312308),(383,1387199398966370324),(385,53171655395067583412431608611286155295),(386,102266259734690),(393,8523368657784918974599),(395,140752924811429),(396,105016045478050),(397,74357461333503724295209093),(398,51682885181447),(400,563009331411722271),(404,130302598029444),(412,9445746397715736567965),(417,2029380555932409446420),(419,633901773380099974109601497269),(422,140753327480999),(428,7969961817126437175348),(437,3914977999496187675971710406951044),(439,4543789646985221830505886876049544),(450,1126035161940942995),(455,1878034033922203674),(456,28412155085388391460806675),(457,4612122918174616723509),(463,7748474768760792842387),(464,1860038327513047062),(466,11363464595622852853780),(472,1139536064412975204),(478,103365100077108),(480,118759403888787),(481,15237402456538739040278),(485,1031445275443626117),(486,16979828788),(488,104465886920854),(492,3579091732647842619414),(495,1396149423549374486),(497,119996218070699937080983573),(498,130870721258093759498174490),(500,454892702778204165),(501,5111711971772587458231506138464396),(502,103366241058963),(503,3579091732650393059375),(504,1400633229484130312),(505,1108009767241474203),(506,41709335863394956913749609676515999884),(518,1265580220942393389),(520,14905446626656480772125),(524,19949194611137382822494212),(526,869298643609600157),(527,76473265890690621108625570),(530,9335065933273747415185),(533,1139531664957300917),(537,851279847053607069),(549,972877035583119493),(556,210013029621791),(562,869299742987010207),(568,29319919473862673623670806),(569,436893148011290649),(570,12886237208),(571,76472859994752709356159124),(574,215421213909605466986906886161),(575,1139532216121606172),(580,139103322169540),(581,9445795929614452318384),(582,75263602133745854196228249),(583,5071152112789361040430736530907270),(592,80273342496835),(593,1459221259950268420),(594,981900731069595794),(595,124825354434387697194942468),(596,3689794720588882346055),(597,887298196832829572),(598,896305396087570564),(599,950348591616016516),(600,124804368744580),(602,1648378493358686254),(606,125358017388676),(614,2150158270771006118244576347389979),(617,74357129229057803783684231),(620,15790975927630359339028),(621,126457663250566),(622,589328980125787105439928926342),(623,465552803077886752121695516220810607116306),(624,4612181450124217982998),(625,15238051037014467027031),(626,4612235510914415722556),(630,127008023109798),(632,15053020595190753755202),(634,923326993851793540),(636,2535563670948496279326200072478766),(637,932334193106534532),(639,623997043697225914418342690969),(640,986377388634980484),(641,2398346975800010866710),(642,71939609662750368669941926),(644,307041169708493862060008423452),(645,114860939934234693262360653),(648,99517749076101),(650,1540284404982276118),(653,125909249695949),(654,9187347847901191880864),(658,1035947775090065607),(659,138554371768461),(662,77681453790995006733983796),(668,128452427041132916653998094),(678,131402243891334),(679,8781663611061588770958),(693,1540282755445891091),(700,11400650854583381794869),(701,8744788131264694026421),(718,567044846913747885772385984562),(719,1121518367771648162),(720,999917878962077846),(723,11363757328498918924313),(728,139103322169477),(734,136903963369668),(738,1040455773166428295),(740,968380035039117471),(741,129661795582611912733114394),(743,127008962699471),(747,66498041319243261653786772),(761,9224385467181551575197),(764,1139547059999326365),(774,5192923325414011220623764684701848),(779,17614238573113873849913672600012554271),(787,1540281106178498585),(792,2150173131189928875084353894891550),(811,193529013477473),(816,633901772974204035648227377238),(819,262474421489161483201370275844),(821,15436906723),(828,139103590449315),(835,846784538363160590171068751897),(836,7969961801184122708116),(837,6567757048903082606739),(838,8523251546600273862791),(841,130857387475110),(843,1031423831812808851),(844,1130522268155822230),(850,106113879220276),(853,3579091739247999762454),(854,1010274528383812660026277462082),(855,972883632921452694),(856,19647000139804861349961748),(857,5838921759),(858,4612109404625277739030),(860,4612235513113774637133),(863,963857185367072791),(870,9334921801041160978591),(872,9445872497405053116589),(873,13023964316573926596628),(878,100617461989529),(882,131407076245678),(883,56826646987983072070371289755791048708),(884,77380071066480321991770272),(885,8043753306917111496837),(886,3813571725788089097428966604677465285943738412),(888,125908712800453),(898,1878068121400131634),(916,999917878961578119),(917,136905708208321),(919,139104933036248),(931,138555311210671),(936,16712122521),(937,63144820480369490933441471402446692412),(938,139104865722574),(939,7932987261437885997188),(940,563009331411722288),(949,2535563662182935433296210846433284),(954,139104932864148),(955,8052963448264860111174443603304473),(961,136904298913985),(964,1751936540138848260),(965,125909249327237),(966,14499438108649850052614),(967,1387141674270367780),(969,1787965337157812228),(970,32038674262801896899411984),(971,1823994134176776196),(972,1842008532686258180),(973,99516138307731),(974,100615985537171),(975,963862685744357416),(976,1769972931565568044),(977,193520556802065),(978,3547445),(979,14905446628856040898589),(980,68009715161149554038136982),(984,716156463324733575),(985,3350799),(986,3481873),(987,3547409),(988,20771337599837721755763337266649415684),(990,3350805),(991,16321605477540953281576964),(992,3252503),(993,562985691509088278),(994,10293760624173689438274),(997,16711868569),(998,3514649),(999,3547417),(1002,3318043),(1003,3350811),(1004,3416349),(1005,27807507699143586152136724),(1006,3514653),(1007,3547421),(1008,3383583),(1009,3514655),(1010,3547423),(1011,51509734935509093791522631834990166022),(1013,3350821),(1015,252559716987521837668862312452),(1016,3350823),(1017,1878069772278399036),(1018,12617996332615759814681),(1019,3579060207450451075097),(1020,14352044320389790793794),(1021,1783483730447679532),(1022,14499618272979467206722),(1023,1819512527466643500),(1024,1842030525603495980),(1025,14794766178158820032578),(1026,2150158270771006118244577152696351),(1027,1338760365869130634451910846971913),(1028,1176501089039917271056484411686916),(1030,11252991316006586122306),(1031,14942340130748496445506),(1033,1139547610896007344),(1034,8080520668986331078804),(1036,119990499674619278847828021),(1037,463901001544572935),(1039,3137847),(1041,3547447),(1042,3318109),(1043,3350847),(1044,193520556793885),(1046,14094852763866106617878),(1047,80273342496875),(1053,3547457),(1054,756685010740740136),(1057,120960775921797),(1058,139103322087600),(1059,3481929),(1061,1026900988382969956),(1062,864771401797632064),(1064,1134987379439861884),(1065,963850593599782998),(1066,819735405523927094),(1067,1035908187637710950),(1068,4612235510914549719069),(1070,188574633541694),(1071,3514711),(1073,684627416702812184),(1074,262472305979671133941301526556),(1075,968374537346662550),(1076,1008886589873487968),(1078,15839568035),(1084,122060220588185),(1085,657604719426961424),(1087,8523265057398753345686),(1088,9445746397715736567953),(1090,32947139744644019507281964),(1091,549492487027613727),(1094,140754468692184),(1097,51177428023221085793878941840464576518),(1098,1135012671898640540),(1099,51177427936563469212387985891740778502),(1100,1585320401457348685),(1101,3579082729298824781846),(1102,9335160511064878538899),(1103,136354073264332),(1105,113260906021007),(1106,7268841412844082880644),(1107,15301525545),(1110,1441187618913329169),(1111,1116993323170717828),(1118,725163654659670032),(1119,9445746397715736240273),(1120,1139528916379541661),(1122,123617277219031559224901678),(1125,1491011),(1126,8449478085502700003490),(1129,869298643609600052),(1135,139103322169492),(1136,3579082729298489434137),(1138,1261038133911388167),(1141,548888),(1142,940927521757171778295085572116),(1148,4612109404625479065625),(1152,139101979811997),(1153,7969714099905612619911),(1155,8302034751047790207121),(1158,4612122919274396909628),(1159,1040435979809374343),(1165,3468379737509964488712),(1168,16711688375),(1169,1108003716772405311),(1171,15436669071),(1175,711649014467035166),(1178,7969961819875954598036),(1180,76169411045732989051043988),(1183,125357547167876),(1185,14906410421716555046953),(1186,103366240968851),(1187,636366469308212113727013699720),(1189,136904097587350),(1192,1585384727182581852),(1193,269902968640626434001976442908),(1194,99516809379987),(1195,4095636594410694066220),(1197,1153060607324987597),(1200,1035946124077375622),(1201,1040450275608289415),(1203,139104932896988),(1204,7969961814378463568007),(1205,8412706209390170570900),(1206,756688860038086696),(1207,15053034108739421585474),(1209,66498889887485050399801476),(1210,3579091739244912386068),(1211,1139516820744970402),(1215,529902114403450998727661224070),(1221,11363649245956354228265),(1224,1139541562978214096),(1225,77380587498737247328641172),(1226,139101174472756),(1227,14648255077280829849604),(1228,1135006621899997308),(1229,127008962420909),(1230,1139536612759576738),(1231,1153045214363574432),(1232,1031443624297406628),(1233,9335065933273479381197),(1234,7785390790851347792020),(1235,36557684857128993526488914619855372424),(1237,140753327743152),(1238,11437373174605322559519),(1244,14647975838708622630932),(1248,139103724937380),(1254,1387212592636117012),(1258,29319661151891647615131670),(1260,102266460979345),(1262,9445746397716005191887),(1264,8302007699759789449364),(1265,1396149423549374502),(1266,135802303979684),(1267,37782510945686460199002141),(1269,136349240836228),(1271,26296424243129542303277076),(1276,12618009843414642122777),(1282,2150158270771006118239077379776518),(1287,1387177408666705956),(1291,1720442134777831503),(1295,14020088513049668362285),(1297,1013428127618293917),(1299,1441187618913443871),(1300,1540287703718486098),(1301,12618036870511105556559),(1302,100617461989524),(1303,76473782579684604398510133),(1304,1720443783642538031),(1305,99517413433477),(1306,9445872482560035274912),(1307,1139532766213562525),(1308,210015110283326),(1309,1720443783642275871),(1310,519972228317351986096842500730718748393516),(1311,3468379737509561810964),(1312,3468379737509561810952),(1313,3579060201952221798408),(1314,108313439240333),(1315,12618009843414641926169),(1316,3383639),(1317,3383607),(1318,40878264097695866566059376236701097992),(1319,2287643992258225815572),(1320,3416445),(1321,1715924790651093072),(1322,7121303503895436451997),(1323,4612235516962065334364),(1325,130857387319462),(1326,1261055728110739476),(1327,11806672898777292439592),(1328,1860053723695816759),(1329,31133049728170860531056648),(1330,515044718680813029445344657553),(1331,1589822349669490710),(1332,1544786353395785750),(1333,1540282755446104086),(1334,138003475005588),(1335,9445872506202152960148),(1336,1396149973036736534),(1337,11437373172956055117855),(1338,3383679),(1339,67102504287595721525436558),(1340,4612122919272450531357),(1341,8154023878365960175647),(1342,11363568183911840456729),(1343,981885336094474395),(1344,170157302256692433843703631796592034627590),(1345,1153060609405583580),(1346,8302007703608214364295),(1347,7969862721992052097160),(1348,990910679371653273),(1349,1116981224716894238),(1350,1860053723696054334),(1352,140754200477849),(1353,65287639638491247896166430),(1354,8264857501485405077600),(1355,3137889),(1356,210562987049040),(1357,549490835948273695),(1358,3121461),(1359,26296424243129542303227924),(1360,139103590695108),(1361,3579091739247999860806),(1362,3514721),(1363,2892097),(1364,176478126587984),(1365,29319919473864323361112112),(1366,120411020042388),(1367,210015110414430),(1368,120960776052869),(1369,549492486222389279),(1370,9298023796647515365416),(1371,210015110414398),(1373,16711876823),(1374,1031448024223162516),(1375,1720443783441031223),(1376,188023401308247),(1377,4612077867331848757265),(1378,1400655222267109407),(1379,57429843203460139597349006),(1380,1139531116677685405),(1381,65289742580820402420555828),(1382,1585320401323090000),(1383,135802303979668),(1384,609136020865056176677292982406),(1385,125358352932996),(1386,175926222970928),(1387,9335065917328211648672),(1388,210014103650355),(1389,756688860037414952),(1390,16711876791),(1391,1153060608197492924),(1392,1153060608666992819),(1393,4612145421327199019049),(1394,262470492037476332793191841836),(1395,15237433991081509568537),(1396,563009333357953084),(1397,12617949331),(1398,1855551772463710237),(1399,1107986125593690175),(1400,9445872513898734166197),(1401,120960776331412),(1402,3449175),(1403,140754468380829),(1404,76472860093831350999777426),(1405,1139529467074683028),(1406,6198831172421740118044),(1407,103366375415956),(1408,860288146155643045),(1409,3416373),(1410,1153060607593390268),(1411,125908243038405),(1412,589422230777055086124487090599910554640404),(1413,4611924736697375596552),(1415,495447640419844144),(1416,725163659088871452),(1417,2150175607069490846926199471661060),(1418,1013396238090027144),(1419,16980582625),(1420,1013428126947205273),(1421,210013231210558),(1422,1153058405079498792),(1423,7969961814377993674887),(1424,210013029646387),(1425,37783433282871452972195881),(1426,131407076188334),(1427,3468280652822080643092),(1428,14094852755069543628822),(1429,1860038328989499414),(1430,124809335308436),(1431,85838345315539249942134796),(1432,4612122915424361177113),(1433,118208439959606),(1434,106114214838408),(1435,9445872482559699689625),(1436,292766964819312678),(1438,4612122896731656658969),(1439,1391681012522254396),(1440,175926223011895),(1441,169878909059127),(1442,292766964819337236),(1443,1711436584387518493),(1444,208915598639164),(1445,103366039601204),(1446,2398346975800010883108),(1447,4612122897831369629721),(1448,1261037034399662085),(1449,19647258425753689154437156),(1450,226503757905980),(1451,869298093920936096),(1452,292766964819337254),(1453,563000535318773820),(1454,7969714102104837128325),(1455,37222724788103240020365959704943403144),(1456,554661822473859659052858130574),(1457,1040449723704950919),(1458,4612122896731656716317),(1459,1540284404713799750),(1460,1860096054021251154),(1461,274854729019115366590001463342),(1462,9335183031809378451618),(1463,3137879),(1465,175926222913567),(1466,3449161),(1467,4501428926438655279142),(1468,5829855722268025618455),(1469,1153060608666992797),(1470,1040437629077045423),(1471,1139514621721690274),(1472,136904298913945),(1473,1396149973036736550),(1474,1139514621251829917),(1475,118761685811348),(1476,1157563659410440256),(1477,860254605547389020),(1478,9482657902458339401864),(1479,1445703312832929799),(1480,3800466176179530096665),(1482,2150098845719447346883892655210500),(1484,123160269267102),(1485,2810167),(1487,1396151622304178214),(1488,7047079610260176412692),(1491,9187347844051626098845),(1493,194068164886588),(1494,3579091739246523301948),(1495,9445602257235134111805),(1496,4612235510912603635741),(1497,11806479192864413949969),(1498,2398355985748044693524),(1499,4612235510914550038588),(1500,851249054888763423),(1501,17181909207),(1502,391851654179627039),(1503,4612235516959917588540),(1504,17614238560737193540154000016475856905),(1506,28412966863738020437475350),(1507,28412966809694825110355993),(1508,62870636653085369849487502),(1509,1860043276791848991),(1510,67102393467518591576490129),(1511,436899747228794902),(1512,153941761531912),(1513,1540287703248265241),(1514,9445602263833278390417),(1516,5192905994554511962466671706570914),(1519,9445868003702573760684),(1520,140753461944496),(1521,4503148070659668846165739286274198),(1522,1261030437330010129),(1523,117658348167263),(1524,9076816018191838306482),(1525,115456917238169915588354092),(1526,130855843790957),(1527,69219305189674169667272909),(1528,153941761531924),(1529,623989487800123290906336002184),(1531,77378373745326065200660625),(1532,103366375415972),(1533,77378373754332164943773841),(1534,2398346971949840908296),(1535,123709756448921),(1536,77379554463061318959358109),(1537,544751954487240799467821211788),(1538,1062975421309206734),(1539,14610298737421724516418),(1540,7637807818416556556438),(1541,1126021967331451037),(1544,756695457309204614),(1545,99517749108884),(1546,16980582646),(1548,104465886683271),(1549,8117414155484079988869),(1550,126458870407264),(1551,92368640614409),(1552,3579082725447514095624),(1553,13023761630398553096200),(1554,175934544551967),(1555,9076870067985174937806),(1556,62871706577752443885592712),(1557,115465033783040500491018265),(1558,8117414157133750182035),(1559,7674633752569565028488),(1560,563000535318757431),(1561,1261038134985170951),(1562,3449113),(1563,2629913),(1564,66195809909387146512580765),(1565,11437274089914821238809),(1566,140754200477921),(1567,819741999438700567),(1568,117661570228358),(1569,122414069709916001290829830),(1570,118761349423125),(1571,16712122593),(1572,15385147558008749203476),(1573,16980582631),(1574,2040023),(1576,2398346971950914674710),(1577,3579091736498750930966),(1578,153934379556886),(1579,10367484533577781297172),(1580,16711999713),(1581,15385134050510213914643),(1582,138555176222816),(1583,105565935476894),(1584,20771337599841348607198328976205774877),(1585,963857191877664901),(1586,8523409190731657134287),(1587,9076811514592278274246),(1588,1117010917370028164),(1589,4612077860734107885593),(1590,74357461270451130555687062),(1591,33551491928950896100589612),(1592,8781690634858510205062),(1593,972869339471618183),(1595,9445602263832338890911),(1596,9445746397715736682656),(1597,118209782243481),(1598,9445746394417134690464),(1599,549492487027695647),(1600,16711950552),(1601,9445602259984048185489),(1602,9445602263832338882705),(1603,5132021624519694779751801621217425),(1604,9445872497404247711892),(1605,9445602263833748193440),(1606,125358822563987),(1607,11363757328498919055401),(1608,1108009218291196054),(1609,138550612819992),(1610,1153060609606852796),(1611,74357461126311749398634631),(1612,6198822165229935296552),(1613,972880885753053337),(1614,106115154288692),(1615,124806717800596),(1616,118210654806169),(1617,77380587633839737316589620),(1618,262462633466165444101101944862),(1620,1153027619627049120),(1621,549700692145365843257385468049),(1622,9076662876011016405140),(1623,4612100397426224365599),(1624,1711436584253612092),(1625,125906229543045),(1626,1108016912255041711),(1627,1107986125795221654),(1628,436893148682518559),(1629,1153060609405583548),(1630,76473819180408546650243222),(1631,869295344537821319),(1632,932334193576419462),(1633,963870386419851397),(1634,4612077867333123964959),(1635,8301827554674377588872),(1636,66497856797758229383905413),(1637,4501397412237050896409),(1638,15369412741),(1639,549495783079452719),(1641,77379554359460933129224351),(1642,1121500773102297223),(1643,1139534415280095380),(1644,1139516821281816738),(1645,74962477686172243348209766),(1646,1135011022027219100),(1647,1108012517295775942),(1648,972892978501722245),(1649,1387141674538803220),(1650,7969817686545936883860),(1651,1720443782971269151),(1652,9298194926832661831741),(1654,8486322015906839584791),(1655,7896021713497137275014),(1656,1121500773102297238),(1657,17181909175),(1658,3579091732646768836625),(1659,103366241173637),(1660,9076766473643772076103),(1661,869296994543485073),(1662,14647012062339038109700),(1663,1010196854899879905402200621122),(1664,1261030437598470149),(1665,8080642276071874658451),(1666,968373436358566035),(1667,212945636025492529259076435972),(1668,563003286044246078),(1669,2150175605558518093897895155974188),(1670,1396149973036507155),(1671,1261038134314082312),(1673,1139535514053419196),(1674,725166955476254736),(1676,1117015317564457119),(1677,14942159953224739758086),(1678,981897982156210240),(1679,1720545485649223727),(1680,1396146124611641369),(1681,14130629332913430413334),(1682,208924121587772),(1683,68916889231285583149793437),(1684,8080498149338322731155),(1685,1261037034668236808),(1686,1117010915759415428),(1687,14094753691269427855407),(1688,210013029539887),(1689,74356907868128918665355423),(1690,123709488013469),(1691,1139542110049312935),(1692,1396146124343336982),(1694,119696643127111072944242717),(1695,968374535534575763),(1697,633900261816956552704962060445),(1698,210013029621815),(1699,63472786966907651102848931733105393708),(1700,10551960975468025602070),(1701,120960709066900),(1703,1720568579890094159),(1704,175930249584699),(1705,19949194611138482535448580),(1706,108312969494662),(1707,67102725648525156399825031),(1709,193520556802079),(1710,120960708673605),(1711,391842307055493139),(1712,968378385771700374),(1713,16711999681),(1714,309518258860444672981253660708),(1715,990910128676315293),(1716,68916446482411162749247630),(1717,7932955736241568268447),(1719,1720442134375030846),(1720,210014103412795),(1721,37782510923156366763040785),(1722,7637744768021773295756),(1723,1040449725315408017),(1724,269902968788186869195566759980),(1725,4095636594410358423596),(1726,194065480204296),(1727,14905446628855839596585),(1728,3579082704007440048148),(1730,9445602263833748308143),(1731,9445602263833748308127),(1732,1116978477883990077),(1733,16644866089),(1734,74961592143371466979074180),(1735,549499632041295927),(1736,549490835948290108),(1737,170982246170686),(1738,2398355985746165415956),(1739,176480810377236),(1740,76473265944715673285705885),(1741,74961370777932934717628548),(1742,3579060199205053530137),(1743,106115154485405),(1744,188022595969046),(1745,9445602264933595340945),(1746,1033125766064871907334),(1747,626464157218677831915835392145),(1748,42041338539532261265604426541458178193),(1749,1153027619290603581),(1751,1026939476390346884),(1752,69823657410009289765150852),(1753,7121222419309793493125),(1754,14094960856854770204750),(1755,16980582615),(1756,58337607564905675761115289),(1757,9445746381771072995481),(1760,53198639737299335484866695),(1761,563003285909987388),(1762,563003285909766175),(1763,76473302716614328085455010),(1764,1396146124611772457),(1765,8412697201091672653972),(1766,14942340134597927993410),(1767,14610298741271156064322),(1768,136903963369620),(1769,1896029188494884872),(1770,1585335794821480477),(1771,106115355779234),(1772,139101174259764),(1773,16712122561),(1774,3579091732646768836616),(1777,193520556818509),(1778,896315842521899142),(1780,1035953271506206761),(1781,810733705035423879),(1782,549499634189058140),(1783,66498484090639526938181777),(1784,815249400767201437),(1785,193520556802127),(1787,16980599033),(1788,28412155085398837223964697),(1789,130307430326404),(1790,6678523079537558298685),(1791,11437445232199360462895),(1792,3456759802610970293228846808983953707041439748),(1794,7674638256168252850309),(1795,16980582583),(1796,1441220604597739537),(1797,193520556695583),(1798,136901345706137),(1799,14020088513050138124341),(1800,16711876801),(1801,193520556818449),(1802,139104932864215),(1803,1139548160517742812),(1804,436884901539864605),(1805,1139534415279980692),(1806,1153060609606852828),(1807,1139516820879065248),(1808,7969961814378463568020),(1809,1139537711398125655),(1810,126457663250569),(1811,1153047412648550576),(1812,9224480048822248685746),(1813,3579091739247999860758),(1814,74356907723996135383269511),(1815,3800466176181140906009),(1816,8191327264458147291289),(1817,563003286043926557),(1818,563003283292282909),(1819,4612122919274464043068),(1820,7969808679346279424133),(1822,563003285909807135),(1823,126457864577158),(1824,74357424381469331744276614),(1825,64683730018394713165889576),(1826,972865490711117959),(1827,563003284097769503),(1828,37782510954696409709248534),(1830,120960977502356),(1831,77380587534779238755827844),(1832,125909249466541),(1833,139103321989273),(1834,129757876101284),(1835,4612235510914549817373),(1836,5903665252851260727429),(1837,129757876101316),(1838,6752265023136403062824),(1839,1108004270018969750),(1840,815243901531111464),(1842,1540287703718486038),(1844,549492487162134590),(1845,633901773380063927712812351550),(1848,15237433991081509568534),(1850,1720443784515035223),(1852,1153060608667295932),(1853,126459139588160),(1855,563003285842878486),(1856,123160269340877),(1859,1387141674270367764),(1860,1396151622304178198),(1861,2213848007114865426452),(1862,120960776290437),(1863,4612122897829893193750),(1864,887312492832915590),(1865,1261037034668236822),(1868,7563957791726800871560),(1869,1139547609687924917),(1870,262470492037476332793527459884),(1871,1013430876531761305),(1872,1441187618577883165),(1873,609136323133350497794323972231),(1874,1711436584052072477),(1875,7139717697535322645810782765695020),(1876,118209782268051),(1878,1153060608667033757),(1879,15053034108739421659202),(1880,1153060609606557853),(1881,1540287703248216083),(1882,1031445275040972933),(1883,1139548160517439645),(1884,9445872513899807908013),(1885,1008890439170834528),(1886,17181909145),(1887,9076770979996205965462),(1888,10330568524684251570196),(1889,29319919527907518419558425),(1890,9076811514592278274183),(1892,118761350340756),(1893,1062976519612522641),(1894,16711876819),(1895,1013416029299212421),(1896,2398355985748178911254),(1898,16711950489),(1899,120960708944025),(1901,2040033),(1902,1071986468787331217),(1903,9076798002144061571207),(1904,8191327264457945718919),(1905,136904097587335),(1906,940927525594490895379565289492),(1907,74357461301979076927676551),(1908,16711950551),(1909,139103590695076),(1910,4058720593213074628633),(1911,9076784491345179041942),(1912,1107986124788383891),(1913,140754200232147),(1914,139104127328388),(1915,153933305790481),(1916,3800466176181140906025),(1917,188022998622275),(1918,14093875475599671697463),(1919,14563328024),(1920,1139529467074683033),(1921,139102650605721),(1923,1153060607593439420),(1924,3579091736498079449097),(1925,1130525566757953671),(1926,28412044404934394966654998),(1927,1441220604597878813),(1928,68010194790009567702106260),(1929,968373436022988947),(1930,120960775856275),(1931,9445602256685983105184),(1932,8302007728900203028615),(1936,1153060607593193645),(1937,77379554490087314971697305),(1938,11437373174605322559513),(1939,1139536614907412668),(1940,9076798003793396162695),(1942,495449291633590334),(1944,10939588632),(1945,7932955736241568268438),(1946,16711606425),(1947,139103590686889),(1948,1008928926910234782),(1949,1540287703248429078),(1950,124830114095222513684111382),(1951,99517749035161),(1952,972885831676248197),(1953,465524723136475796680574788007636817199108),(1954,1002769214664167623753611198530),(1955,31133049881308641494245398),(1956,62870046294216368882516103),(1957,1540287703248683030),(1959,562997786539687967),(1961,127008962355364),(1962,16711688345),(1964,1441220604597878837),(1965,1013416029299310728),(1966,139103321718937),(1968,1040435979809603750),(1969,136903760986136),(1970,136905774383158),(1975,1010265461440143036158426333250),(1976,16644374629),(1977,100617461989533),(1978,1139540462862344349),(1979,981897982155882520),(1980,15237433991081979469849),(1981,77380587633858430155210914),(1982,74356059173768746019111074),(1984,1139516819469754525),(1985,436900842579345425),(1986,136353803935839),(1987,262470492037476332790507159556),(1988,8412706204991989383300),(1990,175926222905385),(1991,1153060609539743969),(1992,999917878961954963),(1993,9335079445721628950732),(1994,96768366002309),(1995,11363649245956488470569),(1996,9445872482559699771552),(1997,968389931113570457),(1998,549710667369995814319500083332),(1999,126456051449897),(2000,864795044384989340),(2001,1040455773166313607),(2002,119687567288493311217205314),(2003,2398346975799809400854),(2004,3210012722241009295368),(2005,28412966787175725985407001),(2006,1108016365720846471),(2007,74357719596934551949320338),(2008,7932820615056929751176),(2009,9076766458802244731033),(2010,972865490711109768),(2011,262472608284849956900842233900),(2012,3209981195944106106905),(2013,972865490711019653),(2014,1013430876934512785),(2016,945889561694426729069674815510),(2017,9445804952207943655600),(2021,8191210140627843072027),(2022,118207768846472),(2023,7969961814378463568008),(2025,71939609054679745840750600),(2026,2251609936497299083896645445173292),(2027,990910675546087557),(2028,15089828501747556081668),(2029,1711436585125765173),(2030,15089914069593136472110),(2031,1860043277261791294),(2032,1860043276791988246),(2033,16644866151),(2034,126035017979635242799374362),(2035,262474118076930293647676858374),(2036,1819512527936544812),(2037,76473782489606574940135556),(2038,1031445275443699845),(2039,2213857015963387609108),(2041,96725429056286703745384493),(2042,14647106643980540108804),(2043,972861642218995845),(2044,12148039833),(2045,869283245211238428),(2046,1720442135247331383),(2048,14906410421716555104300),(2049,99515802632216),(2050,1720513058646966366),(2051,74356059173766546995822742),(2054,59847953106111429574983815),(2055,2150098845719631791801134525636612),(2056,9961593115210722435078),(2057,762648444787333532176175505428),(2060,1013428677173059744),(2061,15089733919010300411908),(2062,176478126530639),(2063,9445746396615620960409),(2064,11806335077677747380245),(2065,8301904128514842706080),(2066,2150158270771006118240176891420676),(2067,855784545655709831),(2068,3210003715043230982169),(2069,1135026966690889852),(2070,1035947774888738918),(2071,972865490711117847),(2073,981897982156013608),(2074,8302007711304795758740),(2075,14905446628856040955950),(2077,8781690628261239111814),(2078,1107986125795016852),(2080,66497856775238581576958099),(2081,53199193144132843315757192),(2082,102266461036706),(2083,28412966764657727445843988),(2085,1031427681043259561),(2086,860288145685758111),(2087,981897982155915292),(2088,3210026233039891406856),(2089,9445746397716004708497),(2090,136354743509033),(2091,869299743725289634),(2093,767611684168060962188527058950),(2095,1108010315655078054),(2096,9445746396066468855967),(2097,8080394567646874599564),(2098,8264965591174996852832),(2100,9298267022916855414939),(2101,11363685274753373192237),(2102,105015575683230),(2103,1013416031312691357),(2107,1116993323573371012),(2108,123708212748441),(2109,1139536614571647144),(2110,96218610188421),(2112,40877939517238254298639882952757133456),(2113,139100368953408),(2114,136349105725449),(2115,1116980129031184516),(2116,1108012517094187174),(2117,1117016417478754461),(2118,1117016417612955807),(2119,16644882533),(2120,9335065932173363380383),(2121,9445795929614452129967),(2122,1116984526607818884),(2123,1139548160047980764),(2124,7121298999746992775313),(2127,6678505071188846551193),(2128,16980582616),(2131,1720442132025958439),(2132,1117023562760503398),(2133,9335183031808640229538),(2137,1130524462682316933),(2140,1117016417277452492),(2141,8523220018653901873302),(2142,9445602257236141539471),(2143,1153045214162165920),(2144,2398355985746165399560),(2145,119696643127111071736283165),(2147,74357461319992923332534415),(2148,136350045823063),(2149,1139547060267884750),(2150,1117024113858846924),(2151,711652309847171095),(2152,1139536614907412644),(2153,1139516821281841314),(2154,69822218365786218780942486),(2155,1261055726500126740),(2156,53198602834803988945272968),(2157,983009019209995691254937231378),(2158,77380587498735597725696160),(2159,117661570228367),(2162,1391626030229389320),(2163,1139547607807819828),(2164,6862963503626974257287),(2165,136354073247823),(2166,1116979574845399063),(2167,2213847999418284015624),(2168,15238050989730165088281),(2169,2398315440155648008200),(2170,1139547610292175065),(2171,12953395363),(2172,16980582553),(2173,16644882473),(2175,1153060606586519697),(2176,1076427387661172828),(2177,1139531664957227170),(2178,9445872497405791338684),(2180,5030582337589516297595698359279764),(2181,3468280653922062213140),(2182,1153051260939264175),(2183,423374103127711782),(2184,62569032400989367489888392),(2185,127001042673703),(2186,7748182557097831983063236356874284),(2188,126458870366249),(2189,549700692145365843807275499662),(2190,126455112310824),(2192,8301904127414055993503),(2193,9445746396616225054879),(2194,62870636594538024132509831),(2195,433311053604868139712348897324),(2196,512560070679870683213390626860),(2197,1139532215585407016),(2198,3579091732647842619412),(2199,2150158270771006118239079124811820),(2200,7084410015749225414812),(2201,4611978786491718869014),(2202,2398346975800010866708),(2203,9150274191577006022788),(2204,125354526957592),(2205,126459139260440),(2206,126454038077464),(2207,9445872497402972487837),(2208,153933305774097),(2209,9445795937860856701104),(2210,1130507972356915350),(2211,11363433067675876753413),(2212,126459138850857),(2213,125355600699432),(2214,819747495520755752),(2215,1860043276791570457),(2216,633899657759821052573258219695),(2218,77379554490089513927573649),(2219,633900261816956547207403921565),(2220,135804451586196),(2222,124807321936022),(2223,11807303351597028188180),(2224,6641530511650326749316),(2225,140754199961753),(2226,423386195406520339),(2227,51509734994936261081140763764432666646),(2229,139102717714579),(2230,30527775260712291088408584),(2231,139103322161238),(2232,3579082725447514112020),(2233,3579060207449779937300),(2234,135252212474006),(2235,1035951066040688711),(2236,14942159951025246642182),(2237,9445872497403442348194),(2238,8117414157133615865989),(2239,8301967182756440096913),(2240,4422035766125953499335997233741966),(2241,512564606734553706001419346056),(2242,391851652568784904),(2243,67102725648525156399890567),(2244,9334921796641302454417),(2245,193520556679197),(2246,515044718533180521813973803150),(2249,1261037035473543173),(2250,1441187617906696221),(2251,144295177675546342347365594925718141517869),(2252,14094960845859116965966),(2253,1000348642941646050462498267156),(2254,1720435537103675423),(2255,1365185175439622160390),(2256,15089733919008555704326),(2258,851249055560073303),(2259,77379554490089513994674321),(2260,2150098845719558013830939430526982),(2261,1153060607593242805),(2262,103374595022295088895549462),(2263,1441187619047645213),(2264,210015110283311),(2265,12618036868861837647879),(2266,46525129951315658936051423037645537286),(2267,1033125767164584837124),(2269,17249050688),(2271,3579060199205053571097),(2272,519969070893764613792769714392812256346156),(2273,2150158270771006118245676999884844),(2274,122113314174702019548659741),(2275,123709488029855),(2276,876630),(2278,136903627669652),(2280,8302021240248908120223),(2281,609136020532996765649718132870),(2282,540419908405385789073630399235132445892629),(2284,53332153065494),(2285,125358687707222),(2286,126459139768406),(2287,1261021641102753799),(2288,9445602263833949544608),(2289,136354543149262),(2290,1153060607593291949),(2291,139103321686044),(2292,1013430876867543236),(2293,139103321653272),(2294,1121520016367845533),(2295,63475837468670134038831197),(2296,591804858507077240831853338764),(2297,9076770979995400216723),(2298,103366241173657),(2299,7895967656007152246870),(2300,1062963875161890992),(2303,193522435891277),(2304,1040457422635385037),(2307,139104060448956),(2308,9445602253387179745425),(2309,139105000005857),(2310,8191322758108935544991),(2311,1076479072627450006),(2312,547227834528895546174341185669),(2313,121509860581509),(2314,11363757328497979400217),(2315,8449613206687204286623),(2317,8449347462419258081413),(2318,120960776052883),(2319,1387137825576951828),(2320,4612163435725708501021),(2321,138553901154405),(2322,138553902006396),(2323,1153035866635477154),(2324,1135030266232430748),(2325,1031445275376517253),(2326,1787965337627672585),(2327,563000535318757407),(2328,860291444891828382),(2329,563000535318519837),(2330,9445746396616225120463),(2332,564565947656835839992481898628),(2333,262470492037476332790977019913),(2334,29319919527919614054293529),(2336,633883637795466583818462560413),(2338,1153027618351866013),(2339,4612122915424159850521),(2340,1040453574143295641),(2341,990907376675242008),(2342,7969961819875954598024),(2343,7895909108658213396501),(2344,14647012049144898576388),(2346,9335178530957926088861),(2347,138553901154345),(2350,945889556972060246200029601814),(2353,154487893975119),(2354,9187347846800405168287),(2356,1121499673456222356),(2361,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfde3a68a9d1d0d 0x3f9a2bbd22d0329 0x1f1c52583c5066e 0x140868a4f0322) (w 0x43942d340058712 0x10541fb43378226 0x358c4e843f78226 0x312c0018c5d05be)) (q (w 0x1cc028800902a2 0x47545cd89968bb3 0x5441df88cb0ff6 0x358c4e58ec1022a) (w 0xe243e38811191e 0x14400480730006 0x186c59890f10bb2 0x24923845b08ae))) (q (q (w 0x1e4603980510bb2 0x1c44cb8b9b20b5 0x40ea3e9c15100f2 0x1fa615086d50a56) (w 0x22d45e38e750d5a 0x1e4c42f8045098e 0x19f440087fb132e 0x5442c783bf1196)) (q (w 0x142c923845b08ae 0x21c430d87371142 0x213e08a810d21e2 0x21be209906b0e99) (w 0x19f442787d30325 0x1fec3e3861b02a2 0x204443787a10fda 0xe2439b90f11142)))) (q (q (q (w 0x272c923845708b6 0xc3c88d631662 0x1764004805100e6 0x1c746238a028f23) (w 0x383c2898b488fa7 0x18ac19a8a5116d6 0x23e4270881d0c4a 0x271420485031e4a)) (q (w 0x1cdc0a883bf1196 0xc33e8c591bb6 0x1e443e9805100e6 0xe004871d0bb2) (w 0x3c52004c12712a9 0x113c89940518bfe 0x28416483d280e7 0x5ec72e904d1822))) (q (q (w 0x25045168cad1826 0xe54164c7210006 0x3812270c2371b3e 0x18f40e8450393b2) (w 0x10a415741d18ae6 0x15ce001911c8853 0x1e7a2ecc55d083d 0x25045db86110b3e)) (q (w 0x131491e471d8e6e 0x2c744bc88e30f3e 0x261c4908ebd1776 0x260c2f387810006) (w 0x14fc8954791920a 0x1b044ce86fd0dea 0x263c2b9898512ce 0x249229fc7811282))))) (q (q (q (q (w 0x25e458e86b30346 0x1e443c089411242 0x161229fcedb0a7e 0x1bc42c2457395a6) (w 0x1f4e4118b828f23 0x238a3f6cc9b055d 0x213e0848adb14ba 0x246612783831851)) (q (w 0xaba4a7d1ef055d 0x4540c9495599ee 0x434c24c495d80f2 0x10b4057495f893a) (w 0x13dc11c881520c6 0x3a4702809694b3 0x38402e8e3e951f 0x38649380a51792))) (q (q (w 0x2a3e4938e3f151d 0x20f254ec6d517d9 0x3ba55cd17d185a 0x48b492881911a92) (w 0x8c2077c07900e2 0x17403380e90cae 0x418c4b54657817e 0x2846a5922b0972)) (q (w 0x1d4a4b5c2372426 0xffc24347539962 0x2a3a586cea706c6 0xd5c52f82370cae) (w 0x465c24084870886 0x14fc4bd8189161a 0x230c2f389050006 0x154c407880b0aae)))) (q (q (q (w 0x17744c485e312fa 0x202e69a82ae8caf 0x1d2455a840905f5 0x157c4d14a5f92f6) (w 0x1b043788e5a9347 0x2a943cf8dd4951f 0x18646ea4b0d9072 0x1f3c2068ae510fa)) (q (w 0x544222884f01fa 0x110c1988cd512f2 0x179c5868481090e 0x4e473088e3120a) (w 0x26244be8a5f15b6 0xabc4c0853f12f6 0xc7178986881b 0x2492222c53f12f6))) (q (q (w 0xe5427083b7184a 0x384c461844512f2 0x10341578dd5120a 0x14fc4bd81890a0e) (w 0x1c8465644459302 0x14fc09f815112f2 0x29242b584de909f 0x111443e88710f9e)) (q (w 0x10344278e7f1312 0xc4c382af0a0e 0x263c626879f1302 0x16ec7668ec8888b) (w 0x103422284df91c6 0x11164c78507189a 0x141c626840d09bd 0x3acc91d44df931e)))))) (q (q (q (q (q (w 0x213c73f819523b2 0x20d45248c3509be 0xabc20684451062 0x141c4c7898912fa) (w 0xc4c38c4d1302 0x137e25b914a888b 0x3d2c586c5670b16 0x261425b8ee4963b)) (q (w 0x43bc3e482831606 0x3f64916811516a2 0x26244be84f1180e 0x28aa141c4090a0e) (w 0x25ec58e8283161a 0x261c75986090a7e 0x48b45a849858006 0x13c46038fd9161b))) (q (q (w 0x2cee30c82d4963b 0x2cec6038b1d0aed 0x22ac45487cf154a 0x26244be8eb3130a) (w 0x261c26282970a0e 0x2f040ca45778006 0x51414149858322 0x29444388b3b130a)) (q (w 0x218442d8a490f9e 0x25f426282970aee 0xc4c385071312 0x1e4a141c53f12f6) (w 0x53c0a28fa50042 0x6440cb8dd5165e 0x13643e488730fba 0x862f381131892)))) (q (q (q (w 0x3d222bbc97d2459 0x35446180a7046e 0x15dc7d2864f0aa2 0x514283898912fa) (w 0x2616036814b124a 0x1c0c0128a2b05e1 0x31241d483af0bba 0x20cc5248b0314a2)) (q (w 0x1fea178c4091062 0x1e941d4921f0716 0xcc44c2857710fa 0x261c1788f59090e) (w 0x102401089050006 0x2624283853f12f6 0x1bb22bbc14512fa 0x121c381838b0662))) (q (q (w 0xea48af85dd1eb2 0x2c0c6248a491072 0x10243e487c70f9a 0x6442bb81968ddb) (w 0x4dc092883d0dda 0x8448282830212 0xc4c3898912fa 0x14fc4bd84090a0e)) (q (w 0x186418684cc8507 0x2cbc0f283310c26 0x1f7424084871baa 0x312426c883310e6) (w 0x1632186c4090bce 0x4b4266c60909be 0x26244be830d120a 0x25ec00189870a0e))))) (q (q (q (q (w 0xa0c47185bb0a7e 0x14fc1c9897a89bf 0x24122bbc5e70727 0x261c0848577099a) (w 0xa0c47185bb0006 0x263c222898109be 0x4ac1574283989a 0x194428681e68257)) (q (w 0x312426c88730fba 0x24142f3830d088b 0x25f456d8a5f025a 0x14fc4bd898f1312) (w 0x391c492430d8212 0x5c475f90330c7a 0x2b6c2b6896d1dbe 0xc344c0871f0b6a))) (q (q (w 0xa0c29f897b131e 0xba422a809e861b 0x1844819863d124a 0x14fc4bd894b1d7e) (w 0x27a266c56d0e3e 0x27e17484550c46 0x39844bc8073055d 0x27c492817d02fe)) (q (w 0x297c4bd84cd027e 0x27e141898f0a7e 0x82266ccf1055d 0x8c2010c5e7088a) (w 0x10320f4c23303d2 0x840f386510a1a 0x26044c4897d0bce 0x1f6429f810914be)))) (q (q (q (w 0x863e7887d0f92 0x1f2437685e31891 0x4e40108904888b 0x26244be8445055e) (w 0x26044bd8003130e 0x8629f810914be 0x103467885e31715 0x457a09cc737055e)) (q (w 0x3592206c30f0af2 0xbe43cb84cb004a 0x121c2068fe915ca 0x114c2ee85e305e2) (w 0x4e407b8dc30892 0x5144bc879f0e6e 0x65c09f8151029e 0x260452f80210322))) (q (q (w 0xc4c3898912fa 0x8629f897b0212 0x238c01085ad013d 0x40ca010c98f061a) (w 0x452a04fc5cd0c7e 0x3b8c0bb883d0976 0x38f4492809f1296 0x25ec0018987131e)) (q (w 0x176c8e682830a7e 0xaba04fc0211ba2 0x38dc55141398732 0xe663088409061b) (w 0xc3447183f924d1 0x261c26286ab109e 0xe64265c2af0006 0x25ec4c785db098a))))))) (q (q (q (q (q (q (w 0x27c4c080210a7e 0xe663088003130e 0xabc2dd8ecd1511 0x88c112806a89bf) (w 0x37fc1008ab90cae 0x30bc4bc82c70866 0x261c4a0823709c2 0x184429f897b0006)) (q (w 0x15442f3890511c6 0x249407783028447 0x1f3c3f288710446 0x1ecc078883b1046) (w 0x48b460f88611492 0x13c4603855700da 0x314c5208599147e 0x132c26291d90bc6))) (q (q (w 0x137c471884f1cfe 0x25ec4c4897d055e 0x184400189870a7e 0x52c5e0904681df) (w 0x2f0452040f19486 0x1bb40cb4223a08e 0x2dd425184e8844b 0x2cec43a82c78d36)) (q (w 0x1e6441f84f10aa6 0xc7411281150f12 0xc342f18223028a 0xc0e20484c5052e) (w 0x21dc29c8a491e85 0x154c59d80b910e2 0x121c3d78c070662 0xbc403f922d1eb2)))) (q (q (q (w 0x51418180790316 0xc742f180f10446 0x2e62628297061a 0x26244be85bb11c6) (w 0x10243088003130e 0x121a078c53f12f6 0x45411282f1081a 0x178c57284f11fb2)) (q (w 0x3dc22484530bba 0x26244be871d0e6e 0x14ac2048003130e 0x88a07bc53f12f6) (w 0x43408a85e30cce 0x3dc73f90471c56 0xc4c3898912fa 0x14fc4bd84090c22))) (q (q (w 0x1cec3328c5a81ef 0xe9c1848ae5050a 0x1ef43f58119071a 0x38b44bc418b89e2) (w 0x7c015883d0f1e 0x261c4c4897d0316 0x14fc4bd84090006 0x44bc1d4418b91c6)) (q (w 0xcc40c58285a2be 0x20ec3d28481090e 0x179c2f1886110b6 0x25f473f8e2b0b2a) (w 0x14fc4bd84091312 0x121c19882848317 0x292451442858902 0x25f4142881105e3))))) (q (q (q (q (w 0x25ec00189871312 0x159c30889810a7e 0xbc441843098b0e 0x161c2b38003130e) (w 0x1ce42ee8bb685e3 0x26041788308861b 0x14fc4bd8409061a 0x1b4c6f142f18c22)) (q (w 0x102430882f10bc6 0x370a178c53f12f6 0x453440c43098bc6 0x7c41e8e2d12f2) (w 0x301c2bb87bd0232 0xbc4076830909e2 0x26244be818b061a 0x14fc4bd84090c22))) (q (q (w 0x238c29587190e16 0x161c2b3857101ee 0x161c2b790331302 0x263c1cc80ef01e2) (w 0x27c4c080210506 0x137c2ed84ca81db 0x133c54040ef8c3a 0x3de30e80f18d56)) (q (w 0x25e41ca8bb9076d 0x213c07b85e7008e 0x25f415780ef11c6 0x14fc4bd8003130e) (w 0x14fc4bd89251c8e 0x3be7ef8b54808f 0x2944514870310dd 0x20c44198a491606)))) (q (q (q (w 0x32ac7028e5c81ef 0x230c11b80c70aba 0x3dc243835706be 0x14ac4078fe9060e) (w 0x17744a0898912fa 0x1cdc2f389050bc6 0x261c29f897b01de 0x4fc5e640f78006)) (q (w 0x238c1818223183e 0x40cc55681c50b76 0x3bc221914d01ee 0x25ec4c4897d0f3e) (w 0x178c2ee80470a7e 0x261c26285e7120a 0xb2207bc9810006 0x25e460f8395046e))) (q (q (w 0x25ec3cf88f91482 0xc4c384c50a7e 0x238c42788e31302 0x3dc0c5c2af09be) (w 0x260407680470506 0x24142ed8021013e 0x62a076c98f0bce 0x14fc4bd80ed0812)) (q (w 0x8404f8981008e 0x263c2f389050bb6 0x6ac2258c9881db 0x30c207bc2af0362) (w 0x25e407b818b8812 0x25ec57e85bb19ca 0x3de0ec82090a7e 0x26044c780ed0725)))))) (q (q (q (q (q (w 0x1e7c0784223813e 0x238c11182af109e 0x14fc4bd897d01ee 0x26040238003130e) (w 0x3b44c78021013e 0x14fc55a8e428043 0x263c04f802101da 0x16e409881de8043)) (q (w 0x27e3bd91e4808f 0x3472076c11322bd 0x3c6827902b081e 0xaba07bc287055d) (w 0xee415741df876a 0xa0e51982ae8447 0xaba143c41b055d 0x4cc15742c9884e))) (q (q (w 0xbc61dd82ae8267 0xaba09ec3a30279 0x48c1574135826a 0x47e08f82ae8247) (w 0xaba093c127055d 0x4ec157412f825e 0xa3614682ae8277 0x1102181c395055d)) (q (w 0xe8c21d43098746 0xe4e1cb82ae8663 0xaba1cac421055d 0xa3c15743978846) (w 0xa5614a82ae851f 0xa6a14cc299055d 0xe8c14f429b8746 0xe661d1843c853f)))) (q (q (q (w 0xaba1d9c3b3055d 0x10d415743b5886e 0xee65fc82ae876f 0xaba1ddcb8d055d) (w 0x32a4157440d8866 0x108665082ae8837 0xaba211cc13055d 0x2dfc15744279272)) (q (w 0x10d665682ae8867 0xaba21bccb7055d 0x327c157443b97f6 0x11061d18cdc887b) (w 0xaba251cd05055d 0x33bc15744cb92e6 0x13866b082ae89bf 0xaba286cd67055d))) (q (q (w 0x2bfc15745399a4e 0x15e664682ae8aef 0xaba2dacd37055d 0x320c15746139be2) (w 0x195e78882ae8c33 0xaba332ce91055d 0x3a7c157466795e2 0x1bb678982ae8da7)) (q (w 0xaba288c511055d 0x1e6c157471d9e7e 0x1cee51682ae8e73 0xaba3c4ced7055d) (w 0x2b3c15746978d2e 0x1e7e7b982ae8f37 0xaba3d7cf21055d 0x69415747b39c1a))))) (q (q (q (q (w 0x1fae71c82ae834b 0xaba40ccaf7055d 0x379415743c18782 0x213e4f282ae907b) (w 0xaba461c3a31f41 0x40f41574905997a 0x24e682582ae924b 0xaba4a0cad7055d)) (q (w 0x408c157447788ee 0x25b664482ae9297 0xaba4b9ce9b055d 0x47d4157497da13e) (w 0x26261d19130930b 0xaba4c7c3a31c45 0xe8c3064347868e 0x279684182ae8c1b))) (q (q (w 0xaba515d1ab055d 0x37f41574a2da2f6 0x297e66682ae9467 0xaba540d121055d) (w 0xe8c0564a899ff2 0x2ad61d19160815b 0xaba55cc3a315f1 0x487415741f383e6)) (q (w 0xfae1d183ea959f 0x48e256bcaeb055d 0x23341574adb8746 0x2bae72882ae919b) (w 0x37aa578d003055d 0x32cc15743a38746 0x4e00982ae95ef 0xaba57ccbff055d)))) (q (q (q (w 0x36c157486790ce 0x230646082ae81b7 0xaba225c44b055d 0x123415746dd8dba) (w 0x2bf664982ae891b 0xaba51aca35055d 0x2694157451d8a3a 0x26864d082ae934b)) (q (w 0xaba1f6c3ed055d 0x266415742938526 0x25de4bb82ae9333 0xaba215c42b055d) (w 0x67c1574945928a 0x25fe4bf82ae833f 0xaba330c661055d 0xb3c157499b9336))) (q (q (w 0x15ee2bd82ae859f 0xaba558cab1055d 0x158407540098012 0x2bfe29a8630855f) (w 0x34aa58ec27b075d 0x1a7c4fa4b2f80fe 0xf125bfc00316e3 0x4548a343f187e2)) (q (w 0x10c492783a89717 0x2cbc4674b8d87f2 0x68c24e89110486 0x2e0c221878106fe) (w 0x1f345bf898112b2 0x292c6908931102e 0x48244674b939022 0x1f341508b2f05ba)))))))) (q (q (q (q (q (q (q (w 0x1e041bf88171726 0x32525c9cb7f1302 0xc5c877829f07f2 0xb747ca806d04f2) (w 0x2e3424b4b9785c6 0x1f1c5258b830886 0x3e6412188cf165e 0x169c4fe8b970542)) (q (w 0x1c1c1c480031726 0x2dfc4c0878106fe 0x2e360c4924f1222 0x2e3449886bf0685) (w 0x27c25c6c189249e 0x3ac42db89fd169e 0x2e3492289310e66 0x2e3638389590f02))) (q (q (w 0x2e4e1c9839505e1 0x1e420e9c5d103a5 0x27822e8c5ab0ada 0xffc46247918b72) (w 0x173428c889e918b 0x179c5298b468a33 0xf2e09883ca93c3 0x20d45248c350eed)) (q (w 0x46547f447779062 0x203c60387770902 0x294e2f285df0c36 0x1bc3c98d1b22c9) (w 0x34042248fe90ff6 0x498c24091951f1a 0x1be30d8a53203a 0x21f44148de31a8d)))) (q (q (q (w 0x1f1c3e7926314ea 0x4592529cf8d232a 0x294c86d4b978216 0x2e5c4f48a1d0eee) (w 0x294e37f8e568eef 0x23b65818a5111d9 0x18c2593cb271275 0xb5a2e1c5e90b86)) (q (w 0x3f042cc42d78476 0x18c653a8a491ce2 0x481c2d88ef50911 0x1e4c6f18c069737) (w 0x95c3f54b9d822a 0x2e8e38682228fd7 0x2e9663e90cb0cc5 0xbca5d4c77b12bd))) (q (q (w 0x208c2408e8907be 0x3b421efc44f1076 0x363a5dcc389080e 0x2f062278ed10e02) (w 0x1024203847f13f9 0x2f0e6e68ea688ff 0x31da5e4cd4f15c9 0x1b363bd895f0d9a)) (q (w 0x27d24afc00323b9 0xeea5e6c0030d36 0x16721ddc69723ee 0xeec39b844f0712) (w 0x1c247b187308777 0x257c4fd81890776 0x27ec75e89fb1386 0x27ec87c89fc8777))))) (q (q (q (q (w 0x2b744fd43bb8776 0x6247b183bb135e 0x3d8c708459d93f6 0x16764fd859d0312) (w 0x16744c08b7f13f5 0x67e0cf848c8b3b 0x12047c691952385 0x1a2e09c868a891b)) (q (w 0x2a0234bc12b0361 0x1cb44fd4a81848e 0x2d661538b5897af 0x31225edc47f1385) (w 0x26ba5eec4150bce 0x12925facc3f0d7e 0x3fba252c5710ade 0xa5433d4bf982a2))) (q (q (w 0xb048444bfb8d8a 0x27e492e80548583 0x292430d815115ce 0x1afc5bc405594ea) (w 0x2b9e22192468d7f 0xa9e15082a72151 0x2de63ad910d0865 0x24ea5ffc4152051)) (q (w 0x2cf45124c0d8d66 0x78c01483ae981f 0x20b2014c7d91606 0x78e53a8a490c36) (w 0x21923ecc6f115a5 0x196a314c6290c5e 0x544230482d848a 0x1ab42b488270b2a)))) (q (q (q (w 0x38047f346ad96d6 0x11663118458904f 0x2702432c6091bdd 0x31344c642cf859e) (w 0x304e76d898c9823 0x113622681591771 0x238c7178e0712f1 0x260400189870b76)) (q (w 0x263429f897b0042 0x2ee660989831822 0x38bc4bc87210e5d 0x30444c08003130e) (w 0x263429f897b0042 0x14fc87c88e28a7f 0x304c4c180211772 0x158c8d34021931a))) (q (q (w 0x221429a8d708a7f 0x101c5a2472f9af2 0x14bc204875291c7 0x1d4e3008b048a5f) (w 0xefc5fa83f91fdd 0x18dc7938979848e 0x27743be85fd04de 0x25ee084877d0bfa)) (q (w 0x1c442b689790ec5 0x13cc084897b1f26 0x25e63be85fd04de 0x3fbc4bdc1131239) (w 0x1d8c5fa83f9162e 0x25e42c387110ada 0xefc1378253048e 0x2a2a4bcc77d0bfa)))))) (q (q (q (q (q (w 0x2fd44bd8a4f08ba 0x11ec3238253048e 0x25e42d583bf0b6e 0x3ee4848893a92f7) (w 0x16ac2fe89fb123a 0x25ee4bd89790b6e 0x24ea4c0c63b22a9 0x25c44fd86b31f02)) (q (w 0x25e42db85ab12f6 0x25ee73289fa92f3 0x17f480f897923d5 0x42ac01049798efa) (w 0x1a6c350875f1432 0x227c5088dfb0da2 0x2eec44689710c1a 0x17f424485b10b56))) (q (q (w 0x40b2306ce530efa 0x1832368c89f0006 0x17c4368460d92f2 0x8483d869f0c02) (w 0x16e405649839e6e 0x227c34d888d1432 0x211458b89fb1422 0x18344c1877d06fe)) (q (w 0x1a841d8498792f2 0x18344c189870042 0x18cc44f43b192f2 0x376409984768c1b) (w 0x198223bc3b104b2 0x25045cd8f27009a 0xec44ca877d048e 0x1345eb42478bfa)))) (q (q (q (w 0x42145318a188cc3 0x27ec35f88fb1276 0x42ac12d896d0212 0x16dc33089e51282) (w 0x27c3638f271f26 0x39e423b847b1736 0x199c3888707132a 0x91c3be83b10bfa)) (q (w 0x11de4ca8b4a848f 0x1a6c50c87af2155 0x17f43b189711422 0x12d2330c779162e) (w 0xe845e091ad0c56 0x25c4219832d089e 0x292c0a883f9162e 0x297468d888f1492))) (q (q (w 0x20c441a8b8f186a 0xfe41df88cb1682 0x19841da91e723d6 0x1afe58b89ce8cc3) (w 0x27ea330c2470cc2 0x19844f9877d979a 0xeee12383bb0cc3 0x24ec5678a85095d)) (q (w 0x2c5c2dc86d31562 0x62423a86b30bfa 0xeee1dd82470cc2 0x3d7223ac151147d) (w 0x3d1c48e46618482 0x23ec2af8c0102a2 0x24ec8918661113e 0x22344c786b31432))))) (q (q (q (q (w 0x1ebe2fe86470ef2 0x1ebc2dc80ad211d 0xeec8b78b171422 0x45ba1ddc2470d7e) (w 0x1be21ddc3bb009a 0x22944d246bf8d8e 0x4cc36988430b1a 0x24402646dd8dba)) (q (w 0x1a847d18020809b 0xd0e0a483428f5f 0x292c53a90a71705 0x1e5c4a1484388b6) (w 0x21c4f54941a326 0x25aa4b6c021011a 0x4704327496b826e 0xce0198b8692f3))) (q (q (w 0x23d21c5c38b07c9 0x1d3a1f2c0030d36 0x24e40104983988a 0x3a9c70586169273) (w 0x30244518ac68c2f 0x14c68348a3846a 0x45403b90ee80a7 0x1e467e90c280ef)) (q (w 0x2a940cb81912316 0xa3c8ed49878f9a 0x2dfc010800313ea 0xf4020826a931b) (w 0x2b7c3b18317053e 0x1dcc00183f917b6 0x2d32135c98d08f6 0x9ac70389af0712)))) (q (q (q (w 0x26ba135c279131a 0x493c1d48e071686 0x381c4d7838908fe 0x1cb214fc60b0b3a) (w 0x42842bf829f1746 0x214a14fc26b0ee6 0x411428882dd0566 0x245158a2d0e1a)) (q (w 0xc5e3b989590e5a 0xa847c4907d1709 0x2d1459c8109249e 0x2a0c3b186c707f2) (w 0x30544b387070e16 0xe242ce877312b2 0x26bc135829f062e 0x9ae5bf80211c0e))) (q (q (w 0xa7e3b98df70ec5 0x381c60a8b8d135d 0x9ac4e1829f132a 0x11da14fc59d11de) (w 0x26bc386857f171a 0x23bc7038c152142 0xa7c13589c30b3a 0x18bc05b821484d7)) (q (w 0xa7e691876c816f 0x281a18bc59d11dd 0x14b47ad8ba31522 0x4cc6d78ce10082) (w 0x1674210856d0b5e 0xa1c0e986ec88ff 0x2a2433284ab0852 0x16bc49a84210f12))))))) (q (q (q (q (q (q (w 0x265430741d38266 0x1ca472f85cd0f36 0x6b4357825900ba 0x16bc09981711c8a) (w 0x14463c484210a3e 0x14440e984bb08fd 0x8223fc59d0842 0x1c5c5a542e585ca)) (q (w 0xa3e14780208a3f 0x2592296c7191695 0x4e4111460f9e62 0xa4a08fc11f0ccb) (w 0x8fc7d842938592 0x1ca63bd8a348ddb 0xd62270c8cd09c1 0x233609985af0a22))) (q (q (w 0x6924accdd90e51 0x13824b2c47f0c8e 0x23342ce44e182e6 0x74e28881d2919b) (w 0x22c46b855709c9 0x24ea288c5e70dda 0x1cdc2f38511110e 0x36c48e81d3025e)) (q (w 0x23341fc89950852 0x167450884e11376 0x25947b8897108fe 0x59c0b889ea83a7) (w 0x16743e581d288ff 0x138612a890283a7 0x6b402e852d0b49 0x157444f451182e2)))) (q (q (q (w 0x20cc38087f28a5b 0x46922d2c4811da2 0x10a40e9891d0bce 0x2862376c995144a) (w 0x1a6c02e805b0d2a 0x421c4f58a11034e 0x375c6dc8293052a 0x25c456b89850726)) (q (w 0x147c3cd83bd047e 0xa563898b4a8527 0x1d423f9c7e50165 0x499414948cd8f36) (w 0x26d2149c3bd04e2 0x240e2cc84c50d6a 0x2bd4481869f19d9 0x163c5f38a391166))) (q (q (w 0x24cc35989b09207 0x2594844890292cb 0x1254221847916ae 0x249401083931bae) (w 0x1e6c0d081a5130a 0x9c439480db0a3e 0x1fb40e983bd0526 0x110c03289028343)) (q (w 0x25946eb8067092a 0x15dc010839309be 0x6840d381a5130a 0x163c39480db0526) (w 0x9c428f879b03a6 0x179c4434065877a 0x1cdc4dd893b123a 0x8fc125896500cf))))) (q (q (q (q (w 0x68618181d300ca 0x281c49d8159179d 0x125c2ed84431376 0x68406d877b0ec6) (w 0xa541c983031bae 0x19411f83bd04e2 0x281a032c98503a6 0x233403241a180ce)) (q (w 0x47841c9898480cb 0xef403282590f0a 0x1bc42ad918c80cb 0x1c7414e85891d92) (w 0x10ec1a787eb15f2 0x6408188d319f6 0x74c2c7818709be 0x19414382c90852))) (q (q (w 0x40e12c81ab1c8a 0x22041c182270939 0x16e412c81ab0206 0x112c72280948207) (w 0x40c12c8f5b0b72 0xf040c341038f0a 0x163c13882d919a6 0x3c5c46941878592)) (q (w 0x6c40d5818721ee 0x1e1412c81d31c8a 0x40e2dc80650206 0x12720c3c6ed140d) (w 0x2a24469846506da 0x69603282c9047e 0x265406d84290341 0x3af40d2810300ca)))) (q (q (q (w 0x19408181870f02 0x67e0cf851c8207 0x67a0c3c18700c9 0x1941648a8920ae) (w 0x252a032c1870206 0x19408182591512 0x40e2218d0880cb 0x82032c13300c9)) (q (w 0x150406940898112 0xbd41bb8db301d6 0x3a1a069c08b04aa 0x61e5818a511306) (w 0x1e420cfcbef0da1 0x1b1437c41a1825a 0x119c7bd8a24834b 0x155c4a383d113c2))) (q (q (w 0x24744dd88d7140e 0x18443218f390ba6 0x19476f80691d7e 0x96435784e11eaa) (w 0x183c1338171035e 0x74e9268fcd0312 0x3d540e987271375 0x215463d826683a7)) (q (w 0x89c18981d2844f 0x278403241d39f9a 0x281c2ab86af123a 0x3d5446b81af04b2) (w 0x89e308817109c2 0x11ec133d1bb1119 0x89c51282938c86 0x6bc12c924d0a86)))))) (q (q (q (q (q (w 0xa4a113cf5502e2 0x2894926806b0a96 0x155c357891d13c2 0x138446b8259140e) (w 0x5c40d780650c22 0x124c3b2406b9eaa 0x12f436082938ebe 0x1f4c43e42958b0a)) (q (w 0x155c49d845d0c9a 0x176c1508f5500ca 0x2784512806b052a 0x184411386991732) (w 0x1abc48e81d300ca 0x9645038557249a 0x13847aa88d7035e 0xb84010406b82e2))) (q (q (w 0xa4c2908294844f 0x29e451287550b0a 0x3c2c770845d0c46 0x247449d8a0700d6) (w 0x74c9268f5500ca 0x5c40d782590d5e 0x181c2fa801680d7 0xa4e59a802083a7)) (q (w 0x121c224835d1001 0xa567c68fdd0902 0x2f6216cc6c91d71 0x440c6e3905716fa) (w 0x179c27242e1813e 0xae01591b686db 0x41e21bbcd9314e1 0x5940b7801d114a)))) (q (q (q (w 0x70409182008783 0x119e34f88d48877 0x396223cc7790ea5 0x1b9437944938492) (w 0xc34d885689bf 0x212a28ec97109c3 0x2efa270c9eb09c2 0xb7228fc737089e)) (q (w 0x147c4a48cf30dde 0x8487b894d04ea 0x25c400188570d3e 0x12ac139886d0d6e) (w 0x35542708eeb10a2 0x147442542738962 0x9d642882730cf2 0x1b42255c60b1325))) (q (q (w 0x13ec27a85010d36 0x12c4550884b04ea 0x74213ac85104e6 0x14f428c41d18e8a) (w 0xc061808c3889c3 0x12a28cc1370dd5 0x37644bb404b8ac6 0x147e27992008a3b)) (q (w 0x26022a0c5611231 0xc0c7be455b848a 0x174e8ba90068aef 0x2212281c00f0a05) (w 0x2c069464d8d4e 0x19e62048a3281a7 0x35e234cc6a916d5 0x113c4ea46a98d4e))))) (q (q (q (q (w 0x1b4605092108d5f 0x7ba1b5c34f06d5 0x102447641ef94aa 0xa608b80288dd7) (w 0xfa36ec0650db9 0x11b4840403f801a 0x1bb639b8d2e88db 0x4a238ec243134d)) (q (w 0x1d745bc41298492 0x1d4e2b6897e8e53 0x81a247c56f091d 0xdc401043f587ea) (w 0xdce1b9802086e3 0x821bac3750041 0x3dc01042898512 0xd961b2802081ef))) (q (q (w 0x821bec37d0041 0xe04010437f86fe 0xda61b480208703 0x821b3c3670041) (w 0x23c01040918122 0x2360468020811f 0x82043c0870041 0xac4010428d851a)) (q (w 0xace15980208563 0x8215ac2b50041 0xae401042bb8576 0xa2e14580208573) (w 0x82148c2910041 0xb7401042b7856e 0xb6e16d802085bb 0xb12010c2e30041)))) (q (q (q (w 0xb3414e42c5859a 0xa6e166829a853b 0x25a04ac2cd0129 0x50c0024097859a) (w 0xb362048444800b 0x19da171c6a71479 0x41341ea4445851e 0x19cc191829a8d4f)) (q (w 0xae434a43238cee 0x253c0788dc28ebf 0x1d2413983030c26 0x140427a84af04ea) (w 0x892078c27109f6 0x162c6038109245a 0x35942ed85e30dae 0xa5c2048d5f1b86))) (q (q (w 0x1d1c38d4225898a 0x1c84112830301e2 0x21344298b3110aa 0x1e0462688571eee) (w 0x20bc250800309fe 0x9d43a484b104e6 0x140427a84af04f2 0x3c6434827109f6)) (q (w 0x27aa112c7250ebd 0x1dfc27f42718b76 0x9d43a482730e66 0x183c28084f5095e) (w 0x9c40c489eb0006 0x21542568d3284e3 0x48bc6188923125e 0x2134204827516b6))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c13a8bbb0f02 0x9cc2de85db0b5a 0xae41e844a18ada 0x128625089ea895b) (w 0xf4424a82b10839 0xefc0bf84691666 0x16243bf8ef289eb 0x9c4139813d13d6)) (q (w 0x1dfc77991ec89ff 0x13fe4f5827309fe 0x4002280c37f0939 0x16dc4f5460f9c12) (w 0x45d45d344ff89fe 0x215409f82390e42 0x291c4fc8599125e 0x215c262827110c6))) (q (q (w 0x127238dc61b0006 0x21ec2218383049e 0x21c445a8e131472 0x7438d8a4910be) (w 0x9d439b861b10b2 0x27ac25088530f02 0x7627f8869109a 0x19dc13ac69b1095)) (q (w 0x2154390872d01e2 0x218c25882731c5e 0x13fc434801d04e2 0x1284429800310ae) (w 0x1a7c42b401d93d6 0x111413a40f18006 0x74258827301e2 0x3c64f5800310ae)))) (q (q (q (w 0x9ce1c08251198d 0x941d542758142 0xb6a012c1150326 0xa2c16d44a18572) (w 0x3aa407844b186ea 0x1c9c7d944ff806a 0x1c6e15b80f08cef 0x1c848ae83d1070a)) (q (w 0xabe1c082ae870b 0x1d1e50e80031429 0x27223afc6231d85 0x1e4600188f51eaa) (w 0x1fae1ba83690609 0x3a1a3f6d1bb15bd 0x13143fa482f8812 0x102459347f593f6))) (q (q (w 0x18dc306484b944a 0x12e409b858a8c1b 0x12e627985f90ada 0x17e636184b70cf5) (w 0x1bf2426c56d23d1 0x147a428c37f0f0a 0xd44119485589ee 0x1b9407c865306a6)) (q (w 0x4f455a86f70dfa 0x24ec46b80a70702 0x205c3e690d72282 0x13cc4e78409075e) (w 0x2144084855f11f6 0x1c3c5968e17144a 0x9e4148828f180a 0x157c2fc86c30a52))))) (q (q (q (q (w 0x27ec42a8a190d3e 0x12dc42684f709e6 0x3e62db85b90bf6 0xd462af86c310a1) (w 0x39a1a9cc032249 0x41da02bc0eb00ae 0x4840d544f7826e 0x17ee0478ece8a53)) (q (w 0x3ed40d7816f01e1 0x14a60b2852882df 0xb0c18281c701e1 0x1c5c0da4653857e) (w 0x4fc1e883d70886 0x292439282b91e7a 0x22407841b594ea 0x47407846c382de))) (q (q (w 0x6de71081b712d2 0xf447cd80691c81 0xb6a428c1730e4e 0x22403548558512) (w 0xadc0c083d090af 0x21a609080f090c7 0x1c04105820d0ed9 0x3c2105c3a903ca)) (q (w 0xe7a0b4c16902c6 0x12dc2c641c7838e 0x23c7fb420d8c12 0x1db6148878a873f) (w 0x3a3455a486d8cd2 0x220625d8b8690f7 0x1aa442c0891525 0x1ae2b6800b163e)))) (q (q (q (w 0x3b7c77081d31505 0x15247e148878ada 0x1b044ce88870c86 0x2c2b688568c87) (w 0x841cd87ea90af 0x12ec21046778cee 0x5be7dd816e910f 0x1eca452c3570041)) (q (w 0xa341de48cd851e 0x15b4720412f825e 0x240e02e8e5e91db 0x240a019c0370065) (w 0xa3c111490380b2 0x307248cc5790272 0x31cc45249238006 0x4cc0cc819b226a))) (q (q (w 0x2e8a0ccc1091d76 0x340058d552266 0x113c0cc8daf0b12 0x2824385870d0cf2) (w 0x271409f90a10ea2 0x19b456e89b11eaa 0x2242b880f0801b 0x6661cf81ad1b5e)) (q (w 0x6c47228fd701e1 0x2c44096916b0c16 0x10242038a091226 0x3d544e286b3168a) (w 0x6620cdcadd1362 0x2822006c9ff001a 0x6ac58892212142 0x24cc2c484bb152a)))))) (q (q (q (q (q (w 0x343a886b30e16 0x26c4501819b0212 0x6667aa89c515ba 0x66409988cd0019) (w 0x2c04010400d8b76 0xc120ccc3d107ae 0xdd4172419b8562 0x70c87480f0873f)) (q (w 0x162611682310382 0xc500869f0019 0x95404a81ac801b 0x256078852902ca) (w 0x281a33cc28f0e75 0x2440d3400d801a 0x24be15c80208e77 0x338a051c0a301a5))) (q (q (w 0x144c32640d38806 0x25260438dc0928f 0xb724a5c199044d 0x2ada4a6c3d30632) (w 0x122a4b2c4530db2 0x450c2d4448b8a76 0x2cda4b3c48b0aba 0xac42bb496986fe)) (q (w 0xb922bbc2c911a6 0xacc02d830501ee 0x25de01d83f492e3 0xacc2bf890305b5) (w 0xe4c07887631946 0xef40ef813b0e26 0xdfc4ca83ed109e 0x260629e85a892ff)))) (q (q (q (w 0x42224c1c13f1d15 0x6c078498d856a 0x17c4008c011002e 0xd2c06740178c02) (w 0x22fc7708b190a0a 0x18dc268854f0b66 0x33e020829a8037 0x127a282c28f0cf5)) (q (w 0x94c920454f84b2 0x180615980928be3 0x3c8a45fc97105b9 0x5400e49938b72) (w 0x2b424d2c019001e 0x110437249a79d8a 0x42220c49b0df2 0x17bc008449ba17e))) (q (q (w 0x264c85f865d0ab2 0x1b0a4c9c5b904b2 0x16e412c85290bf6 0x31f44cf849a8a53) (w 0x3dc82b46c38b56 0xdfc2bb84970772 0x418431d8010933f 0x27761458f5293ab)) (q (w 0x741ed81370439 0x32438787170e2a 0xafc1aa90c7019a 0x26943ce85f10dc2) (w 0x2f7a064c4690e4a 0x234c370898d0cd2 0x3361bf841b093e 0x31c4349805d0041))))) (q (q (q (q (w 0x489c38486e1056a 0x127424f80cd11a6 0xa2c33a40cd86fe 0x23c00e421d8d9e) (w 0xa2438d43db8112 0xe741ed41998332 0xee607b83b88837 0x60615b818110cd)) (q (w 0x1cea1dbc3b70771 0x344f843b98212 0x1b3e7ee84f08be3 0x22fc172808f01e1) (w 0x4ac4be8b9306d2 0x4238ac28f023e 0x92c5ae471b818e 0xe7e07b839e8e77))) (q (q (w 0x3c234bc24d0d2d 0x3e00c800f002a 0x23c200ac37d2131 0x58c1ed40198be2) (w 0xdcc07541638362 0x821b9c237014a 0x4032433c369056a 0x135c15d808702fa)) (q (w 0x25f61c98be891e3 0x23ca4d2c389191d 0x185a4f2c9c700ca 0x14441ac49f3888e) (w 0x16bc3c481330eb6 0x5f60be84d28a23 0x2142269c07f100d 0x17d400848078b5e)))) (q (q (q (w 0x7fc0e0801c90a3 0x18240538087011a 0x252200ec3811d32 0x25ac00880f1014e) (w 0x28ae14782da9413 0x136a504c2371411 0x486a519c9271aae 0x29c15742918522)) (q (w 0x28d609b922a855f 0xbae17586a91fb5 0x201a138c13104e1 0x352a403c173095a) (w 0x4cc7644a3d8de2 0x6f252ec56d0b5e 0x6f610b821501e6 0xf6a10bc46910c5))) (q (q (w 0x19de15c86771d52 0x3a24b4c77b12d1 0x1c6e11b8e990e36 0x1b32531c0910702) (w 0x42538c00f047e 0xe0474c871b0aba 0x2a262e087fc950b 0x3362548c00f0d99)) (q (w 0xe044974a938562 0x2a861258494952b 0x31c169863f2235 0x3c11b817f0aba) (w 0x155414a84f0959f 0x46745724ad18c2a 0xcfc6524adf98de 0x323c4c5864c867f))))))) (q (q (q (q (q (q (w 0xc1c1cd819a9317 0x457a0cdc3d507a2 0x2a1257ac83b0f4a 0x2c160368b01846e) (w 0x1f3458188390509 0xcbc3e94b118f92 0x1b6c3b78b0f116e 0x235a36dc44f0c3e)) (q (w 0x1f4e8a08197160a 0x22dc19987e50379 0xb9c36c8adf161e 0xb9e0078676837b) (w 0x187c2a986d71e59 0x58461a91de8667 0x12046ca838d106a 0x298c46b4161976a))) (q (q (w 0x87233bc5510aae 0x1b043b28d990e1e 0x298e0078b851422 0x472419987c502c1) (w 0x146c00847c585da 0x1bf437a870f0dc6 0x202608a88088a37 0x21ac3278fdd1755)) (q (w 0x17b430f85530db6 0x202236dc44f02ae 0x384c20283fb065e 0x24ec24084850fa6) (w 0x53441d87cf154a 0x22dc45a8df90286 0x2c6c2e3837716ee 0xe242e086150e7a)))) (q (q (q (w 0xc1c86a4809889e 0x120449d8fe902fe 0x2c160078a1d05da 0x10147ee8fe907dd) (w 0x1e521f7c2b9160a 0x1214709840507f6 0x22d441d8aa50902 0x1e5630a8b1b116e)) (q (w 0x1e741c08acf1411 0x2c1619a8d7a9413 0x32e4796840507f6 0x24ec311845505da) (w 0x2b647ee8ff2961f 0xccc36b84531fd2 0x29d443e87a51076 0x154c30f864f10e2))) (q (q (w 0x2b641f78a1895b3 0x2094327887d1076 0x26ec30f855310d6 0x287436d81570bda) (w 0x52423843ef93d2 0x2dd427444718c46 0x2ce42408683106a 0x1046964683889e)) (q (w 0x1c3c2d48eeb0ce6 0x42143418a2f0e0e 0x1b8c37b855d0a4a 0x284453186c106d2) (w 0x23ec2b68a190d36 0x227c68c83891e06 0xa8452646839592 0x13442768723210a))))) (q (q (q (q (w 0x346444f86831aee 0x113c238893b1592 0x11c678188fb0ada 0xbb45598735145d) (w 0x1b8c29d86f68d07 0x5fc68c889f0b52 0xda4341893b1592 0x1a6c5088a630d82)) (q (w 0x2c3a29dc7270ada 0xae4276889f1592 0x11c44dd853b1432 0x13ac283850f0aaa) (w 0x13cc29d44718bb6 0x235c38b8557180a 0x115449d8a091ad6 0xcb415887950886))) (q (q (w 0x1a6c5088a630d82 0x4512287c5c1143a 0xbb45178b6d18be 0x14ee007847b0412) (w 0xbd43d7870f24a9 0x24ec3ce90d501e2 0x147c6348a110a76 0x13b444f86c70972)) (q (w 0x26ec2878a190572 0x11c41f785c11012 0x23ec0ec87490bb6 0xfbe626800f1e06) (w 0x11c65a089871071 0x12e615c8ba11ad5 0xfcc18282b11e65 0x3fa4119830714fe)))) (q (q (q (w 0x163c33587c50886 0x5fc3938113080e 0x247470c893b1376 0x14ac40784fd1432) (w 0xfce0078a1d13d2 0xe041ba82652235 0x1b0437b450f801e 0x136c71f854507e6)) (q (w 0x24ec4dd920d124e 0x28ca1f9c91d1c32 0x1f14072844304ca 0x11ec56984bd0a46) (w 0x24ec20389e90c8e 0x286448e81131c32 0xcc43b24265924e 0x28f4258874103a2))) (q (q (w 0x1746a582650d82 0x2c1d1817d056e 0x163c493850f07e6 0x48340bf87270c8e) (w 0x11ec08984711376 0x15b450e89e9080e 0x74648e8e191276 0x373c7f487c102c1)) (q (w 0x87c7e741619b9a 0x87e5a289bb100e 0x87c6c68b451375 0x15b4203812107b6) (w 0x87e0848e191276 0x101c1c481491f4d 0x1f3c3d2826c84cb 0x1c5c6b5426d9076)))))) (q (q (q (q (q (w 0x286422182b9044a 0x1a9a198c69b2216 0x17e4602828b0e2e 0x18fc36383311422) (w 0x184468c859b0c7a 0xcc6007817f0e4e 0x21f445b845312f1 0xc1c0b0826d2216)) (q (w 0xcc40e882b921aa 0x11c44dd872702fe 0x163c77f85af0226 0x24ec20389e9143a) (w 0x586007891d1c32 0x3e448e986110971 0x287423889bb0e4e 0x24ec2b6840713d2))) (q (q (w 0x4f41d180fb1c32 0x34b4084821f11f6 0x24ec0b08e8d0b0e 0x3ee2b6891d1c32) (w 0x15b4090831301e1 0x17942ef80fa827b 0x3ee1f785db123a 0x1d4455a83a311d9)) (q (w 0x15b42d68dd11d1a 0xfbc07d80030e3e 0xf8c6ca40fb8bb6 0x504586925082c3) (w 0x2a947058c0702c2 0x3d6441a8839186a 0x4b42c341618812 0x9b647d81d19dfe)))) (q (q (q (w 0x4092198c56d0b1e 0x2d140398333022a 0x28f21f1c409089e 0x1a6c6ee8a110212) (w 0x282446b90850aae 0x2864308863f0c7a 0xfbe723893b0662 0x2efc183869b0d51)) (q (w 0x1024221904d0666 0x136a1f9c00f0e6e 0x1adc3c9848b008a 0x2efc08a810d180e) (w 0x1cdc20487c50666 0x38245e444b187c6 0x211c41d8a7510ee 0x12cc27488491082))) (q (q (w 0x12c422484531a96 0x1fac46b90850aae 0x8c40f481c3046e 0x12fc49383f30466) (w 0x1c9c0bf83ef0b52 0x286419883e31376 0x15b44f48a1d0b1e 0x3c723893b0e6e)) (q (w 0x37c08a8b1283d3 0x10242278b4500e6 0x37740848d4a8467 0x154428b8561210a) (w 0x184468c86cb0dfa 0x128401b8d4a87c7 0x3b9c07881370512 0x5fc86a837507c6))))) (q (q (q (q (w 0x8cc4dd82b90f3a 0x28740f487230662 0x391c49d856d13d2 0x176c3c381e9801e) (w 0x17742f1864708f6 0x3ec51285e7123a 0xcc61f48cfc81f7 0x3c221819b1fd1)) (q (w 0x3ee62680fa8337 0x4134182839b07a9 0x464c80743e3801e 0x154c31087cf07b2) (w 0x11444f98ae510fa 0x227a0b0c161088e 0x28421f7c5cf0a3e 0x11407886a12456))) (q (q (w 0x65c084810d1a0e 0x163c61a919318aa 0x2f0a1f9c08313d2 0x121c4a18f8d06ba) (w 0xfcc41a88751aa2 0x8cc49d89bb0f3a 0x27a450e84091c8e 0x24742b6858f04da)) (q (w 0x9fc35486ea84db 0x43bc2a987c904f6 0x24b4041912d032e 0x374430881091c8e) (w 0x111e00784090b3e 0x20e450689db0509 0x1f243e6827f1606 0x44b40cb90ef0aa6)))) (q (q (q (w 0x18f408486f10106 0x16f46e886110c7e 0x111c00784090b3e 0x179c2f185dd04da) (w 0x23d2142c5db01f6 0x2452223c917025a 0x485a228c8f3025a 0x4b447f44a18c7e)) (q (w 0x114472384a111ba 0x16f46e884470d3a 0xa1400780030b3e 0x176c2f385e304da) (w 0x35fc65c426d81f6 0x55c2f68553104a 0x3cb45828cb8850b 0x114622a84eb0aaa))) (q (q (w 0x12c635083ef1421 0x12c225cc93b1592 0xfec22882850b82 0x9b431182ed080a) (w 0x3ec50c89e9143a 0x289407d8a190972 0x2502142c91d04da 0x3ea228c83b0f9e)) (q (w 0x2842142c2850d3e 0x43bc8b682791382 0x43ec08984070106 0x9b451280fb050a) (w 0x38c45ac89ba850b 0x15b470c893b0942 0x2474203869d1422 0x4f450c8a251e06)))))))) (q (q (q (q (q (q (w 0x3bfc9258e8d0b0a 0x3ec2ed858f0ada 0xa1614288fb04da 0x1c3c77580cf0ce5) (w 0x286a067c6c11c3a 0xa14001826d1b6e 0x33a07dc0fb0d3e 0x365c24040cf8ee6)) (q (w 0x87415883e284db 0x1b0a142d15d07a2 0x237c5cd877903ea 0x3644289862883eb) (w 0x287449d84550642 0xc8639b840913d2 0x313407d81f5140d 0x269c3838c0a8973))) (q (q (w 0x288c2af8559113e 0x76433e83210c72 0x289407d8a070b56 0x36c226dcc4d0972) (w 0x286419086391d1a 0x15b40ec85db09b6 0x289407d8a070b56 0xc860078c4d0972)) (q (w 0x74225cc08701e1 0x157c30641d18ada 0x136e3bc8ba50cba 0x6da157c091055d) (w 0x317c4c441b782e6 0x184431c8b2689d7 0x247447d8113080e 0x48848e389ba8a1f)))) (q (q (q (w 0x247450e80fb140e 0x4228bcc4d0642 0x1de44d1888d246a 0x20d409f8dd28a77) (w 0x24ec39382e90b46 0x287491085171376 0x143c47d8113080e 0x24742b680fb140e)) (q (w 0x13c22a2cc4d0642 0x11543178bb52036 0x1e4038893b1096 0x17842f485450a2e) (w 0x21ec2c34517944a 0x471c47189ba8a8b 0x167e48e88fb0226 0x9944dd8f911571))) (q (q (w 0x247447d859f1276 0x3ec50383210a1e 0x27a450e8517189a 0x247447d8113080e) (w 0x281c2d58c4d0642 0x137a132cc4d01f6 0x1de446f85b1027a 0x1b1c26d86550c6e)) (q (w 0x230c2d9853b0c1a 0x11ec29d860d08f2 0xc842ed84df8b66 0x3ec6268a0704ca) (w 0x1dbc29b87b88a2f 0x1f8453a8215009e 0x43c08b81db1062 0x24ec22a910b235e))))) (q (q (q (q (w 0x3ec50386110c72 0x9940c48407143a 0x247428b8a250bd2 0x26ea027cc4d0642) (w 0x287402788792442 0x247428b8a2504ca 0x33d2027cc4d0642 0x1b0428d40fb8aae)) (q (w 0xac41e841db9c3a 0x9961b39042842b 0x3a1c069841315c9 0xd9e2098b1c8643) (w 0x130e26184c91409 0x176c4e784310fd9 0x107a264c04f1b16 0x1bc43ab848b1302))) (q (q (w 0x387480987410976 0x176c3f686c1133a 0x3c393856d009e 0x20c0cb87c91606) (w 0x44c6c5804f139e 0x313447d84c9123a 0x52422e8376883f 0x8e41bbc93b0c46)) (q (w 0x10c475890dd0e6a 0x16a2264c00f0bb6 0x1bc42508d2d0916 0x404c54187410976) (w 0x15b4360899d1c3a 0x24ec3e48b03001e 0x44c0418343032e 0x26ec264891d1b16)))) (q (q (q (w 0x273c50385db083e 0x46ec62688fb009e 0xd946c2441f809e 0x11ce239893a8993) (w 0x1c1c756843105c1 0xb860078eb10e26 0x3ac439a8f8106ed 0xd0c49d4377801e)) (q (w 0xb841bb89ba8a2f 0x46ec02789cf0bb6 0x76a170ca07009e 0xdfc0edce1d0e82) (w 0xdde00791bb2206 0x3c3458181dd0751 0x34840a4845d103a 0x37720eec1130712))) (q (q (w 0x2b946e690850aa6 0xfe420084111b46 0x205c1d583a90502 0x44c4f48a1d130e) (w 0x2c0c8cd42818712 0x34ac29587c9101e 0x1d043639085113e 0x28743b187671b46)) (q (w 0x440c196811313d2 0x1006007809f08ca 0x30bc11885611a31 0x235c0368243018a) (w 0x4fc3e68b2f032e 0xfe41d48e8b102e 0x27c08984650802 0x772200c00f2206)))))) (q (q (q (q (q (w 0xe24200893b0c46 0x177c2f289cf0bb6 0x260a0eec04f2376 0xfe41e983d1070e) (w 0x1c9c82b84c90562 0x44c50381dd1376 0x23ec20f82e1123a 0x176c881809f2376)) (q (w 0x3c0278c4d139e 0x30b452a822c83bb 0x3c11c81770382 0x3b9c43680f082ef) (w 0x26e2116c56d0e46 0x468419088170f9a 0x286440d8ccf05c3 0x27a42788737045a))) (q (q (w 0x4912116c389143a 0x104c74e4321801e 0x459a200cfef149e 0x2c0c5288a4b10de) (w 0x48b40ca87c90f8e 0xfa467e8401021a 0x2844200c3890e6e 0x13d40bb89bb045a)) (q (w 0x188c6e7893b0472 0x273c2ed86110c3e 0x178c4f48a1d009e 0x8b62f3891d0bba) (w 0x107e2a98a99142d 0x107c27882e1180d 0xe2439b881b199e 0x18f4696858885c3)))) (q (q (q (w 0x27741f7886d08ca 0x286228dc00f0472 0x27a450e851b05c2 0x301a28dcb4f1276) (w 0x33f40ca44018802 0x143fd8537a45a 0x29d4421886f1a8a 0x21c43e787a514a2)) (q (w 0x154c327887d10e6 0x1cdc1f482e10802 0x23438e40058712 0x3c11c917d0142) (w 0x30b40f781fe85c3 0x3c11c81250382 0x146c0028a1087d3 0x13d2002c9e9143a))) (q (q (w 0x17414944018472 0x149437b405d856e 0x34a415c84b7164a 0x352c83482b10cde) (w 0x4941ce8ea91a7e 0xdfc2b6805d01e2 0x415a27aca350e4e 0xadc43182dd0516)) (q (w 0x14f437b451b801e 0x227c292c66f0a92 0x34fc6948d4b20d2 0x146c0788125073a) (w 0x31a427a85a91732 0x1004393856d146a 0xac414944f586fe 0x93c8be808d083a))))) (q (q (q (q (w 0xd416e4293801e 0x1a6c50c82b9125e 0x1742d4451b86fe 0x15b428d8c6901e2) (w 0x17600289bb0e4e 0x80e216824f0405 0x3cb436a869b19b5 0x166c10188d70aae)) (q (w 0x118c38b81d70b0a 0x218c1eb844320ae 0x31a407884bd056e 0x1004393856d0a36) (w 0x1741bf80051376 0x1745cc800f1422 0x281c00289bb0802 0x423a02eca1106fe))) (q (q (w 0x284402e8ea90572 0x281c00289bb09ea 0x176c1bf822d144a 0x17742f1804f139e) (w 0x281c51285e7123a 0x3b9c0be8a32800b 0x26ec393920d08d2 0x34c1b38ae51b92)) (q (w 0x1f243e38b031496 0x20c02291a1032e 0x13c42b68a3501e2 0x5dc11c8a1d13d2) (w 0x187c311893b1b16 0x13c4e785db0c22 0x179c48e85dd0bc6 0x5f63918ee680bb)))) (q (q (q (w 0x75e2b683ef0c7a 0xd4a116d1872419 0x3c11c8561014e 0xd4e0eb90fa814f) (w 0x4940bb84a11a95 0x362c51a835301e2 0x13c4e785e7123a 0x77451280050bb6)) (q (w 0x5de6268a0711f6 0x47e21a9c4d721f5 0xfbc51e866f1c7e 0x34a46a590691bae) (w 0x4941ce8d3f038e 0x31a42d4835301e2 0x3c393856d146a 0x13c4e785db1b16))) (w 0x26ec00285e7123a 0x23ec0bb893b169e 0x31340ee8a25140e 0x6a7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,623996741465757435630601961497),(3,8781713153955353460868),(4,11007057972),(6,123155570753623),(7,163),(8,14631420108),(9,127008962437172),(10,7121298999745717608488),(11,139103322218702),(12,123159664394264),(13,77380034145970576338575513),(14,507603779006562259830355435560),(16,96768164429864),(17,153933305790469),(18,93097618525725993520513029),(19,1207024627612819469),(20,15384854802590412783621),(21,1365185175439756402694),(23,128450877253388956818538501),(24,515044718053547161499015979150),(25,118761685328005),(31,4462669919949759019669971574923397),(33,59243416400319521383055493),(35,123708816695429),(37,1013416028762390664),(38,9335079406134445023319),(39,118203741642805),(40,123709554925715),(41,212947147625596995554257289220),(42,124825169935404168776982532),(43,7674638256168252833927),(46,5030569933705017937857681752924185),(48,63475505413779753958277267),(50,12953264180),(51,9150404802564007632993),(52,9076770979996205637767),(53,7969961819877565210759),(55,17614238568164833406926900441416704025),(57,562985691240636438),(58,84634842762101855451463685),(59,2213848002167801323525),(62,2398355975300804952081),(67,79723788034088),(68,84121834545192),(70,79723788017704),(71,84121834528808),(72,84122371432488),(74,534848434394278147707638939689),(75,684622468900487209),(78,14315015698960621871108),(79,139102986444973),(81,7121222422059109458053),(83,66498484113156975319195783),(86,1139537709519003701),(88,515044717463179285298995593348),(89,389300641935207681905832873525591345864708),(91,10551893428619366842385),(92,170158797820741759823713488285254761750553),(94,14462598659850004193286),(97,4422080338314117699579800034803847),(100,42539981658873453799827732060861341749),(101,8301967165713808564359),(102,633901470964015468239433138216),(103,76473745600619275146928169),(105,1387177408666705940),(109,138548733771828),(111,563001634830401589),(112,69520577224711166858862737),(113,1265563176700141590),(118,96725429056282854917644313),(119,3800452665382258851900),(120,9798992004),(122,37783433354953239219109968),(123,95118829191208),(124,125909182652621),(125,436900842579329041),(126,436899197472710678),(127,1135044007576961048),(128,69823915677937673893593235),(129,860256254814830684),(130,563000535318716445),(143,90170222338100),(145,86321663205428),(147,10000425012),(148,4381522934052627903213456376086673),(149,86321931657268),(151,846760851511083048),(153,10268876852),(154,86321663090740),(156,12013690932),(157,10000310324),(158,8523368657781093736580),(169,14648255077280829923332),(171,307041169708493860410606764060),(175,421964425521710937570674693505602948218884),(176,1393940870750453478197760117887777242909761561),(177,534838459870822613129095454760),(180,87421443301508),(183,972878135564640392),(187,8265109706363139498037),(190,8523395679382683246727),(192,968374534258720808),(194,8522832661801041584153),(195,1032507282506461867226973003829),(197,563000535318716469),(204,609121814067971090450304008232),(205,1000329907432677491013017133096),(207,69219305189674169667272806),(208,123705931047065),(209,1121502420960272541),(210,9445804948358646071469),(218,15238051037009635106856),(219,7969961814378463600793),(220,389300641935232441916208542080267184160785),(221,10404368998033204142103),(222,211027136001348743023440463666500318997117475177619484),(227,7748474770410060284051),(230,623979815212817127169307402387),(232,8117535752674018508824),(233,139103053660295),(234,15385147558008749203492),(235,9150625517982371274887),(237,9445872502353861935279),(238,9335061425821265403957),(239,103366039732276),(241,1860047125753815062),(244,2854832982078036323973254067051484935522525224),(245,37783433305411993916276796),(247,477901982886594815883943747725),(249,9187505484881386831924),(250,139103322169501),(253,1589806406750773265),(254,56826413324834500674486412),(257,8117436682278578372753),(261,63476884484065407467442492165276753940),(262,1031443075682246804),(266,855784546259615784),(267,7932969247039175057448),(268,389329884951174371177438964367626783047694),(269,495449291633688638),(270,1139536614974136360),(271,337596001502554067958723638841017412943901),(272,544751350430150354575589302420),(273,97867541938228),(274,1040455772025577512),(275,91270472073256),(278,4503227309703179664397241121161351),(279,67103463518288104782012558),(281,2535563673064042631638959589335065),(291,139103321989175),(306,52896408282395678191190056),(307,139102919524416),(308,139103321989303),(309,139104932773974),(310,5054700644261083422740),(311,9445746396616225054880),(312,84122639941766),(313,8301741978034784763944),(314,8301741978034516303912),(315,1020159309868109682623417360406),(320,191584598035895288967545761681867777485274892210511897),(321,95118292983860),(322,626472017265773289097361801256),(323,106115557187636),(324,95118829854760),(325,125905692565544),(326,90718635196456),(327,125905154768936),(328,8449315930624192716840),(329,66498041346262109699219496),(330,15090877862453650563113),(331,563003285842878534),(332,125905155432500),(333,774709854475821097),(334,1026915284114505769),(335,4501428926437044469782),(338,262472607989607468980878123028),(339,9150657026126594252839),(340,128462463042699176935047215),(342,10847144907794660253702),(343,7563885732483227066408),(344,100617059360808),(345,96218475716648),(346,127005338427432),(347,100616522227752),(348,127005875298344),(349,127004801294376),(350,71938096854073946101915783),(352,1108012517094187143),(354,819750800901324841),(355,1042443439870068585368710610948),(356,106115557072948),(357,1035927981531652233),(358,46691668915620048241965111134101348372),(359,76473634951686081421729844),(360,1711436585126035516),(361,7674624745370176069774),(362,193520556818511),(363,9445746397714998091933),(364,1153060609606557869),(365,792724804889280552),(366,96768164659240),(367,3579060199205053571094),(368,66498041238175718642327592),(369,63473172402020505893931246749439475756),(370,96768030212136),(371,8523364136589279535144),(372,175926223011871),(373,7707625164623922361790234163109941),(374,436884902009806879),(376,846774597487591476),(377,307041168527758110209454997532),(380,309518561313305554164122075180),(381,10537312308),(383,1387199398966370324),(384,8080543201829485658269),(385,12282388532),(386,102266259734690),(388,9298010295745312423989),(390,563003286044237884),(393,8523368657784918974599),(395,14362001432),(396,105016045478050),(397,74357461333503724295209093),(398,51682885181447),(400,140750441668765),(401,8449626707035758698537),(404,130302598029444),(408,982954919004755152506145939479),(409,56631359037502),(411,37780887443024900887068680),(412,9445746397715736567965),(415,274854727617041208801543684126),(417,247727118644092948),(419,633901773380099974109601497140),(422,140753327480999),(424,1031448023484866600),(425,8265141262346856669237),(428,7969961817126437175348),(434,106114751782952),(435,11363757328498583478292),(436,11879702568),(437,477902587829124472164515381380),(438,4612235510913610252317),(439,4543789646985221830505886876049544),(440,106114751766568),(441,62870525909568882736169000),(442,11879686184),(443,9335083946570932551720),(446,106114751537192),(447,12953460776),(448,11879456808),(450,75567051060247575357587496),(453,130870721258093759498199066),(455,1878034033922203674),(456,28412155085388391460806675),(457,12550823988),(458,103916399468596),(459,139100906020916),(460,9298023808194401632309),(463,95116883034152),(464,1860038327513047062),(465,702645114753835061),(466,11363464595622852853780),(472,1139534413735321653),(473,103914923008052),(474,139100905775156),(475,1139511322648936488),(476,5903647236803147399189),(477,1139536065151549495),(478,103365100077108),(480,68008829591321131181178908),(481,15237402456538739040278),(485,1031445275443667077),(486,16979828788),(488,104465886920854),(492,3579091732647842619414),(493,689131016530862120),(495,8782590399549848612117861386911766),(497,9076622338665963839638),(498,136899399032856),(500,66498041238175718977986705),(501,5111711971772292256281481385705525),(502,103365100068916),(503,1117019716550607063),(504,16624574865259053319356424),(505,69955653860521505860892085782204104729),(506,5091471663012079701385450131456140),(507,37783433354930146722947097),(512,64986884071754269531021352),(518,851275997957562420),(520,14905446626656480772125),(524,19949194611137382822494212),(525,6752314559432829083688),(526,869298643609600157),(527,549495785898360911),(528,118210654576692),(529,97868145918004),(530,9335065933273747415185),(531,76169411045731338307141684),(532,106115556941876),(533,1139531664957300788),(537,1139514621251829812),(538,9076662876008936013876),(539,1107986125392363572),(541,66497856775239681491230772),(542,124805576818740),(544,2854838429254667412996924299090438550570893365),(546,1031448572635545640),(547,1035909834756816920),(549,972861641346555956),(550,3210026233041367851037),(552,8782545821619176133271723962417158),(556,210013230948383),(562,869299742987010207),(563,126453501206544),(566,4989982850318530796942535959953552),(568,2150175598304372799328918849134612),(569,9150296682632745246745),(570,3468379737511575101460),(571,1139516820543406132),(572,139103322087612),(574,215421213909605466986906886161),(575,1117010915356762244),(580,139103322169540),(581,1153051260872089776),(582,53171269989667405922270528088012300317),(583,619037123143232548877483810950),(585,707149264204210309),(589,9445746395516713418912),(592,1031446924644360351),(593,968361341596360756),(594,14161658060),(595,124825354434387697194942468),(596,3689794720588882346055),(597,9445872484210107981972),(598,1040435979809374248),(599,950348591616016516),(600,1117019715812384809),(602,1648378493358686254),(604,657605269384101928),(606,125358017388676),(609,2150190460838805019495259122638869),(612,9445602263833748299816),(613,66498889801911708402352180),(614,1121500773102043188),(617,163422896224259110650868023305),(620,15790975927630359339028),(621,76473708689116732172460192),(622,589328980125787105439928926342),(623,5132063715993553054950019880722485),(624,136354408931537),(625,15238051037014467027031),(626,4612235510914415722556),(629,7084410015747748888629),(630,127008023109798),(632,15053020595190753755202),(635,9150409306713458139285),(636,2535563670948496279326200072478766),(637,932334193106534532),(639,7932924201697455186054),(640,1153027620230922280),(641,7674683292164526555269),(642,1062975419294580776),(644,307041169708493862060008423452),(645,114860939934234693262360653),(646,990910128676118580),(647,614086269791118155807495561269),(648,9482765999846794141748),(650,1540284404982276118),(651,9150296659541188878356),(652,981903479848280197),(654,139101174374452),(655,127008962724045),(658,8449631225483827388592),(659,138554371768461),(660,1013416031312617512),(662,1117012568382734481),(663,7708107968795214563182757821292597),(667,119996218070701036592578564),(668,68916889231285581740482612),(669,9335065933273747882199),(671,9445746397716004724881),(672,923344037020311688),(674,66498890018086140991692853),(678,131402243891334),(679,9445746381770938777753),(685,9445746396615620681873),(693,1540282755445891091),(697,8412706208290927419524),(699,74356059200793091890380840),(700,125358822285364),(701,8744788131264694026292),(708,4503165401215386987793049950797956),(718,14362550358),(720,999917878962077846),(722,37782916652445147639242774),(723,11363757328498918924313),(728,139103322169477),(730,1139542110049198132),(737,20771337607270500553677534112361201693),(738,1040455773166428295),(740,968380035039117471),(741,129661795582611912733114394),(743,127008962699471),(744,8449622216636043550926),(745,9076667379610174193814),(747,66498041319243261653786772),(748,76473265886179324631203985),(760,123159664861280),(761,9224385467181551575197),(764,15369609380),(765,1013416029299187752),(768,52896666505286962776145960),(774,1117016417613045964),(775,122113314260292952658509841),(777,801736402056486964),(779,58488567378209362450399145763029745695),(780,9445602249538486280244),(787,1540281106178498585),(792,15238050988080897646614),(801,2854839789220938930743178765702377832696717447),(806,4021840609816753848364),(809,571983612852525207852974039172),(811,68010194789996373361197108),(816,139103321710745),(818,90169886793780),(819,9445872513898734166068),(827,614084151809489378340271431720),(828,1031424929914322984),(835,846784538363160590171068751897),(836,7969961801184122708116),(837,5866771763054439981108),(838,8523251546600273862791),(841,130857387475110),(843,8302007697010741805108),(844,33551455035463848864268334),(850,106113879220276),(852,32946918338680239438708780),(853,3579091739247999762454),(854,19184919440311345588843564327201409392984948369366129597202457),(855,3579060199205389131798),(856,19647000139804861349961748),(857,5838921759),(858,4612109404625277739030),(860,4612235513113774637133),(863,9445872507300859191472),(865,140752589611168),(870,1139516819469762719),(871,2150158270771006118245676865724462),(872,66800272769640569601327237),(873,1013430876531531828),(878,68010194893593458978791476),(882,131407076245678),(883,56826646987983072070371289755791048708),(884,77380071066480321991770272),(885,15385147566805177770004),(886,14094753692918695297071),(888,125908712800453),(898,1878068121400131634),(906,8449338455220539523112),(909,65894131807252909323853960),(916,76472712488368409553420340),(917,136905708208321),(919,519969569536819576361047827610897152852012),(924,84672462872628),(925,7969862720892540354693),(931,876646),(936,16712122521),(937,63777589204654980603101236),(938,139104865722574),(940,563009331411722288),(943,3579082717203190243353),(949,2535563662182935433296210846433284),(950,125909249073192),(954,139104932864148),(955,8052730660229118212312928069328921),(958,14362124374),(961,136904298913985),(964,120960708714548),(965,125909249327237),(966,14499438108649850052614),(967,1387141674270367780),(968,136896043286552),(969,1787965337157812228),(971,1823994134176776196),(972,1842008532686258180),(973,135802303709236),(974,100615985537171),(975,100616321081396),(976,1769972931565568044),(977,193520556802065),(978,3547445),(979,14905446628856040898589),(980,68009715161149554038136982),(983,1040455773166035045),(984,716156463324733575),(985,136900204765236),(986,3481873),(987,3547409),(990,3350805),(991,16321605477540953281576964),(992,3252503),(993,562985691509088278),(994,9409498498975759105277677895440727650712544288788),(997,16711868569),(998,3514649),(999,3547417),(1001,693321383444125635744805101588),(1002,3318043),(1003,3350811),(1004,981899631557910660),(1005,27807507699143586152136724),(1006,3514653),(1007,3547421),(1009,3514655),(1010,3547423),(1011,51509734935509093791522631834990166022),(1012,8523359606048798924839),(1013,102266460979240),(1014,1139536614571606080),(1015,252559716987521837668862312452),(1016,3350823),(1017,589386673684719498422297142695471054200836),(1018,103372308125938305789583385),(1019,3579060207450451075097),(1020,14352044320389790793794),(1021,1783483730447679532),(1022,14499618272979467206722),(1023,1819512527466643500),(1024,1842030525603495980),(1025,14794766178158820032578),(1026,2150158270771006118244577152696351),(1029,123709487816756),(1030,11252991316006586122306),(1031,14942340130748496445506),(1033,1139547610896007344),(1034,8080520668986331078804),(1036,140754468184116),(1037,463901001544572935),(1039,3137847),(1041,3547447),(1043,231979223061511774609214882860209876081912074664460292),(1044,193520556793885),(1046,68010268698602297355395217),(1047,11363757335096324431892),(1053,3547457),(1054,896305396288897076),(1057,1860053720004730927),(1058,139103322087600),(1062,123709823836356),(1063,135802303840308),(1064,139103053660364),(1065,963850593599782998),(1066,6494033127949890265128),(1067,7969961819875551797288),(1068,4612235510914549719069),(1070,188574633541694),(1071,3514711),(1073,968378385771323432),(1074,7564011834922329342097),(1075,127005338173480),(1076,84122639843460),(1078,127008962027560),(1079,114859316620756203868667949),(1084,122060220588185),(1087,8523265057398753345686),(1088,1031443076353261701),(1090,534836343918515799165768106014),(1091,1031442522436575284),(1094,140754468692184),(1097,51177428023221085793878941840464576518),(1098,1135012671898640540),(1099,51177427936563469212387985891740778502),(1100,1585320401457348685),(1101,3579082729298824781846),(1102,9335160511064878538899),(1103,136354073264332),(1105,470467693448185180483509993616),(1106,91268592312360),(1107,15301525545),(1110,1441187618913329169),(1111,1116993323170717828),(1118,725163654659670032),(1119,56221544604673610776739880),(1120,1139528916379344948),(1122,15089999660526313381934),(1125,1491011),(1126,1121522211564716072),(1129,869298643609600052),(1135,139103322169492),(1136,3579082729298489434137),(1137,292764215905853460),(1138,1261038133911388167),(1141,548888),(1142,9076834030941080043654),(1144,8523364123394603802664),(1148,4612109404625479065625),(1152,139101979811997),(1153,1108004270018470023),(1154,76473819180403598176731188),(1155,8302034751047790207121),(1158,4612122919274396909628),(1159,1040435979809374343),(1164,972858893237911592),(1165,3468379737509964488712),(1168,16711688375),(1169,136904230871136),(1170,1107986123714625588),(1175,1040432131048800296),(1178,7969961819875954598036),(1180,1031427681042202664),(1183,125357547167876),(1184,53174799168548895386710690205729439750),(1185,14906410421716555046953),(1186,103364361871412),(1187,4021840619162602684460),(1188,53198639737299335484858408),(1189,9076622334266440745000),(1190,609123627825693949460714111016),(1191,63475837256996001871011892),(1192,1585384727182581852),(1193,269902968640626434001976442908),(1194,103366039478324),(1195,4095636594410694066220),(1196,139101174235188),(1197,1153060607324987597),(1198,1261037034399776773),(1199,136904500232278),(1200,1035946124077375622),(1201,1040450275608289415),(1202,1720443784045010991),(1203,5192905996368712438710296126865553),(1204,1139516819134160936),(1205,7933027780640057204869),(1206,1116972981668618280),(1207,15053034108739421585474),(1208,56221544618184409658851368),(1209,1139547609687924788),(1210,3579091739244912386068),(1211,41709335863394957061346095107736240261),(1213,12618689956779578343446),(1214,9076816018191838306356),(1215,633901772605174562637667008552),(1218,103366039642164),(1219,1062184593820041681650153889812),(1221,51177813408813617934255669873480155177),(1222,1108012517094187048),(1223,1139537705760907317),(1224,1139541562978214096),(1225,1153045214564720793),(1226,139101174472756),(1227,14648255077280829849604),(1228,1134989028707237940),(1229,127008962355252),(1230,1139536612759576738),(1231,77380329122715876549099560),(1232,1031443624297267252),(1234,11363757329598632009769),(1237,140753327743152),(1238,11437373174605322559519),(1248,139103724937380),(1254,1387212592636117012),(1258,77379554494590914330362015),(1260,102266460979345),(1264,4612122919273658490909),(1265,1396149423549374502),(1266,1026875694917255192),(1267,37782510945686460199002141),(1269,136349240836228),(1271,26296424243129542303277076),(1276,12618009843414642122777),(1282,2150158270771006118239077379776518),(1284,65894390093195138649169960),(1287,1387177408666705956),(1291,1720442134777831503),(1295,14020088513049668362285),(1299,1441187618913443871),(1300,1540287703718486098),(1301,8449401510561984184360),(1302,9445872497402972487732),(1304,1720443783642538031),(1306,1031445275376590981),(1307,1139532766213562525),(1308,210015110283326),(1309,1720443783642275871),(1310,8449599697538193670292),(1311,3468379737509561810964),(1312,3468379737509561810952),(1313,3579060201952221798408),(1314,108313439240333),(1315,12618009843414641926169),(1316,3383639),(1317,3383607),(1319,2287643992258225815572),(1320,3416445),(1321,4612122919273859915805),(1322,7121303503895436451997),(1323,4612235516962065334364),(1324,66195809783272061550067844),(1325,130857387319462),(1326,118211258556468),(1327,15369019444),(1328,1860053723695816759),(1329,76473708666573441307803688),(1330,515044718680813029445344657553),(1331,1589822349669490710),(1332,1544786353395785750),(1333,1540282755446104086),(1334,138003475005588),(1335,9445872506202152960148),(1336,139101174227097),(1337,11437373172956055117855),(1338,3383679),(1339,67102504287595721525436558),(1340,4612122919272450531357),(1341,8154023878365960175647),(1342,11363568183911840456729),(1344,1013416029903380532),(1345,1153060609405583580),(1346,65892360843259539224592424),(1347,7969862721992052097160),(1348,14500127188533453094978),(1349,1116981224716894238),(1350,1860053723696054334),(1351,1139537714687459534),(1352,139101174235295),(1353,76471679385118693282562088),(1354,1040432128968425512),(1355,3137889),(1357,549490835948273695),(1358,114361021358189),(1359,26296424243129542303227924),(1360,7121298999746992775321),(1361,3579091739247999860806),(1362,3514721),(1363,2892097),(1364,176478126587984),(1365,29319919473864323361112112),(1366,120411020042388),(1367,210015110414430),(1368,120960775659572),(1371,210015110414398),(1373,16711876823),(1374,1031448024223162516),(1375,1720443783441031223),(1376,188023401308247),(1377,4612077867331848757265),(1378,1400655222267109407),(1379,57429843203460139597349006),(1380,1139531116677685405),(1381,65289742580820402420555828),(1382,1585320401323090000),(1383,7933032297433958424721),(1384,53171270007003704591520698593307959337),(1385,125358352932996),(1386,175926222970928),(1387,12617670708),(1389,564565947656727751402334486581),(1390,16711876791),(1391,519969071015459071414569056472053036974111),(1392,1153060608666992819),(1393,4612145421327199019049),(1394,262470492037476332793191841836),(1395,7047219239442622898201),(1396,563009333357953084),(1397,125909249400884),(1398,1855551772463710237),(1399,1107986125593690175),(1400,81922609283096),(1401,120960776331412),(1402,1950094376336465940),(1403,125906027847732),(1404,123709756219444),(1405,1139529467074683028),(1406,138546787024920),(1407,2251609938311388875172779078991902),(1408,8043496574799511093288),(1409,3416373),(1410,4095636594410358448172),(1411,125908243038405),(1412,589422230777055086124487090599910554640404),(1413,4611924736697375596552),(1416,46691283510215941041864468669145718804),(1417,2150175607069490846926199471661060),(1418,1013396238090027144),(1419,16980582625),(1421,210013231210558),(1424,210013029646387),(1425,37783433282871452972195881),(1428,14094852755069543628822),(1429,1860038328989499414),(1430,124809335308436),(1431,1261037034668236817),(1432,4612122915424361177113),(1436,292766964819312678),(1437,193520556761167),(1438,4612122896731656658969),(1439,1391681012522254396),(1440,175926223011895),(1442,292766964819337236),(1443,1711436584387518493),(1444,208915598639164),(1445,103366039601204),(1447,4612122897831369629721),(1448,1261037034399662085),(1449,19647258425753689154437156),(1450,226503757905980),(1453,563000535318773820),(1455,37222724788103240020365959704943403144),(1456,554661822473859659052858130574),(1457,1040449723704950919),(1458,4612122896731656716317),(1459,1540284404713799750),(1460,1860096054021251154),(1463,3137879),(1464,126458199195689),(1465,175926222913567),(1466,3449161),(1467,4501428926438655279142),(1469,1153060608666992797),(1470,1040437629077045423),(1471,136903559659561),(1472,136904298913945),(1476,1157563659410440256),(1477,11363433067675876794373),(1480,3800466176179530096665),(1481,842263300809064500),(1482,2150098845719447346883892655210500),(1483,423386195674996755),(1485,139103322169532),(1486,3925075450783760369066426662858031348259635206),(1487,1396151622304178214),(1489,135800693096500),(1492,1139516821348827296),(1493,194068164886588),(1494,3579091739246523301948),(1495,9445602257235134111805),(1496,4612235510912603635741),(1497,11806479192864413949969),(1499,4612235510914550038588),(1502,391851654179627039),(1503,4612235516959917588540),(1505,67299307004308901388319978416165470252),(1506,28412966863738020437475350),(1507,28412966809694825110355993),(1509,1860043276791848991),(1511,436899747228794902),(1512,153941761531912),(1513,1540287703248265241),(1514,9445602263833278390417),(1518,15385147560757058314260),(1519,9445868003702573760684),(1520,140753461944496),(1521,4503148070659668846165739286274198),(1522,1261030437330010129),(1525,115456917238169915588354092),(1526,130855843790957),(1528,153941761531924),(1529,623989487800123290906336002184),(1530,963870386418819095),(1531,77378373745326065200660625),(1532,3210003715043230949396),(1533,125907236134964),(1534,2398346971949840908296),(1535,4612077861835095908377),(1539,14610298737421724516418),(1540,7637807818416556556438),(1541,1126021967331451037),(1542,136350045757495),(1543,76171476657660502212845593),(1546,16980582646),(1548,104465886683271),(1549,8117414155484079988869),(1552,3579082725447514095624),(1553,13023761630398553096200),(1555,9076870067985174937806),(1557,115465033783040500491018265),(1558,8117414157133750182035),(1559,7674633752569565028488),(1560,563000535318757431),(1561,1261038134985170951),(1562,3449113),(1563,2629913),(1565,11437274089914821238809),(1566,140754200477921),(1567,819741999438700567),(1568,117661570228358),(1569,122414069709916001290829830),(1571,16712122593),(1572,15385147558008749203476),(1574,2040023),(1576,2398346971950914674710),(1577,3579091736498750930966),(1578,153934379556886),(1579,10367484533577781297172),(1581,15385134050510213914643),(1582,138555176222816),(1584,20771337599841348607198328976205774877),(1585,963857191877664901),(1586,8523409190731657134287),(1587,9076811514592278274246),(1588,1117010917370028164),(1589,4612077860734107885593),(1590,74357461270451130555687062),(1596,9445746397715736682656),(1598,9445746394417134690464),(1599,549492487027695647),(1600,16711950552),(1602,9445602263832338882705),(1603,5132021624519694779751801621217425),(1605,9445602263833748193440),(1608,1108009218291196054),(1610,1153060609606852796),(1611,74357461126311749398634631),(1614,106115154288692),(1621,549700692145365843257385468049),(1623,4612100397426224365599),(1626,1108016912255041711),(1628,436893148682518559),(1629,1153060609405583548),(1631,869295344537821319),(1632,932334193576419462),(1633,963870386419851397),(1634,4612077867333123964959),(1636,66497856797758229383905413),(1637,4501397412237050896409),(1639,549495783079452719),(1643,1139534415280095380),(1644,1139516821281816738),(1647,1108012517295775942),(1650,7969817686545936883860),(1651,1720443782971269151),(1652,9298194926832661831741),(1657,17181909175),(1660,9076766473643772076103),(1662,14647012062339038109700),(1663,1010196854899879905402200621122),(1665,8080642276071874658451),(1667,212945636025492529259076435972),(1668,563003286044246078),(1669,2150175605558518093897895155974188),(1670,1396149973036507155),(1671,1261038134314082312),(1673,1139535514053419196),(1674,725166955476254736),(1676,1117015317564457119),(1679,1720545485649223727),(1680,1396146124611641369),(1682,208924121587772),(1684,8080498149338322731155),(1686,1117010915759415428),(1688,210013029539887),(1692,1396146124343336982),(1694,119696643127111072944242717),(1695,968374535534575763),(1697,633900261816956552704962060445),(1698,210013029621815),(1701,120960709066900),(1704,175930249584699),(1705,19949194611138482535448580),(1706,108312969494662),(1709,193520556802079),(1710,120960708673605),(1714,309518258860444672981253660708),(1716,68916446482411162749247630),(1717,7932955736241568268447),(1719,1720442134375030846),(1721,37782510923156366763040785),(1722,7637744768021773295756),(1723,1040449725315408017),(1725,4095636594410358423596),(1726,194065480204296),(1727,14905446628855839596585),(1728,3579082704007440048148),(1731,9445602263833748308127),(1732,1116978477883990077),(1733,16644866089),(1734,74961592143371466979074180),(1735,549499632041295927),(1736,549490835948290108),(1740,76473265944715673285705885),(1741,74961370777932934717628548),(1742,3579060199205053530137),(1744,188022595969046),(1745,9445602264933595340945),(1746,1033125766064871907334),(1747,626464157218677831915835392145),(1748,42041338539532261265604426541458178193),(1749,1153027619290603581),(1751,1026939476390346884),(1752,69823657410009289765150852),(1754,14094960856854770204750),(1755,16980582615),(1756,58337607564905675761115289),(1757,9445746381771072995481),(1761,563003285909987388),(1762,563003285909766175),(1764,1396146124611772457),(1765,8412697201091672653972),(1766,14942340134597927993410),(1767,14610298741271156064322),(1770,1585335794821480477),(1771,106115355779234),(1773,16712122561),(1774,3579091732646768836616),(1777,193520556818509),(1780,1035953271506206761),(1782,549499634189058140),(1785,193520556802127),(1789,130307430326404),(1792,3456759802610970293228846808983953707041439748),(1794,7674638256168252850309),(1796,1441220604597739537),(1800,16711876801),(1801,193520556818449),(1802,139104932864215),(1804,436884901539864605),(1805,1139534415279980692),(1806,1153060609606852828),(1807,1139516820879065248),(1810,126457663250569),(1811,1153047412648550576),(1812,9224480048822248685746),(1815,3800466176181140906009),(1817,563003286043926557),(1818,563003283292282909),(1822,563003285909807135),(1827,563003284097769503),(1828,37782510954696409709248534),(1830,120960977502356),(1831,77380587534779238755827844),(1834,129757876101284),(1835,4612235510914549817373),(1837,129757876101316),(1839,1108004270018969750),(1844,549492487162134590),(1845,633901773380063927712812351550),(1848,15237433991081509568534),(1850,1720443784515035223),(1853,126459139588160),(1855,563003285842878486),(1856,123160269340877),(1859,1387141674270367764),(1860,1396151622304178198),(1862,120960776290437),(1863,4612122897829893193750),(1865,1261037034668236822),(1868,7563957791726800871560),(1870,262470492037476332793527459884),(1872,1441187618577883165),(1873,609136323133350497794323972231),(1874,1711436584052072477),(1875,7139717697535322645810782765695020),(1876,118209782268051),(1878,1153060608667033757),(1879,15053034108739421659202),(1880,1153060609606557853),(1882,1031445275040972933),(1883,1139548160517439645),(1886,17181909145),(1887,9076770979996205965462),(1890,9076811514592278274183),(1892,118761350340756),(1893,1062976519612522641),(1896,2398355985748178911254),(1898,16711950489),(1901,2040033),(1902,1071986468787331217),(1907,74357461301979076927676551),(1908,16711950551),(1909,139103590695076),(1910,4058720593213074628633),(1911,9076784491345179041942),(1912,1107986124788383891),(1915,153933305790481),(1916,3800466176181140906025),(1917,188022998622275),(1918,14093875475599671697463),(1919,14563328024),(1920,1139529467074683033),(1921,139102650605721),(1923,1153060607593439420),(1924,3579091736498079449097),(1927,1441220604597878813),(1932,8302007728900203028615),(1938,11437373174605322559513),(1940,9076798003793396162695),(1942,495449291633590334),(1946,16711606425),(1948,1008928926910234782),(1949,1540287703248429078),(1952,972885831676248197),(1954,1002769214664167623753611198530),(1955,31133049881308641494245398),(1959,562997786539687967),(1962,16711688345),(1966,139103321718937),(1968,1040435979809603750),(1969,136903760986136),(1970,136905774383158),(1975,1010265461440143036158426333250),(1978,1139540462862344349),(1980,15237433991081979469849),(1984,1139516819469754525),(1985,436900842579345425),(1986,136353803935839),(1987,262470492037476332790507159556),(1988,8412706204991989383300),(1990,175926222905385),(1991,1153060609539743969),(1993,9335079445721628950732),(1995,11363649245956488470569),(1996,9445872482559699771552),(1998,549710667369995814319500083332),(1999,126456051449897),(2004,3210012722241009295368),(2005,28412966787175725985407001),(2006,1108016365720846471),(2007,74357719596934551949320338),(2011,262472608284849956900842233900),(2014,1013430876934512785),(2021,8191210140627843072027),(2025,71939609054679745840750600),(2026,2251609936497299083896645445173292),(2027,990910675546087557),(2028,15089828501747556081668),(2031,1860043277261791294),(2032,1860043276791988246),(2033,16644866151),(2034,126035017979635242799374362),(2035,262474118076930293647676858374),(2036,1819512527936544812),(2037,76473782489606574940135556),(2038,1031445275443699845),(2039,2213857015963387609108),(2042,14647106643980540108804),(2045,869283245211238428),(2046,1720442135247331383),(2050,1720513058646966366),(2054,59847953106111429574983815),(2056,9961593115210722435078),(2060,1013428677173059744),(2062,176478126530639),(2064,11806335077677747380245),(2067,855784545655709831),(2068,3210003715043230982169),(2071,972865490711117847),(2074,8302007711304795758740),(2075,14905446628856040955950),(2080,66497856775238581576958099),(2083,28412966764657727445843988),(2086,860288145685758111),(2088,3210026233039891406856),(2089,9445746397716004708497),(2090,136354743509033),(2091,869299743725289634),(2095,1108010315655078054),(2096,9445746396066468855967),(2097,8080394567646874599564),(2098,8264965591174996852832),(2100,9298267022916855414939),(2102,105015575683230),(2103,1013416031312691357),(2107,1116993323573371012),(2108,123708212748441),(2114,136349105725449),(2115,1116980129031184516),(2116,1108012517094187174),(2117,1117016417478754461),(2118,1117016417612955807),(2121,9445795929614452129967),(2122,1116984526607818884),(2123,1139548160047980764),(2137,1130524462682316933),(2140,1117016417277452492),(2141,8523220018653901873302),(2142,9445602257236141539471),(2143,1153045214162165920),(2144,2398355985746165399560),(2145,119696643127111071736283165),(2148,136350045823063),(2149,1139547060267884750),(2150,1117024113858846924),(2151,711652309847171095),(2152,1139536614907412644),(2154,69822218365786218780942486),(2155,1261055726500126740),(2156,53198602834803988945272968),(2159,117661570228367),(2163,1139547607807819828),(2165,136354073247823),(2166,1116979574845399063),(2167,2213847999418284015624),(2169,2398315440155648008200),(2170,1139547610292175065),(2172,16980582553),(2173,16644882473),(2175,1153060606586519697),(2176,1076427387661172828),(2177,1139531664957227170),(2178,9445872497405791338684),(2180,5030582337589516297595698359279764),(2183,423374103127711782),(2184,62569032400989367489888392),(2185,127001042673703),(2186,7748182557097831983063236356874284),(2188,126458870366249),(2193,9445746396616225054879),(2195,433311053604868139712348897324),(2196,512560070679870683213390626860),(2203,9150274191577006022788),(2204,125354526957592),(2205,126459139260440),(2206,126454038077464),(2207,9445872497402972487837),(2208,153933305774097),(2212,126459138850857),(2215,1860043276791570457),(2216,633899657759821052573258219695),(2219,633900261816956547207403921565),(2220,135804451586196),(2222,124807321936022),(2223,11807303351597028188180),(2225,140754199961753),(2232,3579082725447514112020),(2233,3579060207449779937300),(2235,1035951066040688711),(2236,14942159951025246642182),(2239,8301967182756440096913),(2240,4422035766125953499335997233741966),(2241,512564606734553706001419346056),(2242,391851652568784904),(2244,9334921796641302454417),(2245,193520556679197),(2250,1441187617906696221),(2252,14094960845859116965966),(2255,1365185175439622160390),(2256,15089733919008555704326),(2260,2150098845719558013830939430526982),(2264,210015110283311),(2265,12618036868861837647879),(2266,46525129951315658936051423037645537286),(2269,17249050688),(2271,3579060199205053571097),(2274,122113314174702019548659741),(2275,123709488029855),(2280,8302021240248908120223),(2284,53332153065494),(2289,136354543149262),(2296,591804858507077240831853338764),(2297,9076770979995400216723),(2303,193522435891277),(2309,139105000005857),(2311,1076479072627450006),(2314,11363757328497979400217),(2320,4612163435725708501021),(2321,138553901154405),(2322,138553902006396),(2324,1135030266232430748),(2326,1787965337627672585),(2327,563000535318757407),(2328,860291444891828382),(2329,563000535318519837),(2330,9445746396616225120463),(2339,4612122915424159850521),(2340,1040453574143295641),(2341,990907376675242008),(2343,7895909108658213396501),(2344,14647012049144898576388),(2347,138553901154345),(2353,154487893975119),(2361,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d4069836715bd 0x65c3e487c71606 0x1cdc20f84f12342 0x19a42e244638106) (w 0x287402284631432 0x118e5a789bb13d2 0x41a46eb85251479 0x34fc0e38d291a96)) (q (w 0x118c0788125073a 0x1c9c2b68a3518d2 0x3c5128b4f1376 0x5dc49d83531b16) (w 0x178c02789cf0bb6 0x1742f3891d0bba 0x23ec0ee8a25000a 0x4212002cc4d140e))) (q (q (w 0x26ea02ec06d0a82 0x1742092c24704d2 0x2b920bbc6330c6e 0xe8c7ce41c78c5e) (w 0x15b474685870a8a 0x16ac91a81dd801e 0x273c00287850bb6 0x3c8374269809e)) (q (w 0x118e12986c286a7 0x273c002878504d2 0x14844264269809e 0xdfc3c285db0dfa) (w 0x18342af804f139e 0x4152134c00504d2 0x48d450c81dd02ee 0x77227ac7850b56)))) (q (q (q (w 0x18cc25841dd8b56 0x16ac91a84f503ba 0x273c13487850bb6 0x118a0eec005009e) (w 0x13c4e781dd0f0a 0x160028ee9000a 0x492c746885710d1 0x6242c7856d1dfe)) (q (w 0x1402789cf03bb 0x23c23f42698bb6 0x146e2ed81dc89eb 0x1614378847f1d7d) (w 0x1c443a08eff1d1a 0x163c3608e1d1506 0x362c8dd81890bb6 0x273c0028a250a36))) (q (q (w 0x74448e404f809e 0x163c503804f0bce 0x13e00281890bb6 0x16cc098813d21f5) (w 0x13e027800504d2 0x492a0e8c7850d85 0x176c2c7856d009e 0x143e580050312)) (q (w 0x2840469110800b 0x8e406382311a5a 0xd941f1404f86fa 0x1c9c200817f06e2) (w 0xdc61f480f084d3 0xfa6170837d9a5a 0x33645328e271421 0x235c4148da30502))))) (q (q (q (q (w 0x15442aa855710fa 0x293c8b887cf08b6 0x11ec8dd837f0322 0x247408983431276) (w 0x3f2c0f24281801e 0x310c46b84110486 0x1f3c3ef82a9165e 0x27a450e887d10ee)) (q (w 0x7961c4881b0226 0x235c6d182431b51 0x46ec0f286510aae 0x20841a1893b08f6) (w 0x27a450e8987116a 0x1d9a0f2c00f0226 0x34643aa86c7139a 0xaa623d91bb0c7e))) (q (q (w 0xa0409f814303c9 0x336465d4143923a 0x4fc3aa848b0b52 0x119452791030d92) (w 0xaa40a1844308d6 0x28740028987102e 0x46ec1c4837f13d2 0x44c1a1893b08f6)) (q (w 0x50e007856d123a 0xddc36089ab0ea9 0x79623d91bb06fe 0x346424587070b51) (w 0x4fc30387550ec2 0x293c66c91030d92 0x46ec221846b08ca 0xa06007856d08f6)))) (q (q (q (w 0xe2448e8143181d 0xf4454984968287 0x3c0bf84690553 0xaa600782a886ef) (w 0x27c36489670ea9 0x1c9c1bf82a920ae 0x3c2b6847b2376 0x1d543ae85d88803)) (q (w 0xb6c01e80411a96 0x2341bf8cd90562 0x1046007840118d2 0x125c82b83cf10a9) (w 0x1004634808d0822 0x3c23d91bb06fe 0x11ec8dd837704be 0xf3e0078e1f06fe))) (q (q (w 0x155c3fc809d03cd 0x185430f87df0aaa 0x1cdc71988ab09ca 0x28740028415168e) (w 0xc1400f830713d2 0xe741cd82b101e2 0x85c23485c907a2 0x24ea04ec00f02fe)) (q (w 0xf3c512809d1c6a 0x281c50c81431376 0x27647d891d0226 0x1bec1aa80c50ac9) (w 0xad437084ed17c2 0xa8409f83f08287 0x346426884ed0b52 0x368c3038755210a)))))) (q (q (q (q (q (w 0xa040a18cd92206 0x26ec1c487230ada 0xdfc23d91bb06ee 0x23ec48e8113001e) (w 0x21c27f4143813a 0x24bc70f82dd04be 0x85e007837f0572 0x24ec10b83431375)) (q (w 0x23ec48e81130286 0xe1c5b14143813a 0xb7413c84ff075a 0x3a1c4dd82b9125e) (w 0x10545a388ab0f4a 0x44c04e8143144a 0xdfc50388fb123a 0x50e11c8a90813b))) (q (q (w 0x2845224217813a 0x12ac04f83f5097a 0x182c7588ead03ca 0x11ec8dd84310212) (w 0x85c28b42819202 0x85e47d809d0502 0x31a407882b707ad 0x2b841958d3f0512)) (q (w 0x1b240fb81f903da 0x387c24b9057013e 0x46ec10b89bb0e4e 0x2741bf847b0862) (w 0x2cfc74341ed801e 0xe241988a4e83ef 0x18242fb801083f3 0x42142ab8c20842f)))) (q (q (q (w 0x2fc1f4428191ae 0x13c008822f0bee 0xfa2027c2391a32 0xfa2117c609014e) (w 0x1b14145867b0afa 0x4fc50889490b42 0x293c0fc80e1014a 0x3464027844308ca)) (q (w 0x27a40028281045e 0x13e007823906fe 0x38600885f707d1 0x333c209804f0ff5) (w 0x1cdc0fb84031432 0x1447d8a07013a 0x13e50e81ed144a 0x35dc478822f01c1))) (q (q (w 0x23ec002828101c3 0x13e0278a07013a 0x1fea070c0e111ad 0x373a0fcc4030826) (w 0x7e45db84e50aaa 0xe24667881b0f26 0x33f40fc422f8e6e 0x21c43e788431dee)) (q (w 0x155c272865110fa 0x2864070828b8e6e 0x27a450e8005045e 0xcc66ba889e81c3) (w 0x13c08a810d01c1 0x7b45128a0711f6 0x2d3c49d404f813a 0x289450388fb009e))))) (q (q (q (q (w 0xa24195404f83da 0xe742e980f10152 0x218c1e883d50562 0x63c09f81030e4e) (w 0xfe435b887d0f9e 0x1cdc6e280f50c9e 0x9a449d837f0c46 0x2a646b90850aae)) (q (w 0x24ec31181030029 0xfe4054801584d2 0x14134893b1b8a 0x9c05a80d88153) (w 0x3bdc92887ab03f2 0x27a450e90850aae 0x54054811511ae 0xfe443e87cf0f6e))) (q (q (w 0x146e28d5b14ae 0x1cdc134893b0c46 0x7b4512804f1376 0x5650388fb013a) (w 0x101c4f48a1d08e1 0x23ec48e8113139e 0x192c8c58fb6804f 0x20e443e80ed0902)) (q (w 0x1f243e687cf1606 0x3cc3ed404f880e 0x12403c8d07071a 0x38640278191032e) (w 0x163c024c113080e 0x9c4f48a1d000a 0x23ec00a89cf123a 0x15543674027940e)))) (q (q (q (w 0x2b543288df3065e 0x21f45cf8b1b0902 0x1f3c5258a751072 0x27622787c70f9a) (w 0x373c55285550ca1 0x12045d68cfd1072 0x369a054c44f1da2 0x235c30a8555224e)) (q (w 0x1e8c32586511be6 0x2d600789e9143a 0x2e7c68f814d104d 0x208c53a8ad51d12) (w 0x2d443e88711076 0x434054840507f6 0x2b243e98109022a 0x2740c58a250c16))) (q (q (w 0x2874002875f1276 0x1942070c38913d2 0x20e443e864b0a5e 0x1f243e687cf14a2) (w 0x281c07089ce81e7 0x3d65648a0881c3 0x65c19a814109a5 0x20ec3e784850322)) (q (w 0x356c202821b10fa 0x40e17684550c46 0x2bd430a861f1a15 0x2edc27284530892) (w 0x2d2439b8b5b1156 0x24ec07a8a250812 0x287400282810206 0x14c274410393d2))))))) (q (q (q (q (q (q (w 0x21d43e78b751dee 0x42143d1855710fa 0x163c10480f511ae 0x652029c9bb13d2) (w 0xcd426987fb24a2 0x21f441d87cf16e6 0x356c20283fb0436 0x3d617684550c46)) (q (w 0x14e3058d5d00a5 0x7a446b85f71411 0x139430a85550aae 0x1e1c2048737176e) (w 0x3d449d8053144a 0x40c0848115021a 0x273c4f48a1d000a 0x9c07089bb140e))) (q (q (w 0x1b3200ac8fb002a 0x13c49d89cf0486 0x2f7443e8a251ab6 0x20c0cb87c90f9e) (w 0x27a450e80050502 0x23ec0898a07002a 0x24ea013c91d001e 0x13e0078f811b02)) (q (w 0x1d2c8ff86a10d51 0x2c0c528887d06ce 0x185430f87c90f9e 0x1cdc0418975032e) (w 0x3860078c8480a7 0x8b468c8609014d 0x5fc234896b01e2 0x8e42b6879d159e)))) (q (q (q (w 0x28944f4805281eb 0x281c00a8027009e 0x13e4e7800511f6 0x14e328855315a1) (w 0x1f343e7883910fa 0x40e0418975032e 0x13c4f48a1d000a 0x13e00a8a0711f6)) (q (w 0x75c4b585f706f9 0x28646c58d7707de 0x14145822f11ae 0x43408a89e9143a) (w 0x3c4e78f81144a 0x8c42a385a88283 0x20543048d190022 0x139443a83f907e6))) (q (q (w 0x8242b680050ca2 0x26ec0bf879d0e4e 0x155c07a88d682ff 0x5044dd846902fe) (w 0x289439b82390212 0x3d600789cf1f02 0x352c75889770979 0x46ec21887ed1eea)) (q (w 0x28e20a0c9010c16 0x315492881f908be 0x21f443887cf14ea 0x4543118d5b1b8a) (w 0x3d449d8141144a 0x4244f48a1d000a 0x35f46ad40f5939e 0x3d607a8a068283))))) (q (q (q (q (w 0xfec41c8aa50169 0x2a46198941080a 0x27a450e8389013a 0x21d4029864a813b) (w 0x26ec3ce83f3106a 0x2874002860b013a 0x2b42029c20913d2 0x2edc45585531076)) (q (w 0x102439b8b4909ca 0x140298a25013b 0x1142029c9e9143a 0x356c0a0887d028e) (w 0x1404180531276 0x43407a89e9143a 0x9c0278109022a 0x5600a8a0711f6))) (q (q (w 0xc12013c20b1d25 0x3c232404f801e 0x2a6007840c80a7 0x107205ac00f11a5) (w 0x3c64540f5801e 0x51e0078cd88283 0x2fda0bfc00f0865 0x3c25741d7801e)) (q (w 0x7b600784fa83d3 0x375a0fcc00f0c25 0x3c6cc420b801e 0x8be0078db8845b) (w 0x2412134c00f1079 0x3c82b4281801e 0xc16007904c8517 0x4352195c00f17c5)))) (q (q (q (w 0x3c89f432f801e 0xd9e0078caa8687 0x369a1bbc00f2205 0x3c8c4437d801e) (w 0xfa6007887e879f 0x321a1f9c00f1459 0x3c6d843f5801e 0x40600781008803)) (q (w 0x3302206c00f1339 0x3c18c4411801e 0x107600789d88633 0x4a2219c00f0bad) (w 0x3c0f74129801e 0x11460078a5483df 0x123a22fc00f1751 0x3c2654465801e))) (q (q (w 0x68e00781a2891f 0x2a02255c00f0c31 0x3c0d044af801e 0x132e00787288343) (w 0x1b721e0c00f0781 0x3c2c444fb801e 0x146e00787148a2f 0x1faa066c00f0199)) (q (w 0x3c45f4521801e 0x14be00786528a4b 0x190a2a0c00f12fd 0x3c4cf4545801e) (w 0x159600785768a93 0x25c22bbc00f1299 0x1cdc0fb400f801e 0x1448e8113082a)))))) (q (q (q (q (q (w 0x544e78125144a 0x543c2846311f6 0x9c49d4463939e 0x44c1d483870b92) (w 0x1f7c3d287cf11f6 0x1d3c4508a751156 0x289420a80050e6e 0x247400a89cf024a)) (q (w 0x273c23189bb06a6 0x153476e4027802a 0xc94193805701ce 0x75c24e84690516) (w 0x15e3c2856304b6 0x16c456d850f0b45 0x9c00a856d0b56 0x17f40bb853a81cf))) (q (q (w 0x75e00a81778b56 0x48bc4dd91c71275 0x5450e80052442 0x2894013891d080e) (w 0x3faa0ebc1d708c7 0x16c424485fd0e0e 0x75c231801501ce 0x75e0fa801481cf)) (q (w 0x24ec8e3818b1375 0x2d24455883b05d2 0x9c2048015000a 0x5607381d7144a) (w 0x4f2013c10101e1 0xf6a073cdcb1d1a 0x2a1c49a813d8242 0x4c444041d782da)))) (q (q (q (w 0x6242c78efe83eb 0x17f426f4463802a 0x273c0f28fe28a1f 0x1536538801483cb) (w 0x1a742c284b71421 0x138437c45898c0e 0x122c537920f0b42 0x1034360841108fe)) (q (w 0x1a74508854503ea 0x7942c4889f0a9a 0x28644e791bb04ce 0x540c48eff0ada) (w 0x3bfc0eb41e58b1e 0x38920ebc58f0312 0x492c0d48d9b2452 0x284408481f51d92))) (q (q (w 0x8fc0eb869d1d0e 0x29d451d893b02da 0x2d1c45588a10f4a 0x3bfc0f28a25082a) (w 0x540c4858f0ada 0x26ec50389cf123a 0xf41b541e59432 0x127c0d382db028e)) (q (w 0x9540488f9908be 0x1384924403d86fe 0x1d5436f84d10df6 0x548dd837f03ba) (w 0x75c49d41dd939e 0x2d1c4508a751476 0x247400a81dd144a 0x39a0ebca07139e))))) (q (q (q (q (w 0x62477f856d0eaa 0x223425840e78b1e 0x540c4858f1dfe 0x7d401341dda376) (w 0x62477f831307de 0x2d92013c56d0b1e 0x540138a1104fe 0x28941c48a07123a)) (q (w 0x26ec0f281d703ba 0x3bfc035896083af 0x77600a81890b1e 0x2c8204fc755013d) (w 0x3f5a0f2c38715de 0x25449a81ad1e72 0x29d40f283ad0212 0x2d1c45588a10f4a))) (q (q (w 0x3bfc75f806b140e 0x1c9c2b6858f0312 0x5443c861102e6 0x9fc04f8a25082a) (w 0x3bfc0138ebf1422 0x24740c4858f0ada 0x7741f482e70e4e 0x273c0eb801502e6)) (q (w 0x1ac12c81d080d7 0x57a035c015139e 0x238c1c4810f022e 0x2ce441882ab1496) (w 0x163c70c844f1682 0x101c00a818913d2 0x256035891d0712 0x289204fc50f0029)))) (q (q (q (w 0x287404f815fa442 0x281c0e8c06b123a 0x415204aca19012a 0x386410f893b0942) (w 0x1ac0e9924b0b0a 0x62477f856d123a 0x74e005858f002a 0x235c6b5823d2301)) (q (w 0x29e42ab8eef0886 0x247470c89e11276 0x397c031806900d6 0x3afc0e98a250c22) (w 0x15b42c781891dfe 0x258443c872702e6 0x286404a89bb002a 0x32547f14063940e))) (q (q (w 0x1c4438c83d509d6 0x432c63e8ebf0482 0x1ac23d877909be 0x16cc0b987271432) (w 0x5404a89bb00c6 0x471c917893a80d3 0x101c0348a25000a 0x2544dd891d00d6)) (q (w 0x3bbc073406980c6 0x5b42d7802709da 0xbb459c893b0542 0x101c1c48723002a) (w 0x1ac48e8a0700c6 0x247450e815e812b 0x26ea04ac06b012a 0x18c00a809505ce)))))))) (q (q (q (q (q (q (q (w 0x3bbc2a180e683a7 0x16bc43c80271cbe 0x1ac20382ed1276 0x18c3918a07123a) (w 0x5404a89bb02e6 0x27a4002809c80c7 0x281c03581d3143a 0x26ea031c063144a)) (q (w 0x1a400a82e703a2 0x48bc512409580c6 0x148e3809f1276 0x1ac031891d080e) (w 0x1b7c00d409f9376 0x1ac3bc84df2196 0x6e034801500c6 0x1ac04a8ae3013d))) (q (q (w 0x6c51280690cfa 0x6ac08e83da8037 0xf6c39d4063835e 0x92c031816708fe) (w 0x118c034c0150036 0x25687d806b939e 0x289472386891275 0x6c00a8f03025a)) (q (w 0x25604a8463013f 0x39e3d8849313d5 0x273a04ac095140d 0x16cc78c406980d2) (w 0x59e30284da823b 0x6dc4dd80050315 0x9340b38a2500d2 0x25400d80150b66)))) (q (q (q (w 0x1aa002ca190d3e 0x1a65038463013e 0x5400280271b15 0x4b4579400580d2) (w 0x1400d85b30bfe 0x5c475f4005802a 0x68c48b401583da 0x1662680048037)) (q (w 0x9e0018c151435 0x188c6e28dab1a11 0xb7416582e480d3 0x277c04e8a1a80d7) (w 0x27634d89b2812b 0x286a04fc3e511e5 0x386448b416795c6 0x59c4da4173926e))) (q (q (w 0x6de842818e82cf 0x227a0e8c1c3009d 0x20b20cfc19f01f2 0x9437341d3a11a) (w 0x208458187cd10be 0x44c7f741d7903a 0x79607c8abc83bb 0x476427891a1208d)) (q (w 0x1c0c7f041ed863a 0x28fc4fd41f58f8e 0x2474089861b000a 0x27ec0928143140e) (w 0x50e4e788fb000a 0x943428c5b1c01 0xe241e28d4510de 0x965578a510e6e))))) (q (q (q (q (w 0x11845428a891055 0x64c069806d0106 0xaf40e8421f8412 0x381483b89eb1812) (w 0x7462ae80c705a6 0x227c83b81ef20c5 0x1a7c00e82e1092a 0x87c08481d1042e)) (q (w 0xe0c01289bb0f3a 0x285c46b86d50886 0x384c5188aaf1472 0x21c445a82390a16) (w 0x208c3e787a514a2 0x216c524885f123a 0x186c4bd885910c2 0x23ec4e78a1d13d2))) (q (q (w 0x13140a18a250e6e 0x7be00289fb1432 0x176c2b1855b0881 0x7dc35b90850886) (w 0x10541fb8337153e 0x289439b891d0226 0x1a7c1bf83890f0a 0x144fd8a1911f6)) (q (w 0xf0c5d78e8683ef 0x64c3e487c71606 0x13cc2ac9156843f 0x455c1a88fe284cf) (w 0x302a15ec69f0f0a 0x227c52c90632166 0x42415e855f211a 0xdfc2629085043e)))) (q (q (q (w 0x144fd88fb0d3e 0xb2e3c285ff04ce 0x17fc16585630579 0xcda0fbca1903ee) (w 0x27ec84281b703ea 0x15a0fac113000a 0x23ec0fa82bd8706 0x7d41a9891c83eb)) (q (w 0x281c54581f71376 0x289410489cf03de 0x27ec50c84c50286 0x42348294143800a) (w 0x75a02ed08500ba 0x3f9c1e28bc50ad2 0x21c428588e510de 0x18c445087c71022))) (q (q (w 0x1cdc1c4867d054a 0x491c22b845b0c36 0x36d43f48aae83af 0x11426388b5178e) (w 0x265c3c9889110be 0x204443787fb1002 0x45408684a71142 0x491c22d845703ae)) (q (w 0xe2433e87370c36 0x23ec50e89e91376 0x144fd80ad144a 0xae482f822483af) (w 0x28c435641ef8e4a 0x21f4069850b1652 0x29445248a7503c6 0x1f243e387cf1606)))))) (q (q (q (q (q (w 0x13040f780830326 0x186c39b867d097e 0x1b4041892e83df 0x166443087cf0326) (w 0x3e0c46b838303de 0x23ec4e78a1d13d2 0x27ec30d80ad144a 0x23407841ef800a)) (q (w 0xe0c15c892f197e 0x45425387c718aa 0x1e747c181ef11ae 0x1cdc30d8859123a) (w 0x19f447d820913d2 0x144fd80ad144a 0x273c0a181d708d2 0x1adc2b186fc83af))) (q (q (w 0xe2419b83f7210a 0x21bc7f341ef91f6 0x2c0c528884301a6 0x64c26387c90f8e) (w 0x17fc02e821f07e2 0x27ec50e81ef123a 0x26ec1c480050f0a 0x19f41bf873711f6)) (q (w 0x144fd80ad144a 0x7be190891c80bb 0x26ec1c48083066e 0x44c0f741f591f6) (w 0x7d402e878511f6 0x144fd80ad144a 0x478c374405d8f0a 0x19a466f8e550d1e)))) (q (q (q (w 0x165c3088a11097e 0x1c0c535827904fe 0x289447d85a7242a 0x2c0c00289fb015a) (w 0x7be3e38a490f92 0x10cc13384f708d9 0x3242ff83830416 0x3263928785000a)) (q (w 0x247408981ef0325 0x1c9428080830192 0x2a2c3c2805d08d2 0x273c0a181d7140e) (w 0xaa202ec8fb0412 0x12520a1c37f2376 0x370a0ebc23901ea 0x24740f7c4150bce))) (q (q (w 0x50c51281f583ae 0x4fc1bf83d10562 0x1740a889bb08d2 0x144fd89cf11f6) (w 0x227c05389ea83ef 0x13a053c2170a32 0x80c11480c50602 0x29e10b80a7038a)) (q (w 0x71650c869f03ed 0x27ec05681ef1449 0x302423641ef800a 0x11a41c1820b0386) (w 0x155c6ee41f78472 0x29c36f81d08407 0x7dc3ce823908d2 0x43ac6da40a78e4a))))) (q (q (q (q (w 0x29d41068889155a 0x284443881090f1a 0x186c3508e130406 0x144fd89e90e6e) (w 0x29c46b88fb0106 0x289425681ef123a 0x16fc0e2867d015a 0x11a40a7813f0c8e)) (q (w 0x23ec02e81511376 0x29e4e7800513f6 0x6cc2ed8c57165d 0x45fc604865f11ae) (w 0x23ec08985590c76 0x8c42fc908c838b 0x1a3485d8a1101a2 0x43bc1c3827904fe))) (q (q (w 0x105447d81131616 0x423407c8d8a81a3 0x478c068853f1f7a 0x32448e8415038a) (w 0x2894280808321f6 0x281c54581250f0a 0x11a409f8209014e 0x23ec02e81511376)) (q (w 0x1764e7800513f6 0x1e5c410885f2365 0x204443787ff1c02 0x45408680551142) (w 0x116c30d87370712 0x2df202ad24708ae 0x3d437082bf14b6 0x63c2628f08814f)))) (q (q (q (w 0x187447d814b0226 0x144fd805d1276 0x1745de893a8193 0x34600289fb098a) (w 0x10c430584c90685 0x2fb43a641c5a376 0xbe42a881d18826 0x314c39b84590daa)) (q (w 0x7145128951155e 0x32448e80d11376 0x52c4e789e906fe 0x17449d861d11f6) (w 0x2e4400289fb098a 0x1f3c5288871116a 0x218442d8a4910be 0x187447d8a190fea))) (q (q (w 0x144fd805d1276 0x23ec5a789ba8193 0x2b4512805d1276 0x716064800513f6) (w 0x223c4cb8b6f1b69 0x63c4078c07022a 0x22843e388710a16 0x1cdc27191d91cfe)) (q (w 0x71415c892f00da 0x273c50e89e906fe 0x24ec30e88fb0296 0x2b4512867d00ba) (w 0x63e00289fb0192 0x29245358b8b094d 0x31543e487c71606 0x27a4064867d031e))))))) (q (q (q (q (q (q (w 0x24ec30e88fb0296 0x32600289fb00ba 0x29d40f18a310d31 0x7720c7c7c724c6) (w 0x453c3e341c5882a 0x15c48e8113036e 0x286406889bb06a6 0x27ec02e893b0296)) (q (w 0x32450388fb000a 0x862068c9cf06fe 0x222c25a82ef0682 0x15ac3b881530fa2) (w 0x217c45b895d0c4e 0x208441187c70fc6 0x117469084c11ef2 0x1cdc0a58bbd038a))) (q (q (w 0x16464b41b78c5a 0x15c16e80350126 0x26ec39282b9125e 0xdfc068867d036e) (w 0x24ec47d800513f6 0x281c0928a2500ba 0x6da068c9cf0192 0x17449d89bb0d3e)) (q (w 0x289447d800513f6 0x273c0648a07024a 0x31ac49d40d181a2 0x289400289fb00ba) (w 0x273c0648a07024a 0xd4c503405d91f6 0x247406889cf0192 0x1054823405d80ba)))) (q (q (q (w 0x478a064c14b0226 0x256c86640d18a96 0x71644686f50dfa 0x2c0c5248a7d1451) (w 0x3f7a0eec7c90f8e 0x21f44388af51fd2 0x65c621922d1a7a 0x53c089861b03ba)) (q (w 0x27a40eecf47028a 0x27ec47d805d143a 0x11bc10a41ef800a 0x3fb4531907703ef) (w 0x26ec7f1860b0cda 0x80e51289fb1c5e 0x468403c82cd16a1 0x178c27881ed1fb2))) (q (q (w 0x186c6e1841f063a 0x421210ac4090e6e 0x2c0210cc06d1602 0xa5c10a421f92da) (w 0x7bc48e8203042b 0x281c2df8a1d13d2 0x286426288fb00ba 0x2ea0f7c00513f6)) (q (w 0x171c1088213067a 0x476444d8de302ae 0x2ee30e8a1d13d2 0x102473f8de303d9) (w 0x1f9443887ad0176 0x2184524807f0f1a 0x291c521831d147e 0x24ec0a5861d1f56))))) (q (q (q (q (w 0x27a450c84c503de 0x281c00289fb143a 0x3a9a05dc8fb00ba 0x4fc438832f060e) (w 0x178c15c81ed09c6 0x114c22489bb061a 0x2cc430d8dc301be 0x102447d8a1d13d2)) (q (w 0x144fd80ad144a 0x178c0f6415780ba 0x27a44dd81511c92 0x102418689fb143a) (w 0x7be47d800500ba 0x55c101cf4f1275 0x2ec0568a250812 0x174503800513f6))) (q (q (w 0x289405690fa8177 0x55e05d800513f6 0x84650c869f0175 0x44c2f380f3032d) (w 0x147c28a068427 0x41dc48780f0844b 0x37c2ed84431fda 0x102400289fb1b86)) (q (w 0x8940f7805d0f3a 0x8442df86a11422 0x20c0ab8213123a 0x1740028a070176) (w 0x5820f7c9e911f6 0x3144186855506ba 0x24ec0a5861d0fee 0x2ec0ab840903de)))) (q (q (q (w 0x27ec50e89e9140e 0x2ee47d800500ba 0x1f543cb81bf0051 0x3b47f486250892) (w 0x1f243e68b031072 0x2cbc860814f028a 0x27a420381131e8e 0x27ec0568a19143a)) (q (w 0x109446b90850412 0x2ec00285fd0c22 0x350a014c05d11f6 0xa448e8a3705ae) (w 0x184405d87790bfa 0x144fd8a252192 0x292453e85928053 0x55e3e487c71606))) (q (q (w 0x30bc37286bf2119 0x158c2ad8381084a 0x65c46b806d048a 0x24740898157165e) (w 0x1de42fe88fb00ba 0x2b450c84c50176 0xa400289fb144a 0x423451b889e82c3)) (q (w 0x99c1b48845037f 0x1de42fe81610686 0xba20b0ca250176 0x20ec3cb832d206e) (w 0x218403c810d0686 0xc745208a3f123a 0x24ec0a58fab0fea 0x17450e89e902c2)))))) (q (q (q (q (q (w 0x2ec3bc85fd11f6 0x28940568a19098a 0x586014800513f6 0x24740898157032d) (w 0x23ec02e800513f6 0x42fc07c8fe283df 0x17f411d8267037e 0x246c49d40f98ef2)) (q (w 0x58404181ef01f2 0x2b450c84c50052 0x23ec00289fb144a 0x3b463040298176) (w 0x18943158b490dda 0x1f1c53a8a510812 0x44c06987cd1072 0x27a4056c7c91606))) (q (q (w 0x144fd891d143a 0x34e02e802911f6 0x17a426c87dd03cd 0x1024312862b180e) (w 0xe0491680eb0132 0x51403682450ac6 0x2cbc0c8819711ae 0x2ec50e89e901a6)) (q (w 0x144fd891d0226 0x80c02e802911f6 0xa4204800513f6 0x54403940d380ba) (w 0x144fd89bb00e7 0x3ae02e802911f6 0x121c4b7830f1001 0x1d344b28d5101db)))) (q (q (q (w 0x294453a88391692 0x1cdc3e487c70f9a 0x1d14192839881f3 0x5866059063102a) (w 0x2efa0dfc46f0f51 0xc1c7f48b5b12de 0x58444f81bf0656 0x3f643cb84f10a0e)) (q (w 0x424086813f029e 0x27a40cb819516a2 0x1d2447d847b143a 0x3ac05d823b0812) (w 0xa402e87370c22 0x144fd862b0c4a 0x354437680ec837f 0x29d441c8b490e9a))) (q (q (w 0x1f243e387cd14a2 0x27a439b862b037e 0x102400289fb143a 0xcaa076c05d0052) (w 0x158c1b98c2f20ee 0x3b4036908504ea 0x8ec30888fb01d6 0xea2069c0bb01a6)) (q (w 0x1f1c5818a491e76 0x87a075c1930f92 0x11ec084879d02c2 0x34c101419380ba) (w 0xa4204800513f6 0x2b40cb40d380ba 0x28744f4891d0226 0xa4002805d13f6))))) (q (q (q (q (w 0x2b647d80d30106 0x1cdc5a489530e99 0x20c07680ac837f 0x27ec10180d311f6) (w 0x1740148409000a 0xcbc1838bea815b 0x28640f782b90982 0x29f42d38a290e02)) (q (w 0x1f1c5818a4914ea 0x24ec4dd813f0f92 0x3245fc9047032e 0x144fd891d0226) (w 0x174014840911f6 0x224c4a340c9815a 0x3124375883922be 0x65c3e487cd1606))) (q (q (w 0x14c480840d38812 0x1ed455780d701ba 0xd7c418883714ea 0x112422987ff0c1e) (w 0x423206bc7371b22 0x35c46b8193003a 0x1ffc18383eb0132 0x1e343cb87ad0bfe)) (q (w 0x34c0848115021a 0xc746c884530892 0x1d2423d8a1d13d2 0x32411d82090812) (w 0x23e44dd87370176 0x17447d8029015a 0x9d200ec00513f6 0x3260ba907712da)))) (q (q (q (w 0x144fd801d0405 0x7602e80290812 0x1ac413e84491729 0x43cc5cb831d1b22) (w 0x28744f4891d0226 0x74056840911f6 0x17439b800513f6 0x13bc25a40d78052)) (q (w 0x7542f58aaf0d3e 0x20cc13d86bd14ea 0x250c7f487591062 0x1e5c444886b1afe) (w 0x454086878d2342 0x3644229844901a6 0x76439b8409063a 0x27ec50e89e901ae))) (q (q (w 0x2ec32388fb000a 0x17400e80ad0052 0x1d3454e8aae803b 0x3fa457a88ab116e) (w 0x44c5cb8d910f2e 0x102450e89e9123a 0x158c03c8071015a 0x20c84283810176)) (q (w 0x144fd88fb003a 0x35e014805d0e6e 0xdcc064863506cd 0x24ec4dd80d71602) (w 0x144fd8f4f11f2 0x2b402e80290812 0x42142b1808300da 0x7605d88fb003a))))))))) (q (q (q (q (q (q (q (q (w 0x3682014c4091621 0x1f1c93185091492 0x45cc22a90d7179e 0x14547b7405d8296) (w 0x133c524887d2342 0x29043e387cf24c6 0x30dc5f240ad832a 0x22bc0d340bb915a)) (q (w 0x35e0488c1b0193 0x3765b0854721bd 0x24412a90bd01d1 0x193c1bb88d70aa2) (w 0x2f3c43885db1c26 0x3b630d837f1656 0x50c158819d0041 0x117c24b89bb028e))) (q (q (w 0x46ec076844308ba 0x273c538893b06fe 0x3b6002801d13f6 0x714370857d06ed) (w 0x10343608e5b0dea 0x3b434f8a191b16 0x5d64e78a252376 0x64e11f824b00cd)) (q (w 0x1a620ceca971c25 0x36848d885331132 0x78c552897b0b32 0x22844548a4914ea) (w 0x186c4f485e7168e 0x316a0eac00513f6 0x1ef41d681190cfe 0x285c74e84f10622)))) (q (q (q (w 0x22d43a68a39155e 0x216c42f87a514a2 0x28744f4897b10c2 0x27ec30d801d0312) (w 0x79e1c48737000a 0x219c17280f51991 0x17742f181e71432 0x26ec843801f0bb6)) (q (w 0x247409681a702d6 0x7411f837f03aa 0x29244bd84a683cf 0x7c0f3874f1142) (w 0x8fc4f481a7210e 0x1cdc00289fb0c36 0x740ea891d025a 0x7fc2168a4483cf))) (q (q (w 0x7042b88c2d0b16 0x7042ed81ea8383 0xf6c04888d70aae 0x186c11f812d03ce) (w 0x247439b800513f6 0x22ba0f3c01d03aa 0x28ec46b89bb0526 0x217c43888b51c26)) (q (w 0x41044f541eb9492 0x8466180f50576 0x25ec50c892f10ce 0x24ec30e837f03d6) (w 0x27ec125812d034e 0x3d42ed8dc281eb 0x46c434c40f593f6 0x178c2628a7503c6))))) (q (q (q (q (w 0x13948ec8c5310e2 0x18742ab8e13121a 0x24407a41eb8e6e 0x75448e81eb11ae) (w 0x27ec4f481e71276 0x5d44e7801d000a 0x1d34285898a81eb 0x79e450881110e2)) (q (w 0x1a646bd85e31645 0x78c28a85990a66 0x116c22b81e71492 0x79e1c487370d6a) (w 0x79a0f7c0051f09 0x5ac4dd81e78d3e 0x75448e812d034e 0x144fd801d13d2))) (q (q (w 0x7fe0f7801d047e 0x1b4410380a721f5 0xe0c0d388af0142 0x26ec46b824b025a) (w 0x75435981eb123a 0x7fc49d801d13d2 0x43ea053c00513f6 0x82c0ffc1d7057e)) (q (w 0xf4407388a30386 0x26ec0b584690f3a 0x75448e812d03ce 0x27ec0f7801d13d2) (w 0x29ec10341e7800a 0xf5421680a50886 0xe7487d872507d2 0x21404588af13d6)))) (q (q (q (w 0x26ec46b824b025a 0x75435981eb123a 0x144fd801d13d2 0x3d405381e71276) (w 0x51a053c9cf02ea 0x3d624c849d06ca 0x28620a3c3db034d 0x21c422181b51fbe)) (q (w 0x235c4dd8e130286 0x25a449d803d02b2 0x289430d91bb14e2 0x74053813f139e) (w 0x70201ec00513f6 0x4b40d383db0122 0x8fc2ed85e7123a 0xee446b4143803a))) (q (q (w 0x2a9432485570752 0x1d3c45588a90f4a 0x27ec1c4861b0e6e 0xf40a1823f000a) (w 0x273c053813f003a 0xac41bf81f482eb 0x5d44dd846907a2 0x27ec053813f139e)) (q (w 0x3620bac03d000a 0x46c41078ae50136 0x29d47ef82eb02a6 0x1a6c3db8a511492) (w 0x21cc43885e3180e 0x24346e1841f10fa 0x24446b85571c26 0x92c09681a700da)))))) (q (q (q (q (q (w 0x27a439b8e35123a 0x7430e813f143a 0x26e00289fb1432 0xae43928ef107b5) (w 0x26ec1bf809b125e 0xf40ba893b02b2 0x4fc4e7800513f6 0xdf201ec01d014e)) (q (w 0xe3c458409b96be 0x2b943eb8a390376 0x54e0ac84f11d3a 0x1c1444788b11b69) (w 0x13042c884a9101e 0x116c34c8d6482eb 0xa9c7fa8b7704fa 0x27a429586df180e))) (q (q (w 0x27ec30d8389143a 0x6ee50c8737000a 0x70625d91590635 0x7041918a590de1) (w 0x29d46da41d58cd2 0x203c7cb888f1022 0x5d61c484c102ea 0x29d43c78d450fcd)) (q (w 0x22ac45088230f4a 0xdc40ea41e78e9e 0x1a4c508805b0382 0xefc09f86a10376) (w 0x5d450c81591276 0x287430d869f0e6e 0x144fd812d13d2 0x3740eb86e1003a)))) (q (q (q (w 0x1774323869f1432 0x69c2ed84330bc6 0x28942f3891d025a 0x24ec11f813f1522) (w 0x7400289fb02b2 0xa8c295815282eb 0x11445bb83072212 0x4b40ba844300a6)) (q (w 0x17742f185e7123a 0xe2450e89e90bb6 0x2a4451287370c36 0x56449d801d047e) (w 0x1cdc0f3800513f6 0x55450e89e90c36 0x8fc5488a2502b6 0x27ec0ac893b003a))) (q (q (w 0xb641f44153800a 0x29d4802869f1432 0xf3c46b8e1310e2 0x186c4e78a252376) (w 0x10cc0ff83d082eb 0x235a0ddc12d08d2 0x110c0528a39033a 0xde42168495040e)) (q (w 0x4b434f8a1907d2 0x176c2f3891d0496 0x54c4dd81750c36 0x29c09f803d139e) (w 0x67600289fb003a 0x222418383e10f41 0x12d41f485690b96 0x155434f8a190d32))))) (q (q (q (q (w 0x2abc8d88acd1be6 0x22a453a8aa51472 0x1cdc0ce874f1142 0x28744f4861b02ea) (w 0x144fd813f003a 0x29c01e81531376 0x421c28b403d939e 0x1904884889f0156)) (q (w 0x27a42218e9d0a56 0x13a2053c207143a 0xeac2608553005a 0x2dd4572807b04fa) (w 0x22cc151876b0f4a 0x28e45bb8155116e 0x17742f180a70d6a 0x186c50e89e90bb6))) (q (q (w 0x104c20187370712 0x105448e812d102a 0x1acc49d83f9003a 0x1ee00289fb0c8e) (w 0x116c8ec8d7b1bd9 0x1cdc30d869f0d6a 0x2b3454b8db4814f 0x2ae30d85570d3e)) (q (w 0x54e518881f1b91 0x27ec53890ed01d9 0x3b64e7801d000a 0x2b342ed82210285) (w 0x247409688150cee 0x28e445a8aa5082a 0xefc0c984950886 0xfe44e7837f003a)))) (q (q (q (w 0x3b4512861b007a 0x820a1c00513f6 0xf2446b82a10122 0x50c49d81591c26) (w 0x22dc45a8823154a 0x64c24a84431472 0xe241bf80ed144a 0xfe44e7801d077e)) (q (w 0x144fd861b007a 0xddc3648e6a81db 0x125c26484430516 0xdfc30d8a252376) (w 0x28c0644143939e 0x384c09688d70122 0xa2c51c88b5154a 0x92c550844308d2))) (q (q (w 0xdfc0a18415123a 0x273c00e80ed1376 0x27ec30d803d07f2 0x14ac05540a3800a) (w 0x39c11788d72212 0x289439b8c2d0866 0x326096823f1522 0xe0c6ba80a5045d)) (q (w 0x85c29580ab11ae 0x200409f88910192 0x1ec0a9891d014e 0x1cdc20a84030826) (w 0x24ec11f8a91144a 0x273c00e8a1d0d66 0x144fd803d07f2 0x129c438407b8146))))))) (q (q (q (q (q (q (w 0x235c00f8e130d3e 0x5d41e7813f115e 0x186c4e789e9144a 0x2ae0b581ba814f) (w 0xe0c052828b0929 0x4764402829e8193 0x83c51c40ed8c36 0x3b43db8a7501b2)) (q (w 0x155c709887d10e2 0x24ec06488d70102 0x81c0d980990156 0x17742f1812d0402) (w 0x186c50e89e90bb6 0xa7a076c24b0e6e 0x50e30d91d912ae 0x34243db820f01b1))) (q (q (w 0x1a7c6f6887d0286 0x235c04085571c26 0x81c0d980990192 0x2ac49d812d0402) (w 0x3b412587370c36 0x100c2098415123a 0x28c03d89bb014e 0x744e7803d07f2)) (q (w 0x3422055c00513f6 0x186c34f8ded12ae 0x2ac10b852b0e6e 0x100c209891d01da) (w 0x1ec4dd80a7082a 0xfe44e7801d0146 0xf600289fb007a 0x3e1a03dcaa91d41)))) (q (q (q (w 0x40742aa81170e7a 0x3a8403d88e31b22 0x554227861b080e 0x384a03dc2df02b6) (w 0x369427440a39756 0x3f7c4088841074a 0x2d4a053c44f098a 0x220c35140ab8712)) (q (w 0x29c05582ad0fe2 0x12f433682db04f2 0x15442b7858b0966 0x30bc58083490142) (w 0x24404d832d04ca 0x235c1c0837d055e 0x113c30d81890146 0xb7c0ad8155027e))) (q (q (w 0x8d4512812d0c16 0x27a450e807b123a 0x27ec32386b31276 0x26e00e803d000a) (w 0x12145cf835b1fcd 0x21c441d88231fbe 0x2c0446b8e1310fa 0xfec616881507b6)) (q (w 0x186c04d83f9080a 0x182c16f815b089e 0x247411a8a25025a 0x24ec4f48a1d00f6) (w 0xf400289fb0d66 0xa6c4e0409b803a 0xdf4249804d05ea 0x8d409681a70c16))))) (q (q (q (q (w 0x235c0fd8e128147 0x26c77c8a190146 0x4fc49d807b123a 0x28744f482df0d66) (w 0x113c4fd861b003a 0x26e0028a25007a 0x20bc1d3815b0055 0x29e445b87a505be)) (q (w 0x113c04d84091dfa 0xf400e81890712 0xae00289fb0c36 0x252a04dc61b01dd) (w 0x1c9415c83d70836 0x29e09082708147 0x24407481a7017e 0xd5c46b8551047a))) (q (q (w 0x21c42418e130c9e 0x2ae30d8fdf1062 0x13c6aa812100c1 0x87477586730e1a) (w 0x159c50886c1050a 0x45745248a290d36 0x5ac1e882b1056e 0x24405381a680c3)) (q (w 0x21c470988d7047a 0x110c1e882b700c2 0x5ac0518a190156 0x3864719893b144a) (w 0x27ec30d803d080e 0x7401589bb000a 0x8d43ce814680c3 0x35a055c12d02d6)))) (q (q (q (w 0x182c70988d70492 0x2f2c51283f910e2 0x2ac49d8e4705da 0x27ec30d803d025a) (w 0x7401589bb000a 0x235a030c061123a 0x22bc709808f152a 0x28640da80a310e2)) (q (w 0x26ec30d801d00c2 0x18600289fb0056 0x3a042ea852d0161 0x27ac05f82310452) (w 0x28e11e81210262 0x13c2055c69f00c1 0xa548c588291676 0x22b2058c83110e2))) (q (q (w 0x572064ce13154e 0x1c0426383a9021e 0x36d45818b670b2a 0x123444488332332) (w 0x20a459d87fd0f82 0x101c30d918b1a7a 0x2c453a8a491c32 0x3663df889681af)) (q (w 0x1a842b38eb51421 0x129c06c84c70b26 0x29247c687a5003e 0x460c3aa81d90146) (w 0x26ec0b584810886 0x21f441d848706ae 0xac05880ab01ae 0x8f44f48a1d0312)))))) (q (q (q (q (q (w 0x18420380c911ae 0x289400e8e191276 0x186c323803d1c66 0x4032058c00513f6) (w 0x1bc46c540d98586 0xe74083858b039e 0x2c406c80f10ae2 0x76405191830eaa)) (q (w 0xd5c50c8e33144a 0x120422180dd090e 0x2ac06b887d1076 0x5ac4f48a1d0312) (w 0x235c11e802b1376 0x186c03084070192 0xf470c893b13f6 0x28e0028647003a))) (q (q (w 0x337c378889d01e1 0x2143608e5b0cd2 0x374051804d0116 0x21f441d84810886) (w 0x32446b823d01ae 0x5ac0558a190e4a 0x3864719893b144a 0x62450e89e9080e)) (q (w 0xac4dd861b003a 0x184323800513f6 0x22c89b4085807a 0x28e5f982168117) (w 0xfac1bd8e990661 0x2ae00e812d20c6 0xdf2058c46f06dd 0x28c05540d78c16)))) (q (q (q (w 0x28e01e847b0c8e 0x13c05f81c3158d 0x28405289eb060a 0x22c05880d70146) (w 0x22f40b5812d0f3a 0xbb4064893b11ae 0xac4dd861b003a 0x184323800513f6)) (q (w 0x28e042891d007a 0x155c70983611845 0x81c46b80990102 0x32e2040c23507ea) (w 0x7a204cc55706c2 0x2cb42b884a51d46 0x270402684bd0b16 0x22bc052829b0a5e))) (q (q (w 0x219460d8201040e 0x24ec04c88d70492 0x26ec30d87250102 0x27ec1fc80610056) (w 0x1024512812d0c16 0x2474002803d0146 0x18487d801d010a 0x179c5298aa28057)) (q (w 0x221405381aa807b 0x16e412c8209210e 0x1864e78a070bf6 0x41b2040c1a1140d) (w 0x36ec1f3830900c2 0x1e141bf854f024a 0x273c0158a07003a 0x186015801d0102))))) (q (q (q (q (w 0x26b441188b719cd 0x19840af40819276 0x281c03089bb143a 0x24ea042c01d0056) (w 0x144fd8085089a 0x196a042c9bb00c2 0xec84690632172 0x17fc12685b9008e)) (q (w 0xf6a01dc12d20f2 0xec8438b1500a2 0x740158a070b72 0x9347ae8a250102) (w 0x144fd8085123a 0x26ec0158a07003a 0x4f40b7404780c2 0x1862dc8241206a))) (q (q (w 0xac50385290039 0xadc0104081808e 0x2162dc81ad014e 0x25ec00f87f310c1) (w 0xd7c042813f115e 0x3f7c418848306ae 0x263c22a862d1432 0x144fd8a1d13d2)) (q (w 0x95c46b80611276 0x5bc126891d080e 0xac50380470b72 0x21604089cf003a) (w 0x144fd88a51989 0x29c15b893b139e 0x24742038061035a 0x11c2dc816f049a)))) (q (q (q (w 0x273c00e802b140e 0x1f940dc40998102 0x331445b85e906be 0x1154673862d195e) (w 0x2145128099027e 0x93446b891d080e 0x28744f4816f04ae 0x2044e7800513f6)) (q (w 0x11c030893b0b72 0x21600e802b140e 0x1f9405b8fe515c9 0x17842f4835b06be) (w 0x1cdc66288b71162 0x102422a8ce7195e 0x28940d9824d123a 0x235c66b81070356))) (q (q (w 0x4842b88165073a 0x24ec04283db0122 0x28744f485b900c2 0xac503800513f6) (w 0x2044e7801d008e 0x6940688030808f 0x1b541c185631f7a 0x2cc3b88a1111ae)) (q (w 0x1f8c45b8f97134a 0x208441181171606 0x117453989ef103a 0x1844846893b02b2) (w 0x28944c98737082a 0x96409287852032 0x144fd8a1d13d2 0xac50385b9008e)))))))) (w 0x18c91d003a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2040039),(2,1761333),(3,8781713153955353460868),(4,11007057972),(6,123155570753623),(7,6862981520772651450408),(8,14631420108),(9,127008962437172),(10,609131789255712106652380577924),(11,139103322218702),(12,123159664394264),(13,9187514482735195144220),(14,16644243509),(16,96768164429864),(17,153933305790469),(18,20942753274434087012285782720650512563375897473680031038513174),(19,136905707454566),(20,46691668915616118532025549192419516436),(21,16643792949),(23,128450877253388956818538501),(24,1116998820929396789),(25,118761685328005),(29,9150598457897807716485),(30,37782510954693659789369373),(31,4462669919949759019669971574923397),(33,59243416400319521383055493),(35,16643432488),(36,17614238565688651096901232936595202073),(37,1013416028762390664),(38,9335079406134445023319),(39,12483674284),(40,123709554925715),(41,106115691282591),(42,170158797820741757707318491162363591598101),(43,1013416031312806033),(46,20605184110270847300277308107710996500),(49,65287897924442826694107176),(50,12953264180),(51,9150404802564007632993),(52,77378373691250979472375839),(53,8486322025807276703784),(55,17614238568164833406926900441416704025),(57,4612077867332788461593),(58,84634842762101855451463685),(59,2213848002167801323525),(61,262472607989657015174788718621),(62,2398355975300804952081),(67,79723788034088),(68,84121834545192),(69,1116976830026489993),(70,79723788017704),(71,84121834528808),(72,84122371432488),(74,5111736704578590014239616551788585),(75,684622468900487209),(77,3800466176181140963388),(78,125356540223542),(79,136904499724312),(84,103915527053364),(86,144296839352550129878503938221975074414600),(88,4543789644869601646180285820313736),(90,106115557081140),(92,170158797820741759823713488285254761750553),(93,2398346968101550211089),(94,14462598659850004193286),(97,4422080338314117699579800034803847),(101,8301967165713808564359),(102,77380550654787044327718952),(103,76473745600619275146928169),(105,170158797070213365444500573038952633663494),(107,9334836215053907296401),(109,138548733771828),(111,563001634830401589),(112,1153027620096696465),(113,1265563176700141590),(115,614066320079845070220752470161),(117,255041944443212948184538185736),(119,3800452665382258851900),(120,9798992004),(121,84931650950845872730546229),(122,9445872482560639238184),(123,95118829191208),(124,5699666615676275411149609673171004),(125,436900842579329041),(126,436899197472710678),(127,1135044007576961048),(128,8523427206779501207699),(129,2150175606162427542829055334359060),(130,563000535318716445),(142,1013428127551135879),(143,90170222338100),(145,86321663205428),(146,139104865755329),(147,10000425012),(148,534853873601235722806479700113),(149,86321931657268),(151,846760851511083048),(153,10268876852),(154,86321663090740),(156,12013690932),(157,10000310324),(160,1153027620096893088),(171,695750715045193414815976235033),(175,76171476698199496264687645),(176,5111716931693436549965376409206837),(177,534838459870822613129095454760),(179,76170812957706756037189673),(180,87421443301508),(183,972878135564640392),(185,69519064501586093236822069),(187,139103590686935),(190,8523395679382683246727),(191,139100905914420),(192,968374534258720808),(194,8522832661801041584153),(195,1032507282506461867226973003829),(197,563000535318716469),(199,5699666614467128208093046320414742),(204,609121814067971090450304008232),(205,1000329907432677491013017133096),(207,74961850438322544826761318),(208,15100780697),(209,136902150971549),(218,15238051037009635106856),(219,37782695390591606166118425),(222,211027136001348743023440463666500318997117475177619484),(223,7707625166437532506185357479870492),(226,9445872512800296468656),(227,2150170653798176430888464083681311),(230,623979815212817127169307402387),(232,940906368617794316284484558893),(233,614086269680442223555658375313),(237,9445872502353861935279),(238,2150190462954831009671933895876633),(239,103366039732276),(241,1860047125753815062),(242,125909182554260),(246,144295842370696158860698959500151798046742),(249,9187505484881386831924),(251,824254949747769384),(252,97868213100596),(254,56826413324834500674486412),(262,1031443075682246804),(266,20771337624602265345149672199847059481),(267,14832746653),(268,74961444312681801295536137),(269,495449291633688638),(273,97867541938228),(275,91270472073256),(278,9335115471767049961629),(281,2535563673064042631638959589335065),(291,139103321989175),(308,109411407282228),(309,139104932773974),(310,5054700644261083422740),(311,9445746396616225054880),(313,8301741978034784763944),(315,1020159309868109682623417360406),(320,9335183005420361007156),(321,95118292983860),(323,106115557187636),(324,95118829854760),(326,90718635196456),(327,125905154768936),(328,8449315930624192716840),(331,563003285842878534),(332,125905155432500),(333,774709854475821097),(334,1026915284114505769),(338,262472607989607468980878123028),(339,9150657026126594252839),(344,100617059360808),(345,96218475716648),(346,127005338427432),(347,100616522227752),(348,127005875298344),(349,127004801294376),(350,123708011634833),(352,1108012517094187143),(354,819750800901324841),(355,1042443439870068585368710610948),(356,106115557072948),(359,76473634951686081421729844),(360,1711436585126035516),(361,7674624745370176069774),(362,193520556818511),(365,792724804889280552),(366,96768164659240),(367,3579060199205053571094),(369,63473172402020505893931246749439475756),(370,96768030212136),(373,7707625164623922361790234163109941),(374,436884902009806879),(376,846774597487591476),(377,307041168527758110209454997532),(381,10537312308),(383,1387199398966370324),(385,12282388532),(386,105015642783903),(390,563003286044237884),(393,8523368657784918974599),(395,14362001432),(396,12819341489),(398,51682885181447),(404,130302598029444),(409,56631359037502),(411,37780887443024900887068680),(412,9445746397715736567965),(415,274854727617041208801543684126),(417,1153060607593136285),(419,633901773380099974109601497140),(422,140753327480999),(425,123708011634845),(428,7969961817126437175348),(435,67102135271649454511538321),(436,11879702568),(438,4612235510913610252317),(442,11879686184),(443,139102986444974),(447,12953460776),(448,11879456808),(450,75567051060247575357587496),(453,130870721258093759498199066),(456,28412155085388391460806675),(457,12550823988),(458,103916399468596),(459,139100906020916),(463,95116883034152),(464,1860038327513047062),(465,702645114753835061),(472,1139534413735321653),(473,103914923008052),(474,139100905775156),(475,1139511322648936488),(477,1139536065151549495),(478,103365100077108),(480,8301859076023881072668),(481,15237402456538739040278),(485,1031445275443667077),(486,16979828788),(488,104465886920854),(492,3579091732647842619414),(495,8782590399549848612117861386911766),(497,9076622338665963839638),(500,1040437629076996246),(502,103365100068916),(503,1117019716550607063),(505,1153060607593136180),(512,8523395679932774604932),(518,139103590424753),(524,19949194611137382822494212),(526,12483698833),(527,549495785898360911),(528,118210654576692),(529,97868145918004),(531,76169411045731338307141684),(532,106115556941876),(533,1139531664957300788),(538,9076662876008936013876),(539,1107986125392363572),(541,66497856775239681491230772),(542,124805576818740),(546,1031448572635545640),(547,1035909834756816920),(549,972861641346555956),(556,210013230948383),(562,75566055071195379501539462),(563,126453501206544),(568,2150175598304372799328918849134612),(569,9150296682632745246745),(570,3468379737511575101460),(571,1139516820543406132),(572,139103322087612),(574,215421213909605466986906886161),(580,139103322169540),(583,8117540254073347932212),(589,9445746395516713418912),(593,968361341596360756),(594,14161658060),(595,124825354434387697194942468),(597,1153027618150424628),(599,123708011438132),(604,657605269384101928),(609,2150190460838805019495259122638869),(613,9335047911177784369204),(614,1121500773102043188),(617,163422896224259110650868023305),(622,589328980125787105439928926342),(626,4612235510914415722556),(632,15053020595190753755202),(634,9150553418602596343848),(636,2535563670948496279326200072478766),(637,8302025743846857711668),(639,7932924201697455186054),(641,7674683292164526555269),(642,1062975419294580776),(644,307041169708493862060008423452),(645,114860939934234693262360653),(646,990910128676118580),(648,9482765999846794141748),(653,1031410636598706216),(654,139101174374452),(655,127008962724045),(656,12483698728),(658,6862981519123384008744),(659,138554371768461),(667,119996218070701036592578564),(668,68916889231285581740482612),(669,9335065933273747882199),(672,77380587476217597977329704),(676,9445840957362776997928),(690,9076667382909312073768),(697,8412706208290927419524),(699,74355911599816155940028456),(700,125358822285364),(701,8744788131264694026292),(718,14362550358),(722,37782916652445147639242774),(728,139103322169477),(730,1139542110049198132),(737,20771337607270500553677534112361201693),(743,127008962699471),(760,123159664861280),(761,9224385467181551575197),(764,15369609380),(768,52896666505286962776145960),(774,1117016417613045964),(775,122113314260292952658509841),(779,58488567378209362450399145763029745695),(806,4021840609816753848364),(811,68010194789996373361197108),(818,90169886793780),(819,9445872513898734166068),(828,1031424929914322984),(835,846784538363160590171068751897),(837,5866771763054439981108),(841,130857387475110),(843,8302007697010741805108),(850,106113879220276),(853,3579091739247999762454),(855,3579060199205389131798),(857,5838921759),(858,4612109404625277739030),(860,4612235513113774637133),(865,140752589611168),(873,1013430876531531828),(886,14094753692918695297071),(888,125908712800453),(909,65894131807252909323853960),(917,136905708208321),(919,519969569536819576361047827610897152852012),(924,84672462872628),(931,876646),(936,16712122521),(937,63777589204654980603101236),(940,563009331411722288),(943,3579082717203190243353),(950,125909249073192),(954,139104932864148),(955,8052730660229118212312928069328921),(958,14362124374),(961,136904298913985),(964,120960708714548),(965,125909249327237),(967,1387141674270367780),(968,136896043286552),(969,1787965337157812228),(971,1823994134176776196),(972,1842008532686258180),(973,135802303709236),(974,100615985537171),(975,100616321081396),(976,1769972931565568044),(978,3547445),(979,14905446628856040898589),(983,1040455773166035045),(985,136900204765236),(987,3547409),(993,562985691509088278),(994,9409498498975759105277677895440727650712544288788),(997,16711868569),(998,3514649),(999,3547417),(1003,3350811),(1004,981899631557910660),(1015,252559716987521837668862312452),(1020,14352044320389790793794),(1021,1783483730447679532),(1023,1819512527466643500),(1025,14794766178158820032578),(1029,123709487816756),(1030,11252991316006586122306),(1031,14942340130748496445506),(1033,1139547610896007344),(1034,8080520668986331078804),(1036,140754468184116),(1041,3547447),(1044,193520556793885),(1053,3547457),(1058,139103322087600),(1062,123709823836356),(1063,135802303840308),(1064,139103053660364),(1065,963850593599782998),(1068,4612235510914549719069),(1070,188574633541694),(1071,3514711),(1074,7564011834922329342097),(1075,127005338173480),(1078,127008962027560),(1079,114859316620756203868667949),(1091,1031442522436575284),(1094,140754468692184),(1098,1135012671898640540),(1103,136354073264332),(1107,15301525545),(1111,1116993323170717828),(1120,1139528916379344948),(1122,15089999660526313381934),(1125,1491011),(1126,1121522211564716072),(1135,139103322169492),(1136,3579082729298489434137),(1141,548888),(1142,9076834030941080043654),(1148,4612109404625479065625),(1153,1108004270018470023),(1155,8302034751047790207121),(1164,972858893237911592),(1168,16711688375),(1169,136904230871136),(1170,1107986123714625588),(1180,1031427681042202664),(1183,125357547167876),(1185,14906410421716555046953),(1186,103364361871412),(1191,63475837256996001871011892),(1194,103366039478324),(1196,139101174235188),(1199,136904500232278),(1201,1040450275608289415),(1202,1720443784045010991),(1206,1116972981668618280),(1207,15053034108739421585474),(1209,1139547609687924788),(1214,9076816018191838306356),(1218,103366039642164),(1219,1062184593820041681650153889812),(1222,1108012517094187048),(1223,1139537705760907317),(1224,1139541562978214096),(1225,1153045214564720793),(1226,139101174472756),(1228,1134989028707237940),(1229,127008962355252),(1232,1031443624297267252),(1248,139103724937380),(1258,77379554494590914330362015),(1265,1396149423549374502),(1266,1026875694917255192),(1267,37782510945686460199002141),(1269,136349240836228),(1276,12618009843414642122777),(1282,2150158270771006118239077379776518),(1287,1387177408666705956),(1291,1720442134777831503),(1295,14020088513049668362285),(1299,1441187618913443871),(1301,8449401510561984184360),(1304,1720443783642538031),(1307,1139532766213562525),(1308,210015110283326),(1310,8449599697538193670292),(1311,3468379737509561810964),(1312,3468379737509561810952),(1316,3383639),(1317,3383607),(1319,2287643992258225815572),(1320,3416445),(1326,118211258556468),(1327,15369019444),(1328,1860053723695816759),(1331,1589822349669490710),(1332,1544786353395785750),(1334,138003475005588),(1335,9445872506202152960148),(1338,3383679),(1339,67102504287595721525436558),(1345,1153060609405583580),(1350,1860053723696054334),(1351,1139537714687459534),(1355,3137889),(1357,549490835948273695),(1362,3514721),(1365,29319919473864323361112112),(1366,120411020042388),(1368,120960775659572),(1371,210015110414398),(1373,16711876823),(1374,1031448024223162516),(1375,1720443783441031223),(1376,188023401308247),(1377,4612077867331848757265),(1378,1400655222267109407),(1380,1139531116677685405),(1381,65289742580820402420555828),(1385,125358352932996),(1386,175926222970928),(1387,12617670708),(1390,16711876791),(1392,1153060608666992819),(1394,262470492037476332793191841836),(1395,7047219239442622898201),(1396,563009333357953084),(1397,125909249400884),(1398,1855551772463710237),(1400,81922609283096),(1402,1950094376336465940),(1403,125906027847732),(1404,123709756219444),(1405,1139529467074683028),(1406,138546787024920),(1407,2251609938311388875172779078991902),(1408,8043496574799511093288),(1409,3416373),(1410,4095636594410358448172),(1411,125908243038405),(1412,589422230777055086124487090599910554640404),(1417,2150175607069490846926199471661060),(1418,1013396238090027144),(1419,16980582625),(1421,210013231210558),(1429,1860038328989499414),(1432,4612122915424361177113),(1438,4612122896731656658969),(1440,175926223011895),(1442,292766964819337236),(1444,208915598639164),(1445,103366039601204),(1447,4612122897831369629721),(1450,226503757905980),(1453,563000535318773820),(1460,1860096054021251154),(1463,3137879),(1464,126458199195689),(1466,3449161),(1469,1153060608666992797),(1471,136903559659561),(1472,136904298913945),(1476,1157563659410440256),(1481,842263300809064500),(1483,423386195674996755),(1485,139103322169532),(1486,3925075450783760369066426662858031348259635206),(1489,135800693096500),(1494,3579091739246523301948),(1496,4612235510912603635741),(1497,11806479192864413949969),(1499,4612235510914550038588),(1502,391851654179627039),(1503,4612235516959917588540),(1505,67299307004308901388319978416165470252),(1507,28412966809694825110355993),(1511,436899747228794902),(1512,153941761531912),(1513,1540287703248265241),(1514,9445602263833278390417),(1519,9445868003702573760684),(1528,153941761531924),(1530,963870386418819095),(1532,3210003715043230949396),(1533,125907236134964),(1534,2398346971949840908296),(1535,4612077861835095908377),(1539,14610298737421724516418),(1540,7637807818416556556438),(1542,136350045757495),(1546,16980582646),(1548,104465886683271),(1555,9076870067985174937806),(1557,115465033783040500491018265),(1558,8117414157133750182035),(1559,7674633752569565028488),(1560,563000535318757431),(1562,3449113),(1565,11437274089914821238809),(1566,140754200477921),(1567,819741999438700567),(1568,117661570228358),(1569,122414069709916001290829830),(1571,16712122593),(1572,15385147558008749203476),(1574,2040023),(1577,3579091736498750930966),(1578,153934379556886),(1582,138555176222816),(1585,963857191877664901),(1586,8523409190731657134287),(1587,9076811514592278274246),(1588,1117010917370028164),(1590,74357461270451130555687062),(1596,9445746397715736682656),(1599,549492487027695647),(1600,16711950552),(1608,1108009218291196054),(1614,106115154288692),(1623,4612100397426224365599),(1626,1108016912255041711),(1637,4501397412237050896409),(1639,549495783079452719),(1643,1139534415280095380),(1647,1108012517295775942),(1650,7969817686545936883860),(1652,9298194926832661831741),(1657,17181909175),(1660,9076766473643772076103),(1662,14647012062339038109700),(1663,1010196854899879905402200621122),(1665,8080642276071874658451),(1668,563003286044246078),(1670,1396149973036507155),(1671,1261038134314082312),(1673,1139535514053419196),(1674,725166955476254736),(1676,1117015317564457119),(1679,1720545485649223727),(1682,208924121587772),(1686,1117010915759415428),(1688,210013029539887),(1692,1396146124343336982),(1694,119696643127111072944242717),(1698,210013029621815),(1704,175930249584699),(1705,19949194611138482535448580),(1706,108312969494662),(1716,68916446482411162749247630),(1719,1720442134375030846),(1721,37782510923156366763040785),(1722,7637744768021773295756),(1725,4095636594410358423596),(1731,9445602263833748308127),(1732,1116978477883990077),(1733,16644866089),(1734,74961592143371466979074180),(1735,549499632041295927),(1736,549490835948290108),(1742,3579060199205053530137),(1744,188022595969046),(1745,9445602264933595340945),(1751,1026939476390346884),(1755,16980582615),(1761,563003285909987388),(1765,8412697201091672653972),(1766,14942340134597927993410),(1767,14610298741271156064322),(1770,1585335794821480477),(1773,16712122561),(1777,193520556818509),(1780,1035953271506206761),(1782,549499634189058140),(1789,130307430326404),(1796,1441220604597739537),(1800,16711876801),(1801,193520556818449),(1802,139104932864215),(1805,1139534415279980692),(1806,1153060609606852828),(1812,9224480048822248685746),(1815,3800466176181140906009),(1817,563003286043926557),(1822,563003285909807135),(1827,563003284097769503),(1828,37782510954696409709248534),(1830,120960977502356),(1831,77380587534779238755827844),(1834,129757876101284),(1835,4612235510914549817373),(1837,129757876101316),(1844,549492487162134590),(1848,15237433991081509568534),(1850,1720443784515035223),(1853,126459139588160),(1855,563003285842878486),(1862,120960776290437),(1863,4612122897829893193750),(1868,7563957791726800871560),(1874,1711436584052072477),(1876,118209782268051),(1879,15053034108739421659202),(1880,1153060609606557853),(1883,1139548160517439645),(1886,17181909145),(1890,9076811514592278274183),(1893,1062976519612522641),(1898,16711950489),(1901,2040033),(1907,74357461301979076927676551),(1908,16711950551),(1909,139103590695076),(1910,4058720593213074628633),(1915,153933305790481),(1916,3800466176181140906025),(1917,188022998622275),(1918,14093875475599671697463),(1919,14563328024),(1920,1139529467074683033),(1923,1153060607593439420),(1924,3579091736498079449097),(1927,1441220604597878813),(1938,11437373174605322559513),(1940,9076798003793396162695),(1942,495449291633590334),(1946,16711606425),(1952,972885831676248197),(1954,1002769214664167623753611198530),(1955,31133049881308641494245398),(1959,562997786539687967),(1962,16711688345),(1966,139103321718937),(1968,1040435979809603750),(1969,136903760986136),(1970,136905774383158),(1980,15237433991081979469849),(1985,436900842579345425),(1988,8412706204991989383300),(1990,175926222905385),(1991,1153060609539743969),(1993,9335079445721628950732),(1999,126456051449897),(2004,3210012722241009295368),(2006,1108016365720846471),(2007,74357719596934551949320338),(2025,71939609054679745840750600),(2026,2251609936497299083896645445173292),(2027,990910675546087557),(2028,15089828501747556081668),(2031,1860043277261791294),(2036,1819512527936544812),(2038,1031445275443699845),(2045,869283245211238428),(2046,1720442135247331383),(2050,1720513058646966366),(2060,1013428677173059744),(2062,176478126530639),(2064,11806335077677747380245),(2067,855784545655709831),(2068,3210003715043230982169),(2071,972865490711117847),(2075,14905446628856040955950),(2083,28412966764657727445843988),(2088,3210026233039891406856),(2089,9445746397716004708497),(2096,9445746396066468855967),(2097,8080394567646874599564),(2098,8264965591174996852832),(2102,105015575683230),(2107,1116993323573371012),(2108,123708212748441),(2114,136349105725449),(2116,1108012517094187174),(2117,1117016417478754461),(2118,1117016417612955807),(2121,9445795929614452129967),(2122,1116984526607818884),(2123,1139548160047980764),(2143,1153045214162165920),(2144,2398355985746165399560),(2145,119696643127111071736283165),(2151,711652309847171095),(2152,1139536614907412644),(2156,53198602834803988945272968),(2163,1139547607807819828),(2170,1139547610292175065),(2172,16980582553),(2173,16644882473),(2175,1153060606586519697),(2176,1076427387661172828),(2178,9445872497405791338684),(2183,423374103127711782),(2185,127001042673703),(2186,7748182557097831983063236356874284),(2188,126458870366249),(2193,9445746396616225054879),(2196,512560070679870683213390626860),(2204,125354526957592),(2205,126459139260440),(2206,126454038077464),(2208,153933305774097),(2212,126459138850857),(2216,633899657759821052573258219695),(2222,124807321936022),(2225,140754199961753),(2235,1035951066040688711),(2236,14942159951025246642182),(2239,8301967182756440096913),(2242,391851652568784904),(2245,193520556679197),(2250,1441187617906696221),(2255,1365185175439622160390),(2256,15089733919008555704326),(2260,2150098845719558013830939430526982),(2266,46525129951315658936051423037645537286),(2269,17249050688),(2271,3579060199205053571097),(2274,122113314174702019548659741),(2275,123709488029855),(2280,8302021240248908120223),(2284,53332153065494),(2289,136354543149262),(2296,591804858507077240831853338764),(2297,9076770979995400216723),(2303,193522435891277),(2309,139105000005857),(2320,4612163435725708501021),(2321,138553901154405),(2322,138553902006396),(2326,1787965337627672585),(2328,860291444891828382),(2329,563000535318519837),(2339,4612122915424159850521),(2340,1040453574143295641),(2343,7895909108658213396501),(2347,138553901154345),(2361,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2675589 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c49d847d11ad 0x7400289fb0482 0x186023802b140e 0x273c0308f5d02bd) (w 0x7450e891d0062 0x26ec0d0802b140e 0xc600e802b140e 0xac50385b90039)) (q (w 0x20687d804680c3 0xc7c1938e550ae5 0x3f5c25288af07d2 0x5bc80c826f0cc6) (w 0xc412c87850282 0x2160158a07003a 0x478c2a18cdf1b15 0x1e1439280471326))) (q (q (w 0xac503801d0062 0xb8a042c061010a 0x283c183864d08a6 0xf2c72a82790536) (w 0x28442ed85e10bd2 0x2c0c52886a11692 0x20c441986b714ea 0x273c1b08bb30eb2)) (q (w 0x744f488d7010a 0x1cdc20a8061008e 0x27ec015898f144a 0x147c6c54085800a) (w 0x24ec8e881d30133 0x273c2b184151e9e 0x263c5128031057a 0x18400289fb008e)))) (q (q (q (w 0x2474040808504ae 0x18600e802b140e 0x6cc376838b1af5 0x20ec53a8ab7060e) (w 0x228422183050456 0x18ec8bf80c71156 0x176c8f18b490a56 0x3d3c49d816b00c2)) (q (w 0x21412b82bd139e 0x263c51284150e6e 0x144fd80810cfa 0xc40158a07003a) (w 0x4a42c34061923a 0x13f401f83c100a2 0x41e42dc824d03b2 0x22c58a403f825a))) (q (q (w 0x1912028c16b0f3a 0x4b401f8051155a 0x18401885b9120e 0x281c2b18005003a) (w 0xb4c1b3403f8056 0x24ec0b5908d018e 0x176c301908b195e 0x5842ac87d880a3)) (q (w 0x41e4096803b0cb6 0x3d7401883530b72 0xac5038061049a 0x235c561893b003a) (w 0x9347ae8a2513f6 0x1841a989cf000a 0x740158a07008e 0x264040403b8062))))) (q (q (q (q (w 0x2b0c49d908d0c6a 0x9347ae8a2513f6 0x1841a989cf000a 0x281c023801d0062) (w 0xea023c8d70056 0x281c03080470bfe 0x14401f803b8056 0x10244fd803b0ac6)) (q (w 0x141268f5d144a 0x281c0308353139e 0x7600e80310056 0xc3c881511369) (w 0x38421780528057 0x2ffc50d403181ea 0x9f403b403b91ea 0x23f47aa89d0807f))) (q (q (w 0x23cc7aa89c6808f 0x191c58b8c5c80a3 0x1de13589fc80c3 0x18e11a816300c5) (w 0x2902040c23519c9 0x5ec07840859e12 0x24dc2dd80628117 0x76400188f5088e)) (q (w 0x18e09680628133 0x28e4958f5511b9 0x2442028c69b00a1 0x2d3c59e89310346) (w 0x1c844f889af0712 0x1e04708872d0b6e 0x7400280771386 0x2d142f38048814f)))) (q (q (q (w 0x27dc4e9924f1222 0x62400e80770812 0x178c0c54049800a 0x187c20f40ab8466) (w 0xa45f8819a8167 0x178c2ee880f0f8a 0x1cdc05980ab0812 0x18542aa8b088053)) (q (w 0x2edc27288ab1066 0x10240148b491892 0x20d2014c7370166 0x2de2ab860f058e) (w 0x23405090631601 0x2dc4678237017f 0x4684916804510a6 0x1fe42788c07107e))) (q (q (w 0x178c2ee84c3101e 0x24c4024879d0812 0x42439b80b31c8e 0x1c84014810d022a) (w 0x1dc05380ab135e 0x27dc00e800313ea 0x66a022c00513a6 0x301c407922d17a2)) (q (w 0x139407986150aaa 0x4340228b5b176e 0xc4fa80b30052 0x26bc39087370812) (w 0x27dc03b80a70156 0xa600e800513a6 0x113c0c388330901 0x30f43858721135e)))))) (q (q (q (q (q (w 0xa44f8877f0b6e 0x7403b84090e6e 0x745bf8005014e 0x3ac448b4029800a) (w 0x3d943b99029008b 0x9c50d89c90e0e 0x9e014801d0006 0x11d2024c15101d5)) (q (w 0x29e01488d10c36 0xa843d282ff05b5 0x186c4fc8bc710c2 0xc612180308157) (w 0x2ac62e89c51266 0x1b403f80a70702 0x131400e8bbd0092 0x231a024c029004e))) (q (q (w 0x411c5fa803101f6 0x26f44d889a90c36 0x1260248029000a 0x244c03f861b1481) (w 0x1fc05640a79176 0x27144e588c90c36 0x3ac449e40ab8052 0x2ac6ed81a30e0e)) (q (w 0x7467988cb014e 0x13145de81510226 0xc448f40a78052 0x38744e340318346) (w 0x1b543b4869b0e6a 0xa8445a844306aa 0x2f1c42f8a69018a 0x186c4fc80d70c16)))) (q (q (q (w 0xc44e289d11216 0xa40a884c5003a 0x10c45ea40318702 0xc449e88ff1256) (w 0x13145de80a70702 0xc608981090052 0x242460a87071d61 0x44c01889bd1352)) (q (w 0x9c00e8cf30092 0x1263b98b88804f 0xc4da802b149d 0x2ae0a88a4e814f) (w 0x28fc364805317e9 0x26f44d8861b0ec2 0x1405384c50156 0x110c00e80290092))) (q (q (w 0x1160228a1a814f 0xc44de8eb11211 0x1c1c0538113008a 0xc1bf8ddb092e) (w 0x12401383f919e6 0xc423a4027803a 0x27244d4861b098a 0xa40018027138a)) (q (w 0x9e00e804919e6 0x29240f186871ce1 0x18401340318c36 0x6c49b4027803a) (w 0x7400181b70076 0x6e01487490312 0x127c24b8ae71ff5 0x349201dc3f9082a))))) (q (q (q (q (w 0x1d2401880551142 0x68c489404582a2 0x2fe408980451266 0x6c2628bbd0076) (w 0xdfc67988cb0052 0x178c502401b803a 0xc748ec8a3f1cfe 0x68c4948c3f00d2)) (q (w 0x186c26288591212 0x6c4d889b5136e 0xa439b800306fe 0x6e00e8cf31196) (w 0x204441188b50049 0x218442d885f0f8e 0x333c0a889f90062 0x26a430d84c5004b))) (q (q (w 0x6c4e289c91396 0x232c01487370006 0x6e013801d19e6 0x9639b861b0049) (w 0xb94058819907c5 0x23425c403b8702 0x2fc078403b8076 0x232468a803b02f6)) (q (w 0xea022c90b0f3a 0x11468a81370116 0x116485879d1192 0x110c1c2915d0ed9) (w 0x29d47ef9005138e 0x314c438813f0d36 0x131430d85571c26 0x185a02ac0031392)))) (q (q (q (w 0x28c422c86d503a2 0x294443888b51cea 0x292442f85510aaa 0x52c5e98c5310b6) (w 0x232402283811256 0x944d4872100aa 0x272c4df8005098a 0x216400e80031392)) (q (w 0x2714014861b0e6e 0x9c00e801b0f02 0x137200dc01d1db6 0x31404386e30aba) (w 0x28dc1a18b010022 0x3174305838121fe 0x244c49988d10c22 0x2f4c77b859900e6))) (q (q (w 0x54400284c51e8e 0x30ac0018a010f9a 0x208442f8823116e 0x7400d80291e4a) (w 0x1fc58088d8804b 0x76c4d9402780da 0x182c1a183690d36 0x26d446581dd1212)) (q (w 0x7400d89b70006 0x944de80291362 0x232c30d80b8808b 0x26dc00189b50052) (w 0x11400d8409003a 0xeea012c0251362 0x11600e80051f1e 0x3c9439b81871039))))))) (q (q (q (q (q (q (w 0x16dc61e870b0812 0x317400d8029003a 0x94323801d008a 0x15658b801c808b) (w 0x8ec2f991230935 0x55c8a040618bfe 0x19641228611118e 0x46d2034c1130cc6)) (q (w 0x114c22487c915ea 0x2d245ad8c491156 0x1192053c1130812 0xe8c2af80110c6a) (w 0x176c2c3912300d2 0x3d1c0a2814f014e 0x26dc4658189098a 0x3d3c49480611212))) (q (q (w 0x317400189b50812 0x6c014864700aa 0x16dc61e87070e16 0x33cc0128045003a) (w 0x46fc62e4025803a 0x1cc4da4045937a 0x943b980450006 0x15600e80290036)) (q (w 0x26dc4d884c50429 0x1dfc02288cb00e6 0x7401480250ee6 0xea022c0550036) (w 0x236449e82370f3a 0x28fc07d805d027e 0x247c30d89ed1442 0x9c2e085088077)))) (q (q (q (w 0x476405686ab18a6 0x131430d89ed1442 0x2dbc5604027923e 0x40dc2428b9d1a62) (w 0xccc077883110e2 0x1e5c09f819b1fbe 0x186c18e810d022a 0x15a439e8cca80ab)) (q (w 0x314c0138509127a 0xec02a91d90d56 0x27b430d84c503ba 0x1462e8a1b1442) (w 0x1dfc3b9801b0006 0x1143908029004a 0x7c1c24027803a 0x66c1ea87970e26))) (q (q (w 0x110c0f6813f028a 0x37c186831d0bc6 0x2854500861b1b86 0x1024390800313be) (w 0x29d477d91148077 0x13c40883071492 0xe1c1cd82b10752 0x28fc09f83d507a2)) (q (w 0x131404240558c36 0xdc172405d8c36 0x162c290804f0512 0x1c641cd82b1070a) (w 0x4fc1ea83d10e26 0x110c02a810900ba 0xa5c06f85db0bc6 0x1024390861b1b86))))) (q (q (q (q (w 0x9c01d84c50e6e 0x6c012877f008a 0x3e201bc029003a 0x15651f81910c56) (w 0x1b411b81611601 0x3e477b819511a2 0x24cc23d86110c56 0x4247a389131e9e)) (q (w 0x13144eb8a0300aa 0xa444ff405d8812 0x29444688a1f20ca 0x1b403f87fb0336) (w 0x11243c9879710b6 0xc742cc8a4108a6 0x454086805d01de 0x1cdc7a3891300aa))) (q (q (w 0x24cc50189d7098a 0x2d6a02ac4091e9e 0x301c0cd8bbf0a26 0x65c03c922d0f2e) (w 0x1cdc312862b01f2 0x66c8bc80d280bb 0x17407784530892 0x3abc5ad405d8812)) (q (w 0x1e5c0cd80ef177e 0x53c02e81152342 0x280c02a813f028a 0x1dcc01d803713ae) (w 0x1c8401480250efe 0x6c204801d008a 0x3c200dc0270e6e 0x129c3e34025803e)))) (q (q (q (w 0xac1528c55022a 0x740018a15136a 0xa430d88cb0036 0xde34f801a804f) (w 0xec44da4027804e 0x740018a011392 0xce201dc01b0d3e 0x245c2db90bf13aa)) (q (w 0x6dc19b8ffb126e 0x26d4015877f0712 0x495c0418a011392 0xc01480270076) (w 0x42013c01b003a 0x42fc83089d518f2 0x1a7c013402b8b6e 0x46fc7cf40278036))) (q (q (w 0x280458b81668077 0xa400d80270076 0x6c34f801d0006 0x1c846ed89c8804f) (w 0xee00e8003004e 0x44c203806f0205 0xbd40679148808b 0x245c3b9860b0686)) (q (w 0x277c50a803b008a 0x7400180290036 0x1e5c80e8942808b 0x7b47ec814509e2) (w 0x10242f185dd007e 0xc740228a1b012a 0x28544ef801b0c36 0xec014801d0006)))))) (q (q (q (q (q (w 0xa611d802a8037 0xc00d8c471401 0x6e00e80270e42 0x182c5bd8439019d) (w 0x9e360801d0ee6 0x4200dc0370035 0x47c437a402b8ac2 0xbd41bd86c5014a)) (q (w 0xa63bf8028806f 0x2644da807b122d 0x28543c888f51e6a 0x6c18b88eb0006) (w 0x1cca01dc01d000a 0xfe396870921ea 0x236c01f8e33008d 0x1ccc2dd88e90346))) (q (q (w 0x6c18b861b003a 0x38cc4854045800a 0x12447485bb00c6 0xc5c30d801d0f02) (w 0x142023c0050036 0xec00e8047008a 0x1e3a022c01b0412 0x11e1c483a9233e)) (q (w 0xd0c1b481db2271 0x7475e88db0c16 0x102402340498036 0x56c408804911fa) (w 0xb7c03d8fdf02aa 0x33cc473861b089e 0x744758ebd11ee 0xc5c02282090076)))) (q (q (q (w 0x247a024c0050036 0x16ec4de806300f6 0x23ac47e80ff1442 0x1dcc002801b062e) (w 0x20440234051803a 0xb7c7ef815502b6 0x186c01e8409089e 0x1400d8317098a)) (q (w 0x24242dd8062808f 0x186c01e804711ce 0x6c18b84c5003a 0x1140248051000a) (w 0x9202ac2090076 0xebc1c6811902f6 0xc4443787bb0336 0xbac5728803101e))) (q (q (w 0x285c3768a390bba 0x22d45a4874d0a16 0x20ec3d28a5110e2 0x218442d8a4910be) (w 0x74390840911d6 0x1400d83170c36 0x3d140cd40258e6e 0x4fc0778dc30166)) (q (w 0x186c2628ac10b32 0x1a6c012405d8e6e 0xf446d879d00ba 0x1c8479a88f70c36) (w 0x124028840900aa 0xec262801d11d6 0x6c18b80450412 0x33cc4734025800a))))) (q (q (q (q (w 0x3cd4474403b9d7a 0x2ef401d87811352 0xc5c3c880a3098a 0x11600e80050036) (w 0x24dc79a86b31369 0xb7a024c00311ea 0xc5c75e803b219e 0xee00e80050036)) (q (w 0x14646e8e4711f9 0x15649e86b31379 0x15472380471251 0xec3b980511e6a) (w 0x74002801b062e 0x94022801d0092 0x96002801b062e 0x6c00e869f0f21))) (q (q (w 0x110c42e403b804a 0x74001913c808b 0x37ea023c01b004a 0x6a4537858d1fae) (w 0x111c013860b046a 0xb7c03d813f122e 0x23ac3b99163136a 0x6c18b803b004a)) (q (w 0x285402385bb000a 0x202013c01d0006 0x286c7198917088e 0x94001802702ce) (w 0x6c18b861b0076 0x7402385bb000a 0x3c1a013c0250d3e 0xfe457d87730c16)))) (q (q (q (w 0x391c176812d1436 0x23d449b81730b76 0x1a7c00d801d0006 0x9601d8025004e) (w 0x488462e920b0775 0x2ef446e802911b6 0x1314383872111ce 0x23d447b88e9187a)) (q (w 0xc5c0018ed51c22 0x6c00c85b70efe 0x16012801d000a 0x6e1df88cb130d) (w 0x20a46e682d5101d 0x173c547401da316 0x9e3038850804b 0x335a01dc5e319fd))) (q (q (w 0x42023ce1b160e 0x3baa024c81510ca 0x146002828f087a 0xa3c48c8ba30029) (w 0x221c2b685af0266 0x47cc0784015800a 0x156391831309a2 0x15450c869f0029)) (q (w 0x15b43c48027110e 0x36c00287cb0b5e 0xed475b405d800a 0xed42bd4061800a) (w 0x2332031c00500c2 0x4cc0284069800a 0x1b847d74051800a 0x8b411a843b0e0e)))))))) (q (q (q (q (q (q (q (w 0x14030860b076a 0x35ec41d8f8c80df 0x14ac20583fd10fa 0x9c5d6821b0c96) (w 0x1bfc5b440738bb6 0x36443708831054e 0xfe40bf8b41221e 0x1e6002844f0c36)) (q (w 0x177c20583fd2251 0x364444f804f0bca 0x1cd43a087431cd2 0x247403980790eca) (w 0x270472d84b700de 0x286449d86691336 0x1b0430d818911d6 0x3be43a386b3089e))) (q (q (w 0x43ea037c00500a2 0x1bc4dd80050026 0x1462ce805121f2 0x18c4dd80cb1819) (w 0x29b41e5848f09f6 0x1dd40238e1b19ae 0x1442f885b90bfa 0x11e002859d0266)) (q (w 0x17402390e7139d 0x11e002806501b6 0x13c028c00512f9 0x173c4c684450de2) (w 0x1439186691336 0x266433280f080bb 0x297c16e82e500b6 0x18e002828f06fe)))) (q (q (q (w 0xbc2037c77b0a81 0x1ce00287650b06 0xda415980871455 0x49c0784079800a) (w 0xc0c0c0867915ee 0xb3c012407b800a 0x9600286c10e46 0x1fe3058a6d00c1)) (q (w 0x2892037c00500dd 0x3bfc55d4081989a 0x2162c7804711f6 0x2c6c8c58537180d) (w 0x44453a8c35154a 0x20c441a88390216 0x24741fc848108e2 0x1c5c199806100e6))) (q (q (w 0x14147758a190e1e 0x273c22786c100ba 0x1ec465828f143a 0x1ec62689bb000a) (w 0x1ba030c081010a 0x2040308005051e 0x1840bb8a0680c3 0x43ea030c081189a)) (q (w 0x36dc0308081004a 0x1c8c63640258102 0xda429289ea80c3 0x2bdc0bf8397024e) (w 0x26ec18189390cf2 0x1be002828f1c5e 0xa3c03789c11431 0xa3c868406f800a))))) (q (q (q (q (w 0x1bc50385fd000a 0x944fd804711f6 0x1fa037c9cf144a 0x3642039c00505f6) (w 0x1fec8d48fe90e7e 0x46547c681971886 0x34f443e883b0f9e 0x186c18e8777172e)) (q (w 0x247404189e9143a 0x191c2df86c100e6 0x944fd804711f6 0x1be03789cf144a) (w 0x1bc42ac86e31321 0xfcc3888741068e 0x17f43608779212e 0x14512806f140e))) (q (q (w 0x46ec20681c480df 0x4942df847b0d82 0x940238a2500de 0x15dc15b899880df) (w 0x1c8418189390cf2 0x286a039c005051e 0x3174001807b9c5e 0x1fc03189d080ff)) (q (w 0x9403b8073137a 0x96037804711fa 0xf8c023c58117f5 0x94001925680c7) (w 0x1dcc01f402580de 0x3152012c02500de 0x1734794403f81c6 0x2e8c08f801101e2)))) (q (q (q (w 0x542d78789110e 0x2974002828f0266 0x96c3004015800a 0x297c16e806b05ca) (w 0x1741bf87850d86 0x560028015051e 0x1428d8aeb087d 0x10f41de82230726)) (q (w 0xa3c01287490266 0x23ea037c8fb000a 0x14037807380ca 0x40402a86f080df) (w 0x16bc2b6831301e2 0x43ec00288870842 0x1a2a03bc06f0b3a 0x1409980e7000a))) (q (q (w 0x4fc5528dd5123a 0x1ad445a893b11ae 0x186c2278efd1ae6 0x1fe4e780250d66) (w 0x1b4c247870b1f59 0x19a42dc85ff1fda 0x4140124081800a 0x904846865b0bb6)) (q (w 0x24742078f4f1276 0x1a7c50c86df0102 0x2be400880250ab2 0x342dc8133157a) (w 0x1dc4e7800500fe 0x340a006c8fb00de 0x10a4024406f8272 0x1cc0064077800a)))))) (q (q (q (q (q (w 0xa643c5400d800a 0x2340214073800a 0x13c03c80f10976 0x128c5c98237006e) (w 0xde002828f05f6 0x13e2021c0050d49 0x1e658d848123fe 0x1d41ad87a10179)) (q (w 0x1edc56a8d511c12 0x1a047fe40759076 0x1d442488b709d2 0x155c8a08d53005a) (w 0x24ec01b88d7210a 0xefc4658149029a 0x286439b80b3143a 0x2474006802500ba))) (q (q (w 0xdc239402d800a 0x174006908509ce 0x340168194806f 0x1e2016c91d006e) (w 0x29d441c887d12ca 0x2cc3e387cd0f9e 0x2ec401640378e6e 0x11ec2278787006e)) (q (w 0x28741df88cb0e92 0x9439b805d1432 0x29dc049402d940e 0x3c1a58d2d1a32) (w 0xb9403382fd08d6 0xdfc03582dd14be 0x9401689cf0086 0x345038189077e)))) (q (q (q (w 0x1402e828f0bf2 0xb65628c3a801f 0x1b484283811455 0x170c1684037800a) (w 0x324438486750d6e 0x232c012813f0292 0xba03ac647077e 0x12cc0848311062a)) (q (w 0x161c3978799006e 0x25bc15082ab109a 0xf1c2ed85e10bd2 0x343403a8c310b4a) (w 0x20dc5258a7514a2 0x1b5c36c88311066 0x113c6c784811b22 0x2874465866d0e6e))) (q (q (w 0x17e430685ab0ada 0x273c207800d051e 0x247401283bf002a 0x17450c800f1016) (w 0x92007c00513f6 0x281c006800f1662 0x260028008802b 0x297c172909505b9)) (q (w 0x14147800906fe 0x5600a802f939e 0x6541fc88150431 0x8ec41887c70902) (w 0x1acc227893b0786 0xde00282fb02a2 0x362402ec3c316a9 0x131401bc151006e))))) (q (q (q (q (w 0x113c006800f004a 0x1c3434a4075802a 0x27ac17d82bb05e2 0xfe420783ed123a) (w 0x54401b85a5097e 0x395443686b7000a 0x113c03a8a190cd2 0x34007828f004a)) (q (w 0x3e0178005002a 0x72402782c101e1 0x85c51e820100a2 0x1cc4cd82fb0852) (w 0x1439185cf0cd2 0x27ac3388008802b 0x1b848448fad069a 0x297c0288e4d009e))) (q (q (w 0x1c8c4cd83ef042e 0x1a7c50c86690b9e 0xbec01287490f0e 0x14007847b1016) (w 0x5243118f82805f 0x8e4127893b11ae 0x273c34f8a19002a 0x202c503800f005e)) (q (w 0x56002800d123a 0x3c2017c69f001d 0x3b9c2d4826900de 0xfbc039863d1a5a) (w 0x1439186690ada 0x940ec83bf00ce 0x27ec0178a19002a 0x3b141348c66802b)))) (q (q (q (w 0x31948f1819f0b0e 0x16ac0178a190e46 0x27ec2b68015140e 0x13543494015800a) (w 0x1c6a017c09700b6 0x3e0c46b83830aba 0x1acc30d89cf1276 0xbc01bc1511662)) (q (w 0x19a401286df00e6 0x44007869f1432 0x191c2df820d155a 0x340c480150b1e) (w 0x2982028c00505f6 0x6547e987c70daa 0x3b2a037c44f02a2 0x2e8c2c581f90ce2))) (q (q (w 0x1417d870b0e1a 0x1a4461782c480eb 0xbe6138fad005e 0x1b8436f80a90091) (w 0x235c2b18075005e 0x113c49d807d0476 0x20c0c483bf20a2 0x1cc2ff82fb02a2)) (q (w 0x144503858f0cd2 0x3400a869f1432 0x42017c005001e 0x414c37d85d50dbe) (w 0x81c05783830ac6 0x1e1421482530cae 0x266c039802f139e 0x3c34f8a190cd2))))))) (q (q (q (q (q (q (w 0x14450381e50bfe 0x1ba017c00505f6 0x179c0c240518e6e 0x1bc2578a0680df) (w 0x1444e786b31276 0x1a7c50c802f123a 0x340078083002a 0x3ea2006c005004a)) (q (w 0x16c078400f88ba 0x5617282dd14be 0xb7411383191831 0x2bdc078802f856e) (w 0xc0c14789390012 0xdfc00a4051800a 0x56002828f0012 0x2457b802f13d5))) (q (q (w 0x26ec181828f1272 0x2a6a017c005001a 0x6f4462405b8c46 0x177401d83ff0fae) (w 0x115463f805b0bc6 0xba01dc7370c46 0x26ec0098a190d3e 0x24ea006c005001a)) (q (w 0x4e00284af230a 0x32017cabb0019 0xbc18b405b989a 0x1aa017c00d1ec6) (w 0x19d417d88950dde 0x213c39987091746 0x943a4828f0e62 0x1ae002800d0006)))) (q (q (q (w 0x11ec0358b7f0019 0x1bbc292406f80b6 0x88c39686750726 0x43040848ba3087a) (w 0x34348ff8dcf245a 0x20c441c8a4b154a 0x1cdc2278d910902 0x297c078802513ee)) (q (w 0x14147800d0012 0x232c14789a107f2 0x1bc2db89f1135e 0x14017805b001a) (w 0xc02d89f50d3e 0x544e1402f801a 0x272202dc00d189a 0x1c7c395806f8d3e))) (q (q (w 0x16c00680030b5a 0xc02d8b71005e 0x1492017c02f001a 0x1ccc4278491050e) (w 0x26a02dc0050e62 0xa3c4d083f9089e 0x64034800311ea 0x1400685b70b1e)) (q (w 0x1ac034802f11ce 0x172039c00d08f6 0x54422786af22ee 0xe541b4852480bb) (w 0x17203ac0050152 0x1cc1fc802f0006 0x1ac14789a10b6e 0x176002800d08f6))))) (q (q (q (q (w 0x186c01e80751211 0x1744da89b1098a 0x268452f85b701e2 0x94147806b0012) (w 0x11ec0068003005e 0x40bc35a405d800a 0x3be447a88d50492 0x35cc227800305f6)) (q (w 0x2d02039c0050c36 0x20ec0398ef919d2 0xc3a48efd116e 0x1cc640801880e7) (w 0xa449b40798b1e 0xc34f8a010d66 0x3402e8079248e 0xa6227802f004a))) (q (q (w 0x1f0c29a835d1609 0x20c6c78bfd0d6a 0x544014869f19d2 0xc017874900f2) (w 0x113c012873700ba 0x3be400c4029801a 0x446203cc58f11ea 0x16ec2db8079248e)) (q (w 0x3400180250052 0xa6227805d005e 0xa402e80031f3d 0x544744029801a) (w 0x1e4434f800d00d2 0x242a02ec00d0052 0x186c03a803115da 0x272403580f11342)))) (q (q (q (w 0xa3c00a800914be 0x5440148003004a 0x14006802f00ba 0x24dc25588d48063) (w 0x1e0430d86b31f06 0xc018869f1392 0x1740a88029001a 0x1aa017c005005e)) (q (w 0xa3c00480f100b6 0x26002800d14be 0x5400485b71389 0x3b6c5004009801a) (w 0x3400180090d3e 0x52004c029005e 0x26a400189b50d3e 0x260148009001a))) (q (q (w 0xbec3ce808b0869 0xf401d88db11ba 0x131439b861b0166 0x23ac7b188f711ea) (w 0x2bdc79a8003004a 0x2b7439089210606 0x560028009001a 0xa6004869f00a1)) (q (w 0x31541ec8555031d 0x24da017c61b1cfe 0x52c21b843500c6 0xa44ef802f027e) (w 0xc012801516e2 0x2b743908c4d1242 0x14004800d00a2 0xc490805100de)))))) (q (q (q (q (q (w 0xc1200ac00d0012 0x41942668435008e 0x20c26291851266 0x31344f880191402) (w 0xc4908c4715ba 0x341818af70e42 0x1400a800900a2 0x362f386aa8013)) (q (w 0x1447780651385 0x6600281de802b 0xa0a012c0050445 0x145a54029800a) (w 0xc60028286805f 0xbc201dc0050591 0x141de4047800a 0x16e00282fa80a3))) (q (q (w 0x4ea02ec005024d 0x1408d4063800a 0x1ae002830280d3 0xe5a037c0050725) (w 0x141d94075800a 0x1fe002899480fb 0x2a2040c0050769 0x1405a4083800a)) (q (w 0x2360028420810b 0x109a049c0050845 0x140bf4095800a 0x26600284a2812f) (w 0x14e204dc0050a19 0x142bc40a3800a 0x2a600282f2814f 0x16d2055c0050831)))) (q (q (q (w 0x140fc40ad800a 0x2c60028954815f 0x1ce2059c0050ccd 0x143c440b5800a) (w 0x2e6002879a816f 0x1eca05ec0050f3d 0x1440c40bf800a 0x32e00290e68193)) (q (w 0x2492067c0050501 0x144b940d1800a 0x35e00283f281a7 0xf3206cc0051015) (w 0x144c240db800a 0x37e00281f281bb 0x253a070c0051595 0x1456b40e3800a))) (q (q (w 0x3ae002843481cf 0x2302076c00515e1 0x1422540ef800a 0x3d6002835881e7) (w 0x256207cc00515f9 0x1428e40fb800a 0x406002842a81ff 0x3272081c0050ea5)) (q (w 0x140914105800a 0x436002812a820f 0x2ac2087c0050265 0x142144113800a) (w 0x45e0028134822b 0x132a08cc005095d 0x14032411b800a 0x47e002894480cb))))) (q (q (q (q (w 0xa32090c00508ed 0x1407b4123800a 0x49e002812e81ef 0xeda094c0050d2d) (w 0x141cf412b800a 0x33600280cc825b 0x1522097c0050a49 0x140c04131800a)) (q (w 0x4d600285648267 0x144209bc00513c9 0x45c0784005800a 0x4e608a802e822f) (w 0x23a209dc06f009d 0x286209ec8fb0f06 0x6aa0a0c9c90f06 0x434126812909ea))) (q (q (w 0x1574015410d8b66 0x157408d402b81ca 0x6bc3868263008e 0x234020800b11da) (w 0x2dc0138daf0066 0xce004810f0ada 0x98c371855d0de5 0x6c404b875b0eba)) (q (w 0x5c46d780f501e6 0x43c05b80270066 0x24ea019c0090ada 0x2dc2ed89cf1c7a) (w 0x1074131404181f2 0x1d740d8853d0df2 0x3d4079924900ea 0x15436f84d1000a)))) (q (q (q (w 0x9c01987230626 0x2dc2d780411e02 0xc5c47d856d021e 0x1c40554005940e) (w 0x8c0c881e10722 0x1f1c513875f1a1e 0x52431183a11062 0x273c46589bb1276)) (q (w 0x36ba002ca07000a 0x2342d7816d1e82 0x23ec004856d021e 0x35540234023862e) (w 0x1b54347817d0e2e 0x384c7fe84bf0c22 0x212443e88b709d2 0x1c8c2ab84b30ada))) (q (q (w 0x2adc6b78b048067 0x2f0c3ff40418e6e 0x8dc0244047a3fe 0xd6c09f88d700c2) (w 0x208c55280471a72 0xfe402088b7116a 0x2b542408d510616 0x247402d8a1d0ada)) (q (w 0x286439b844f1762 0x3c400f80688083 0x1eec916817d032e 0x47fc4018c070c22) (w 0x343458d8abf1ade 0x292c53a8c35154a 0x10441888351072 0x247404c869b1432))))))))) (q (q (q (q (q (q (q (w 0x28742b687371762 0x106004844f1422 0x310c0ca800119f9 0x347c3d384d30ff6) (w 0xc2c41187cf1a1a 0x113c24083fd15aa 0x192c5898d388003 0x462c08890210f4e)) (q (w 0x11e552801b003a 0x440788d130f5d 0x5343f78061003e 0xf7c68689e3027e) (w 0x2a439f80331046 0x86411b88d706b6 0x182c56480ef0146 0x15b40ec805b0132))) (q (q (w 0xfe41858a25143a 0x113c508869b1432 0x11c45a401f8012 0x120456a88230002) (w 0x42c29b4001889e 0x373c3e6801b0222 0x1e9c68f8d311042 0x21f445b801d2316)) (q (w 0x120400f891d0002 0x1042278a1d15aa 0x44429b90c28003 0x6e552801b2316) (w 0x155c7098cf909d1 0x286446b813f0e46 0x12cc34d8237032a 0x2b2407780a30432)))) (q (q (q (w 0x6c48e860b0102 0x2dd461a8aa51a1a 0x20c441a88391496 0x113c0208a250002) (w 0x15b44dd8a1d1422 0x1401188a71196 0x281c4e789fb0012 0x39c05880f08003)) (q (w 0x17403180f0800b 0x18c0918024803b 0x3c402e80ea803f 0x229c099801f18d2) (w 0x24000806b0e4e 0xadc04b80048003 0x4ac18283d10562 0x44fd402380d6))) (q (q (w 0x1740bc80ea8003 0x1ac099801f01e2 0x343400d40258e4e 0x20d441c8a4b186a) (w 0x3540ca401b9062 0x20c43e3864f090a 0xce22783a114ce 0x1063278a971a89)) (q (w 0x45411c80530929 0xdfc3bd8496808f 0x48c028404980fe 0x39c07680f100a3) (w 0x4cc09a800480ab 0x142002c06b0e4e 0x3c2028c0f100c6 0xbdc07b8029025e))))) (q (q (q (q (w 0x4e2014c099008e 0x39c028404780b6 0x1b24570801880a3 0x1dec024805301ee) (w 0x41c08b401980fe 0x814091893e80a7 0x176c02d80430136 0x11747478d090366)) (q (w 0x19447d86230292 0x24ea021c009022a 0x289450380430052 0x4404349402986fe) (w 0x135c0be82bb0c22 0x1cdc028869b1432 0x242b685e71422 0x140c69682308087))) (q (q (w 0x184446b8243018a 0x2edc23585510aae 0xfe4042803106da 0xefc03387370086) (w 0x281c014891d0bce 0x144dd4029944a 0x44fd88a70052 0xc606d80298012)) (q (w 0x181c2fa855d0185 0xca40154027804e 0x2cc3b3834f0e82 0x2c043802706ee) (w 0x1fc002805120da 0x64024877b06fe 0x19400c80fb04be 0xc4000802913f6)))) (q (q (q (w 0x26d2000c009114e 0x313400040278d36 0x4004895e8053 0xc91240018052) (w 0x2404f40298012 0x395c34d89168063 0x2840fe85028087 0x14e11b805301e2)) (q (w 0x17634d80091421 0x18648e85e713cd 0x25c027806f01b9 0x3102031c867025a) (w 0xd7c3498d7b0a56 0x2aac19682b50dc2 0xfe404b80411e5a 0x22446b80550aae))) (q (q (w 0x28642278063009a 0x17430d858f139e 0x3e447d80090002 0x4b409d80ae8083) (w 0x384c46b404d90ce 0x2a94030804d0122 0x273c50c8abf116a 0x10447d80010c36)) (q (w 0x14c4406404180ba 0x193c1b18de31b42 0xc2c19a8a6714d2 0x3bb422786af0066) (w 0x186c50e89cf1b3a 0x1040a883bf1196 0x23c11340338002 0x1c941eb88af0246)))))) (q (q (q (q (q (w 0x1ac02e8a190572 0x10601988fb1376 0x142026c2b7204d 0x15615882b7012e) (w 0x17c02c838101d1 0x29c709818311ae 0x98432785510b7e 0x6d41eb830510e2)) (q (w 0x17450c87251ec2 0x4ac03580db00aa 0x186c2c78a251376 0x402081890066) (w 0x2b4c8a840558012 0x161c2c6870b1bf6 0xfe46e185db0b7e 0x16c057802f06d2))) (q (q (w 0x1ac000858f003e 0x26ec72b891d0012 0x1d2439b8787139e 0xcc020818900aa) (w 0xb72019c0010c36 0x204c7c480ad00fa 0x22e43b1838121fe 0x193c70985db0aa2)) (q (w 0x23d47ef88710c96 0x1c3475e844f003e 0x1dcc06587070e16 0x4001861b182a) (w 0x10601980f90012 0x9da02ac07b13a1 0xe8448b8a150036 0x32c71788e1089e)))) (q (q (q (w 0xefc46580030c36 0x15406d800102a2 0xcc00180010082 0x1c8404e8f648037) (w 0x240148c150083 0x36ba00dc0330036 0x156004801f00b6 0x1762f380e111b5)) (q (w 0x294406f8ea511b5 0x430d8abf1162 0x1c3402a805d003e 0x15600487310e16) (w 0xc02a85bb2275 0x48c6d740558012 0x43c3a880bf0e16 0x154474805d8b76))) (q (q (w 0x15600d80330012 0x402a8b311cf5 0x2400d80330006 0xc4004805c80ab) (w 0x17600480408063 0xac42cc804507a5 0x34426280af027e 0x16c50589b300d6)) (q (w 0x1adc00340458012 0x164574810301c6 0xf4c010844308de 0x9c06882b1196a) (w 0xbc1b483f91b86 0x16c0c4801f015e 0x1e004861b008a 0x114003806b004d))))) (q (q (q (q (w 0x1e30d800300ba 0x282c48a84c50079 0x186c00380430012 0x39ec01887370006) (w 0xcc00480030002 0x362a003c0550036 0x44ea00dc0070012 0x6c00180f921f2)) (q (w 0x54401f40218012 0x3e7a013c0010c36 0xa4001877319e6 0x6c0038021004e) (w 0x8406589d08043 0x16ec03c40218036 0x9e001800100e6 0xc2dd8add1f3d))) (q (q (w 0xc00380272276 0x9e00480210036 0x245a014cb311f3d 0x1cdc30d8e570d3e) (w 0xd2c86c84668063 0x2ec22183d3068a 0x36446318039006a 0x3441fc829d027e)) (q (w 0x2f4057802f0126 0x1ac390803100b6 0x163c01381890052 0xc00380010c36) (w 0x2401087370036 0x6c00180071bd2 0x393c88240078012 0x24ec0a58bcf0bb6)))) (q (q (q (w 0x1dec02480190886 0x289403f80510016 0x2e004806511f6 0x1f1c6d184431ef1) (w 0x24ec7c18c5511ae 0x186c512807f0ef6 0x19447d86b302a2 0x110c0a58bce8033)) (q (w 0x361c2ed84971276 0x1fc3bd810101fe 0x2c00c89bb144a 0x1942c788fb0b7e) (w 0x23ea005c001000e 0x105c7ea401980ca 0x34246f686ab07ba 0x179c07e8e490d72))) (q (q (w 0x1a00dc7370c36 0x7c460440218032 0x14c6b480590b1a 0x31c6ba80370aba) (w 0x235c1c1807710ca 0x20542df80a71f06 0x247411c811500b6 0x1acc221801b1276)) (q (w 0x54435a8a1d1422 0x163c1df88cb0042 0x400380650c36 0xcfa010c0090016) (w 0x34240a583dd082e 0x179c00d8dc31bda 0x28444dd8105123a 0x8400c89e9143a))))))) (q (q (q (q (q (q (w 0x11ec30d800b0e6e 0x2e0048001000e 0x11ec09b869b0f21 0x15fc05c40198012) (w 0x376c708807f01a6 0x482010c0091426 0x1c3491180d30afe 0x840018ddb1c22)) (q (w 0x32010c0070016 0x245058915098a 0x285400d8916801b 0x1c34023800d0d36) (w 0x544001861b1bb6 0x841df88cb0032 0x600080070016 0x400480411bb5))) (q (q (w 0x281c000c0070016 0x2400089ff1246 0x6c404781688003 0x22c0fb40038356) (w 0x1ac00f80af0f3a 0x284476d8000800f 0x474078400b8012 0x11e4093811f0022)) (q (w 0x362d98779111a 0x5c3ae85592125 0x183200bc0970ef2 0xda400b853b108a) (w 0x16cc70a800d012e 0x2c00080f90d42 0x30c42ed80b6801b 0x4086891d081e)))) (q (q (q (w 0x944dd40178f96 0x400b8ee908f6 0x1a84005400d801a 0x23ea006c00d002f) (w 0x418b800d1dd2 0xec8368496801b 0x1945c089ce8033 0x40068015027a)) (q (w 0x33c15c8e28801b 0x3c42ba81791d52 0x1c9c099812b0162 0x372a00ac00900d6) (w 0x319400e8e8d0bde 0x15b431c817d0802 0xaa00dc0090b56 0xda40608a831206))) (q (q (w 0x37ec291801d04ba 0x1b0c7c9888d012e 0x16c424488df0bfa 0x15b42d580d91736) (w 0x62410480090ef2 0x863239273048e 0x24ea012c26b13f5 0x1a6c0108a190036)) (q (w 0x6e0008ee90d42 0x219c15c84ff0aed 0x540998a19012e 0x1ac39386a10d36) (w 0x94774801b1376 0x2c000864724e6 0x72c1004015801a 0x1b7c041804f0022))))) (q (q (q (q (w 0x149c05286f70dc2 0xe042b182731d32 0x71a008c00904a2 0x17a42f086bb0676) (w 0x2efc0168d8f1b22 0x1b543088a8c8037 0x63437c86590f8e 0x44c0848dfb15a6)) (q (w 0x16ac2b6884d0b0e 0x2862010c0090002 0x36344b18611222a 0x16ac2c38e8d003a) (w 0x1aec4188a750ada 0x12042ed85e90bc2 0x11542079233177e 0x964f487370002))) (q (q (w 0x6a013c0d90001 0x1cdc20792330f86 0x8200dc45d0292 0x1b7c12d908523c6) (w 0x2f7c34d8141019a 0x1cdc3a4837f0032 0x273c3c2845d0292 0x247449d89bb0036)) (q (w 0x240008a1d13d2 0x1a8400240198d42 0x24ec00c8025139e 0x178457f4005923a) (w 0x30c46c78d910bd2 0x4323840f089e 0x24744f48a1d0e6e 0x4644e791c71376)))) (q (q (q (w 0x401380050412 0x3ba40058015001a 0x16005877d0002 0x9042dc810f0005) (w 0x362078f4e8007 0x386c53781131bf5 0x43c2dc87790bfa 0x3407c40158012)) (q (w 0xc48e893b002a 0x1944e780010342 0x12001c00511f6 0x25b4008400d981a) (w 0x3bdc1fc88d7185a 0x191c45087c7037e 0x76451289e9143a 0x402d85ff0476))) (q (q (w 0xf1c8898ab68023 0x565258a750786 0x20c40088f0f1239 0x23e43158625002a) (w 0x1a6c00540119432 0x3422781510022 0x3683b80228017 0x20c43e38c432389)) (q (w 0x11545958b97063a 0x3449d862d0296 0xeec4dd806b003e 0x35c064832d123a) (w 0x1de409285fd139e 0x163c000864724e6 0x2600489e9143a 0xc00487490015)))))) (q (q (q (w 0x16c48e400b800a 0x361fc840f005e 0x3c404981cd0169 0x4600f8051003a) (w 0xdd4084826d05b5 0x110c182809501ee 0x41dc00882b7009a 0x347a7893b000e)) (q (w 0x2c4dd806b003e 0xc004847b0e92 0xd3c9184007800a 0x96c025849d093e) (w 0xefc007806d210a 0x46449d837f0f0a 0x131400940098002 0x4c43928a19210a))) (w 0xdfc00489bb00ae 0xc00389cf0f0a 0x3b6c00b80050002 0x2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h60 h63 h64 h92 h100 h106 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z720,Z4134,Z720,Z720⟩,Z1506,Z2369⟩,⟨⟨(R u36 Z160 36),Z3786,(R u36 Z160 36),(R u36 Z160 36)⟩,Z901,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u52 Z2600 52)⟩,⟨⟨(R u65 Z446 65),Z3941,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z558,Z4024,Z558,Z558⟩,(R u120 Z1227 120),(R u106 Z2158 106),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z762,Z4158,Z762,Z762⟩,Z1532,Z2391⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,Z936,Z1659,(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨(R u106 Z489 106),Z3961,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u121 Z3029 121)⟩,⟨⟨Z600,Z4044,Z600,Z600⟩,Z1282,Z2218,Z3334⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,Z810,Z1551,(R Z2429 u127 127)⟩,⟨⟨Z332,Z3899,Z332,Z332⟩,Z981,(R u36 Z1770 36),(R u120 Z2790 120)⟩,⟨⟨Z513,Z3982,Z513,Z513⟩,(R u21 Z1145 21),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨Z645,Z4066,Z645,Z645⟩,(R (R Z1363 u28 28) u59 59),Z2276,Z3425⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,Z826,Z1574,Z2486⟩,⟨⟨Z400,Z3921,Z400,Z400⟩,(R (R Z1039 u92 92) u116 116),(R u36 Z1825 36),(R u120 Z2839 120)⟩,⟨⟨Z538,Z4002,Z538,Z538⟩,Z1199,(R u120 Z2053 120),(R Z3206 u122 122)⟩,⟨⟨Z690,Z4090,Z690,Z690⟩,(R u21 Z1461 21),Z2339,Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3547,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z724,Z4139,Z724,Z724⟩,Z1513,(R u106 Z2373 106)⟩,⟨⟨Z175,Z3820,Z175,Z175⟩,Z921,Z1634,(R Z2620 u59 59)⟩,⟨⟨Z459,Z3945,Z459,Z459⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,(R u57 Z1239 57),(R (R u106 Z2167 106) u122 122),Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R u1 Z41 1),(R u1 Z41 1)⟩,Z771,Z1538,(R u63 Z2398 63)⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,Z954,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z496,Z3965,Z496,Z496⟩,(R u85 Z1112 85),Z1957,(R Z3050 u127 127)⟩,⟨⟨Z613,Z4050,Z613,Z613⟩,(R (R Z1311 u28 28) u58 58),Z2222,Z3372⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3660,(R u1 Z90 1),(R u1 Z90 1)⟩,Z814,(R u63 Z1557 63),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z343,Z3903,Z343,Z343⟩,Z985,(R u36 Z1775 36),(R u120 Z2794 120)⟩,⟨⟨Z518,Z3986,Z518,Z518⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z3158⟩,⟨⟨Z651,Z4072,Z651,Z651⟩,(R Z1367 u59 59),(R u37 Z2296 37),Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R u1 Z836 1) 21),Z1585,(R u121 Z2516 121)⟩,⟨⟨Z404,Z3925,Z404,Z404⟩,(R u21 Z1045 21),(R (R u36 Z1840 36) u44 44),(R u120 Z2888 120)⟩,⟨⟨Z543,Z4006,Z543,Z543⟩,(R u120 Z1215 120),(R u57 Z2076 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z698,(R Z4097 u60 60),Z698,Z698⟩,(R u85 Z1478 85),Z2349,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R Z4145 u60 60),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1517,Z2382⟩,⟨⟨Z184,Z3825,Z184,Z184⟩,Z925,Z1647,(R Z2642 u116 116)⟩,⟨⟨Z470,Z3951,Z470,Z470⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4034,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u57 Z1251 57),Z2185,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,Z775,Z1542,Z2404⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,Z967,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z500 106),Z3971,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z617 u92 92),Z4056,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1319,Z2255,Z3388⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,Z1561,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3909,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u52 Z1002 52),Z1808,Z2799⟩,⟨⟨Z522,Z3990,Z522,Z522⟩,(R u85 Z1170 85),Z2011,(R Z3182 u64 64)⟩,⟨⟨Z660,Z4077,Z660,Z660⟩,(R Z1388 u92 92),(R u101 Z2311 101),Z3445⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3758,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 (R u65 Z862 65) 85),(R Z1601 u127 127),Z2586⟩,⟨⟨(R u1 Z414 1),Z3931,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1057 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2901 120)⟩,⟨⟨Z547,(R Z4012 u60 60),Z547,Z547⟩,Z1219,(R u121 (R u106 Z2100 106) 121),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z706,Z4124,Z706,Z706⟩,(R u85 Z1488 85),Z2358,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z750,(R Z4151 u60 60),Z750,Z750⟩,Z1525,Z2387⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,Z929,(R Z1655 u92 92),Z2646⟩,⟨⟨(R Z481 u42 42),Z3955,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨Z592,Z4040,Z592,Z592⟩,(R u121 Z1271 121),(R (R Z2195 u44 44) u59 59),Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,Z806,Z1546,Z2415⟩,⟨⟨(R Z321 u5 5),Z3895,(R Z321 u5 5),(R Z321 u5 5)⟩,Z971,(R u106 Z1756 106),Z2770⟩,⟨⟨(R u106 Z504 106),Z3975,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1141 21),Z1983,(R u57 Z3111 57)⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2262 106),Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,Z822,(R u63 Z1569 63),Z2482⟩,⟨⟨(R Z375 u16 16),Z3916,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1027,(R Z1813 u100 100),(R u63 Z2824 63)⟩,⟨⟨Z531,Z3998,Z531,Z531⟩,Z1187,(R u120 Z2045 120),Z3198⟩,⟨⟨Z671,Z4086,Z671,Z671⟩,(R Z1392 u92 92),Z2325,Z3452⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3762,(R u36 Z156 36),(R u36 Z156 36)⟩,Z883,(R Z1605 u127 127),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z437 65),Z3935,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u120 Z2909 120)⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,(R u120 Z1223 120),(R u106 Z2145 106),(R u120 Z3304 120)⟩,⟨⟨Z712,Z4128,Z712,Z712⟩,Z1500,Z2365,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z721,Z4135,Z721,Z721⟩,Z1507,Z2370⟩,⟨⟨(R u36 Z161 36),Z3800,(R u36 Z161 36),(R u36 Z161 36)⟩,Z903,(R (R Z1630 u16 16) u64 64),(R u52 Z2604 52)⟩,⟨⟨(R u65 Z447 65),Z3942,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨Z560,Z4025,Z560,Z560⟩,(R u120 Z1228 120),(R u106 Z2161 106),Z3309⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z763,Z4159,Z763,Z763⟩,Z1533,(R u63 Z2392 63)⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,Z941,(R u37 (R u1 Z1666 1) 37),(R (R (R u52 Z2669 52) u56 56) u60 60)⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨⟨Z604,Z4045,Z604,Z604⟩,Z1288,Z2219,Z3337⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,Z811,Z1553,(R Z2432 u127 127)⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,Z982,(R u36 Z1771 36),(R u120 Z2791 120)⟩,⟨⟨Z515,Z3983,Z515,Z515⟩,Z1154,(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨Z647,Z4069,Z647,Z647⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2278 37),Z3427⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,Z827,Z1580,Z2487⟩,⟨⟨Z401,Z3922,Z401,Z401⟩,(R (R Z1040 u92 92) u116 116),(R u52 (R u36 Z1828 36) 52),(R u120 Z2842 120)⟩,⟨⟨Z539,Z4003,Z539,Z539⟩,(R Z1205 u56 56),(R u120 Z2057 120),(R Z3207 u122 122)⟩,⟨⟨(R Z692 u16 16),Z4091,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u21 Z1467 21),Z2343,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z736,Z4141,Z736,Z736⟩,Z1514,(R u106 Z2374 106)⟩,⟨⟨Z178,Z3821,Z178,Z178⟩,Z922,Z1635,Z2636⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨⟨Z567,Z4029,Z567,Z567⟩,(R u57 Z1242 57),(R (R u106 Z2168 106) u122 122),Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,Z772,Z1539,(R u63 Z2399 63)⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,Z956,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z497,Z3966,Z497,Z497⟩,Z1128,Z1958,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z614 u92 92),Z4051,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2250 106),Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,Z815,Z1558,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z344,Z3904,Z344,Z344⟩,Z988,Z1782,(R u120 Z2795 120)⟩,⟨⟨Z519,Z3987,Z519,Z519⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z654,Z4073,Z654,Z654⟩,Z1378,Z2299,Z3434⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,(R u21 (R u1 Z842 1) 21),Z1587,Z2537⟩,⟨⟨Z405,Z3926,Z405,Z405⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u120 Z2894 120)⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,Z1216,(R u57 Z2080 57),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z699,(R Z4098 u60 60),Z699,Z699⟩,(R u85 Z1481 85),(R Z2351 u42 42),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4146,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1518,Z2383⟩,⟨⟨(R Z189 u100 100),Z3830,(R Z189 u100 100),(R Z189 u100 100)⟩,Z926,Z1648,(R Z2643 u116 116)⟩,⟨⟨Z471,Z3952,Z471,Z471⟩,(R u21 Z1085 21),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4035,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1256,(R (R Z2191 u44 44) u59 59),Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,Z776,Z1543,Z2409⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,Z968,Z1712,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z501 106),Z3972,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u21 Z1132 21),(R u37 Z1970 37),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z618,Z4057,Z618,Z618⟩,Z1331,Z2256,Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R u1 Z103 1),(R u1 Z103 1)⟩,Z819,(R u63 Z1562 63),Z2467⟩,⟨⟨(R Z352 u69 69),Z3910,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1010 u28 28),Z1809,Z2804⟩,⟨⟨Z525,Z3991,Z525,Z525⟩,(R u85 Z1171 85),(R u36 Z2016 36),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4083,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1389 u92 92),(R u101 Z2316 101),Z3446⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3759,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 (R u65 Z868 65) 85),(R Z1602 u127 127),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u1 Z417 1),Z3932,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z548,Z4013,Z548,Z548⟩,Z1220,(R u121 Z2102 121),(R u120 Z3301 120)⟩,⟨⟨Z708,Z4125,Z708,Z708⟩,(R u85 Z1490 85),Z2359,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,Z4152,Z753,Z753⟩,Z1527,(R u63 Z2388 63)⟩,⟨⟨Z259,Z3861,Z259,Z259⟩,Z930,Z1656,(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨(R Z484 u42 42),Z3956,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z593,Z4041,Z593,Z593⟩,(R u121 Z1274 121),Z2201,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,Z807,Z1547,Z2417⟩,⟨⟨(R Z323 u5 5),Z3896,(R Z323 u5 5),(R Z323 u5 5)⟩,Z972,(R u106 Z1758 106),Z2771⟩,⟨⟨(R u106 Z505 106),(R Z3978 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨⟨(R Z640 u5 5),(R Z4062 u60 60),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1339 u122 122),(R u106 Z2265 106),Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,(R u63 Z1571 63),Z2483⟩,⟨⟨(R Z378 u16 16),Z3918,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1036 u92 92),(R Z1814 u100 100),(R u63 Z2826 63)⟩,⟨⟨Z532,Z3999,Z532,Z532⟩,Z1190,Z2046,Z3200⟩,⟨⟨Z678,Z4087,Z678,Z678⟩,Z1393,Z2329,Z3454⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3763,(R u36 Z157 36),(R u36 Z157 36)⟩,Z894,Z1606,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z440 65),(R Z3937 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1065 85),(R u101 Z1894 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z555,Z4019,Z555,Z555⟩,(R u120 Z1224 120),(R u106 Z2152 106),(R u120 Z3305 120)⟩,⟨⟨Z713,(R Z4130 u60 60),Z713,Z713⟩,Z1501,(R u106 Z2366 106),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z722,Z4136,Z722,Z722⟩,Z1511,Z2371⟩,⟨⟨Z172,Z3810,Z172,Z172⟩,Z906,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2607⟩,⟨⟨(R u65 Z449 65),Z3943,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z562,Z4026,Z562,Z562⟩,Z1229,(R (R u106 Z2164 106) u122 122),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z765,(R Z4165 u60 60),Z765,Z765⟩,Z1536,(R u63 Z2394 63)⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,Z944,(R u37 (R u1 Z1672 1) 37),Z2700⟩,⟨⟨(R u106 Z492 106),Z3963,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u121 Z3040 121)⟩,⟨⟨Z609,(R Z4047 u60 60),Z609,Z609⟩,(R Z1309 u28 28),Z2220,Z3339⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,Z812,Z1554,(R Z2434 u127 127)⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,Z983,(R u36 Z1773 36),(R u120 Z2792 120)⟩,⟨⟨Z516,Z3984,Z516,Z516⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨Z648,Z4070,Z648,Z648⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2281 37),Z3430⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,(R u65 Z128 65),(R u65 Z128 65)⟩,Z829,Z1582,(R u57 Z2490 57)⟩,⟨⟨Z402,Z3923,Z402,Z402⟩,(R (R Z1041 u92 92) u116 116),(R u52 (R u36 Z1834 36) 52),(R Z2858 u127 127)⟩,⟨⟨Z541,Z4004,Z541,Z541⟩,Z1213,(R Z2059 u100 100),(R Z3209 u122 122)⟩,⟨⟨(R Z694 u16 16),Z4092,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1470,Z2344,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z737,Z4142,Z737,Z737⟩,Z1515,Z2375⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,Z923,Z1642,Z2639⟩,⟨⟨Z462,Z3947,Z462,Z462⟩,(R u21 Z1079 21),(R u37 Z1909 37),(R u121 Z2938 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4031 u60 60),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u57 Z1245 57),(R (R u106 Z2169 106) u122 122),Z3319⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3612,(R u1 Z44 1),(R u1 Z44 1)⟩,Z773,Z1540,(R u63 Z2401 63)⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,Z959,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z498 106),Z3967,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1129,(R u37 Z1959 37),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z615 u92 92),Z4052,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1313 u58 58),(R u106 Z2252 106),Z3384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,Z816,Z1559,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z346,Z3905,Z346,Z346⟩,Z989,Z1783,Z2796⟩,⟨⟨Z520,Z3988,Z520,Z520⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z656,Z4074,Z656,Z656⟩,Z1379,(R u101 Z2304 101),Z3437⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,(R u21 (R u1 Z847 1) 21),Z1591,Z2541⟩,⟨⟨(R u1 Z408 1),Z3927,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1049 21),(R u37 Z1878 37),(R u120 Z2899 120)⟩,⟨⟨Z545,Z4008,Z545,Z545⟩,(R u120 Z1217 120),(R u121 (R u106 Z2093 106) 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z701,Z4099,Z701,Z701⟩,(R u85 Z1482 85),(R Z2354 u42 42),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),Z4148,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1519,(R u63 Z2385 63)⟩,⟨⟨(R Z190 u100 100),Z3833,(R Z190 u100 100),(R Z190 u100 100)⟩,Z927,(R Z1653 u92 92),(R Z2644 u116 116)⟩,⟨⟨Z473,Z3953,Z473,Z473⟩,(R u21 Z1086 21),(R u37 Z1915 37),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4036,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u121 Z1265 121),(R (R Z2193 u44 44) u59 59),Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,Z804,Z1544,Z2412⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,Z969,(R Z1737 u42 42),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z502,Z3973,Z502,Z502⟩,(R u21 Z1133 21),(R u37 Z1972 37),Z3105⟩,⟨⟨Z619,Z4058,Z619,Z619⟩,(R (R Z1336 u92 92) u122 122),Z2259,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,(R u63 Z1563 63),Z2470⟩,⟨⟨Z372,Z3911,Z372,Z372⟩,Z1016,Z1810,Z2806⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,Z1180,(R u36 Z2022 36),Z3187⟩,⟨⟨(R Z669 u69 69),Z4084,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1390 u92 92),(R u101 Z2317 101),Z3447⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,(R u85 (R u65 Z873 65) 85),(R Z1603 u127 127),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u1 Z421 1),Z3933,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z550,Z4014,Z550,Z550⟩,(R u120 Z1221 120),(R u121 Z2106 121),Z3302⟩,⟨⟨Z709,Z4126,Z709,Z709⟩,(R u85 Z1493 85),(R u106 Z2361 106),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z757,(R Z4156 u60 60),Z757,Z757⟩,Z1529,Z2389⟩,⟨⟨(R Z270 u5 5),Z3866,(R Z270 u5 5),(R Z270 u5 5)⟩,Z932,(R Z1657 u92 92),(R u52 Z2651 52)⟩,⟨⟨Z486,(R Z3958 u60 60),Z486,Z486⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R u121 Z3027 121)⟩,⟨⟨Z596,Z4042,Z596,Z596⟩,(R u121 Z1277 121),Z2205,Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,Z1548,Z2421⟩,⟨⟨(R Z326 u5 5),Z3897,(R Z326 u5 5),(R Z326 u5 5)⟩,Z979,(R Z1761 u100 100),Z2773⟩,⟨⟨Z506,Z3979,Z506,Z506⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z643 u5 5),Z4063,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1340 u92 92) u122 122),Z2268,Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,(R u63 Z1572 63),Z2484⟩,⟨⟨(R Z379 u16 16),Z3919,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1037 u92 92) u116 116),(R Z1815 u100 100),(R Z2829 u56 56)⟩,⟨⟨Z533,Z4000,Z533,Z533⟩,Z1193,(R u120 Z2047 120),Z3204⟩,⟨⟨Z681,Z4088,Z681,Z681⟩,(R u21 Z1449 21),Z2332,Z3456⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,Z897,(R (R Z1627 u16 16) u28 28),Z2594⟩,⟨⟨(R u65 Z441 65),Z3938,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z556,Z4020,Z556,Z556⟩,Z1225,(R u106 Z2154 106),Z3306⟩,⟨⟨Z718,Z4131,Z718,Z718⟩,Z1503,(R u106 Z2367 106),Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z723,(R Z4138 u60 60),Z723,Z723⟩,Z1512,(R u106 Z2372 106)⟩,⟨⟨Z173,Z3816,Z173,Z173⟩,Z920,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2613⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,Z1076,Z1905,(R u121 Z2935 121)⟩,⟨⟨Z564,Z4027,Z564,Z564⟩,Z1235,(R (R u106 Z2166 106) u122 122),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,Z769,Z1537,Z2395⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,Z945,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z495 106),Z3964,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u121 Z3041 121)⟩,⟨⟨(R Z612 u92 92),Z4048,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1310 u28 28) u58 58),Z2221,Z3341⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,Z813,Z1556,Z2435⟩,⟨⟨Z335,Z3902,Z335,Z335⟩,Z984,(R u36 Z1774 36),(R u120 Z2793 120)⟩,⟨⟨Z517,Z3985,Z517,Z517⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R Z3155 u127 127)⟩,⟨⟨Z650,Z4071,Z650,Z650⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2285 37),Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,Z830,Z1584,Z2511⟩,⟨⟨Z403,Z3924,Z403,Z403⟩,(R u21 Z1044 21),(R u52 (R u36 Z1837 36) 52),(R u120 Z2887 120)⟩,⟨⟨Z542,Z4005,Z542,Z542⟩,Z1214,Z2064,(R Z3210 u122 122)⟩,⟨⟨(R Z697 u16 16),Z4093,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u85 Z1475 85),Z2345,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z741,Z4143,Z741,Z741⟩,Z1516,Z2379⟩,⟨⟨Z181,Z3824,Z181,Z181⟩,Z924,Z1646,(R Z2641 u116 116)⟩,⟨⟨Z465,Z3948,Z465,Z465⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4032,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u57 Z1248 57),Z2170,Z3320⟩⟩,⟨⟨⟨Z61,Z3613,Z61,Z61⟩,Z774,Z1541,(R u63 Z2402 63)⟩,⟨⟨(R Z296 u69 69),Z3881,(R Z296 u69 69),(R Z296 u69 69)⟩,Z962,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z499,Z3968,Z499,Z499⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z616 u92 92),Z4055,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1314 u28 28) u58 58),(R u106 Z2253 106),Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,Z817,(R u63 Z1560 63),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z347 u69 69),Z3908,(R Z347 u69 69),(R Z347 u69 69)⟩,Z990,Z1785,Z2797⟩,⟨⟨Z521,Z3989,Z521,Z521⟩,(R u85 Z1169 85),Z2009,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z657,(R Z4076 u60 60),Z657,Z657⟩,Z1384,(R u101 Z2310 101),Z3439⟩⟩,⟨⟨⟨Z149,Z3756,Z149,Z149⟩,(R u21 (R u1 Z849 1) 21),Z1596,Z2573⟩,⟨⟨(R u1 Z411 1),Z3930,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1050 21),(R u37 Z1879 37),(R u120 Z2900 120)⟩,⟨⟨Z546,(R Z4011 u60 60),Z546,Z546⟩,(R u120 Z1218 120),(R u121 (R u106 Z2096 106) 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z705,Z4100,Z705,Z705⟩,(R u85 Z1487 85),(R u106 Z2356 106),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),Z4149,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1520,Z2386⟩,⟨⟨(R Z191 u100 100),Z3835,(R Z191 u100 100),(R Z191 u100 100)⟩,Z928,(R Z1654 u92 92),(R Z2645 u116 116)⟩,⟨⟨Z476,Z3954,Z476,Z476⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4037,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R u65 Z65 65),(R u65 Z65 65)⟩,Z805,Z1545,Z2413⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,Z970,(R u106 Z1755 106),Z2753⟩,⟨⟨(R u106 Z503 106),Z3974,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z621,Z4059,Z621,Z621⟩,(R (R Z1337 u92 92) u122 122),(R u106 Z2261 106),Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,(R u63 Z1566 63),Z2478⟩,⟨⟨(R Z374 u16 16),(R Z3915 u60 60),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1018,Z1811,(R u63 Z2823 63)⟩,⟨⟨Z530,Z3997,Z530,Z530⟩,Z1182,(R u36 Z2029 36),Z3193⟩,⟨⟨(R Z670 u69 69),Z4085,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1391 u92 92),(R u101 Z2322 101),Z3449⟩⟩,⟨⟨⟨Z155,Z3761,Z155,Z155⟩,(R u85 (R u65 Z875 65) 85),(R Z1604 u127 127),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z434 65),Z3934,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z551,Z4017,Z551,Z551⟩,Z1222,(R u121 Z2109 121),Z3303⟩,⟨⟨Z710,Z4127,Z710,Z710⟩,Z1496,(R u106 Z2362 106),Z3517⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z760,(R Z4157 u60 60),Z760,Z760⟩,Z1530,(R u63 Z2390 63)⟩,⟨⟨(R Z272 u5 5),Z3868,(R Z272 u5 5),(R Z272 u5 5)⟩,Z934,(R Z1658 u92 92),(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u121 Z3028 121)⟩,⟨⟨Z598,Z4043,Z598,Z598⟩,(R u121 Z1280 121),Z2217,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,Z809,Z1550,Z2426⟩,⟨⟨Z331,Z3898,Z331,Z331⟩,Z980,Z1765,(R Z2776 u56 56)⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z644 u5 5),Z4065,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1341,(R Z2274 u100 100),Z3424⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,Z825,(R u63 Z1573 63),Z2485⟩,⟨⟨Z393,Z3920,Z393,Z393⟩,(R Z1038 u116 116),(R u52 (R u36 Z1824 36) 52),(R u120 Z2838 120)⟩,⟨⟨Z534,Z4001,Z534,Z534⟩,Z1196,(R u120 Z2051 120),(R Z3205 u122 122)⟩,⟨⟨Z688,Z4089,Z688,Z688⟩,(R u21 Z1452 21),Z2333,Z3458⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3773,(R u36 Z159 36),(R u36 Z159 36)⟩,Z898,(R (R Z1628 u28 28) u64 64),(R u52 Z2595 52)⟩,⟨⟨(R u65 Z443 65),Z3940,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1068 85),(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,(R u120 Z1226 120),(R u106 Z2156 106),(R u120 Z3307 120)⟩,⟨⟨Z719,Z4133,Z719,Z719⟩,Z1504,(R u106 Z2368 106),Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
