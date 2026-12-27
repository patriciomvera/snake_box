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
private def s2654621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913358972) (lf 57349) (lf 57349)) (lf 1466531) (lf 127007486173319) (lf 1007675)) (node (lf 112709673787525) (lf 12684992653) (lf 14027432081) (lf 3162431)) (node (lf 99516339626117) (lf 103366241058964) (lf 15101305051) (lf 11275567132)) (node (lf 837756402579759250) (lf 9298023808194401632412) (lf 131407143297191) (lf 1925288))) (node (node (lf 1335443) (lf 1324083581831888902) (lf 1925325) (lf 1153060609606910140)) (node (lf 927837190414786694) (lf 16040452263) (lf 14832672917) (lf 3318163)) (node (lf 47830836371463) (lf 8254890043) (lf 1826911) (lf 98966650126366)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 1941613) (lf 117659958689846))) (node (node (lf 11074183301) (lf 792726454291169416) (lf 15906480325) (lf 3227907)) (node (lf 10134659219) (lf 12953460909) (lf 9076798002144061571270) (lf 9663963152)) (node (lf 118209782145171) (lf 68723570860085) (lf 123710025162959) (lf 12214255651)) (node (lf 8191210140627843104910) (lf 4362567728) (lf 16040960177) (lf 14362001475))) (node (node (lf 13356032135) (lf 1532067) (lf 14966972615) (lf 3195173)) (node (lf 29138736029701) (lf 12282388627) (lf 14967070931) (lf 11275534360)) (node (lf 119307817394313) (lf 139101174472891) (lf 141302345474209) (lf 876579)) (node (lf 106113677893777) (lf 680003) (lf 2023603) (lf 14362173526)))) (node (node (node (lf 155655) (lf 1315075282931302404) (lf 1035945575395639430) (lf 1135045110511911098)) (node (lf 112711552966797) (lf 3288719399) (lf 6107619411) (lf 3162443)) (node (lf 6641530511650192507012) (lf 34088551858198) (lf 139103053766813) (lf 10469531676)) (node (lf 981886983952621714) (lf 35738356244511) (lf 1108012517094375590) (lf 12080144436))) (node (node (lf 1409359877) (lf 100616656707719) (lf 1794243) (lf 8188182622)) (node (lf 44531361882121) (lf 8781505959783715618958) (lf 120960373522580) (lf 3309933)) (node (lf 84023517546408279781031942) (lf 12685107379) (lf 6510338135) (lf 13087522846)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 15906676909) (lf 12214689846))) (node (node (lf 1543577607) (lf 96768366002312) (lf 8707854109071898083468) (lf 3326211)) (node (lf 10403111059) (lf 11879653521) (lf 9076798002144061472918) (lf 105562780467216)) (node (lf 118209782145159) (lf 68723839311925) (lf 122609976598687) (lf 548899)) (node (lf 88521357631633) (lf 106115691323553) (lf 140753462198448) (lf 1867843))) (node (node (lf 13745036271621) (lf 3288703013) (lf 14966972559) (lf 3227943)) (node (lf 86321931657363) (lf 33538661834773) (lf 16846119067) (lf 10201096216)) (node (lf 972861642219094152) (lf 106115557138605) (lf 9445746397716005191840) (lf 16912449571)) (node (lf 123705863905425) (lf 1728707) (lf 1859795) (lf 15436873824)))) (node (node (node (lf 9518817198302440767492) (lf 125906229469349) (lf 43985163288584) (lf 68727664902204)) (node (lf 9961593105863934074886) (lf 4228243495) (lf 1794259) (lf 3293515)) (node (lf 47830433718291) (lf 1107989974220161190) (lf 139103322218701) (lf 15302098972)) (node (lf 270231922305826828) (lf 4362592311) (lf 893035) (lf 15302295604))) (node (node (lf 4630814725) (lf 127005875364007) (lf 6241787981) (lf 17249050849)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 47834326425623) (lf 3309935)) (node (lf 87421443301511) (lf 16845889723) (lf 6510338079) (lf 15436333086)) (node (lf 423355409148067854) (lf 105015642808479) (lf 139104127590573) (lf 13087801408))) (node (node (lf 2582715319200744800263) (lf 483373) (lf 7449747535) (lf 3293453)) (node (lf 14161240211) (lf 3959857203) (lf 123709622509721) (lf 15302000656)) (node (lf 1253401) (lf 33538661785629) (lf 6510329948) (lf 14362001443)) (node (lf 106113677910169) (lf 1153027620231151792) (lf 140753327751344) (lf 876611))) (node (node (lf 92919001325703) (lf 7315234853) (lf 6510223439) (lf 3244331)) (node (lf 10537312403) (lf 270245118056103956) (lf 53332555816989) (lf 15302066200)) (node (lf 87421711769747) (lf 139101174472877) (lf 1594332548849745954) (lf 12886278208)) (node (lf 8265006124671490523280) (lf 13758931077) (lf 16577781975) (lf 1884388)))) (node (node (node (lf 1597573) (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 141304224653501)) (node (lf 113810124972175) (lf 11879702695) (lf 14698569875) (lf 3178845)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 14832738461) (lf 138548935098396)) (node (lf 103914654638235) (lf 4228341815) (lf 1941739) (lf 138550545711156))) (node (node (lf 13221568645) (lf 8486285992611741450374) (lf 14027432133) (lf 141304157438144)) (node (lf 7674638256168252833928) (lf 11879702673) (lf 51682885550102) (lf 3219847)) (node (lf 118207768879239) (lf 35738222026805) (lf 6376054815) (lf 1376291)) (node (lf 122608365592727) (lf 1581121) (lf 16040911023) (lf 15436611648))) (node (node (lf 13355786375) (lf 1433773) (lf 14027448519) (lf 3277077)) (node (lf 29138736029715) (lf 12282405043) (lf 6376087635) (lf 85772107743256)) (node (lf 1677901832) (lf 95509714830349899919622172) (lf 123710025179345) (lf 1867811)) (node (lf 123708011454623) (lf 1153027620096835744) (lf 67076786634802) (lf 16913031292))) (node (node (lf 684626317392527492) (lf 15906250925) (lf 15101206735) (lf 3178801)) (node (lf 10537345173) (lf 103366241173668) (lf 68725987057693) (lf 138548666662936)) (node (lf 120407060603027) (lf 139100905971869) (lf 129757741858980) (lf 15033761888)) (node (lf 417827) (lf 5839118407) (lf 1024123) (lf 1884267))))) (node (node (node (node (lf 155653) (lf 1859747) (lf 127008023044231) (lf 16980599003)) (node (lf 95118293082253) (lf 15906349229) (lf 15101206673) (lf 3211583)) (node (lf 10537312389) (lf 1499191) (lf 139103322218715) (lf 98966515908636)) (node (lf 981871590655615122) (lf 9298010295745849426076) (lf 1108016365720846534) (lf 16912810108))) (node (node (lf 1597587) (lf 100617059377319) (lf 1695939) (lf 1153060609606779068)) (node (lf 927837191354310790) (lf 12819226767) (lf 120960776290500) (lf 3228003)) (node (lf 47832447049751) (lf 4228341811) (lf 53332690034775) (lf 100066161770526)) (node (lf 8117288054694580748428) (lf 96111964126363120197550110) (lf 1639370194860736556) (lf 123157516910646))) (node (node (lf 13221666949) (lf 96768366002340) (lf 13758931085) (lf 3252619)) (node (lf 10403094675) (lf 11879686289) (lf 8191327264458147414166) (lf 11275468816)) (node (lf 100615985488007) (lf 68723570860061) (lf 123710025162911) (lf 12215148598)) (node (lf 8191210140627843072142) (lf 106115691421873) (lf 17248919761) (lf 14362894422))) (node (node (lf 7305658333200028598407) (lf 1925307) (lf 16040714439) (lf 3227941)) (node (lf 29139004465157) (lf 12550824083) (lf 16846151899) (lf 98966247473176)) (node (lf 720660063086346376) (lf 103916399665309) (lf 141302345375905) (lf 1925155)) (node (lf 123705863938193) (lf 811075) (lf 2056419) (lf 15772336214)))) (node (node (node (lf 548871) (lf 99517413531813) (lf 663623) (lf 2072701)) (node (lf 918828891648401540) (lf 4228259887) (lf 5839151123) (lf 3195211)) (node (lf 1237015) (lf 30239925518358) (lf 15101305037) (lf 13087506460)) (node (lf 1286173) (lf 4362592315) (lf 1108016365720617126) (lf 13087703092))) (node (node (lf 2483101701) (lf 127005875314855) (lf 1925339) (lf 8188182590)) (node (lf 44533509398541) (lf 1450033) (lf 120960776175764) (lf 3211631)) (node (lf 87421443301523) (lf 12685107355) (lf 53332690001951) (lf 117658348077086)) (node (lf 8117414157133615890572) (lf 106115691372703) (lf 16980484301) (lf 15772074038))) (node (node (lf 2617319431) (lf 96768365985928) (lf 1695823) (lf 3350935)) (node (lf 12013723795) (lf 12953460881) (lf 9076798001593970114710) (lf 9664225296)) (node (lf 6715326495144419672198) (lf 35738221912093) (lf 1008928926708973774) (lf 1597475)) (node (lf 106113677910173) (lf 106115557105825) (lf 130857723101360) (lf 1867971))) (node (node (lf 1677795333) (lf 4094042157) (lf 16040714383) (lf 3309863)) (node (lf 99516071190675) (lf 32988906012708) (lf 9224371956933029675162) (lf 13087473688)) (node (lf 972865490711134344) (lf 106115557138589) (lf 9445746397716005126304) (lf 16912769148)) (node (lf 123708011454617) (lf 1859779) (lf 1859763) (lf 15033262176)))) (node (node (node (lf 1106053) (lf 125905424130181) (lf 630851) (lf 68727664771132)) (node (lf 87420906365063) (lf 7449468967) (lf 1728659) (lf 3342667)) (node (lf 17044108140551) (lf 1107989974220161174) (lf 123709890863261) (lf 15436316700)) (node (lf 414347110381682700) (lf 35738356146207) (lf 909419) (lf 15436513332))) (node (node (lf 9463472261) (lf 127005338427527) (lf 7315529805) (lf 17249050817)) (node (lf 7674638247921714299016) (lf 11879702697) (lf 51682885648454) (lf 3342703)) (node (lf 100615985504407) (lf 12550824091) (lf 6376087639) (lf 10604077086)) (node (lf 423372451913875478) (lf 864796144299327662) (lf 1957999) (lf 117660629778496))) (node (node (lf 9597689991) (lf 483375) (lf 6375989319) (lf 3211535)) (node (lf 7748434236364146507923) (lf 3557187603) (lf 15101272217) (lf 15436218384)) (node (lf 13745439023113) (lf 68723570810925) (lf 53332622934096) (lf 14362632278)) (node (lf 123705863954585) (lf 1153027620231151776) (lf 1007699) (lf 1925187))) (node (node (lf 84122371432581) (lf 7315365933) (lf 6510223437) (lf 3260715)) (node (lf 12147925139) (lf 32988905898004) (lf 68725718605853) (lf 15436283928)) (node (lf 102815008792731) (lf 139101174472861) (lf 15504023779) (lf 1376323)) (node (lf 1335331) (lf 15369543813) (lf 16577781943) (lf 1867883)))) (node (node (node (lf 1204359) (lf 8412490009117514285188) (lf 1695949) (lf 141304224522429)) (node (lf 96217938911367) (lf 12819243183) (lf 14832836805) (lf 3277149)) (node (lf 47830433718279) (lf 1531963) (lf 16980353181) (lf 10603487262)) (node (lf 103914386186389) (lf 4228341791) (lf 1958123) (lf 105565330604086))) (node (node (lf 10000375941) (lf 8486322024707295297670) (lf 14832771277) (lf 3162371)) (node (lf 1204243) (lf 106114751766697) (lf 423386199232135190) (lf 83572547584016)) (node (lf 118209782161559) (lf 35738222026781) (lf 6375989279) (lf 1376419)) (node (lf 7010483411371519295630) (lf 35738289143856) (lf 16040714415) (lf 12885778496))) (node (node (lf 13355835527) (lf 1532077) (lf 14966989007) (lf 3326229)) (node (lf 29139004465171) (lf 12550840499) (lf 14967087323) (lf 86871619387416)) (node (lf 1677885448) (lf 95509714816837451367415836) (lf 141302345490641) (lf 1867939)) (node (lf 88521223381137) (lf 1597507) (lf 2056439) (lf 123159664394326))) (node (node (lf 756683911430455428) (lf 12684992677) (lf 123709085573265) (lf 3178813)) (node (lf 99516071190661) (lf 103366241173652) (lf 68725718491165) (lf 86871887822876)) (node (lf 102815008776339) (lf 139100905906333) (lf 125909249589412) (lf 1867944)) (node (lf 811043) (lf 5839052807) (lf 8389615707) (lf 1925350))))) (node (node (node (node (lf 286725) (lf 1351717) (lf 963883583311200390) (lf 16980598971)) (node (lf 112710479126669) (lf 15906218125) (lf 1008921229322190992) (lf 3326271)) (node (lf 12147990677) (lf 34638307680279) (lf 16980353243) (lf 100066027552796)) (node (lf 981886983952629915) (lf 1564735) (lf 1108016365720846502) (lf 100067638165556))) (node (node (lf 873787397950718084) (lf 96218610196615) (lf 1794255) (lf 1139548160517701820)) (node (lf 26939175854089) (lf 16040583343) (lf 120960776290452) (lf 3309923)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 6510338139) (lf 105563719991326)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 16980484325) (lf 15302311990))) (node (node (lf 13221798021) (lf 792726454291169416) (lf 15906611405) (lf 3260675)) (node (lf 12013707411) (lf 106114751733905) (lf 9076798002144061571222) (lf 98965710602256)) (node (lf 118208171532423) (lf 35738221977645) (lf 123710025097375) (lf 12885426211)) (node (lf 8191210140077751713934) (lf 106115691421857) (lf 15906513073) (lf 15033172035))) (node (node (lf 1122313) (lf 1053944579064430754) (lf 13893165199) (lf 3309861)) (node (lf 10182728842672787832836) (lf 6863008549520194945170) (lf 14967070875) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 9445746397716005191888) (lf 1335403)) (node (lf 123708011454621) (lf 1614019) (lf 2056403) (lf 138552827412566)))) (node (node (node (lf 286739) (lf 125905692598437) (lf 5436399625) (lf 68726792364093)) (node (lf 918828892453707908) (lf 3288719375) (lf 12470404365078690807826) (lf 3244363)) (node (lf 17044108140563) (lf 34088551759894) (lf 16980386013) (lf 117658213859356)) (node (lf 51129237069845) (lf 35738356211759) (lf 9076870067985174806694) (lf 117659824472116))) (node (node (lf 2483200005) (lf 127004935774343) (lf 1053962173398220994) (lf 8188051518)) (node (lf 114908697059465) (lf 1369121227842879504) (lf 1761367) (lf 3244399)) (node (lf 100615582834835) (lf 16845873339) (lf 6510338127) (lf 123155906297886)) (node (lf 1302559) (lf 106115691307167) (lf 16980484269) (lf 138550679928886))) (node (node (lf 2617434119) (lf 385069) (lf 5436465223) (lf 3178765)) (node (lf 14161207443) (lf 1466419) (lf 15101272279) (lf 117657408552976)) (node (lf 7895918115861830975622) (lf 68723839311917) (lf 1843297) (lf 1335363)) (node (lf 123705863954589) (lf 141300197728433) (lf 1153052362329948336) (lf 1884227))) (node (node (lf 1677860873) (lf 7315267629) (lf 8781650092566125265038) (lf 3162411)) (node (lf 10268876947) (lf 32988906012692) (lf 1810525) (lf 117657945423896)) (node (lf 972865490711117960) (lf 139101174472885) (lf 9445746397715736690848) (lf 12080971828)) (node (lf 123708011454609) (lf 1613893) (lf 1728691) (lf 15772418144)))) (node (node (node (lf 1204357) (lf 125906229502117) (lf 647235) (lf 563017030879117372)) (node (lf 113809185431687) (lf 4228243471) (lf 14698602707) (lf 3227987)) (node (lf 30238650343447) (lf 1107986125593821334) (lf 139103322218653) (lf 10469859356)) (node (lf 414364153013288972) (lf 4362592303) (lf 876643) (lf 12080472116))) (node (node (lf 10000343173) (lf 127005875298439) (lf 6241755205) (lf 141304224555201)) (node (lf 7674638256168252850316) (lf 106114751783057) (lf 51682885648406) (lf 3252619)) (node (lf 118208171548823) (lf 16845856923) (lf 52232909938719) (lf 15771877406)) (node (lf 423372451913875470) (lf 864796144299262110) (lf 1648378493627121710) (lf 123158187999296))) (node (node (lf 10134560903) (lf 483363) (lf 7449731143) (lf 3178773)) (node (lf 1220629) (lf 3959873587) (lf 123159866687640) (lf 15771762704)) (node (lf 1677901844) (lf 68723570810909) (lf 6510329936) (lf 15033172003)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 1007667) (lf 1597547))) (node (node (lf 92919001325701) (lf 11879686309) (lf 53331750395921) (lf 3309867)) (node (lf 86321931657349) (lf 103915996995749) (lf 68725987057741) (lf 10201423896)) (node (lf 120407194837147) (lf 103915996946589) (lf 130307497435301) (lf 1597608)) (node (lf 303139) (lf 1026932878448541828) (lf 16577650871) (lf 1925348)))) (node (node (node (lf 1335431) (lf 8412526040113556504708) (lf 1679555) (lf 139104127525053)) (node (lf 113810124955783) (lf 12819226791) (lf 14832836757) (lf 3293533)) (node (lf 47832447000599) (lf 4228358203) (lf 139103053652125) (lf 10940039198)) (node (lf 121508719730843) (lf 4228309039) (lf 1925347) (lf 12214362166))) (node (node (lf 11074117765) (lf 92919941079177) (lf 15906513101) (lf 3187075)) (node (lf 1543675923) (lf 11879686313) (lf 119311441649815) (lf 85771570872336)) (node (lf 100615985488019) (lf 68723839311931) (lf 123710025195735) (lf 12080021539)) (node (lf 8191075032088930599054) (lf 4362584124) (lf 17248936173) (lf 15772155968))) (node (node (lf 11208417415) (lf 1532079) (lf 16040730831) (lf 3227927)) (node (lf 15944596496389) (lf 12148170899) (lf 16846135515) (lf 10200834072)) (node (lf 88520954929289) (lf 106115557187765) (lf 123709890961569) (lf 1884195)) (node (lf 106113677893785) (lf 565315) (lf 2023651) (lf 15302574166))) (node (node (lf 9887797121270329483268) (lf 11611185293) (lf 14027448465) (lf 3244349)) (node (lf 10268876933) (lf 99517749035156) (lf 12839366271999406604316) (lf 10469269532)) (node (lf 120407194820755) (lf 7084401006900703232156) (lf 1062975421309026468) (lf 1884328)) (node (lf 1351843) (lf 127008023109831) (lf 8389615675) (lf 16913318012))))) (node (node (node (node (lf 548869) (lf 29140078338053) (lf 1035941177349128326) (lf 16846119099)) (node (lf 95118293049477) (lf 1433647) (lf 1728595) (lf 3350935)) (node (lf 12147925125) (lf 34088551858214) (lf 14832853149) (lf 105563585773596)) (node (lf 981886983818403986) (lf 35738356244535) (lf 1071983720075411622) (lf 105565196386356))) (node (node (lf 1089541) (lf 127005338443943) (lf 1925327) (lf 1153060608667254972)) (node (lf 44533509398543) (lf 16040452239) (lf 118761350267028) (lf 3178861)) (node (lf 84023517438318590189256710) (lf 12819341499) (lf 53332690034719) (lf 10603749406)) (node (lf 8117414157133615939724) (lf 106115691405471) (lf 15906676941) (lf 15436529718))) (node (node (lf 1105927) (lf 92919873962120) (lf 14832738445) (lf 3293443)) (node (lf 14161191059) (lf 12953460905) (lf 9076770979996205891734) (lf 100065222246416)) (node (lf 118209782210711) (lf 35738221977629) (lf 122610245099679) (lf 12886237248)) (node (lf 88521357631641) (lf 141300197744829) (lf 140753462198480) (lf 15033983072))) (node (node (lf 1677795335) (lf 1417261) (lf 16040845519) (lf 3211559)) (node (lf 10182836929063844724740) (lf 1482805) (lf 14698569883) (lf 105563317338136)) (node (lf 972865490711134356) (lf 139100906021021) (lf 8302034753247350751392) (lf 1925283)) (node (lf 106113677861009) (lf 1630403) (lf 2056371) (lf 15302656096)))) (node (node (node (lf 548883) (lf 99517145063557) (lf 663561) (lf 68727664902236)) (node (lf 1171471) (lf 7449485359) (lf 1761491) (lf 3260747)) (node (lf 30238247673875) (lf 855784546461073558) (lf 15101304989) (lf 123155772080156)) (node (lf 51131384569877) (lf 35738356211743) (lf 1925227) (lf 123157382692916))) (node (node (lf 4630683653) (lf 100617059360903) (lf 1679437) (lf 7382745150)) (node (lf 6493974569610265067656) (lf 106114751783081) (lf 52232641470487) (lf 3285391)) (node (lf 118207768879251) (lf 12819325083) (lf 53332689936415) (lf 15302115358)) (node (lf 279240221072211982) (lf 105015911309471) (lf 139104127590605) (lf 12885450816))) (node (node (lf 4765048839) (lf 368675) (lf 6376005711) (lf 3244301)) (node (lf 12013756563) (lf 3691421747) (lf 14564384921) (lf 123154966773776)) (node (lf 7896026205551422750854) (lf 68723839311901) (lf 53332622934096) (lf 1597603)) (node (lf 88521357598865) (lf 869299194305052832) (lf 140753461969072) (lf 1884355))) (node (node (lf 92918464454791) (lf 4094009381) (lf 1712209) (lf 3195179)) (node (lf 99516339626131) (lf 29140413874196) (lf 68725987057755) (lf 123155503644696)) (node (lf 1269787) (lf 106115557073053) (lf 9445746396616225063072) (lf 12215189558)) (node (lf 8265006124671624773776) (lf 15369609413) (lf 1126035161941164210) (lf 138553498501216)))) (node (node (node (lf 1335429) (lf 125906229436549) (lf 745551) (lf 68726725247036)) (node (lf 96217938927759) (lf 7449600047) (lf 14430134419) (lf 3277139)) (node (lf 47830836387863) (lf 1107989974220062870) (lf 16980353229) (lf 15771861020)) (node (lf 88521223397517) (lf 4362592287) (lf 1007723) (lf 15772057652))) (node (node (lf 11074084997) (lf 6715398561535624495238) (lf 7315628109) (lf 17248821441)) (node (lf 7674638256168252850312) (lf 12953460911) (lf 47834259308566) (lf 3187075)) (node (lf 100615582834823) (lf 1548349) (lf 6376054863) (lf 138549069316126)) (node (lf 105014166282395) (lf 860289795624386718) (lf 16040911055) (lf 15302393920))) (node (node (lf 11208302727) (lf 10994736881380318609442) (lf 7449862223) (lf 3227925)) (node (lf 15944596496403) (lf 3691405331) (lf 6376104027) (lf 138548129792016)) (node (lf 13745371906056) (lf 68723570745373) (lf 6510313552) (lf 15033720928)) (node (lf 123705863954577) (lf 1153027620231053472) (lf 679987) (lf 16912449603))) (node (node (lf 92919001391241) (lf 12685025453) (lf 6510223377) (lf 3326251)) (node (lf 99516339658901) (lf 103915996881045) (lf 53332555702301) (lf 15771828248)) (node (lf 102814874558611) (lf 139100905971885) (lf 129757741859012) (lf 14362673238)) (node (lf 319523) (lf 1630279) (lf 2056315) (lf 16913301628)))) (node (node (node (lf 1597575) (lf 1368103) (lf 1794253) (lf 1153060609606910172)) (node (lf 113811198828687) (lf 11745419407) (lf 14564237461) (lf 3342685)) (node (lf 47832446984211) (lf 4094124083) (lf 9298167940976811278492) (lf 11275583518)) (node (lf 121508719763613) (lf 4228309023) (lf 2056427) (lf 13087719478))) (node (node (lf 13221601413) (lf 97318121808009) (lf 14832738501) (lf 3195139)) (node (lf 5570207763) (lf 106114751766673) (lf 118211661586583) (lf 86871082516496)) (node (lf 118208171532435) (lf 33539064504349) (lf 123710025195679) (lf 12080930868)) (node (lf 8191210140627843104918) (lf 4362584112) (lf 16040960209) (lf 138551351017536))) (node (node (lf 13355901063) (lf 1925295) (lf 14027448463) (lf 3277079)) (node (lf 29139004497941) (lf 12550856883) (lf 14832853147) (lf 10939990040)) (node (lf 119307280507017) (lf 106115557187741) (lf 123709890896033) (lf 1884323)) (node (lf 123705863938201) (lf 581699) (lf 2023635) (lf 15436791894))) (node (node (lf 86321394720901) (lf 15906218149) (lf 15101206733) (lf 3277117)) (node (lf 12147957909) (lf 846776247694688404) (lf 12839492372788972978204) (lf 10940022812)) (node (lf 120409073901723) (lf 9298023808194401697964) (lf 129757741613220) (lf 1376363)) (node (lf 1368227) (lf 118211393151111) (lf 1007707) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5a401c38f0779 0xc4a187c30f0bc2 0x17e4316431785b2 0x682403c39f100b) (w 0x18b2404c27b04fa 0x110c045480b8ba6 0x203e2988806901b 0x20462f085eb0b09)) (q (w 0x2ca409c11d02a9 0x256216808d012a 0x12942d2804307e9 0x1244301861f0946) (w 0x205e2ea8308902b 0x14fc21648198c5a 0x175c25a481b8a8a 0x207e1678308903b))) (q (q (w 0x4c401248218246 0x48c25b48238256 0x130c2ef84c8904b 0x132606f82ec8987) (w 0x20a62eb8827868e 0x20ae3cc85a50f21 0xe9e1d383ad04c9 0x1292416c1d102d5)) (q (w 0x1ae4345482f81fe 0x7ac0e8872c8d17 0x20ce26987789063 0x18a241ac5a50aed) (w 0x150c26248378bf2 0x20ee2e986289073 0x99241ec5f90c55 0x7f410582110fea)))) (q (q (q (w 0x21061c8862c907f 0x89413248438bf2 0x211e0ee86fa908b 0x154a424c0ff0e05) (w 0x178417d45538a52 0x213615d82649097 0xefa427c2cf05dd 0xb1c1ec48518722)) (q (w 0x21562ea862890a7 0x189a42bc0ff0ed9 0x1a8434848598b4a 0x216e12b84190cea) (w 0xbea42ec2290629 0xc4a42fc0f305ba 0xdb43114861870a 0x13b419b862290c7))) (q (q (w 0x19da0c8c1930322 0x129233bc2570c96 0x202c2594865891e 0x21a6114830e90cf) (w 0x1552435c60504c9 0x1ad432e486d8a52 0x212607c88488cbb 0x1c7a437c51b0949)) (q (w 0xb6417d4871838e 0x21d613a826490e7 0x21de28e85ab0c4d 0x21e63c781eb0f0d) (w 0x21ee10882c70495 0x21f60ef81c70e59 0x21fe0fe81ff048d 0x130a440c1df02c9))))) (q (q (q (q (w 0x17fc31648838a86 0x177c2f68314910b 0x22262ea862c910f 0x1592445c1d102c5) (w 0x19d412b488d8a22 0xc9c14e83b68ceb 0x224616385ce911f 0x224e2d682bd0ba1)) (q (w 0x5b244ac80b0969 0x9244bc1dd01ee 0x4bc38ec71d0e52 0x1caa394c1350272) (w 0x1ca43a987c31046 0x208e2fa83148e53 0x22660ff82010e86 0xf6244dc2c70491))) (q (q (w 0x184a44ec1dd06e6 0x228627c889f86aa 0xbb2451c3910779 0x17e430948a5859e) (w 0x22a62fc8610914f 0xe4418348ab8b42 0x3d607a816c915b 0x6ec23084e50a95)) (q (w 0x1adc33648af8386 0x193603e82570c9a 0x12ca458c6070bdd 0x1a2c35548b38a52) (w 0xe54345c5b50832 0x19c435a8640916b 0xddc13248b78022 0x13bc2a848b986ca)))) (q (q (q (w 0x22f616782ea9177 0x13aa45fc2d905f9 0xbea460c1750a12 0xb3c18348c3866e) (w 0xd9c1bd8264918b 0x6f419783b2918f 0x192c32443b38386 0x192e16e80d28c93)) (q (w 0xbec1d7827b04c9 0x232616c831705fa 0x181c465c2df0bdd 0x233e16f8264919b) (w 0x2312468c5f90c1d 0x180c2f748d38722 0x235e1d283d291ab 0xe9a46cc11702b1))) (q (q (w 0x72c1ec83d706de 0x190c320801091b7 0xa7414c83d08c83 0x237623785c68c87) (w 0x184a46fc173037d 0x14c439548e1866e 0x125445848e38a52 0x239e2d085ca91cb)) (q (w 0xc4a474c10b02a9 0x233e0ff8231119e 0x17ba475c2d905f1 0x89c13248ed8662) (w 0x23c61c2862a91df 0x183a45bc8b704ad 0x11dc2ab48f38b42 0x19c6338825691eb)))))) (q (q (q (q (q (w 0x992346c68d0831 0xd8c13248f786ba 0x5d4275437586ea 0x23ee13d82fa91f3) (w 0x2102172c0cf05c9 0x1b436148fd8baa 0x24062d8857891ff 0x18ee31e863b0021)) (q (w 0xc5a31ec10b0971 0x7541e74903870a 0x10161f38404920b 0xc2a483c06b02b5) (w 0x13b42524909859e 0x15ea486c0d51217 0x175c25b490f87e6 0x244e29485509223))) (q (q (w 0x101248ac5210989 0x5c40d2491780c2 0x246e04180b49233 0xbb448ec5d50c25) (w 0x248616180b4923f 0x1dda491c0d50951 0xb842f749258a52 0x5c406949278926)) (q (w 0x8ac3b8492981e2 0xd3c451492b8f36 0x18562fc8614925b 0x692497c10b02c5) (w 0x3540b3493182ea 0x24d624784c49267 0xcd619a83330bdd 0x1c1a49bc32b06fd)))) (q (q (q (w 0xda447b493986aa 0x24ee24784a691ef 0x18b249ec34f0781 0x53249fc539072e) (w 0x23da0a6c021003a 0x25061eb83d3056a 0x13024a1c097016d 0x125c26349458a82)) (q (w 0x9924a3c5f50282 0xc521afc35f06de 0x16124a4c05f00c2 0xa7411c494b8ae6) (w 0x253626f81868473 0xc5418989490471 0x201a11cc13b098e 0xea41af49498a72))) (q (q (w 0x235a4a7c3d707b2 0xb0415b826506be 0x206c39048d7929e 0xe9a40dc78b0f2e) (w 0x253e1e983d90582 0x22624a8c5430ad9 0x8e611c89538276 0x255623c85410ad9)) (q (w 0x59a4abc3f70b19 0xf5a4acc16b006a 0xda447b83a70532 0xf6415f83a692b7) (w 0x25c154495d87a6 0x23dc4ad83a7056a 0x9924adc95d06d2 0xf641d283a90582))))) (q (q (q (q (w 0x8c4188495f87a6 0x258e31b85c892c3 0x24d24b2c3a504c9 0x16943104967899a) (w 0x21d614d887492d3 0x70a4b5c0590b11 0x3fc253496d8136 0x25c62f582f892df)) (q (w 0x25ba4b9c5eb05f9 0x19240084975891e 0x15cc2f885888c93 0x25e615b88f692ef) (w 0x23da4bdc2350629 0x25f61ec83d70752 0x2da4bfc0970385 0xc9c1da49818126))) (q (q (w 0x260e10b82fc876b 0xb6418b829d0629 0x261e2f98960930b 0xed24c4c5f3062d) (w 0xbf218bc317130a 0x232418b43b591f6 0xc5e16c82fb130a 0x23260ec83a707ad)) (q (w 0x129247dc30312a5 0xd8413249538a1a 0x15cc2c1498b86e2 0x263e01c84a6931b) (w 0x26462ef80fd02da 0x24fa4c9c3ab061d 0xe5c1df49958bf2 0x1eb41a78704932f)))) (q (q (q (w 0x25f44bc895e9333 0xda416083d892f3 0xb6416e814e92fb 0x267629c88049337) (w 0x267e01e827d0435 0x267a406c03f1019 0x167c304499f83fa 0x101e1f384068c13)) (q (w 0x8da1fac3e507e9 0x7fc11d423783fe 0x10261f384088477 0x86210dc1fd0435) (w 0x7f410e421983fa 0xb9619982e4843b 0x21d24bac4cf12e9 0x16442d1487583fa))) (q (q (w 0x8860fb82208b47 0x16d2246c3e10919 0x16542b845b58b26 0x8260fa82088ae3) (w 0x2572467c5f3119d 0x10a440a495d83aa 0x268627c8550902b 0x8e24adc1d512b5)) (q (w 0x7c04a42398606 0x191e3238010812b 0x4231fc63f0021 0x19b412b40118c8a) (w 0x19b633782568c8b 0x106212bc67304ad 0x1a3c20c466f8d12 0x1a2634884188ce7))))))) (q (q (q (q (q (q (w 0x123220cc6930831 0x1a5c246468f8d2a 0x1a463518570891b 0x1a022b8c6a50ae1) (w 0x1adc32246818d6e 0x19be35b866e8c8b 0x18fa330c6b90cc1 0x1ae4336463f8d72)) (q (w 0x195e35a86568cdb 0x19a2331c6b50cc5 0x1ad434746698d6a 0x1a4635a86908d1f) (w 0x95a008c6af0021 0x1abc33942578d5e 0x194635086508ce7 0x191a349c6a10d39))) (q (q (w 0x1a8434446478d42 0x1a1634386848d13 0x9232dc6870cb5 0xfa401244238846) (w 0xf961f2802487d3 0x92343c74b0049 0xf6c01246958faa 0xf9e1f3802487b7)) (q (w 0x921f5c3eb0049 0x10a4012441d883a 0x1a5e3ba80248853 0x9234ec7cb0049) (w 0x1f6401246a18f62 0x1a963e180248d47 0x92357c79f0049 0x1bac01246b58f9e)))) (q (q (q (w 0x1ae63e380248d6f 0x92375c78b0049 0x8c21640258e16 0x1c2e3a7842c8047) (w 0x10b200cc0190859 0x1d9c385401f803e 0xb9610082e4885b 0x1a52343c1f30d0d)) (q (w 0x1d341ed46958eca 0xfae10183ea87b7 0x1a422b8c1fb0ae1 0x1cec34b469183f6) (w 0x1a763ad869c8d2f 0x1a8a350c7470d41 0x1d4c35246a38ed6 0x1abe3a186ae8d4b))) (q (q (w 0x1ada35ac75f0d69 0x1d5c35c46b78dbe 0x1bae39f86ea8d73 0xc3a012c6ff0049) (w 0x107c40a470b919e 0x8e62fa82388e97 0x1a8204ac0130129 0x15f23a7c137025a)) (q (w 0x13b42f486170b42 0x1c622bec4ab094e 0x22da3b3c3470692 0x86a3bac2d305a2) (w 0x1e2e17e83b5006e 0x1e7e09b812d07c9 0x1ec61c781230611 0x8ac3e1c5f30b11))))) (q (q (q (q (w 0x181415e837c8f8f 0x1694313861f0ba2 0xb6c2d483808f97 0x25cc18082fd0af2) (w 0xe7c41047cf8422 0x1f6616e82fc8fab 0xe5c1de48158422 0x190245bc3471043)) (q (w 0x12d425c848b07f6 0x268e16787b0919f 0xb644d2c20f05f9 0xd241a78702934f) (w 0x26ae23c85649353 0x20bc4d6c49307c9 0xd3c40149af8956 0x4dc09686ea9363))) (q (q (w 0x26d611585849367 0x25924dbc51b0c4d 0xf641e982b5057e 0x26e61d483d692cb) (w 0x17dc2c685b30c55 0x10417c49bb8bc6 0xc044cf81aa8083 0x188c13c886a933f)) (q (w 0xad413242798c4e 0x43c32042b5857e 0x21ae1c283ce857f 0x56a442c5251109) (w 0x45440c49bd81ba 0x12544604819873e 0x34a460c6030a8e 0xb7424b89bf827e)))) (q (q (q (w 0x197a077c0ef02e2 0xc22008c1290022 0xb5e087812985ae 0xc224e0c5250aa1) (w 0x181431149c38bae 0xd6c12b867e938b 0x270627889c086b7 0xfd24e3c4430119)) (q (w 0x179c22082ff008a 0x41431186270952 0x18ba4e4c48f0a36 0xf6a4e5c39f0a62) (w 0x12924e6c0f3020e 0x12924e7c51b020a 0x35c32349d1820e 0x7c01186a093a7))) (q (q (w 0x175418349d58032 0x27661cd862c93af 0xc2215fc119057d 0x18443ff49db822a) (w 0xfd24eec5910b2e 0x165c30749df807e 0x278e16a85d893c3 0xd0c4f2c5fd0c25)) (q (w 0xa2c147862a8687 0xa2c147862e93cf 0x27ae06a815a93d3 0x279a4f6c3ff003d) (w 0x275e145828913ae 0x1a8a4f7c6450cf1 0xc324f8c1490282 0x27824f9c28b0512)))))) (q (q (q (q (q (w 0x9ac30b49e18b22 0x27de19e89e493eb 0x23aa4fcc4710d19 0x18cc3d749fb86da) (w 0x18a24ffc7d713fb 0x18b2500c5970b26 0x28161c58a038c02 0x18a2503c48f0951)) (q (w 0x2826296855508a2 0xf92505c38b0779 0xe241de4a0d808a 0x14c42a84a0f867a) (w 0x8c00f869c9423 0x9b44fa4a138032 0x28561ca83be93eb 0x12a24c0c1d51301))) (q (q (w 0x18b250bc48f020a 0x7f45064a19870a 0x286e0a38318941b 0x16d24eac7bd13a9) (w 0x14b43164a1d8d5a 0x2886300862a943f 0x147a511c1150615 0x2d2512c4a7087e)) (q (w 0x23c2513c09908fa 0xff42364a298b66 0x152404c847d0b6e 0x1a2435485a288db) (w 0x28b635985b49457 0x282a517c5a10ba1 0x8c42c24a0b867a 0x7c3524a318b72)))) (q (q (q (w 0x28ce3f180230032 0x155c2d985a111b9 0x181431248dd8c1e 0x28de3298090946b) (w 0x21ca47ec8fd0611 0xf5251cc36b020a 0x18a251dc2cb03aa 0xa841324a3d8b66)) (q (w 0x178c30285890b06 0x28fe31386230b5a 0xf42520c11502b1 0x10fc1fa4a43870a) (w 0x3cc522c4a5094e 0x16e42c54a47802a 0x22e42d686209493 0x17c0a54a4b84ca))) (q (q (w 0x28320a5c4c50982 0x641fa4a4d803e 0x1294253843f149f 0x14b4292868894a3) (w 0x14b4292868c94a7 0x250415288f694ab 0x256e0ea895d12b6 0x99223ac4750aad)) (q (w 0xbe252bc2c1056e 0x9252cc20103fa 0xc0252dc105020e 0x3cc1f34a5d86d6) (w 0xe3c29888fc94bf 0x296e0798a5a94c3 0x8da47ec39111f9 0x298e2c485830542))))) (q (q (q (q (w 0xfa2020c04105f5 0x25c05a4a65892e 0xec44b04a678572 0x4141ba82fa92c3) (w 0x29ae04980ae94d3 0xc22536c1150e55 0xfd2537c115071e 0xfdc2084a718882)) (q (w 0x27be4f782ac94e7 0x1a8253ac0650489 0x2dc05c809300fe 0x14be297855494ef) (w 0x184253cc54d0c71 0x641f34a7b8692 0x129c28585010182 0x155253ec05f0946))) (q (q (w 0xcc0464a7f88ee 0x282019c0b5016e 0x2360df81bd0546 0x12aa540c6310c3d) (w 0x169430f4a838a1a 0x262c52b89b8950b 0x25ea543c95f06c2 0x1164202497b8be6)) (q (w 0x2a2e19581869513 0x20e626881351071 0x25aa546c5a10afd 0x169c2e8496b80ae) (w 0x2a4629889a0951f 0x5b2549c633150d 0x221c2634a9580e6 0x118420348878276)))) (q (q (q (w 0x2a6626384c5152f 0x5b2039c0730d2d 0x15ea54dc16700aa 0x12442544a9d92e6) (w 0x16a410a8578953f 0x2a8e2b985789543 0x131a552c5730aed 0xe144ce4aa7891e)) (q (w 0x44408d86489553 0x2aae3468419119e 0x189a556c4cd10c9 0x5245534aaf8a1a) (w 0xd344fa83c09563 0x7dc0fc830693eb 0x2ad608e84b69567 0x104455bc06d0d95))) (q (q (w 0xf741ef846f0906 0x2ade55b81589573 0xf7c55a4abb83c6 0x17e43eb4abd87c2) (w 0x15a4560c635157f 0x2b162b985ee9587 0x1762563c3910611 0x15cc3e64ac98bf2)) (q (w 0x128c02184a49597 0xbec16e8a0c959b 0x37c0aa4acf8602 0x2b4e56784a895a3) (w 0xf6a56ac9cd0949 0xa9c0e14ad78186 0x2b6e45987c095b3 0x2b6a56bc0fd15ad)))))))) (q (q (q (q (q (q (q (w 0xf7c56b84a5099e 0x2b7626f84e707c2 0x2b261f183e11591 0x14ac2a84adf859e) (w 0xf8456185d895c3 0xb3c2698ac387c6 0x137c56e87c503d6 0x1f22571c79d09ca)) (q (w 0x1044032877310f6 0x20ba43dc3dd07be 0x2b8c3c48ae589a6 0x137c2738add0f8a) (w 0x2b8e55e87c095bb 0x27342528ae7899a 0x422574c4df09ce 0x129425180c30086))) (q (q (w 0x2b42084c4df09ce 0x7943938709022a 0x2b9c1678ac303b2 0x137c2728ae90f12) (w 0x2b0e56e86e90f3a 0x5e41ed81030949 0x1f5a0bcc4df09ce 0x5e40844ac99592)) (q (w 0xbb406f87088213 0x27fc311833706e6 0x1c9a0bcc3b90fae 0x17e40bc4ae9822a) (w 0xf8416785d915d7 0x1e7426f84e907c6 0xbfa56ecadd0dd2 0x1c2450684f911c2)))) (q (q (q (w 0x1c9a470c17502fa 0x176416688e1101e 0x12a42fc83e307c2 0x238626f84e7139a) (w 0x1f5c1b689cd15a5 0x139c56e878911c2 0x2b0c3e2879d09be 0x2b0e1a388a291c3)) (q (w 0x189456ec3371145 0x2bbe2d287c895db 0x137c2748af195da 0x2b743114af38fae) (w 0x137c274863115eb 0x2be656b84a495ef 0x15aa57dc4df09ce 0x1e7257ec6310906))) (q (q (w 0x2bce47087af15e6 0xd3433680a5146d 0x283c4f98159035e 0x1d2420a83bf077a) (w 0x4541c7800b0fa2 0x6be2698afa814b 0x20961f083df1049 0x1f0451bc5f10f99)) (q (w 0x2b9c56a810895ff 0x139c3ce81af0dd2 0xd3c453410989be 0x5d438484f9035f) (w 0x2b560b780a50e4e 0x193257dc4cf15f5 0xef41e0838d0156 0x155c0ca89f713ea))))) (q (q (q (q (w 0x5d438484f9069e 0x2bec3e088250e4e 0x4243e28ad50dd2 0x1d2447087af15e6) (w 0x1e7420980070fa2 0x84418040ab82de 0xf841ef88b28213 0x65c19d8708832b)) (q (w 0x194c05980b70cda 0x29c365809100ee 0x1d2420a855508de 0x9ac155800b0fa2) (w 0x6d4146808f077a 0x1dcc1c783bf02de 0x1ebc3e287270a62 0x49c32e86708123))) (q (q (w 0x1f443a4881f0672 0xbea053c00f0016 0x49c18482cd15ae 0x1f443a482570cbe) (w 0x1e2419b800f0016 0xefc13589d7014e 0x278a005c151077a 0x29e1f183e10642)) (q (w 0xef405381ad0015 0x6543d780910722 0x2be2005c79d0f8a 0x2012048c4d1091e) (w 0x74c0c141978a42 0xf7c25d41b583be 0x2094393428d87c2 0xc8604887c103a6)))) (q (q (q (w 0x10561f083df096d 0x2b5c255803902c9 0x193603a87728977 0x105408584d30975) (w 0x2c04887c10642 0x134c25240918f3a 0x2441ed80c301a2 0x641ed40918016)) (q (w 0xc8623c80d18046 0x143c3eb81af0e11 0x244276850d035f 0x70a005c7af0016) (w 0x1dc3b9409188be 0x11dc36581e702c6 0xdac0c344bb90f6 0x1dc36546538656))) (q (q (w 0x1f1420884770ee6 0x58c0b3806509a6 0xf741ef818503a2 0x1f1457087c087bb) (w 0x197e27684d3099e 0x59c0f58a110f89 0x5ec39384ed0cbe 0x1f020bdc0c907ba)) (q (w 0x59c39384cf104a 0x3240bd81dd02e2 0x193444587268193 0x42c25b417b904a) (w 0xf6c1f083df02f6 0x2ac0058ad70192 0x19340b6417b8f3a 0x7740e8818287bb)))))) (q (q (q (q (q (w 0x1f0426783dc8c9b 0x3241ed864d02f6 0x1e74055800b15ae 0x5ee2f884c68193) (w 0x134c2678adb0f89 0x197e31b856a87bb 0xf761f083df07b9 0x42c445c1d102cd)) (q (w 0xf7c41284b70e4e 0x1f02470cad707c2 0xf7456b88e110ca 0x23860b8870887bb) (w 0x1e724f1c3730c45 0x2e064800b07ba 0x12ac21c845b01a1 0x7ac269856f0ad2))) (q (q (w 0x11fc19040c98fa6 0xf7608487728643 0x229a56ac2110ee5 0x1f2256bc7c509f2) (w 0x194c1ee4ad595aa 0xbf21eec0ab0f92 0x273456a83dd019e 0x194e28d862487bb)) (q (w 0xf8c1f085f70bb1 0x2b86331820895ab 0xd44054807d0c9e 0x56c17681910aae) (w 0x13b428687c5109e 0x5bc2098007150a 0xb3c56a870901be 0x2a630583b913fe)))) (q (q (q (w 0x646061810307b5 0x146c2ec85f702f1 0xf8c1f0860b0152 0xb3c3e48ac9059e) (w 0x2c37483dd0f12 0x24b438440a98f3a 0xbfc2f5890e87bb 0x85c1f98a07033a)) (q (w 0x294393817107b6 0x1ba455e87c102de 0xf6a0cec7af07ba 0xf740ce80c30202) (w 0x2a3430b41018f5e 0xfcc1028a0709da 0x1c9c0b883db05d6 0xb3c1a48191014a))) (q (q (w 0x5bc1ee81010f12 0x1ba43d78abd0f82 0x2a43eb800b0f92 0x230c1de41018f3a) (w 0x1ebc3ce83910f5e 0x33c06180a90323 0x2b0c47087268187 0x1292067c2cf14de)) (q (w 0x33c3c4419d899a 0x1e7400586e90186 0xd6a061c0a90f5e 0x275c16a82cf04d6) (w 0x17dc1df85d9077a 0xf84384851b15e2 0x182c1f187d10e92 0x273417d40cf8722))))) (q (q (q (q (w 0x1e24167882687bb 0x61c199832b07ba 0x1ba43d780ab0316 0x1e7400580a90186) (w 0x2a43d78101019e 0x1184263400b8f3a 0xb3c4ed40a9898a 0x129421f84a68157)) (q (w 0x40651284a48187 0xc82199c2b507a9 0xe7c05543218fa6 0x238628584aa8c9f) (w 0x276e260805f0989 0x514512c3ff0985 0x14542888183003e 0x116c00f4a8d8036))) (q (q (w 0x2be60a284ca95e7 0x159257dc5a50af1 0x16ac1fa4b018a42 0x1b40ac4b038b4a) (w 0x81406a857c960b 0x9222bec2eb05da 0xb544f74b0780e2 0xef418489f304d6)) (q (w 0x5640368391077e 0x1ba43ce87d10e92 0x1b2c03789809613 0x1c9c43d846f08ee) (w 0x1764167880f0f12 0x1dcc4ff82c70bf2 0x26063d783e307c2 0x2c263ce800b1612)))) (q (q (q (w 0x1d341d3896d04c9 0x13a40c3496d8fa6 0x17742bb4b0b8c0a 0xffc26184cb0936) (w 0x2bb426f8517003e 0x123c08587d30b4a 0x18e4067818b1616 0x2c244c083b90a9a)) (q (w 0x6c3ce81950f82 0x33a586c7c90016 0x2bb4067cb0b0316 0x18e42d5801b0a2e) (w 0x2c342728549003e 0x45439389810772 0x2c3e986e91612 0x6543e0854d0f3a))) (q (q (w 0x2c3607c886e9613 0x155c0c9847700f9 0x1e24073882f09da 0x19d432c8651068e) (w 0x275c053826b04ae 0x1f443a483bf077a 0x5bc209800f000e 0x133c247839102a2)) (q (w 0x123c2678b0d0e12 0x133c58640078f82 0x1c31c400f891e 0x176203ec54d0772) (w 0x29e1f183e1059e 0x20bc0b384df0c99 0x39e24784cf01fe 0x1e220c9c3a7079d))))))) (q (q (q (q (q (q (w 0x1f5c2fc80a701ce 0x6c03e87af13fa 0xbb203ec7c10272 0x1f4584441386aa) (w 0x1f63ce800b032a 0x188430f832b1299 0x17e43eb800f15de 0x39c3c480a70bee)) (q (w 0x189a073c1390036 0x137c00f464d95de 0x3fc41783ff0186 0x29c29087890986) (w 0x4e43e985f91086 0x1f5a1ffc4cf091e 0x1ebc25683ff000e 0x1794311400781ce))) (q (q (w 0x1e74003800a81cf 0x6543e0400780fa 0x139c26f84a487ff 0x1e00383fe8ca3) (w 0x271a146c1150519 0x2cc50381e106d2 0x1b2c27683d707a2 0x1941c2808f08de)) (q (w 0x6c443d8a7f0aa2 0xa343e081590366 0x5bc3938115058e 0x1b2c23b887a811f) (w 0x1f4c3a6808f12b6 0xcac19783d0811f 0x1b2c059c95b0302 0x23c163810514fe)))) (q (q (q (w 0x6c3e9874d0ee6 0x13b42a8408f8026 0x29c2fb8aeb0363 0x1ba40478789059e) (w 0x146c5458620811f 0x1f5c0bc8aef09be 0xb3c05385f70bf2 0x23d436541798036)) (q (w 0x2740e181d5051b 0x145c0c3801f065e 0x2c2c43184ed09be 0x19660a2801b0fa6) (w 0x272431385b112d9 0x196428d81cb02e6 0xdb42988727028a 0x11dc36546598a42))) (q (q (w 0x214c43d81e110c7 0x2ca0f0c36b0ee6 0x23d43b986cb058e 0x1c2427c87d30e9a) (w 0x1e2432c87d703c2 0x1f02059c01b02f2 0x1ba404780b30a52 0x2ce56f8788811f)) (q (w 0x132c0bcc4030f99 0x78655e87c1091e 0x2bfa32cc5211085 0x1e7400386e9157a) (w 0x1f040a2865903c2 0x1f5c0528abd0e4e 0x1ba4005808f0f5e 0x1e740b7807d000e))))) (q (q (q (q (w 0x1ebc00d80ce83c3 0x110400f40cf811e 0x66c0c48549140e 0x146c311861f0656) (w 0x66e272801b0fa6 0xcac00f85170c45 0x66c0c181870a92 0x66e00d87d309ca)) (q (w 0x1bc164847d0129 0x2740e181f10ee6 0x7c0a2825b065e 0x137c2228183030e) (w 0x6c3e986230c42 0x33c0cd8add0a9a 0x1c04787af03c2 0x256005879d00fa))) (q (q (w 0x33c04a851b15e9 0x1c005808f0f5e 0xffc0f0879d00fa 0x2b9455e86e8800f) (w 0xa0c0c3837d09ce 0x2c2c311861f0656 0x6c31883b90a1a 0x1c3e2879d0016)) (q (w 0x70c085841480fb 0xeb404d84e503b2 0xcac4c581870302 0x1f43d786350c46) (w 0x1f143e9874d0a1a 0x2c00d8b0b000e 0x15a42208af280fb 0x18c4047c61f0ade)))) (q (q (q (w 0x19442528a830bca 0x1f4c0ef84d301f2 0x1f1403e85150016 0x2ad4374407d800e) (w 0x1e741f083df00fa 0x132c21e89ec80fb 0x6242a181450ad6 0x176c2f2860509d2)) (q (w 0xdcc31386230036 0x18d43e9851503ca 0x13942a18182812b 0x7642668568819f) (w 0xcac311419b8c6a 0x2c2c31a819b0302 0x70a0c0c01b019e 0x7c0a2832f013a))) (q (q (w 0x15742888183030e 0x60404ec4df151a 0x6c3e98095019e 0x6c067809c812b) (w 0x6063188622813b 0x6c58581870656 0x1ebc57b87d3013a 0x13343e0409d812a)) (q (w 0x66e00387c500fa 0x276a0f0c6310f89 0x188a0f8c5db0bca 0x78428a85690332) (w 0x1f0404e819b03e2 0x2c00387c500fa 0xe3c0d9409d8f3a 0x14842a18727022a)))))) (q (q (q (q (q (w 0x1ba404a87af013a 0x1f143ce800b02de 0x25603e87c1000e 0x27600d800f019d) (w 0x33e31a81eb0ad1 0x2740bcc1790985 0x1f0404a84d10272 0x1c3e2800b00fa)) (q (w 0x134451b89da80fb 0x2761a783bc812b 0x66639381750e12 0x1f043eb89950722) (w 0x25627284e7012a 0xe440b780a50331 0x2563eb80950dd2 0x296201822d12ed))) (q (q (w 0x1dcc0b7c7c90f9a 0x1f020cccabd0f82 0x42c09c819b882a 0x1e244d488a48367) (w 0x59406a80ff01f2 0x96e038877283c3 0x6d40f0c1b303c2 0x134c0cc86e90036)) (q (w 0x1f5c04a81990dd2 0x1f143ce800b00fa 0xb3c2094095800e 0x134c0d9816a8333) (w 0x5e20dac1eb04b6 0x2af43e081450a86 0x159a0bcc1b50dd2 0x96e26f84e51572)))) (q (q (q (w 0x60c12d81ed156d 0x159c29088068307 0x60c0f28ab90a1e 0x6c0bc8727022a) (w 0x2543d781b50dd2 0x1c3e2807d0fae 0x1ba203ec79d0016 0x1ebc03e81b515ce)) (q (w 0x2c00387c5012a 0x2ba455d40078f3a 0x2b9c3ce400b839a 0x25616385d080fb) (w 0x1f603e84d30dd1 0x15e42d280ff0f9d 0x1dcc0f581df0422 0x123c4f584a482f3))) (q (q (w 0x1b2c0368abd0f82 0x2c384418383ae 0x15c03c400b9362 0xb1c0f6824b0486) (w 0x60c393800b0f5e 0x15e42d287d7121e 0x5e437487730422 0x1f5a005c79d00fa)) (q (w 0x18dc31887af1086 0x5e62b3856f0a42 0x5e20c1c01f0641 0x11e40c141b59572) (w 0x187c2b7860308fe 0x96e3e986310b4a 0x11e40c184e1105d 0x1f4c2b7856908fe))))) (q (q (q (q (w 0x283407989ae8643 0x15e42bb81e1042e 0x1ebc3a681790b86 0x96c3eb83210c6e) (w 0x1e7400581b50dd2 0x34a005cacb00fa 0x4bc07582dd092e 0x1ba40e98726836b)) (q (w 0xf841ef8ab5104a 0xc8624984a484b7 0x1ebc39389b10e11 0x2e00587c88657) (w 0x2a1bec1eb0dd1 0xaac51744138a1a 0x1c241a783c10c2e 0x13b420987d70a1e))) (q (q (w 0x104e00585610abe 0x1c9c36581151609 0x7ac0ec81ed0dd2 0x104e3ce84130f5e) (w 0xf5a068c01f01a1 0x10561598243053a 0x1dcc108885311ee 0x104c3e9874d0c6e)) (q (w 0x11e43e9818289c3 0x6ba272c43b0307 0x1f5a0d7c4ed0c62 0x6bc2b6850d0cb2) (w 0x13843d7850109ca 0x104c005807d0f3a 0x1f4c068400b8f92 0x6be09c8a2481a3)))) (q (q (q (w 0x66e09a810b0335 0x104e23f851302f1 0x1c9a270c3910775 0x73437487af14de) (w 0x1f02272c1df03ca 0x148429e84e78966 0xf7c05385f709d6 0x60c248800707c2)) (q (w 0x1394209850f02f2 0x1f40058789059e 0x23c06441798f3a 0x254c374849103d6) (w 0xbb406a80df0956 0x17e43eb8623066e 0x23e2fb82cf0fa6 0x15a42a2853f01a1))) (q (q (w 0x12ac374843903a6 0xbb439380d501be 0x23c3d783471006 0xdf2047c0a7059e) (w 0x22dc1cf87af0156 0x96c3e085430e4e 0x23e047856f0aca 0xf7c290854309cd)) (q (w 0x2b404640ab87c2 0x6f40b2805308be 0x74c05585670336 0x1c9c06a80df0dd2) (w 0x1ebc1a3880305da 0x1f4003808f1582 0x29c0bc8709059e 0x1f63ce800b0f12))))))))) (q (q (q (q (q (q (q (q (w 0x29c03e850d157d 0x2e00587890f3a 0x10f425185e50c3d 0x7ac2b6407d8872) (w 0x23e1678ac6811b 0x12544ed40ab823a 0x3261a482ea815b 0x5e624080850171)) (q (w 0x1c9c3e6846d0519 0x141406885510a62 0x2af43e084ed0a2e 0x19343ce800b0f8a) (w 0x66e16784c88307 0xdb41b987890e12 0x1f5c4ff8183066e 0x2b5a0c1c7af0f3a))) (q (q (w 0x195c33e425b8016 0x72c4298772851b 0x203c39387af06d6 0x60c2fc80a70f12) (w 0xdf63ce800b0f8a 0xdf438488c304b5 0xf8c1f085d9059a 0x60c2fc80a70f12)) (q (w 0x237441e425b8f3a 0x554384830509f2 0x1e2412d80d5020a 0xf842fc80a70bb2) (w 0x60c00587c507c6 0x26043ce425b8f3a 0x1dca182c00b0f8a 0x27344df83db134a)))) (q (q (q (w 0x1c9c3c482cd060a 0x17e440780a70bb2 0x2af43e0848f04b6 0x1c1f183e10306) (w 0x60e00587c50f3a 0x60c1668add07b9 0xee40c8425b8f3a 0x90a0c8c183139a)) (q (w 0x1f4c3a688b90566 0x1f443a489ee860b 0x194c384833b13ae 0xc141de83bf04d6) (w 0x1e741c888ad043e 0x23d42f387730306 0x60c5778aed09da 0x179c3ce800b0f8a))) (q (q (w 0x83c12d81911592 0x298439341918ee6 0xb7406989bf0216 0x1c4e6819107b6) (w 0x2c3e281830f3a 0x2b8c3b9816f091e 0x146c578416f8f3a 0x17e43eb8ac30e12)) (q (w 0x1e240c180a70bee 0x15fa053c79d02de 0x1e2406a884f040a 0x133c3ce8975094e) (w 0x5be24780a70dd2 0xadc0c1c5bb0b91 0x1ebc4ff89691316 0x1d341678ad51586))))) (q (q (q (q (w 0x1e742d2860b0fa6 0x130c29085508323 0x1e240da84230366 0x1f14003874d0322) (w 0x64605386e90016 0xfcc0c883fd0f99 0x1c2427685a502de 0x29c37484cf0a36)) (q (w 0x1f2428b850501a2 0x6460ca87c482df 0x5be0b787c10016 0x6ce09c812f07b5) (w 0x5bc3eb8adf0f39 0x12ec0f087ae84b7 0x1e741f981b307b6 0x133c07f800b0f8a))) (q (q (w 0x1ba44ba8007036a 0xcaa003c7c9014e 0x1e740ed81cf03ce 0x155c43180a70dd2) (w 0x2b6c00587c5000e 0x2c3e283e107be 0x1f5c276825b0f12 0x1d41ed400782de)) (q (w 0x101c260400b80e2 0x6ce116824682df 0x84412588150015 0x91c42283da83c3) (w 0x9dc005890f05b6 0x78440a897305fa 0x3fc3e482110212 0x29c37487d30e9a)))) (q (q (q (w 0x8dc2c240a78ee6 0x1e7405380b283c3 0x133c43240b38fae 0x2bb44ff423781fe) (w 0x1e241678ad50c3e 0x182c003879d014e 0x1e05987c90b4a 0x21d2053c4950989)) (q (w 0x92418a830f05be 0x1f343b9822b048e 0xc52059c0070fa6 0x8ac005825b85c2) (w 0x2e00387cd0ee6 0x12da182c5f30f99 0xf7c09d87c107c2 0x2ca195c0070216))) (q (q (w 0x1c2f9832b0016 0x2ce31888588017 0x1f32195c5f50631 0x17b4189400b8016) (w 0xf7628684a286fb 0xbf2209c22b0629 0x10c0b4443d81fe 0x16444340438072)) (q (w 0x24d222fc5f500ae 0xb3417644bb8bea 0x84407582fc89cb 0x13a613e821889cf) (w 0x1576003822b0f99 0x70c0e688270e11 0x1624231840500b6 0xb342f587cd0b0a)))))) (q (q (q (q (q (w 0x2c37480070632 0x1a2afc55d0a42 0x16a42bc4305860a 0x1f342b2c5730ac3) (w 0xec41d78265041a 0x1f143b983050abe 0x1c3e9874d07fe 0x45c393810b0966)) (q (w 0x1ba41ef83e1096e 0xc163e487c10016 0xc143c482d90629 0x42c00387cd0be6) (w 0xc141158772860b 0xf7c25b87cd000e 0x249a182c7c107c2 0x283413280d10c0e))) (q (q (w 0x15e42bb820d07de 0xffe00387d30e9a 0x169c13288cd01a1 0x100c2dc83ff0b52) (w 0x15cc4bb858507fa 0x123c2fa87d30e9a 0x1f24068c0070456 0xc1618287cd0ee6)) (q (w 0x1c9a1ffc211117d 0x42c08b830f0756 0xf841ef84b70aba 0x1576003800b0dd2) (w 0x15743e080d10f99 0x1f2418287af0ee6 0xc161a483bc81a3 0x29922aec81d0615)))) (q (q (q (w 0x17c426184c50806 0x84416d82f88abf 0x1936157884c8b87 0x231c2dc82b30b91) (w 0xacc12446518c4e 0x17cc1884657844e 0x161c2f884048cb3 0x135c20c467d8b0a)) (q (w 0x17cc46546cb886e 0xe641ce885a8e13 0x1e7602282188e9b 0x15e43e4c57704f6) (w 0x20962b987c68fa3 0x209e1b986330c4d 0x20be13288c71469 0x6400f80230d6d))) (q (q (w 0x3cc32548458dee 0x2074184464b8926 0x1924365484d823a 0x184c1768611005a) (w 0x1dd4176486385d6 0x21962fc88a08eeb 0x2841fe84690995 0x21ee570867088d3)) (q (w 0xd4c17582710c2d 0xc2c02784b6910f 0x14a444a44b7824a 0x7e406448bf8722) (w 0x234c3a248c383ea 0x2336461873c9197 0x225246ec6ab0b69 0x260a49ac539072e))))) (q (q (q (q (w 0x4dc096868701f6 0x4ec263494d85b2 0x25b608389a492b7 0x1a1a42ec14910b9) (w 0x139c18a80fb0452 0x253616c894d07fe 0x25de09b812d0d0d 0x1d624c0c5f30eb9)) (q (w 0x1a1a4a6c981129a 0xc5411480f312da 0x253436e88e905b2 0x45c49a494d81aa) (w 0x25364c0894c934b 0xffe4a683ff0eb1 0x1ce24a5c2311295 0x7a405b43ff87fe))) (q (q (w 0x20ec25a494d8906 0x7e40fb88ac9077 0x26c62d28aa2935f 0x17b417e49bf8422) (w 0x7c0118686938f 0x47418549c98032 0x27b61088afa939b 0x18924f7c1d107a5)) (q (w 0x19cc24649fd866e 0x151c2a489c893ff 0x7ac1eb4a258ec6 0x7e40fb89cc945f) (w 0x17e42948628946b 0xffc4d78740946f 0x23dc2e1826487ff 0x90c2bc82270b52)))) (q (q (q (w 0x1ce416385730422 0x1d143b181f30eb2 0x89c52443ff87fe 0x292608584ca8b53) (w 0x29862c384590cf9 0x170a0c9c1d10325 0xffc3ae4a6586ba 0xbc41aa86fc87ff)) (q (w 0x7d40fc80d501f2 0x1012178c3ff0e7a 0x58a537c58508c6 0x1a1a545c13700e2) (w 0x58c18a807505c2 0x2a362f9822b1516 0x4cc38d852b0971 0xfdc2048a8d0216))) (q (q (w 0x1d62204ca8b095a 0x1d54204875d104a 0x102603a816d09a6 0xe141e782c70e71) (w 0x2a2e3a281dd1566 0x1ce2546ca8d0e71 0x1d7454689770812 0x2a2c3a0874503ba)) (q (w 0xbac19b83550dfa 0x1cf40fa82f11186 0x2332178c1f907fe 0x141c4e4440987fe) (w 0x1012461c7630a32 0x161412485b712d6 0x15cc1158825058e 0x23363ae87590e72))))))) (q (q (q (q (q (q (w 0x23324b5ca6f0f8d 0x26042048745095a 0x23344e68740919b 0x7e40fb82f10dba) (w 0x2336185874085e3 0x1d5438d8a910df9 0x25de0f581d103ba 0x17cc412857314dd)) (q (w 0x7e417749818456 0x27361ff873d03ea 0xd1c311851b0df9 0x17942544a8b866e) (w 0x2ade28d8622951b 0x2a2e1ff8a8b0e79 0x7d4175833713dd 0x2acc1c283ff0e7a))) (q (q (w 0x48c38d89af0e8a 0x26be0fc81f70616 0xbc455cc6330ed1 0x1dc15889429577) (w 0x26bc55d88ca8563 0x1b741ff873d03ee 0x143407389529197 0x63c37e40e789a6)) (q (w 0x7cc4af81dd0aa2 0x1d624a1c3370ec6 0xd1c37e851b10b2 0x1cf429489430e8a) (w 0xbc43b4833707fe 0xd6414680e49287 0x954127800d000a 0x93c0c78912849f)))) (q (q (q (w 0xbbc4a186dc831f 0x1cf40fa81f905d6 0x93e465874107fe 0x33c12ac45b0add) (w 0x11043a2801f03d6 0x1a1c37e83dd068e 0x3e407685e50c06 0x39c557862301fa)) (q (w 0xffc39e8763066e 0x33e175850d09a6 0x7d40fc824f0eaa 0xffc39e82f10ed2) (w 0x18c43b440e78dba 0x63a073c0e705e2 0x17fc2ec418f85e2 0x93e0fd81f90912))) (q (q (w 0x1544146c43109fd 0x1a7c294824f10da 0x63c1a380e50cb6 0x39c3aa89cd05d6) (w 0x7d4006800503f2 0x161ff873d05e2 0xbac2fb86311515 0x7e40fa83ff0e7a)) (q (w 0x1ce4200882481cf 0xfd4343801f0eba 0x121c254803f0886 0x7ec3b180e70bb2) (w 0x5c40d58a350e82 0x146c0e681a502ea 0xcdc06a82f10ed2 0x1bf40fc81f505d6))))) (q (q (q (q (w 0xffc39e89cd01be 0x39e00289a50e36 0x20320c7c9130eaa 0xa141d584a90666) (w 0x189c0b987410bca 0x6ac0d28a350c46 0x35406f86fd06e6 0x1cf43b181f3139a)) (q (w 0x143431a800507fe 0xcce0ec82f10ed2 0x6ac2f289df0951 0x1bf4311885910ee) (w 0xbac06a80df066e 0x1cf40fa81f905de 0x143431a800507fe 0x1bf2221c2f10ed2))) (q (q (w 0x45c22181e515a2 0xffc39e83330e36 0x244c3aa4333800a 0x63e0c787450666) (w 0x282422685d31165 0x10c434c866f0887 0x37c1278555051a 0x1d843a48529139a)) (q (w 0x141ff873d05e2 0x17cc4a54005831e 0xccc0738744831f 0x1a1a002c0050eaa) (w 0x2c1c03a815d04b6 0xb1c2f9822b0492 0x1184115840681cf 0xbc63b189c8849f)))) (q (q (q (w 0x7dc085813b1199 0xcce002875103f2 0xffc39e81f5019d 0x39c39c40cf83f2) (w 0x1d8c0f98a870eba 0x131c230802281cf 0x30c28286870abe 0x1c403a848f094a)) (q (w 0x1ce442780d502d2 0x7d43b181f30be2 0x143a883ff0e7a 0x39e3ae80e70e82) (w 0x2452226c9331399 0x1d43438a7f092e 0x1b0439c816908be 0x1d5437e844d03b6))) (q (q (w 0x35417580cf068e 0x1cf40fa81f9139a 0x2acc3a085f507fe 0x39c3a280050ea2) (w 0x188419b82ea819f 0xffc39e81f503f2 0x179c189444d8b56 0x1d0451285f5089a)) (q (w 0x1d441cb83910e36 0x1d140678385000a 0x12ec3a0444d81ce 0x33c07387450722) (w 0xccc0028751089a 0x33e0028751099e 0x17442dd843905e1 0x11410c82b30b92)))))) (q (q (q (q (q (w 0xdec46385790aee 0x2a1442c85e30c06 0xffc3b181f30b4a 0x1742073c7590a36) (w 0x27320f9c5ab08fe 0x1b7407386fd01be 0x33e1ff873d019e 0x254a073c4830ad9)) (q (w 0x21da10cc48f099a 0x33c3b4444d86e6 0x67232dc409019f 0x1bf400287510a1e) (w 0x7e40fa82eb06aa 0x6761ff873d019e 0x1a7e32d88530e89 0x1c6c2988a431009))) (q (q (w 0x1ce4163869f0396 0x1bf419b865b0e8a 0x1d540fa82eb06aa 0x1cf42ec8487033a) (w 0x33c2fc81fb07fe 0x33e4e680d503f2 0x1d0417883fd1049 0x281c456860307de)) (q (w 0x146c2d287450c4a 0x1d440fc81f70c66 0x1a1a0cec0cf000a 0x92412182e1006e) (w 0x8ac20184bd062a 0x143a885f1104a 0x5d430485ee85e3 0x2892172c33505ca)))) (q (q (q (w 0x6fc0d081a5088e 0xe1408581cb05ca 0x288c559830b0e36 0x18e416382f10e82) (w 0x1d642f88573033a 0xbac19b81f70eba 0x1d44266848f01aa 0xbbc06f86fd000a)) (q (w 0x7d40fc80cf0e72 0x29520cec3ff0e7a 0x1d2400685250d1e 0x1b72006c0050ec2) (w 0x143a8819d099e 0x117c0768686833b 0x25dc0b3895902d6 0x143a8813b033a))) (q (q (w 0x230a172c0cf1572 0x1d6441284a507fa 0x143a8848f033a 0x273437e80d50eba) (w 0x33c31b87551142 0x1da42fc83ff0e7a 0x35406f86fd10de 0xb9436e848f139a)) (q (w 0x143a883ff0e7a 0x18dc06742e5833a 0x1d040fa884e85e3 0x7d61ff873d05ca) (w 0x15442ab84730019 0x17e42ec84a509da 0x7e4319848f0ed2 0x33c002875103f6))))) (q (q (q (q (w 0x3541788755033a 0x93c18a400d83ea 0x125c4a382e1098a 0x5a422f80750d0e) (w 0xccc45687410bea 0x143a881f903ee 0x33e0068745033a 0x123c204886f0ed1)) (q (w 0x33c36e80df0dfa 0x674002875101aa 0xffc39e800d0e8a 0x1ba2002c739139a) (w 0xf8c2b8400b8016 0x33e1f18690801b 0x25820cec6330899 0x2af400541f58be6))) (q (q (w 0x1f621d807c83ef 0x21720fcc5f51561 0x164436541fb8bea 0xb96282874a849f) (w 0x26ea178c5f108d1 0x72453b43338bb6 0x161c2ee858a866b 0x102616e84e687ff)) (q (w 0x27ea223c493148d 0x3744e9444d8416 0x8c526445f800a 0x16b416185d088d3) (w 0xc7418f830689cf 0x1e2c03883e88ae3 0x161e0fe85ed006e 0x284a2c5c11d02ad)))) (q (q (q (w 0xddc31346098fea 0x44425a43778b5a 0x1c411482468c73 0x1a1e0838a5e8cb7) (w 0x70c0e281c7030d 0x71607d8a94830f 0x1a4626981eb02d9 0x1d434fc3cb0495)) (q (w 0x1b0607f820f0602 0x92a365c2c707ad 0xf3610786cb079a 0x9021e1c3c30495) (w 0x166c47b864d0542 0xc041e183cc8dbb 0x3fc03a86c1041e 0xf3628f84a88787))) (q (q (w 0x1b0620e842907ca 0xb74360805d048d 0xdb417e82010bda 0xfd425446e986d6) (w 0x1c6e1638b068dfb 0x92441f82270fe1 0x57c37482c706ba 0x1932374c0ff0786)) (q (w 0x17c120858d0ff6 0x17b436e86c100ba 0xbf44b985e10402 0x57c37484090422) (w 0xd741b683c301fe 0x1a7c0b146dd86d6 0x17b434fc6c100e2 0x102410882fd0402)))))))) (q (q (q (q (q (q (q (w 0xdac1b683c301fe 0xb7434f46e98dba 0x3fc17e82010bda 0x1a7e1b5836d0786) (w 0xfa439cc225160d 0x1cf439c86c08e7b 0x193447b836b06da 0x7f41ae83c30fea)) (q (w 0x3fc36e86e90d3e 0x107c26f86fc8e73 0x107e249864b030a 0x3fc0b181d10e72) (w 0x1b741b5835d0786 0x161c36046fd8dd2 0xf322c3c1fd01fe 0x152c56c43cd87ea))) (q (q (w 0x111421d854b8b96 0x10e42a544458836 0x106c22284a90882 0x107c0be83a7079a) (w 0x1c42c384930c96 0x23dc32686fd02c2 0x1ba434f81fd0fea 0xdb41ae836b0dba)) (q (w 0x133c1e180ff06d2 0xf3408487f4879b 0x203c397444181fe 0x21cc08487f70f4a) (w 0x11040c9863301fe 0x3fc180820b058e 0x922222c3cd14b2 0x1114429864302c2)))) (q (q (q (w 0x82c163844104ca 0xbec52c830105b6 0x22521e6c0ff079a 0x11060918539073e) (w 0xf3407f81090fcd 0x111611282408213 0x1c435c8409083d 0x1fa220fc0ff02be)) (q (w 0xf0c20f8249044e 0xd7432688f706d6 0xf3408487570fda 0x1ae420487e68213) (w 0x107e1e183cd00e2 0x152e098812b0d71 0x4240e8841f02c6 0x4261e180ff079a))) (q (q (w 0xf0c1248b070b0d 0xf36108836b06da 0xf2e1e5823f02d9 0xf2c10884470799) (w 0x9921e5c0ff0212 0x10ac038864d088a 0x17b416e81010d82 0xdb41ae836b0402)) (q (w 0x3fc18082fd06d2 0x1b02080c1090786 0xf0c1b6844707d2 0x17444b821103fa) (w 0x3fc080823d02d2 0x25d44cd43cd8212 0x1741e682fb159e 0x8f40b6816903a2))))) (q (q (q (q (w 0xf36080810901fe 0xb74253871b07c9 0xf0c07f82fb0bda 0xf3408081fd0212) (w 0x40608083cd0796 0x15aa084c2550ad1 0xf7212ac47f0a26 0x136424643c3899a)) (q (w 0x3cc40a84468797 0x15402c84c2879b 0x150c09f855e883f 0x18a2215c021002a) (w 0x20ea222c5ff0a66 0x12d2246c1170a72 0x18aa289c1170a6a 0x14dc42d4535902e))) (q (q (w 0x12a22c3c0050a66 0x10c42a846438bd2 0x1431d44318aaa 0x18fe002863e8c77) (w 0x1902324c0050c91 0x143234641800a 0x192e00286748c8f 0x19c233ac0050ced)) (q (w 0x143224671800a 0x19b6002866c8c8b 0x233a12bc00504ad 0x140084677800a) (w 0x1a7e002885a8023 0xafa1adc00506b5 0x1455542bf800a 0x1b76002874c8d83)))) (q (q (q (w 0x218a374c0050ee9 0x1443d46fd800a 0x1c6e238869e800b 0x88239cc0f10d2d) (w 0x1a6a335c6470cd6 0xa3614686738ce6 0x1ab234dc6470c95 0x11541fd85b50c82)) (q (w 0x204418a46ad9166 0x1d062b989b48e7b 0x9d613f82750b95 0x199610486470cc9) (w 0x1d1628e85091089 0x125c2fa81410989 0x92401b82428e93 0x1d362f3861e8e97))) (q (q (w 0xffc3a8c1ff11dd 0x4e420f81648eab 0x12ee09d84ba8eb3 0x1d76337869909f9) (w 0x130e2af84070985 0xbac176802d0cc9 0x8b420185888ccb 0x17cc20947618be2)) (q (w 0x1d8e08384a88827 0x1da6167811d0611 0x1dd629c81170969 0x1d023c5c2c70f01) (w 0x16420247418be6 0x214e2f989b4902f 0x160a42dc3f707fd 0x2be242ec58500c2)))))) (q (q (q (q (q (w 0x4ec18a48638806 0x5ac060816c90db 0x225e07e869090f7 0x17ba461c0fd02d9) (w 0x16742cf848f0bea 0x14a408e855c9197 0x160c10f85f10fc6 0x23362ce859b07fe)) (q (w 0x18f2467c11d0971 0x163431ec31907ee 0x194c38b48ef8be6 0x1e742bb47179002) (w 0x47c25a479d8af2 0x4bc0768168922b 0x78620181e09267 0x15e24a1c8510f55))) (q (q (w 0x98c12f87f5107e 0x214a131c59d0b32 0x250c41fc59d0b36 0x1e043c587bd0556) (w 0xc1e44483068f17 0x214e08e89c31569 0x2b321e1c48f0785 0xc3a4a1c50d091e)) (q (w 0xd2438b494b8266 0x16642cf8337068e 0x1c5e3c587fa8b3f 0xc6237ec5370df9) (w 0xbe23c5c3850216 0x19d435949538bc2 0x186030840692bf 0x16642cd87170b91)))) (q (q (q (w 0x1eac10f88d292c3 0x16742cd883f0b0a 0x26be10282f292ef 0x59a4dac3f50945) (w 0xe144a549bb81f2 0x4d44ac855e9387 0x16c20349c983a6 0x233e29488ce939b)) (q (w 0x274e2ce85990aed 0x213c176826f0ce1 0x163c0358153057e 0x1fd20a9c2cf0fa6) (w 0x54c20883ed13a6 0x2314185839d0732 0xb3c3b0867d043e 0x109c2cd82630f2e))) (q (q (w 0x7841fb846f0b3a 0xfdc46787e30be2 0x172c2ce825f119a 0xc0c2cc859b0e2e) (w 0x98c3c041538ff6 0x1fec41f878083c3 0x18dc3f681530f56 0xb4417541538f7a)) (q (w 0x1bdc0a98960919b 0x182c1dc8a7882a7 0x2841d9496182a6 0x4543f187350ec2) (w 0x1fec41f87ab023a 0x1b5403681590216 0x172c2ad85630906 0x1664213825f0b36))))) (q (q (q (q (w 0x2861dc87170b3a 0x143c2a184cd0acd 0x28605087ec84bf 0x1e021d9c6450d4d) (w 0x54c37b89610142 0xb8409e89288143 0x2842e4455b8926 0x28638b85990b36)) (q (w 0xe4416688cb0f55 0x14a41de82eb0fc6 0x1e5c10285550b3e 0x172c131857908de) (w 0x16742cc859b0fea 0x200431887ed0e2e 0x54c05087810b92 0x28638b85990b36))) (q (q (w 0x446088811b0c91 0x54e2fe83410c21 0x199a131c05f0809 0x192a2b1c2210cda) (w 0xf5a2cfc3950716 0x87c18646d58756 0xfe01f81aa8def 0x1bf239ac4830b99)) (q (w 0xc24402804d023e 0x20042fc834911a6 0x166c1c885c90c62 0x1c5c3e985990b1e) (w 0x20fc3d582cf0fda 0x7843cb87810ff6 0x16642cd89628dfb 0x25da3f6c7ed0e2e)))) (q (q (q (w 0x1fec37e87e30be2 0x1ef40f087970f02 0x81c17546fd8fda 0x199c336863f068a) (w 0x49431782930442 0x23f44698391023e 0x28143e9858f059e 0x1a7a103c6fd0a52)) (q (w 0x20743d8458f88a2 0x1fb629587d38246 0x190223ac4f508e9 0x7744dd4801824a) (w 0x78410387969197 0x1fec3c0883f0f56 0x42c2ae41e18fc6 0x92406a821f02c6))) (q (q (w 0x79c03b884f0a52 0x172c2bc8485040a 0x1ef408087970fea 0x10842cd87e303c2) (w 0x1c5c2ce8599084e 0x1eac37e854d0142 0x7863fd8781107e 0x15e4506823d1265)) (q (w 0x133c33e87f50aee 0x1fec3c081e10ec2 0x109c2cc859d0142 0x49432440a18b36) (w 0x114c22a883683c3 0x8f62fe8610840f 0x10860e581e50e59 0x1eea213c3910c55))))))) (q (q (q (q (q (q (w 0x114e2c8859714f6 0x16661ac82570cfd 0x162211ec33d0479 0x2864189459b846a) (w 0x9922cec5db0bee 0xc541d283a903fe 0x17622fec0a10626 0x1ffa33ec5970b2a)) (q (w 0x276233fc59111a2 0x17fc20c46fd8c02 0x18bc31684550e2f 0x1e5e1cc8a028f03) (w 0x18b2031c09300c5 0x323d5c601063a 0xdcc3cd400d8d12 0xd0446647bd8e0a))) (q (q (w 0xe241c986708fc7 0x1fee0e986fa8feb 0x20fe31886330f69 0xc4201ec03d09d1) (w 0xbb2274c20103fe 0x18c43c748cd93fa 0x24a609b86a291fb 0x1e8a499c5e30aed)) (q (w 0x47c09449618c62 0x1e4c4158aa48253 0x284132482b8f22 0xe9e05083a684cb) (w 0x236a385c0a10e15 0x28446348db8142 0xdd60508374918f 0xd7a47bc0a111ed)))) (q (q (q (w 0x2844a7435f8142 0x258e0508978929f 0x257243ac0a110e9 0x284464495d8142) (w 0x25de050898a9193 0xc5a45cc0a11171 0x2844a043178142 0x6605080189283)) (q (w 0x9e24b2c0a112c9 0x28415a42798142 0x7e050801e856b 0x28fa011c0a10045) (w 0x28452549798142 0x26ee0508a509317 0x29a24e9c0a1149d 0x28452b49d98142))) (q (q (w 0x27f60508a7c93bf 0x235a501c0a11525 0x28432648d78142 0x194605086508c9b) (w 0x64a417c0a1105d 0x28423441938142 0x1d56050875488d3 0x1b6a050c0a10ea1)) (q (w 0x1d4641886ef03b2 0x1baa509c63712c5 0x50c1874a238032 0x6401186ae944b) (w 0x28fe57e86c6946b 0x64011801f0d69 0x1b5616386d49487 0x2a72073c1ed01cd))))) (q (q (q (q (w 0x76437d4a478422 0x288a210c4210e1e 0x1582511c023003e 0x8c34b4561841a) (w 0x19341eb4a4b8032 0x211e0e88846949b 0xf641e983a50c99 0x25dc32689b8949f)) (q (w 0xbaa4dcca4f06c2 0x9a41dd4a4f8baa 0x192a528c2eb0cca 0x1c0252bc339068a) (w 0x7f417e4a59869e 0x5c3574a5f8402 0x21c3574a698042 0x6940b9817104ca))) (q (q (w 0x1c3a534ca690356 0x1af23fdc87d0ff6 0x1afa43ec1c7039e 0x76e43e86fb03b6) (w 0x1c0243ec3450d3d 0x53418a487190e2 0x4dc434414d83fe 0xacc15e826490d3)) (q (w 0x1d0c4638a6894ef 0x29e60b9826494d3 0x231c0d581a50106 0x7340f2872494fb) (w 0x2a2e0ec8722950f 0x992475c21111d5 0x27521d7c3b1075e 0x7c01245098a12)))) (q (q (q (w 0x1eb2549c0190046 0xb8420949299252 0x292e00f8a4a952b 0x99251ac01f1469) (w 0xb6420943a5874a 0x104c2f587c6953b 0x2ac614882209557 0x1e8a559c5eb0621)) (q (w 0x27ec3b54a8b9516 0x2842c249fb83fa 0x2ae615d83a6956b 0x23224f7c9ef07b2) (w 0x2aee1b883610c9a 0x26121d2c3a90749 0x50c35c4abd8be6 0xa6c1204abf827a))) (q (q (w 0x8b45344ac19172 0x16fc1ff4a69844e 0x2b2e13882ea9593 0x2b4631884790ad5) (w 0x99246bc63711ad 0x1efa46fc3af11be 0xeea56ac6370c62 0x16944994ad793ce)) (q (w 0x8741214933950a 0x277c1ea4ad98e96 0x4cc0e9816695b7 0x29be537858895bb) (w 0xb641da85fd062d 0xbde17b8ac0876b 0x922554caa90621 0x118c13282bd102e)))))) (q (q (q (q (q (w 0xc3c40887c7054a 0x2402560c2df0bd6 0x16e42c24adf841a 0x2b9e2a28ad095c7) (w 0x992574c6311509 0x22e42e189711202 0x170e123824b0532 0x1a8a480c12b0d5d)) (q (w 0xc02575c07500e2 0x16121bac0f706ea 0x170a576c62b0b66 0x9922e1c21110fe) (w 0x9ec1ec487f850e 0x872577c1d91192 0xa4c3154af18026 0x27ee4fd874695e7))) (q (q (w 0x2bec03a807107d5 0x170e10884090b86 0x144628185111445 0x2b061158ac10825) (w 0x55a56bc39515ad 0x16cc1ff4af580ce 0x2406098890095ef 0x205a1d9c3b30b45)) (q (w 0x11e440b4af988c6 0x2bfe23f856e95fb 0x90a584c1750345 0x2bda585c1fd03fe) (w 0x10142c64af787ee 0xd841d38a4c961f 0x27be0e889ef06e2 0x293657485e315f5)))) (q (q (q (w 0x992588c2af04f1 0xc642f582df15c6 0x11a2589c5f3075e 0x24cc301847908fe) (w 0x11a65748a4d0f96 0x1a822ccc26f0b31 0x25e23e5c12b0262 0x5522d4c5a9118e)) (q (w 0x14742844979822e 0x29360fe8afa8a13 0x2aec1ec8ab907a5 0xa6c13c4ab983b2) (w 0x2c5602d84049577 0x18841e885ad074d 0x2c660ec871e962f 0x2b0258dc05d0b11))) (q (q (w 0x2c2c115824902ba 0x2c762d2821c82bb 0x11643788b070809 0x173c2e487550b4a) (w 0xb1c58589770b72 0x2c1e1b083710142 0x1672226c44d0749 0xe9c56d459d8bce)) (q (w 0x2c4658883d495b7 0x2a2e08e81171515 0x13a258fc2c71615 0x88c56c4b218756) (w 0xca4193865895b3 0x16ac2e8432994ee 0x2c962d682649647 0x178c3028a310c4e))))) (q (q (q (q (w 0x9dc2e44b278c46 0x50c2024b298b5a 0x8c457383ff1626 0x1cf2595c8c7039a) (w 0xa642e4473d8be6 0x2cb62dd85c68533 0x2bda14cc2a10531 0x28c413242a1843e)) (q (w 0x2caa597c5e30c0a 0x2cae463837b0b72 0x1e72598c3af0385 0xa140d04b338bc6) (w 0x2cd61d7870a850b 0x14762d7851d0c3d 0xbaa2d7cb330c3d 0xa9c587485590aa))) (q (q (w 0x12ea04dc09f0136 0x13344a1409f899e 0x240609989008977 0x97a0f9c63103e5) (w 0x80c526425f839a 0x28c62f98a309287 0x20aa289c4890a25 0x8040a6482b8c16)) (q (w 0x235e0f288d6829b 0x2722526c1fd15dd 0xa7c04d49c98a86 0xa7e52f83168137) (w 0x29a218bc3df0f01 0x4c53847818456 0x17b4254857515a6 0x146c17d85e70c4a)))) (q (q (q (w 0x15d61bc81050602 0x2ae24e4c4d11391 0x280418b4a698c6a 0x189c3028b24862f) (w 0x2b4e4638ab98c46 0xc62577c06d02b5 0x98a587c5db0bce 0x1d044128ac108c6)) (q (w 0xebc4bf88de84c7 0x2c960ba81be92ff 0x22cc18382a10c5d 0x14fc2b443078a52) (w 0xe4418345038a06 0x2cde2ed8ae29667 0x1f262b987c91545 0x18ba0bfc17f09d5))) (q (q (w 0x17ac2d98319070a 0xfdc085858907fe 0x14a42f988b3096a 0x169428a86509673) (w 0x99259dc6311286 0x1d524e2c8b9138a 0x9742dc8657102e 0x1d5457e85ce967b)) (q (w 0x97415985b90cae 0x2bf61bb8657938a 0x199259fc5e30c45 0x22d25a0c2510672) (w 0x22d640586291412 0x12d2595cb2b164d 0x167c1de4b438236 0x16943e480b2968b)))))))))) (q (w 0x1b0424488b2968f 0x10360358471081a 0x56c5a4c4310aaa 0x1dcc3bf89251697) (w 0xb4d895a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3910970977696532963332),(3,1491011),(5,548888),(6,3911155649472792985666),(7,139102650605721),(8,212945636025492529259076435972),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(25,515044718053547161499015979150),(30,98967322140813),(31,66498188942734347585355909),(32,103366241173637),(33,972885831676248197),(48,126457663250599),(49,59847953106111429574983815),(57,6198795139783477764230),(62,1153060607324987597),(70,77379554490087314971697305),(71,35737819324438),(72,67103094659984316997820566),(74,1153051260939149481),(77,74357461319992923332534415),(78,68723839320093),(79,122060220588185),(80,1040433780048076967),(82,1040457422433755271),(83,9076798003793396162710),(84,9076770979996205965462),(85,391848905400557593),(86,9076798003793396162695),(89,1139536614907412668),(97,118761350340756),(100,562985691106394148),(103,3252323),(104,67),(115,9445746397715736567953),(119,968373436358566035),(122,7969714102104837128325),(128,1008912431551160473),(132,9445746396616225054880),(136,15089828501747556081668),(148,47832917008403),(165,4990022473165680938130737479221394),(166,9076761955201610662040),(169,68726724976693),(174,69823362113463882702135449),(183,609136020754362200886062203014),(188,7563957791726800871560),(189,8523368657784919343254),(191,75566055071195379099197599),(192,1139548159779504316),(193,1153051260871901359),(195,4503234731298638596562915014361230),(199,1071983720276615343),(200,15033098307),(201,58337607564905675761115289),(202,6510272579),(203,14966300734),(204,562980193548083220),(205,270246217769000985),(206,139101979811997),(215,8191327264457945718919),(216,14831853662),(217,1040424433662099591),(218,968373436022988947),(226,7969808679346279424133),(237,725163654659670032),(240,123615875086332472095555588),(248,1130525566757953671),(249,139103322087600),(250,1040432131183337631),(251,5839020087),(252,972895730301067399),(253,968374537145360519),(259,8389255239),(260,160531650748420),(268,139103322169492),(269,1026915284316102788),(270,1026919682631049348),(272,161631296610310),(283,120960708944025),(284,569517707998579924663146971289),(285,1035927981531652230),(286,68726725025851),(295,15053034108739421585474),(298,9445746397714998100125),(299,1806001728584532012),(301,1107986124788383891),(303,1013428127618293917),(305,8523427204028507168930),(306,102266259734690),(314,130855843766437),(316,77380587498732848208527522),(322,71635791567149200395419796),(326,2515281262251981717995589676318748),(332,140753327480999),(335,9076662876011016405140),(336,127001042673703),(344,62870599741582824055185553),(346,869296994543485073),(351,14647012062339038109700),(363,34088551653395),(370,140754468692184),(376,571993285661066193087746924678),(379,5131922579947303091869184766943368),(386,68723839320117),(387,8522832659051927027767),(391,104465886920854),(395,1837520330114523198),(400,120960775782547),(404,69822439776260746980409506),(405,7932955736241568268438),(409,1130530513351917630),(410,4219216619733235869011128433573952),(417,68725651234845),(429,307041168527758110209454997532),(431,869298643609600157),(442,6678505071188846551193),(443,1153060607593193645),(446,1108001519562055830),(466,869299743725289634),(467,869299742987010207),(471,860288145685758111),(473,4021867631414518071340),(474,9076622342513583374484),(481,139103322169540),(485,1801492083522560018),(486,118759403888787),(493,80273342496835),(494,1139534415280095428),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(506,125358017388676),(511,130857387475110),(514,117661570228358),(515,126457663250566),(516,1031423831812808851),(518,2150175606767665287957705822248969),(521,1040432131183288470),(522,9445602256685983105184),(524,15053020595190753755202),(526,923326993851793540),(527,999917878961578119),(528,869283245211238428),(529,932334193106534532),(531,67077591801911),(532,986377388634980484),(533,8523409190731656716435),(534,119860593524899),(536,6510329933),(542,99517749035161),(544,5838921759),(545,53332153081935),(546,7382720599),(547,125358822563987),(550,76471679394125893476884642),(553,105561505751093),(559,14942159953224739758086),(564,5192923325414011229617768054988956),(566,1040449725315408017),(570,68725986926609),(582,60478978252825),(603,391858251249369095),(605,139103322169477),(609,549710667369995814319500083332),(612,270245118056046617),(624,35738154885168),(626,98410317651988),(627,1153060606787821713),(628,135252682399907),(641,77380587521267891392741535),(644,9335047910077265846336),(648,9335065932723052249140),(649,50033617788953),(654,9445872513899338244253),(663,53331683303455),(666,60477300727830),(677,8264857501485405077600),(681,53332488675408),(685,100615985537171),(686,423386197419933718),(687,69823657410009289765077124),(688,125909249401001),(689,3910970977696532979718),(690,127008962355364),(696,33539064520742),(698,16980025501),(702,69218973049151613246545970),(707,262472003526792244406432153644),(709,391843405828882440),(711,2251609936497483573855380341899308),(716,307041168638452088749129244700),(717,9076838540037124972679),(718,138000991436894),(719,1819512527936544812),(721,200118431744044),(724,5192923330552167323912124358738077),(727,633901773380099974107588034728),(730,201218077605934),(737,1139536611954204825),(766,9076667379610442629270),(772,125358956986572),(778,68726725247036),(796,423386199231766547),(797,1751936540138848260),(798,609126650398519927660924878935),(799,1769950938648330244),(800,1787965337157812228),(801,124809335308436),(802,1751958533056086060),(803,1823994134176776196),(804,1842008532686258180),(805,1819512527466643500),(806,869296994543542434),(807,30240126787609),(808,633901773380108981306104496285),(809,1139548160517439645),(811,42540427886743340150269356747825422498),(812,1040435979809603750),(813,824251651548455047),(814,3252503),(815,8302034753246813757600),(816,3219749),(817,3252517),(818,19949489871648497523113990),(820,3252519),(821,2435177404754204606468),(822,1769972931565568044),(823,14352044320389790793794),(824,1783483730447679532),(825,12876304794493026664514),(826,1842030525603495980),(827,14647138180723541983236),(830,7181320242),(831,16912310364),(832,3187007),(834,3350847),(835,896315842521899142),(836,14942340130748496445506),(837,33551602609416438540681262),(838,14610298737421724516418),(839,1787978535861379090),(840,1013416029299310728),(841,3318109),(842,80273342496875),(843,92368775725188),(845,262463237744553761983627837444),(846,125354124558468),(847,262470492037476332793191841836),(848,864771401797632064),(849,1134987379439861884),(850,963850593599782998),(854,274852008382582876066969436164),(855,819735405523927094),(858,126453636186244),(859,684627416702812184),(860,1008886589873487968),(864,2150168177918503742550628370685956),(869,1153027620230996128),(874,9445602261084029583519),(878,262470492037476332793527459884),(884,2150098844208105591415719610859524),(885,810728206269186100),(891,91813382119446),(894,6308716575),(900,9224412492627606724791),(901,1040435979809554582),(907,15053097165180512075842),(909,2150175605558518084890695901233196),(910,711649014467035166),(916,689133764974657566),(922,9445804952208077619345),(924,756691059061342340),(926,1071983717189468310),(928,1071983720276615337),(930,9335047910074916995096),(932,999917878961954963),(933,96768366002309),(934,1153060608667254963),(935,7084373967159050666048),(936,869283245211238424),(938,8781690619463803961513),(940,67103352950413652806238343),(942,262472305979671133941301526556),(944,1040455773166313607),(945,990907379897245829),(947,1134992872366907445),(948,391847256133115929),(954,47834258989081),(960,42041521148061108579830053115740192822),(965,9076622340864583655447),(971,6308716599),(974,8707894651362471149736),(975,7268841412844082880644),(981,6308732987),(984,391848905400533023),(990,9334903781686459678748),(993,1040455772025577638),(995,1040455772025577641),(996,8707903660211597377704),(997,7084265880767993774144),(999,76170776109298042581254292),(1000,8707894651363075195048),(1001,423386198091161631),(1002,47832447229983),(1004,99516809379987),(1009,68723436593188),(1014,436896996973273119),(1018,14610298723676822274079),(1021,725163659088871452),(1024,119989097627488584571437060),(1025,35738154885151),(1026,8389378110),(1027,68725785419807),(1028,6383316631413488566420),(1029,6308913214),(1030,108313439240333),(1031,68725986746399),(1032,130857387319462),(1033,47832447000596),(1034,1031423831812767891),(1035,117661570228361),(1036,51680737746969),(1037,8302039248048467902494),(1038,51682885394454),(1039,34088551882774),(1040,4362567711),(1041,968374537145335958),(1042,1040457421293019305),(1043,1139540462862344349),(1044,373834506756661273),(1045,139101375725620),(1046,7969862721992052097160),(1047,76473265944715673285705885),(1048,869283249036984350),(1049,119308287156320),(1050,139103590695108),(1051,8389509214),(1052,9076811512392851906713),(1053,60479448473622),(1054,8389509182),(1055,141304223498304),(1056,67076518060087),(1057,68725785501751),(1058,981897982155882520),(1059,869283249036443676),(1060,84122639171612),(1061,135802303979668),(1062,423386197889835033),(1063,30240126828564),(1064,4362526768),(1065,391851654649405465),(1066,495447640084226084),(1067,92369245610036),(1068,1153060608197492924),(1069,130857387212871),(1070,1108016365720846471),(1071,12617949331),(1072,1107986125593690175),(1073,74357461301979076927676551),(1074,68725986730013),(1075,51682885550142),(1076,855784545856987271),(1077,869298093987987519),(1078,9076766458802244731033),(1079,1139529467074683028),(1080,756693258352181276),(1081,103366375415956),(1082,105015844151461),(1083,1153060606586618013),(1084,6641553030194527731764),(1085,972865490711109768),(1086,17614096554156082120668584884350394414),(1087,102266125434927),(1088,68010047053911997807755400),(1089,8302007728899599098006),(1090,6510305342),(1091,563000534513369133),(1092,6308741171),(1093,7969862721992052097172),(1094,77380587521269540660576461),(1095,860291444891771038),(1096,1153052360450777257),(1097,1153060606787821737),(1098,51682885484566),(1099,1013416029299212421),(1100,118208439959606),(1101,106114214838408),(1102,9445872482559699689625),(1103,563017029805056029),(1104,563017030140600349),(1105,4362567735),(1106,32989040254996),(1107,8389361724),(1108,8389492796),(1109,15905824828),(1110,35737819299878),(1111,554661822473859659052858130574),(1112,9076816018191502762162),(1113,53332153090118),(1114,2474716444253751811250059450269761),(1115,35737684926493),(1116,1139514621721690274),(1117,68725987065947),(1118,32989040255012),(1119,436896996973273110),(1120,1139531116677685405),(1121,972865490711019653),(1122,34088551882790),(1123,1139514621251829917),(1124,77379554359460933129224351),(1125,972883632921452694),(1126,76473782525632611971645460),(1127,436896997308817433),(1128,8389492828),(1129,35737819324454),(1130,9335160511064878760114),(1131,1013416031312691357),(1132,47830836387848),(1133,9445602257235269116061),(1134,215511728767022),(1135,4503148070659668846165739286274198),(1136,1013428677173084308),(1137,117658348167263),(1138,9076816018191838306482),(1139,130855843790957),(1140,10133643284),(1141,1031427681043259561),(1142,9076816013242425368754),(1143,4827785482278566801817606686490711),(1144,12818792558),(1145,130300517498972),(1146,6510313489),(1147,869298644079460514),(1148,75566055071195379098968221),(1149,118209782243481),(1150,1157564204535513140),(1151,92368640614409),(1152,716156463525953590),(1153,1107986125795016767),(1154,7121298999746992791697),(1155,1677885445),(1156,30240126844950),(1157,118761349873757),(1158,118761349423125),(1159,125909249327237),(1160,47833453846550),(1161,6510313559),(1162,423386199232012307),(1163,117661570228391),(1164,66497856775239681491239059),(1165,62870636653085369849487502),(1166,68725651243059),(1167,563000534983155732),(1168,7674624745369370738828),(1169,120960373522453),(1170,117659019255903),(1171,1126035161940942995),(1172,76167972019532010070442038),(1173,1040437078246555702),(1174,68723839262749),(1175,720660062952030231),(1176,66499000599473590939918484),(1177,1153060608197492932),(1178,47833118138390),(1179,9298023808193998979227),(1180,7084252354570109820981),(1181,118761685811348),(1182,68723839205405),(1183,67076048298015),(1184,77378373754332164943773841),(1185,16980418723),(1186,74357239914028594649227462),(1187,972895730301067411),(1188,68725315657759),(1189,855784545655709849),(1190,8301827550826086908040),(1191,9445602263832338890911),(1192,77379554463065167451390111),(1193,135802303979684),(1194,9445746394417134690464),(1195,9076870067985174544455),(1196,972865490711134341),(1197,74356907868128918665355417),(1198,9445602263832338882705),(1199,1652879341253935148),(1200,1157564204669730870),(1201,9445602261084834906272),(1202,77378373745326065200660625),(1203,1108009218291196054),(1204,1153060609606852796),(1205,609136323133382032338839715974),(1206,99517749076101),(1207,972892981387763865),(1208,124807187701924),(1209,124806717800596),(1210,118210654806169),(1211,1139516821281816738),(1212,47830836387860),(1213,1040432131183132807),(1214,1153027619627049120),(1215,4503148070054836992469201363058833),(1216,8523427204028507168902),(1217,1031423832416747653),(1218,1107986125795221654),(1219,1040435979809603759),(1220,1040435979809628310),(1221,77380587633839737786450082),(1222,1108016365720871110),(1223,972892978166177925),(1224,1112507865954984069),(1225,869295344537821334),(1226,68725315739679),(1227,4362469407),(1228,9297978754048064987190),(1229,7896021713497137275014),(1230,68725315715103),(1231,564567155771003225575670390932),(1232,68725987065885),(1233,391848905400557599),(1234,47833118138393),(1235,824258248953725061),(1236,810733703222796349),(1237,9445746397716005191887),(1238,950367834143244420),(1239,90713736257556),(1240,139103724937380),(1241,6752319063033396625460),(1242,8412706208290927378564),(1243,1153060608666992797),(1244,77380587377132908953485472),(1245,8412697201091672653972),(1246,15944596389893),(1247,1139537714687156393),(1248,6510305309),(1249,824250001945468991),(1250,77380587498728999716487330),(1251,116010624778388),(1252,8523409190178344132761),(1253,60479649538079),(1254,126457663250575),(1255,1139529467074879645),(1256,990910679371653253),(1257,1026940575633998021),(1258,981897982156210240),(1259,3691388975),(1260,815249400767201437),(1261,9076798002144061571207),(1262,16912310332),(1263,106115355779234),(1264,8389484636),(1265,9445872513898734166173),(1266,68725651243067),(1267,8187682863),(1268,6308634671),(1269,9999425544),(1270,1139536614974202025),(1271,77380587377125211902304409),(1272,9298127387684947132540),(1273,30239858483222),(1274,68725651284013),(1275,68725651284027),(1276,119687567288490562035482690),(1277,824258248550875200),(1278,557138307421240675575851663511),(1279,262470492332655769768214151186),(1280,876638),(1281,1139516820879065248),(1282,6308765755),(1283,120960709066900),(1284,8188076111),(1285,8389140539),(1286,108312969494662),(1287,68723839295519),(1288,6510313503),(1289,8301904128514842706080),(1290,4362469423),(1291,990910128676315293),(1292,12818792542),(1293,74356870862035935812698271),(1294,217710752022574),(1295,67076719501374),(1296,7382483003),(1297,981897982156111924),(1298,855784545655709831),(1299,7637744768021773295756),(1300,16040583290),(1301,32947139699609123953328172),(1302,224307821789230),(1303,9445746381771072995481),(1304,127008761110703),(1305,981902380337037398),(1306,981897982156128310),(1307,68726859505751),(1308,106115154485405),(1309,9445602264933595340945),(1310,16040018014),(1311,626465670147101002701392494608),(1312,30238650343432),(1313,126458468614348),(1314,1026939476390346884),(1315,1031432078955454612),(1316,9076798001593970114583),(1317,119860593524904),(1318,9445746381770133381279),(1319,67623992074276),(1320,163427732517905444268813729798),(1321,14942340134597927993410),(1322,14610298741271156064322),(1323,14905446628856040955950),(1324,756690507694350397),(1325,99515802632220),(1326,869294244891959444),(1327,12148039828),(1328,8781690634858510205062),(1329,74357461319984127709347974),(1330,1031430430090764457),(1331,7674633752569565028492),(1332,9335065917327406284959),(1333,53198639737299335484866695),(1334,7895918079571503816727),(1335,9076838540038198575238),(1336,130307430326404),(1337,109406776229896),(1338,792726454291169289),(1339,102266461036706),(1340,6420241645857945133211),(1341,563017030878896181),(1342,5131994375935408803559223275454609),(1343,6510329873),(1344,1139548160517742812),(1345,1139534415279980692),(1346,1153060609606852828),(1347,1013398437381013534),(1348,117661771554950),(1349,58337386136381010359820311),(1350,138003474841748),(1351,1153047412648550576),(1352,68725986549789),(1353,981897982155915292),(1354,1040432130579153043),(1355,126458804101254),(1356,74357424381469331744276614),(1357,972865490711117959),(1358,1040432131384615062),(1359,120960977502356),(1360,125909249466541),(1361,129757876101284),(1362,129757876101316),(1363,1108004270018969750),(1364,74355690216362673466695711),(1365,1040440377856041110),(1366,123709823836308),(1367,1153060608667295932),(1368,161632437460998),(1369,1108010315655078054),(1370,74357719596934551211180201),(1371,1153060609606516893),(1372,9445872497403912110242),(1373,77380587498734498214191266),(1374,1040432131384664214),(1375,8264965591174996852832),(1376,8523359632990726799510),(1377,35737819324445),(1378,9224480049372071608498),(1379,35737819299862),(1380,1067480119307190438),(1381,490925348289396781),(1382,120960776290437),(1383,887312492832915590),(1384,9335065933273747808416),(1385,9445872497402972487837),(1386,141302344679488),(1387,67074571862063),(1388,68915524037109542349537449),(1389,633883637721724642420386431135),(1390,8302007711304795758740),(1391,1139536614974136489),(1392,218256011206660),(1393,1108012517094187174),(1394,1013430876531761305),(1395,9335065932173363380383),(1396,1139548160047980764),(1397,9297920205609078169724),(1398,9076838540034976989246),(1399,1677885457),(1400,1026919682631049351),(1401,67074370428967),(1402,13745371906055),(1403,127004733988935),(1404,131406002446473),(1405,139103590695076),(1406,5192923326018474139437177337356450),(1407,9445746396616225038496),(1408,9445746396616225063007),(1409,139104127328388),(1410,1677901841),(1411,633901773195564964533278941208),(1412,66499000473372251483439244),(1413,11812544675),(1414,1139529467074683033),(1415,1130507972356915350),(1416,5192923322692747408753946417971360),(1417,69822218365786218780942486),(1418,117661570228367),(1419,633901773896446660992415580319),(1420,1013416030306050078),(1421,9076838540037124710535),(1422,9335119953376310501508),(1423,12953395363),(1424,1107991623487479967),(1425,1153060606788083888),(1426,67103463518288104782012566),(1427,633901773749043862781570769058),(1428,1153060608801218733),(1429,348491185552452443357631835472698950279325),(1430,1153051260939264175),(1431,76473819464162811703558306),(1432,549700692145365843807275499662),(1433,8522832659051927052343),(1434,8523220015354494574742),(1435,1130530515231039654),(1436,8523220012051597025362),(1437,9335092958720137961629),(1438,8523359645635513254057),(1439,1153060608063275196),(1440,19949674366112482052947974),(1441,423386199231766535),(1442,1819512527936520236),(1443,76473081517835373604405416),(1444,32040113311524170940751881),(1445,32040113311524170940751892),(1446,756658069550866452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2654621,get4 s2654621 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2654621 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc525a7c2b707a9 0x15525a8c20103fe 0xb3418c4b538886 0x2d5e319877096ab) (w 0x2d5255bcab70db1 0x25dc17683a50462 0x2d562f9833706e2 0x2aba5a6cb4d0dc1)) (q (w 0x1d344304b598b5a 0x2d6419b8283077a 0x1c7c3bc8b350a1a 0x42c5a881170ee2) (w 0x18c43bc474d8be6 0x5543b78b4d0e9a 0x17cc5a88b348e9b 0x9e41188b0e90c3))) (q (q (w 0x1de213cc3d50c46 0x7fc5874b35969a 0xc6213cc62304f2 0x9e45aa820103fe) (w 0xeac38f42798be6 0x554085811704f2 0x9e631a850d0eda 0x7640aa81170e3d)) (q (w 0x9e63a68b3504f2 0x1d361e98abb07b1 0x9e637082790edd 0x90c3a5827f0439) (w 0xa6e14d82649577 0x25ae11585f312d5 0x295c0b9808710fd 0x40c32381a50356)))) (q (q (q (w 0x9fc1214087804e 0x179c1e483a50c42 0x26e41158413061e 0xdc456c897684ff) (w 0x17cc59382c704c6 0x21f21e4c6350a1a 0x202c1768a09072a 0x10c42eb85d30912)) (q (w 0x175e2948b39140a 0x146c28285171525 0x146c489870e90fb 0x744b5487f89da) (w 0xef2502cb27167e 0x29d23c5c1550f16 0x295e1e0815b0556 0x280459c83e10bad))) (q (q (w 0x295a2ebc22b0a52 0x28a42c249af935e 0x18942f185f7161e 0x295e2f98b130b5a) (w 0x1d5c115887f11d2 0x175e4bc85d70e5a 0x13961a384e50f15 0x175e2f9822b0bae)) (q (w 0x8ac2eb8337135d 0x174c24488b48baf 0x1e3c29484311672 0x8ac2eb87950f12) (w 0x15cc109890e8baf 0x175e2eb82788f17 0x16cc1ff88110c79 0x174c4058629070a))))) (q (q (q (q (w 0x18f62f985291672 0x9e411585d70f6a 0x17cc2868a048baf 0x12b44d783370c62) (w 0xf9c3e3487f8456 0x120c36247c787d6 0x8ac589889315de 0x21fc47486310e7e)) (q (w 0x22d64bc87209127 0x2ca243fc87f1126 0x17cc58983191452 0xbb416685d511d2) (w 0x17cc3188b27066e 0x224e28687470456 0x14e42d9885b0971 0x224c3928117091a))) (q (q (w 0x9e4115887f0f0e 0x29c431245d78bae 0x224e16982ec90ff 0xd2e19d834b0c95) (w 0xcfe19f83510c95 0x5321a8c43907e9 0x2d5413f414d9642 0x22d413fc1550216)) (q (w 0x9fa21cc63514d2 0x18f43c7427f8c66 0x53421c822b04fe 0x9e425685f30bae) (w 0x10e659d846884ff 0x175e28687a50c62 0x1ea400385291691 0x9fc2eb87a302b6)))) (q (q (q (w 0x2bbc51f45d784f2 0x2b9c0f98a350a7e 0x2a2c08b8723058e 0x22d62a6850d02aa) (w 0x22d43d185291695 0x9fc00387a90bae 0x8ac31e427f84f2 0x22d616882ec8baf)) (q (w 0xe142c685eb0cb1 0x20ec40583f70b66 0x26be2f984b50972 0x12b436f82630de1) (w 0x16cc4ab84b2940b 0x1b924abc62f1016 0x9e613c827f140a 0x14d42d9885b10a5))) (q (q (w 0x9fe08e86f7023a 0x1bde3c385358722 0x9e2429c48b0cd5 0xa8441d485b9026) (w 0x2816467855d0543 0x214a48cc0f11231 0x21342ae84b5073a 0x213608e8303000e)) (q (w 0xf02429caf71075 0x28a61a282f304d2 0x2816294811d1409 0x1a7a51fc36113bd) (w 0x14dc1498845085e 0x210431584010a66 0x1c2fb86030666 0x87c1c886f50606)))))) (q (q (q (q (q (w 0x47c04386b70302 0x246404788d3024a 0x1b7c1818007039a 0xb3c3d886db0dea) (w 0x146c1a28339066e 0x2cca0c0c3470db2 0xcce1c885291016 0x22940c086e70dde)) (q (w 0x216c37182790dce 0x1d4419b874c8303 0x1b8c36f87d5114a 0x9e42a686350a1a) (w 0x2ad2200c18110b6 0x18a453885b315be 0x17dc3028acd0946 0x189c59f85db0bca))) (q (q (w 0x16dc4484a698c46 0x145c2a7884508de 0x135453484ed0a0a 0x22463778529095a) (w 0x1b6c4ae8a7f0d75 0x60436f85290faa 0x100437788a5066e 0x9e613c885b0dc6)) (q (w 0xc1e294880b060d 0xc2c200c04f0971 0x18cc13c46bb824a 0x1f442241818302) (w 0x1d4428181090ade 0x9e6286854d0db6 0x140e19b8347156d 0x8ac1138ad30e09)))) (q (q (q (w 0x17dc576485b83fe 0xffa534c5db0bc6 0x17142df8245102e 0x7ca2dfc56b15a2) (w 0x274c00e8a7594ee 0x162425485b7080a 0x179430286030b0a 0x2a2e28685db0bc6)) (q (w 0x1012549ca870e0d 0x2b2456885bf15e2 0x17cc59545bf8ad6 0x1d6c388872f156b) (w 0x12b421c8ab78f4a 0x143429c818101be 0x173c0a18a888873 0xdec15985b91626))) (q (q (w 0x17cc59385a915a6 0x1cb42d4c51b0456 0x1e8c3ab870f1513 0x37c25685390872) (w 0x28f447744398302 0x28642f185e70bee 0x214c25c48ef8bee 0x187c2d68b130216)) (q (w 0x1bfc4d286fb11de 0x28d237fc7050e0e 0x16fc29f842d0b52 0x188c1bd81cd15ce) (w 0x1434545861f0b56 0x1d522d4c4ad0e5e 0x123425c85b307ee 0xdec1b385a9022e))))) (q (q (q (q (w 0x12b42868a8b0c46 0x143442d86ff1676 0x16a60c080df01aa 0x1c3c3da89a51511) (w 0x12b42d487a30eae 0x10e621c818101be 0x179430189d30951 0x2d1c2868ab68b53)) (q (w 0x12b429c86ff8a1a 0x26ba3aac18101be 0xf92429c2310216 0xfbc216801f0046) (w 0xfa42544a1987e6 0x7c00c89d30046 0x12b437f49d3885a 0x2b4a37fc18101be))) (q (q (w 0x1d1c4d78a3d8462 0x1bfc08b89a50f36 0x37c3aa87010a1a 0x10e621c87790302) (w 0x216c2d282b31575 0x1c1428d865115a6 0x60406f85d70e86 0x7fc51e46ff8872)) (q (w 0x146c3b7863d0eab 0x60406f86ff0e02 0xf8425944398872 0x115450e43df87be) (w 0x19de25c883b0cee 0x295a37fc06702b1 0x2b8c4b588c70286 0x17cc26a886f0bd2)))) (q (q (q (w 0x2c4a50ec22b0a36 0x28f61158a5706f6 0x1de43ab84ad1439 0x258438789a50e5a) (w 0x37c06a883f0c62 0x18924b0c4390302 0x2b8c2c288c70b7a 0x21ba2dec5e50bd2)) (q (w 0x7243c04a1d89aa 0x29fc2ef85bd0d8e 0x1d0c2a684d510de 0x1e6c4d287230a36) (w 0x35425685d70e0a 0x1ab22dec52901be 0x12242228885072a 0x155421884710d82))) (q (q (w 0x14a41ef8a010e0e 0x10c41c283168d5b 0x12d408581110626 0x21bc2f684871166) (w 0x12b426a83df0d5a 0x36407080df01aa 0x1dbc2f985290a9a 0x60421c89610b7a)) (q (w 0x45c29c89ae862f 0x8ac0a689b90842 0x1d320a6c4ad0be6 0x1ef428d843983ca) (w 0x121e3a187050f46 0x2cec311885b1515 0x1c143d187bd0a36 0x5361dc84ad029a))))))) (q (q (q (q (q (q (w 0x14e426a8a8715a1 0x1794477886f0a42 0x67442c86230b52 0x1c041b9851b0eaa) (w 0xc5c0a683b9095a 0x121c0c080d501be 0xc5c1dc818101be 0x188c2f28a1c829b)) (q (w 0x1c143de819d8a36 0x15341dc84ad0bae 0x6761b9819c890f 0x15340ce84870e01) (w 0x37c06a84ad029a 0xc5c31983170302 0x190c0228244829b 0x5644b586eb00ca))) (q (q (w 0xaac0858143027a 0xcdc14183c11626 0x11a45458b271502 0x14342f9873f0456) (w 0x2d1c3c8419d8f0e 0x60406a84ad033a 0x1e1c4d287210f0a 0x143455a814d0a1a)) (q (w 0x1c843c2873f095a 0x6760a68787134a 0x1e1418bc5d70ed9 0x6760a6819d0f1e) (w 0x23f2243c11b0dfd 0x5343c2819d062e 0xf242eb878e833b 0x202a18bc73f095a)))) (q (q (q (w 0x19dc41d84b5052e 0x67418b876c8b7b 0x16fa0a6c14d0f0a 0x2b4c328852104b2) (w 0x20fc25c8b3b150e 0x19ac502804f0f6a 0xc0c003811d095a 0x13e28d821f0e8e)) (q (w 0x67643b8ae70b51 0xe74383804f0ee1 0x1da404787d50616 0x38406c82cf023a) (w 0x5340c086f701be 0x19ac0258158809f 0x4741858303000e 0xc5e3b4839d059e))) (q (q (w 0x10e61b986350871 0x36407083170299 0x100442645a98302 0x2a2a200c11d0aba) (w 0x2b4c59d8623044e 0x18d6286863306e6 0x2845408ae90b7d 0x288c1b883610c06)) (q (w 0x1c840ec8ae71622 0x9fc2208521070a 0x18cc39f84ad0802 0x7ce16381f30a1a) (w 0x18d40f980dd0e05 0x3542568a050f1e 0x13c2d4876d0e7e 0x2ad2027c181029a))))) (q (q (q (q (w 0x11a4370414d8a36 0x1b7c256814d0de2 0xee4318804f0a1a 0xefc4eb8220829b) (w 0xe44005863f0cce 0x2cc0ce41f391a6 0x1b6419b8503039a 0x7cc01680e305d6)) (q (w 0xb3c0478125023e 0x60406a814d0dca 0x18c402786e30a1a 0x17141d383d6829b) (w 0x180c311861f06e2 0x1b7c2b5847f108a 0x14340ec8ae70c62 0x277c2dc85cc833b))) (q (q (w 0x2a04557860512ee 0x14fc2ac88450b56 0x76413c8ae7033a 0x143436f814d0dce) (w 0x1bbc318804f035a 0x1954072414d809e 0xbaa072c00b0c76 0x48428180e5005a)) (q (w 0x24d444485f7017a 0x1b8c45b8397127e 0x143421c41218a72 0x12b41e486e0833b) (w 0x18c409086e70dbe 0x6b602781810db6 0x6b437281230b79 0x38c36d85390016)))) (q (q (q (w 0x13c37181810db2 0x18c409086e7033a 0x604377814d0db6 0x2452090c04f0dbe) (w 0x72453e414d8916 0x15544e089f8833b 0x175c37041ad8862 0x2c0c3294279809e)) (q (w 0x12ac2f282eb066e 0x146c4378027005a 0xf2606a86d901ca 0x15342568b071121) (w 0x7cc37386e10c66 0x12b426a83c901c6 0x14a435d814d0a9a 0x48413c86e5059e))) (q (q (w 0x48602786e30302 0x18bc10f8af71165 0xe4429488ad1016 0x9e60968a948303) (w 0x42c09989350e59 0x2c604980b08793 0x18b444485f71199 0x110445b87048873)) (q (w 0x1e6c220872488d3 0x1f4a281c1eb03a6 0x11742c145598a72 0x22941a3870e8b53) (w 0x1f1a2dfc0d501f2 0x11fc216801f0032 0x14342b7810905ca 0x171613c863109a6)))))) (q (q (q (q (q (w 0xe1419b84e9164d 0x57415583bf0782 0x17cc318850d0b8a 0xb9423f860889d3) (w 0x134c286856f0212 0x22dc38f46098c62 0x74c0ef861f8e02 0x12b42748b470c12)) (q (w 0x572274c50d0242 0x8ac2e28b270652 0x5762f986310a1a 0x10b2194c7470ee2) (w 0x15bc08482e508fe 0x13a419481eb1406 0x484269850d095a 0x11fc51a43298c62))) (q (q (w 0x14342b7810905ca 0x140a274c63109a6 0x74c0ef872308d2 0xf941ee446989d2) (w 0x64011842d07d2 0x424172847f003e 0x18c4269850d0ade 0x1ec456186fa87bb)) (q (w 0xca42348503059e 0x4841ee81df03a6 0xf2456087788653 0xf2625681210eae) (w 0x1154234c6751459 0x18bc40584b313d2 0x1fec1cb8539132e 0x13a61a38339068a)))) (q (q (q (w 0x16b4281c3a50e15 0x1c2a2b7c59d0c42 0xf141b8897710a6 0x1ae401385bc878b) (w 0x15bc0858137025a 0x280c4188539078a 0x2c1e4883f0f6a 0xf163ab812102a2)) (q (w 0x914329827d1639 0x1de453b807114d2 0x6ac04381730d72 0x1c3c28d81a51232) (w 0x5440058337068e 0x1f5439687570fd6 0xe4409481210b7e 0x234c10f808f024a))) (q (q (w 0x7ca043c3c50f46 0xb3c45282eb005a 0x7cc274808683e7 0xe440478129024a) (w 0x1e8c3f5812102a2 0x16b456d4087878a 0x49631186270c0a 0x7ce06d80e30c8d)) (q (w 0x20fc3da89ef0ef1 0x1e8c3ea872d010e 0xca43ab8121078a 0x1e140ae876c810f) (w 0x1c8439f84ad0ab2 0x21e409083dd03a6 0x484043878f07ba 0x5760f9833e810f))))) (q (q (q (q (w 0xf420f9c4910949 0x72c0924245858e 0x17b418841258a36 0x82c17c427d8bbe) (w 0x91458b83a70bce 0x278a194c36d058e 0x180c50c43c58a36 0xf721e4ca851266)) (q (w 0x11fc52544e983d6 0x16764bb8ab88adf 0x2b7c53b818304c9 0x60e2d285e30c0a) (w 0x2a0c2f6896d07e9 0x14342698ae501fe 0x60e0c183c887eb 0x16fe26981eb0211))) (q (q (w 0x15b2216c42d07d1 0x27122e2c4790a8a 0xe6432545df86ee 0xb432081ac8c13) (w 0x5340fb88a505d6 0x4920fbc2cf0d76 0x79c501412586e6 0x96415c80328c43)) (q (w 0x11cc27b85568c6b 0xe7c09188948c87 0xdc41b685ae8247 0x14a40d885a510b2) (w 0xca0d8c77b0ee2 0x1732019c0b50502 0x15541e0846f0556 0x169429486290b66)))) (q (q (q (w 0x216419b8a850bee 0x16bc27689128b5f 0x9920d8c77b0362 0x6c43bc42b98572) (w 0x16be0a680e48363 0x12a2328c1331325 0x26f4360465581fe 0x10c42aa8443081a)) (q (w 0x1dcc25689251382 0x19cc27f440d8efe 0xf7c0a681e08887 0x78440e86ba83c3) (w 0x5360a683df0c92 0x6c20f0c52916a5 0x16d20d8c54d16ae 0x202c1efc629052e))) (q (q (w 0x1a2435884ff8ba6 0x148c27885508ce7 0x273c2f286528a47 0x2af445c467786f2) (w 0x1dbc16c82fb0f3e 0x187c2ac876d10ae 0x228c3b745598e3e 0x1f2417a88b903ea)) (q (w 0x7d62d28aa3066e 0x16dc31a827504c9 0x180c50c809908fa 0x73c0fa86250c0a) (w 0x15cc2bb83ef1546 0x13b423b86c30b4a 0xfcc2ac85510aaa 0x1cec3be85730aee)))))))) (q (q (q (q (q (q (q (w 0x6c60d8877b0b4a 0xa3420584890965 0x7842a885550862 0x544005860b039f) (w 0x6c60d8818b0efe 0x6c4370840d0e01 0x135433b812083eb 0x16940fa84ad0efa)) (q (w 0x14a40d8877b0a9a 0x173c2dc859c8363 0x15542a8846f09da 0xb407241f58c66) (w 0x3e41588a7c84eb 0x1d1c39287070d92 0x76c22185ff1082 0x13b40a8800b0c16))) (q (q (w 0xac62448672851b 0xcfa04ac6330129 0x7dc0718439073a 0x10640a680950f0e) (w 0x16942e18a010d12 0x11bc21881510016 0x13c4276855508e2 0x4043db414d8aa2)) (q (w 0x47e08f880083ef 0x192219fc3870cd9 0xca21c3c0e101b2 0x18cc12243298c66) (w 0x1bca122c36d089a 0x48c398440d8242 0x238c0fa87a70873 0xb1c3198b0b13de)))) (q (q (q (w 0x110e0d8840d095a 0x11dc3db814d0519 0x2d4c09187bb0362 0x155423784310aa2) (w 0x1034221879b0a52 0x38406c83168247 0x13c3d387931026 0x602091c12302a2)) (q (w 0x102c433414d859e 0x1e9c29483910aaa 0x102c15884b28303 0x14a40f085550862) (w 0x1c0c0814d0f52 0xccc3c9414d8246 0x48e091814d0f0a 0x25c20a6c1f70de1))) (q (q (w 0x8444f686e706da 0x6c42a6814d0b86 0x14a421c414d8246 0x28143dc875f0652) (w 0x14a40fa41f78362 0x1d0c3cd87a7058e 0x48c0d8814d03ee 0x5341998180829b)) (q (w 0x1b942e187a48303 0x60609181b10302 0x1e920fac11d117d 0x6040fa87a7137e) (w 0x48e09181b1029a 0x11741e485170909 0x18cc04a86210b92 0x1ee44a185a5058e))))) (q (q (q (q (w 0x48c0d8854d0fe2 0x7c1f58576829b 0x11740118a190032 0x2542e482e500fa) (w 0x1ee42d282c70c66 0x12b40a687f109aa 0x1eda03ec1b10a9a 0x4dc3e3874b058e)) (q (w 0x1d6c13c822b1582 0x27ec12287b6829b 0x12b4305814d0242 0x5360d8812300fa) (w 0x1f40a6894304c5 0x1f609181b1095a 0x73a0a6c0df09c9 0x16cc42a41818a52))) (q (q (w 0xaac2cf85cb04d2 0xf041de868908de 0x148c0f085550862 0x14a45008195068e) (w 0x28040ca8180839f 0x182c3c981cf0a52 0x1f63f885a500fa 0x22e453b82230485)) (q (w 0x1f410888eb06ca 0x48c0d887f11286 0x1f60d881230bae 0x15aa091cb190ee1) (w 0x117c1a5418183ae 0x6c60a18318832b 0x2ba20e7c48b0c71 0x18c44a1850d0306)))) (q (q (q (w 0x75e1688b408307 0x1fa43be81830fe1 0x245c2c241f580fa 0x21c0fa41f78b06) (w 0x1f43f3408780fa 0x117c4838646848b 0x6c611a81b0851b 0x976130825d0bbd)) (q (w 0x16ac1fa86df0cad 0x18c428683771502 0x2b9436f89c484c3 0x176c2f185e515c6) (w 0xddc12e80a104c2 0x2bf212ec6310a1a 0xa3432542618c62 0x12b412e80868563))) (q (q (w 0x9763bd824503ea 0x544027875b04c1 0x7d4256877b04ba 0x1f42027c2450a1a) (w 0x2f407242458c32 0x1f603e877884bb 0x13c03e89bf010d 0xa6459b407d83ea)) (q (w 0x18c42b98ae90b4a 0x143402781f51172 0x1434059807d010e 0x60c39d804f00fa) (w 0x19e2027c04f00fa 0x1dba03ec2ad0c8a 0x176c59740878722 0x7d60f1856a8167)))))) (q (q (q (q (q (w 0x1302130c1071305 0x131214cc48f099a 0x8ac3bf431786fa 0x61a194c13b061e) (w 0xca4030842508ca 0x13443f585310e66 0xc3c29084c50996 0xc4c16f82e10bda)) (q (w 0x23c4500813b0bea 0x61e3d485930b2e 0x1c5424784cd10dd 0x55a194c0d501be) (w 0x16dc2c643338216 0x1fcc115857307fa 0xd2e2fa877f0ff2 0x259a1bbc5b71319))) (q (q (w 0xd2c3f0437d828e 0xfc255434b8f52 0xd5438a810303ca 0x1eec19b89d10f2a) (w 0x12fc3998695072e 0xc5c27681470292 0x184433f862b070a 0x17d42c985970b22)) (q (w 0x17d414c87490ffe 0xfe3d487e1099a 0x125c54e84070995 0xb640fd85f50282) (w 0x88c17b8310862f 0x1044d388b9006a 0x1d940fd83170d2a 0x7ee3bf82d90bea)))) (q (q (q (w 0x17d419488e912cd 0xd2c01f81fb0f2a 0x1ea43f081870dea 0x7ee11587f8807f) (w 0xfe01f85211401 0xbde0a081490d29 0x1fcc3bf89bf0ff1 0x123c1f98762862f)) (q (w 0x1ccc298855109da 0x20f217bc14705ee 0x1ffc3f982f71206 0x1fac2fa8593062e) (w 0x28f43fc42f78fc2 0x20a43ff87150a36 0xb343dd85d914f6 0x16440fd832b1326))) (q (q (w 0x18ac1c285950eca 0x1ccc0a385930b2e 0x1fac37a8a010a62 0xfc17b87950efe) (w 0xfe3d487e1030e 0x61e29f85010acd 0x2462a280910acd 0x277a0fdc6370da9)) (q (w 0x25f44a788c906ba 0xc5e02787b285ef 0xca62d683710c4d 0x69c0d2803b0115) (w 0x6962fa895a8077 0xd2e22c801f080d 0xf921fac39f1189 0x66a203c1490282))))) (q (q (q (q (w 0x4d4445419b86aa 0x56401481548817 0x110e1b883a68873 0x113650c850b0945) (w 0x117e10b8973121d 0xefa242c1051559 0x12c34d44bf93e6 0xc3421c815905aa)) (q (w 0x12e16b84bf0612 0x12fe1f383e90981 0x8c438582a50e79 0xd2441044e584b2) (w 0x148e290883689e3 0x1f1a0fdc1d903f5 0x8ac123865b00ea 0x13c3c6427984f2))) (q (q (w 0x7f4100843c8ab3 0x7fc00e8a6e8b1b 0x135c25945958406 0x10dc3ae44b38912) (w 0x80c0fe85788b87 0x27c54b84c68407 0x133c24785f50276 0x175e1638242813f)) (q (w 0x177e39f8a5b05fd 0x12aa2ffc3991441 0x10ec2b444ab8a1e 0xd241a785de8877) (w 0x7f400e8201066e 0x177e28085688403 0x143c24246198a7a 0x12242998b42890b)))) (q (q (q (w 0x37c06c84fd0c8e 0x25fa30fc69301c2 0x4d44414621828e 0x25c1af462789a2) (w 0xf4c43a83d8812f 0x12ae26984aa8c6b 0x1a9231cc53d13b5 0xbea32bc12d026e)) (q (w 0x1d4352465b81fe 0x36431f467380e2 0x11cc27a85568cef 0xdde1fe83768cff) (w 0x29a349c5a70aed 0x118450c46ad8a8e 0x123c2af84c709b6 0x119c26046d58be2))) (q (q (w 0x34a233c5f10b06 0x1340ac46f78bce 0x2c6c53146ff80ce 0x146428380188e17) (w 0x17c41fe89448e7b 0x1d362858afe8e87 0x1d56139826d0781 0xbca3adc5730f85)) (q (w 0x173a3b1c0df06aa 0x19d4127476594c2 0x1e0616780c8849f 0x1ec60d189370355) (w 0x1292053c53d014d 0x3e425547c98a0e 0x124c07984a48957 0x1f4e2a184c28fa3))))))) (q (q (q (q (q (q (w 0x5b425280391359 0x77c28784ab1536 0x1fee09784c68fab 0x13b427c88490949) (w 0x202e1f788e09003 0xeda051c2a70145 0x120459142a7864e 0x51409f84be876f)) (q (w 0x2bfc511455f8abe 0x144617289550a22 0x20a623c847f1445 0x7e21bec5f506f9) (w 0xd7c1ea41f98806 0x253c15b835e907f 0x201215bc8db0396 0xb8c06948458a52))) (q (q (w 0x11362268a22909b 0x140405380c10949 0x1d843c586eb089a 0x17c42b987430eda) (w 0x123c26687930f22 0x131427185ee889b 0x17ba062c0c1018a 0x129c26e86d50196)) (q (w 0x17c424780c5094a 0x17c41bb40c58ae6 0xdde2d38aa48197 0x32c51184c59432) (w 0x1d843c586eb018a 0x1cfc3c985730eda 0x16cc4e544dd8f22 0x5042c187210f0a)))) (q (q (q (w 0x15cc2f884bd027e 0x290454a8784897b 0x5f437b84ea89c7 0x127c24d8a190a8e) (w 0x27ac254417d891e 0x1c840be855109da 0x1bac065848f09c6 0x1b8c2b987610f16)) (q (w 0x103c2aa44e3899e 0x1e2c37584bd09c6 0x1e4c2b9876d0ec2 0x1c0a271c4dd0f22) (w 0x13b427c84a901e2 0x1e642d085f90c1e 0x138a275c82b0aee 0x13ac0be87210a62))) (q (q (w 0x1bac25e80cb091e 0x15cc3b687610f16 0x5f626e87910f26 0x5f60be844d0f1d) (w 0x132a00ac0150189 0x28a062c1470bea 0x19c32040a388d6 0x133c260444d80d6)) (q (w 0x25c0e0446b891e 0x14044144097879e 0x13b423785528383 0x5f43c681c10f1e) (w 0x11ae2f8846a8383 0x18ba0dec0930379 0x155225ec531072e 0x14c440c44c18a62))))) (q (q (q (q (w 0xf7e1ef862c89bb 0x153a271c1c90c41 0x15a2275c52d08e2 0x27fa0e0c56d0382) (w 0x5ea26cc4d9017e 0x50418a417b8806 0x1cd2296c5f505c2 0x263a310c2cb0c6e)) (q (w 0x149c34f46d581fa 0x1bde07c88808a4f 0x23e239ac6370e99 0x150451147618a0e) (w 0x141c584482b8a7a 0x6b652a81ac90a7 0x14ba42ac3f3140d 0x1904346852f88e2))) (q (q (w 0x2b7a42bc10d0226 0x38433b485b8ae6 0xc9c13b829a8cef 0x1bb406f870c8537) (w 0xa5c4af48678f1a 0x111440283df0f56 0x1122222c5f90a66 0x1902040c3f10102)) (q (w 0x1912086c10d0226 0x22c2089c3930712 0xa9418c43898932 0x63e2f98231031e) (w 0xe4e16c832705f5 0x31c1c980cd1311 0xe4e0a08404818f 0xcc443980c11311)))) (q (q (q (w 0x17cc06385ef065a 0xbfa063c2d90ae6 0x15e4141832d81e6 0x15cc1188265042a) (w 0x8c6063802105b2 0x8c416c80c10629 0xa0c17f44498be6 0x63a10ac2150af2)) (q (w 0x112410a82650726 0x8c43e1858508c6 0x17cc00d8021018e 0x7a00dc2d90ae6) (w 0x17bc2488a190d26 0x101402f83190662 0x2a8413282d90b02 0x17cc2ca85731462))) (q (q (w 0x85c34b40c78b6e 0xf9210ac235031f 0x852118c57b121e 0x162411a8231104a) (w 0x16542b9801b018e 0x85c11840c78be6 0x16142c1823507ce 0x17cc2ca801b0ae6)) (q (w 0x8440c740c7818e 0x63e2b9801b0462 0x16142e082430d2d 0x5c0fe81ff0406) (w 0x17cc2b9801b031e 0x17cc201859a8037 0x15cc063801b031f 0x31e24a88d48037)))))) (q (q (q (q (q (w 0x25ea0d8c5f30361 0x5244bd4215826e 0x8c650c8576842f 0xa3c22b84d70d15) (w 0x27741dd862d0c56 0x17e453d84370c16 0x292a11ac349114e 0x21d2147c5010a16)) (q (w 0x10cc34f433185be 0xf041de86170516 0x56a1c9c9f513ee 0x120c0fa444981be) (w 0x1554277871a83eb 0xc2a24cc4310aa2 0x18422c0c3091562 0xeee1a683bb04da))) (q (q (w 0x20142c1c297106d 0x166e09d86568b2b 0x117a1bec54306f9 0x125431c445f820e) (w 0x17be24b87fa8b83 0x1bda31cc5f51435 0x12443b0464189a6 0x1676319859c8caf)) (q (w 0x119a092c6330249 0x17c42af446787fa 0x11a62c984688abf 0xbda1daca5f0769) (w 0x96459e42f78c6e 0x1bde082899e8d27 0x6aa1c9c9e10725 0xf601e87b104f6)))) (q (q (q (w 0x175a38dc80d0f61 0x2a841088a650142 0x342ec40a18ae6 0x14cc1ef400d8cfa) (w 0x19f638b86b30832 0xd4c45482711179 0xfa40d286ae8d67 0x135c30941a587ce)) (q (w 0xe9418844d78bf6 0x13261aa84c88623 0x1c5e09781390d71 0xc7618f831d0611) (w 0xe9c1af8083034d 0x11e42b3431f875a 0xc8607883208ec3 0x10ee2a1843b12a1))) (q (q (w 0x25640b580590fa5 0x4d431384d103a6 0x1f0e2fa87a68f63 0x5ba3e9c04f0fbd) (w 0x17942ed841b03e2 0xdcc41087b882df 0x150c3988877066e 0x1dea0b7c7d302de)) (q (w 0x1d7c43b836714ea 0x26aa0b7c16f0a3a 0x5bc52181f18a82 0x18c43e9851505ca) (w 0x20da0b7c7d3099a 0x9921b3c451089e 0x52419544518ac2 0x14761a483c08a2b))))) (q (q (q (q (w 0x11462f582df08a1 0x290a2edc8c70ca5 0x11741e485170a0a 0x169404a86330b92) (w 0x2563be82c70fe2 0x177a1e4c04f0f05 0x1934121445d8a7e 0x2baa2e4c21114ca)) (q (w 0x179626985df879a 0x194e4d3812d1251 0x1eb21dac303076a 0x1f3c3fb46538ca6) (w 0x4042f286908ebf 0x16c15445e58ebe 0x1e0a119c23307fe 0x10243fb45e58bca))) (q (q (w 0x213a3afc78315d6 0x1c2a0aec8bd02ba 0x17c42a384cb018a 0x4bc35140c5892a) (w 0x1404572470b8272 0x1f542f247cf8922 0x1fbc26980ff0ed6 0x3fc2ef816c8ff7)) (q (w 0x2bac0b445df8f06 0x20963c180ff079a 0x209407f86530f05 0x1c2c1f987f68ca7) (w 0x1fb43f2470b92ea 0x4043df88250e16 0x1cdc3fd854d0f06 0x3fc2f246538ca6)))) (q (q (q (w 0x177c32981c70bcb 0x1b5401b89c68bbf 0x1d7c0b1465381fe 0x22fa385c1c701fe) (w 0x1fb439b870b0216 0x177c26787e50ff6 0x4043c145df8bca 0x1fec2a685df0f7e)) (q (w 0x3fc1da87828bbf 0x1ff21dac5df0f5a 0x177c3d683b50be6 0x177e16c8822876b) (w 0x16522f2c51b142d 0x14a4421470b8a52 0x1fb648883088ebf 0x1e3215cc2c30571))) (q (q (w 0x1d5445447fb82fa 0x14a42fc83de9047 0x1e5450486890d62 0x13d427785f90f12) (w 0x15440a881210f32 0x204418c48258a52 0x21ce228879090df 0x17cc39f85eb15c6)) (q (w 0x6c44b548758456 0x16142d9862b070a 0x15cc11584ad0be6 0x1e1c4d287210f22) (w 0x54409087990bf2 0x2aa4390487790ea 0x8ac43a887703f6 0x54409087990be6))))))))) (q (q (q (q (q (q (q (q (w 0x21d6041892083f7 0x1db243bc5c31151 0x7ee412878f03f6 0x1bac0a484031555) (w 0x8ac163852d0e96 0xb8447683188e97 0x1bac13284970282 0x1bae39f8213041a)) (q (w 0xe5c39084510c71 0x26c43cc883d070a 0x29457185b30dd6 0x1e1c3c885730e82) (w 0x17cc39f822b0e96 0x7ee3b681fb0f1a 0x9e44d982130f21 0x1db439f81fb0dc6))) (q (q (w 0x104c272887283f7 0x7ee39f876d03f6 0x1e4a13cc4710aa9 0xe4c2ab41fb83f6) (w 0x183a1c9c4f9069e 0x104e27a854f0866 0x1b8a219c1170971 0x11460fd8785140a)) (q (w 0x1a2c2e584ef11e5 0x17e41ce8a370b66 0x11bc2398471060e 0x1e1c16387890f2a) (w 0x1e342ac87990ebe 0x1e3c0fd878502fa 0x1e4a238c7930eda 0x1e340fd8785060e)))) (q (q (q (w 0x1a2a239c78f02fa 0x1a4c1af44e589de 0x112c22882c70326 0x13bc27c868b0e06) (w 0x1c842a98413146e 0x11c4239839f073a 0x1e443c985730ac2 0x1e642fc875f0f0e)) (q (w 0x5f43c685590a52 0x1e143c487950e7e 0x11463b6878f03f6 0x15643cc89a91041) (w 0x74c0ef872102fa 0x1e120efc78708a2 0x11c64d481fb1146 0x156431884d10a21))) (q (q (w 0x7cc414447388a2 0x143c40285210ace 0x1e141c884511092 0x1e64238818b03f6) (w 0x77e3c381df08e6 0x77c0f9c4d308a1 0x8ee02b823a83bf 0x1e141c8827f0ff5)) (q (w 0x77c37181fb0f0e 0x11fc54741df8f26 0x206c220878c88e3 0xb1c238882b08e7) (w 0x77c31b87910eda 0x11c60fd878508a2 0x15ac2418b050d89 0x474220872103b2))))) (q (q (q (q (w 0x11c40fd87850f1a 0x5f422881df0c6e 0x144608c8af488e3 0xcdc39081d9129d) (w 0x1e642fc86130882 0x13b40be850d0f1a 0x7ec3c2873f08e2 0x11c622881df0c6e)) (q (w 0x1e140be873508e5 0x18dc0f981c103f6 0x15340ef83b910f2 0x5f623886e308a2) (w 0x92a0e0c4651399 0x1f7420482110ce6 0x9ac2c741df858e 0x221437e84310aaa))) (q (q (w 0xefc41084bd13d2 0x23dc0be41f3872e 0x10c654683c483f7 0x22921b6c36d02f9) (w 0x23dc1af817d10ce 0x114619b81510ea6 0x15b428084791465 0x2052238c74d0ad2)) (q (w 0x92c02b86a301e6 0x2994326845f0b92 0x1fdc027876b0422 0x15cc5504473809e) (w 0x153e2668618897b 0x180416a83990649 0x154e318888c864b 0x28aa2acc5071261)))) (q (q (q (w 0x159e402862b08ae 0x5f22b6c3ad06bd 0x2cc49343018602 0x216c18b80a50f8e) (w 0x1e2c2b985f30e8e 0xb840a083188b1f 0x2962f980a50f8e 0xb340e184c91525)) (q (w 0x26040a181b100b6 0x1ed4392894b0dce 0x2943d985290a72 0x17e4314862b070a) (w 0x1efc3c585b30e8e 0x5f429187410b1e 0x1efc3a085b30036 0xc662b985608363))) (q (q (w 0x1c22291c4c513a9 0x99429184910c0e 0xc6618c85730e8e 0x6c43481210361) (w 0xc6415280a50f66 0x1d1c3c5874108c6 0xc6415280a512d6 0x118c2b987470f16)) (q (w 0x4e40bd40a58e82 0x5ee16c843c8243 0x6c63e88acd0d41 0xc2418e82910b31) (w 0x2b3c49d42a58616 0xd5427c891c8613 0x258c0be43198992 0x15c02a830e863b)))))) (q (q (q (q (q (w 0x26443ce89b48b1f 0x4043be45998bba 0x28e40be45cb82fa 0x18664c5817c8c03) (w 0xd4c454827105e5 0x193642a877a8c57 0x11ce3f284730f05 0x1f6a349c3b50df1)) (q (w 0x13c3ee46c5809e 0x19b434183a28dc7 0x15e414182848dd7 0xe2401142859012) (w 0x1c0e2ea8a7a8713 0xbb21a6c34d0ce9 0xea44c347218e06 0x1cfe1d58a248753))) (q (q (w 0x1d062db83fd07fd 0xb6414f897b14b5 0xcb616e832c8e97 0x29723b6c7431375) (w 0x6a23c2c17d020a 0x146404481ab036e 0x6a6184817c8113 0x5f20dbc4910f91)) (q (w 0xbd431242fb85f6 0x180c2828491158a 0xc2608e8a6c85eb 0x1e0a216c0190859) (w 0x11642d4478794b2 0x1e263c387708b53 0x5f22bac57502f9 0x7c2164105820a)))) (q (q (q (w 0x12443018ac4885b 0xb8e17183888f1b 0x18421c4c4f90e19 0x1f62308c3531596) (w 0x143c190478f81e6 0x12542a3817e8643 0xdae1b5817c82ff 0x117439a85c51495)) (q (w 0x12561dc871f0246 0x1992251ca190945 0x22942e980db096e 0xb3c1aa88870c26) (w 0x3e4267816681b7 0x106020817c896f 0x171603580e102ad 0xf4e1eb8a3f07a5))) (q (q (w 0x1c2c20987ab0d3d 0x1dfc3b98777124a 0x17e4307861304e6 0x1a5c08188528ba7) (w 0x2bc24080931496 0x20c1618a270172 0x2ec0e4876f09c6 0x1ac22688ff057e)) (q (w 0x1cec0ad815500ca 0x14c438f89250a42 0x2be3bf877314aa 0xb0e3be80cb0ef5) (w 0x167a0f9c53103e5 0x214c4e944e39046 0x1fc503885507e2 0x1ce203fc1c90e7a))))) (q (q (q (q (w 0x1d542c343f18206 0x5f2332c4371416 0x4bc0394485890a 0x79c0b3816d1536) (w 0x79e23f855280e7 0x292a07bc0f702f9 0xb740be45538a92 0x204049869685bb)) (q (w 0xdfc13b82831236 0x6740b8817306be 0x21439d81a30356 0x69c14d81ba8103) (w 0x2d402a82b902e6 0x3c434b80930162 0x1cec53380810206 0x14fc5924081810a))) (q (q (w 0x42c08b871f0756 0x13c3ff40b183ca 0x5ce319832881e3 0x293a0cec0df1451) (w 0x1d541e08a7b04d2 0x82c0be41a7868a 0xbe617c817c8417 0x5f217ec2fd02f9)) (q (w 0xda40be432986ba 0x3fe07f817c86bb 0x5f217fc2ff02f9 0x3cc0be40eb81d6) (w 0x3ee07d817c81e7 0x5f2083c10702f9 0xb640be420f841e 0xda6173838285b3)))) (q (q (q (w 0x5f216dc2db02f9 0xd940be436386c6 0x846108817c86cb 0xdfa10ec2e70439) (w 0xde40be437f85ce 0xe0e4b7817c86f3 0x5f229fc97502f9 0xa7c0be47399172)) (q (w 0x1cf64c2817c853f 0x5f23c8c94102f9 0x25cc0be479392e2 0x3be077817c8f2b) (w 0x5f23ccc99b02f9 0x27640be4447888e 0x1eae567817c8f3b 0x5f20dac1b502f9))) (q (q (w 0x8dc0be443d887a 0x1026204817c846f 0x5f23e3c84b02f9 0x7140be41018202) (w 0xf361e6817c838b 0x5f2343c68702f9 0x291c0be47c992a6 0x1f66475817c8fa3)) (q (w 0x5f23fdca1302f9 0x196c0be437586ea 0x1036173840c8cb7 0x91237bc6f702f9) (w 0x117c0be424585ce 0xbde17b817c88bf 0x5f22c6c58d02f9 0x217c0be46558caa))))))) (q (q (q (q (q (q (w 0xf6173803c9013 0x1c6a050c0a102f9 0x2a840be471b85ce 0x986130817c902b) (w 0x5f200dc01b02f9 0x177c0be47cf8f9e 0x17262e4817c8bbf 0x5f21dac3b502f9)) (q (w 0x271c0be45e58bca 0x194e329817c9037 0x5f20bdc17b02f9 0x6c40be46938d26) (w 0x77e0ef817c8363 0x5f2239c47302f9 0xcb40be474b8e96 0x16661738598865b))) (q (q (w 0x5f225ec4bd02f9 0x1e3c0be42f585ea 0x206173808082fb 0xb9e0a1813d0d49) (w 0x1f72224c06d0891 0x1d4c3ef877704c6 0x1b341848b0484c7 0x98c3d081ed03b2)) (q (w 0x193c2e487dc8613 0x11441d6829d0e56 0x1d4c18483d707b2 0xb1c13187a10c6e) (w 0x1f941c2819684c7 0x134c1ee86cb08e2 0x1bb214ec63703d6 0x98e3bb829d04c6)))) (q (q (q (w 0xc0c00384f901b5 0xb6c1b182fe81b7 0x61626f8184853b 0xc26266848f0945) (w 0xd321b1c4d30fa9 0x17e444f433d867a 0x157415084b8869b 0x81c30884688543)) (q (w 0x17e425c881d1076 0xf7636e883c875b 0x1d1c2af864f0e49 0x1e2c3db4451899a) (w 0x1eda228c79b08a2 0xa64228822b014a 0x148c3db40a58be2 0x13343a1853d0533))) (q (q (w 0x14044ea4451891e 0x2943b844718a16 0x11444ed84710362 0x17c424784cd0e86) (w 0x6c60f481c4814b 0x8e20e2c5e105f9 0xd142b141e985b2 0x168a0ebc1d714a2)) (q (w 0xd243098a7b086e 0x1146504869e8473 0x18cc1e98443129d 0x110e16682fc87a7) (w 0x1f7a238c3f30fa1 0x19cc23886a50366 0x1ddc07f82110812 0xbde0ec82f68367))))) (q (q (q (q (w 0xd243b3850f0fdd 0x124c248842c8813 0x10062948400885b 0x2cb439c447181c2) (w 0x24f43ae44918c36 0x14dc26b8a2b04da 0x10dc3b9877f0a52 0x128e2fc86131152)) (q (w 0x137e00d85350edd 0x184c4548755049d 0x182c3b9877f0f0e 0x93e1c583950bf2) (w 0xcdc1a484df0ded 0x128c285c77d0792 0x1c7c1e481cd0a1e 0x128e2948779134a))) (q (q (w 0x128c3c3824f0779 0x93e1e4860b0a6e 0xa34251c4e30779 0x1dcc3bf834f090e) (w 0x1dba0e7c3c9039e 0x236408e8123063a 0x1b0c47f8449160a 0xa363b886370e76)) (q (w 0xa3416581ed07ad 0x1dc431b8805070a 0xf244d08779039e 0x17f408583ac839f) (w 0x13b42df842d0b32 0x22a430982df0b42 0xf5c1aa82c113be 0x252437e876f0ff6)))) (q (q (q (w 0x7ac31b8735092a 0x73c370873b09a6 0xe142fc85950e02 0xb061e48771100a) (w 0x184c2e983570889 0xb043bc84f909d6 0x12b4380877f0bf2 0x15cc0fb42c18792)) (q (w 0x2443be877b0be6 0x1c7c276813303a6 0x229c04385b3070a 0x12b441b8805132a) (w 0x268441987790792 0x73c37082c1069e 0x292a043c7010792 0x1df43bd82c3098a))) (q (q (w 0x129406084be83ef 0x29c2e0853d159a 0xb0c0fb85f1051e 0x1334247873b0efa) (w 0xa361dc828c8183 0x1c7c2a281cd0ec1 0xf243b885f9127e 0xa3e28780c10eee)) (q (w 0xa3c0f286370211 0x2c0404341098a1e 0xa3e06087770c6e 0x128c27d84f30d11) (w 0x17e43b9877f0c26 0xa3c3b887890792 0x3043bb804f08f2 0xa3e08487010896)))))) (q (q (q (q (q (w 0x1252160c789114d 0x21c16086370a72 0xf24084828f09da 0x4260608777009e) (w 0x110404388d70edd 0x1cec31b84950a72 0x1dea147c0c10eee 0x424525877d098a)) (q (w 0x3e457786e08213 0x120c0db86c301aa 0x1c7c0e68109030e 0x17e41478771127e) (w 0x42606087770792 0x184c4548ad70cc9 0x17e40848789010e 0xf2402787730efe))) (q (q (w 0xa3c3b880c10eee 0x1b8412780868213 0x3043bb810909a6 0x127c01e41878ee2) (w 0x16840e68aa3154a 0x265445484df0e3e 0xf2426986e1009e 0x143c3b880c10eee)) (q (w 0x4243bd877d030e 0x1c7c47f88d8807b 0xf20e6c1cd03c6 0x61c0e6850f0a16) (w 0x42426986e10ee2 0x253a01ec0c10eee 0xf40ec873b0c6e 0xd5c1584187866e)))) (q (q (q (w 0xd4c2e2869a839b 0xfec0e687010c02 0xe841cd848b0866 0x45c3ba85390ede) (w 0x61c38f8949133a 0x134c37087730efe 0x3043bb83c90212 0xfe43454187807a)) (q (w 0x123429c83a10866 0xe8a0e6c99d0a26 0x122434284b5023a 0x20dc0f1c68b0cfa) (w 0x1dcc1e481cd0772 0x197a127c3f90efe 0x135c3ae828d0906 0x48c276824f0a42))) (q (q (w 0x17e43098437039a 0x134c37081871152 0x1dfc3b9854d0792 0x4241fc803d0772) (w 0x1fea127c0c10eee 0x1dfc26b875d0992 0x10dc2a687730e76 0xbb2147c5f90c26)) (q (w 0x18dc18e86b10c3e 0x15343b9873b07be 0xe64191876f051e 0x184c21b81cd0246) (w 0x1b840c388a90bf2 0x1dfc3b983c909a6 0x1ddc1fc803d0772 0x28aa147c1090182))))) (q (q (q (q (w 0x93c126859509ae 0x184c21b83f9051e 0xf240c388a90bf2 0x1dfc3b980c10eee) (w 0x1d74241828c849b 0x1dfc29085370ad6 0x18dc276854d0ee6 0xe8c3408698849f)) (q (w 0x12e40e7811d09fa 0x734091824f0b2a 0x134c37088a9086e 0xee43bf87730a9a) (w 0x61c309824d0966 0xf24084803d0bf2 0x1732146c0c10eee 0x277c058844b0ade))) (q (q (w 0xc6c2d9876f0eba 0x1e5c25c8087039e 0x18dc127828d106e 0x168439d824d0966) (w 0x184c21b81cd0246 0x1b840c388a90bf2 0x1ddc1e4810909a6 0x1dfc3b9854d0182)) (q (w 0x93a043c03d0772 0x48c043880509ae 0x22a43098437039a 0xf41dc85f9030e) (w 0xf2408484d30dc2 0x1dcc3bf80c10eee 0x81c2728912807b 0x1c2c51b87730efe)))) (q (q (q (w 0xf43bc85290826 0x1a2a043c3c90bf2 0x28dc3b9877f03c2 0x17e429484130e16) (w 0x21c45984890792 0x202043c03d0ef2 0x1142040c5190902 0x13d4277826d1416)) (q (w 0x229c53d8ad70782 0xbc2058c5f90692 0x6ac02d81c10106 0x132c46f80d50386) (w 0x51c29080af0396 0x1dbc41b871f0bea 0xe1436e82970742 0x13d427687730efe))) (q (q (w 0x1cec143835f09de 0x106433a856700b7 0x1dcc2fc8a0909ea 0x1c7a041c77f09de) (w 0x56434b810d0ab6 0x19242268855008e 0x35407080d90ef6 0x20c359862b0ede)) (q (w 0x13d427784190d1a 0x123c454861309da 0x219438080870eee 0x1dfc3b980b10ee2) (w 0xf43bc85f91412 0x1364174800c8107 0x1dfc02d8805015e 0x17e450487770ee6)))))))) (q (q (q (q (q (q (q (w 0x168c468400d86a6 0x19bc34f86a7001a 0x1ddc24787730efe 0x1de42fc8a09010e) (w 0x22ea006c353007a 0x19fc006405b8a4a 0x2194380808300b6 0xf43bc80b10ee2)) (q (w 0x2212006c77f0ee6 0x28ac3228a530b06 0x168c27586a70d52 0x151c2a940838c1a) (w 0x21c0fb8776815f 0x72c18f80968183 0x25c0ba81f6812f 0x21c3bb8081015e))) (q (q (w 0x72c39d831b13be 0x25e29886fc8103 0x1c0453f80810d85 0x1de404b871f10ca) (w 0x2b8452a4081807a 0x13b427a80e10102 0xb443f1861305da 0x1dc400682510682)) (q (w 0x1de43b9877f0162 0x7da006c5f9007a 0x133c07c84a50a0e 0x1ddc247800d0dc2) (w 0x1de44328701010e 0x4ec3a5400d807a 0x133c24785f503d2 0x1d640778a0c8103)))) (q (q (q (w 0x210440785210e3e 0x17e4453833705fe 0xfcc3bd40978bc2 0x14fc09c812f0d2e) (w 0x21c2057c0870eee 0x2bc0548097101e 0x6dc52580810ede 0x1de4400853f0316)) (q (w 0x3fc26780c3007a 0x340438777091e 0x200430582c10ee2 0xf43bc800d099e) (w 0x2060438777091e 0x20403988f50d85 0x1de426780ff1002 0x21c3bb848f007a))) (q (q (w 0x9cc0414073801a 0xd0c32188d10c26 0x17e43b9877f09f2 0x72c2ac80c08103) (w 0x18043b784dd0e3e 0x204380810506d6 0xf43bc80730dc2 0xfdc0624081801a)) (q (w 0x23fc23b84110efa 0x1de404387770d86 0x5140de4083807a 0x20c0e4807f0d2e) (w 0x2a7c32b83ed0bc6 0x1094283854702ea 0x21c3bb80ef0182 0x3408280730dc2))))) (q (q (q (q (w 0x340f9871e801b 0xf43bc87730efe 0x2682006c0810ee2 0x17ec2ab8393089e) (w 0x1e24039c4f90c26 0x2043b8800d0e02 0x182c01e87790ee6 0x146c081864c801b)) (q (w 0x21c3bb800d0f06 0x1c7c46080c08103 0x1e0c3b9877f03e6 0x1de40438777001a) (w 0x8bc28a4083807a 0x18b43b783f1070a 0x17dc26e85310862 0xf1438f8a710bce))) (q (q (w 0x4942ce882710b2 0x20c3b8837316ae 0x3c28d86e10102 0x1ddc01e87790e76) (w 0x2060068783010e 0x20e0ea873b07a5 0x2d5c4b486030181 0x343c1836d0772)) (q (w 0x340418782812f 0x25c06f815b11fe 0x20e04087010ef6 0x270404188570e3d) (w 0x56c0aa806b0c86 0x1dfc3bd809701be 0x1de404087010ee6 0x224c008403d807a)))) (q (q (q (w 0x56c0aa806b00ce 0xd1c06f88b7114a 0x20438080870ee6 0x26c201ec03d0ee2) (w 0x3042d285f105ea 0x343c1877b0efa 0xf60438777007a 0xb94312824505e9)) (q (w 0x26c42b985050c06 0x1df406085a50be2 0x133c00687830ef6 0x21c3bb803d0dc2) (w 0xf62418180801b 0x207a040c2691179 0xcfa026c8c5009a 0x160440f8667071a))) (q (q (w 0x261678009017a 0x20e1ce8af31189 0x24ea03fc10300fd 0x15843704035806a) (w 0xe9437886f30ae6 0x8d400d40878dbe 0xe1437886f30016 0x184a04bc0870dce)) (q (w 0x1f6400640af921a 0x12642978526817b 0x63419280048183 0x20c45288bd01c6) (w 0xd542fc88a70d66 0x38e1c88234818b 0x42608781190c75 0x4361ce86b30c11)))))) (q (q (q (q (q (w 0x190c03582bf0359 0xf5a091c15b02aa 0x1dda092c2b503aa 0x6cc37641758306) (w 0x60e0ba87dc8303 0x128c19e89e71429 0x11d402d86890832 0x77c3bb405b8bf2)) (q (w 0x1b5434887e6830f 0x123c26780ff148a 0x6140da418d830e 0x1eac1f2836b0652) (w 0x102c29f82370b1a 0x147a0c2c0ff099e 0x2a9c26d87c706da 0x232c0f58059083e))) (q (q (w 0x3fc09c8a9b02d2 0x8dc29f843f099e 0x6141f9818c8357 0x6160c3853f0356) (w 0x1a720c3c24b0019 0x28635a800d0142 0xbea0c6c2110019 0xb7417e41ab8bda)) (q (w 0x40400640eb81d6 0x6160c2854d036b 0x5a402c81ab098d 0xb6c32d41ab8272) (w 0x6d40f586370c6a 0x11ec01941b58602 0x86c25380c31432 0xa8c0d887cf087a)))) (q (q (q (w 0x3340fd82b50f22 0x12b40a787990042 0xca41ae836b030a 0x7ac0b38a9b036a) (w 0xb2c0dc83d68067 0x7ac0b3803301ce 0x2a6c03d403389a6 0x7ac34884d30ca6)) (q (w 0x53a019c6370066 0x7f411f88c9079a 0x7ea03dc35d095a 0x59c03d8b1f082a) (w 0x7ac0c28a9b02da 0x134c0da80330c6e 0x172a019c00d0202 0x6d42c681fb0752))) (q (q (w 0x1fea03dc03305b2 0x1ec01981eb0b1a 0x1c4006403381fe 0x1ee16c821480e3) (w 0xd8a057c0af1149 0x23ec0d240cd81f2 0x91c00640e78d5e 0x1ff443287128203)) (q (w 0x232c0908033012a 0x4843f4414f8272 0x53c09c816b03d6 0x61644d800c829f) (w 0x11a20d2c68705fd 0xa2c37441b188ae 0xf0402483bd033a 0x37c1a3815b02aa))))) (q (q (q (q (w 0x676016825c8093 0x1e820dac04f0e19 0x22ac10141b7809e 0x1d1c02786a30402) (w 0x10e436041b987ca 0x6f608b852b0a26 0x22a410085d70d41 0x2bec35181ff001a)) (q (w 0x80c2d083eb141a 0x1a720e0c69d07ca 0x1a8c0e083eb106a 0x5fe303817e8387) (w 0x13120e6c14705cd 0xb6418841cf8836 0x7a62dc823283bf 0x1a2a0fbc5910765))) (q (q (w 0x164451541ff8b26 0x80e1a487208403 0x1242108c5f915ad 0xaec00642158c3a) (w 0x8be15e800c8437 0x32105c20b0019 0xb140064233855e 0x916163800c847f)) (q (w 0x32123c2c90019 0x1dc006424b8566 0x1d603a800c80ef 0x32037c06f0019) (w 0x88c006420f841e 0x896112800c8447 0x32113c2270019 0x8ac006422d845a)))) (q (q (q (w 0x836106800c8457 0x32109c2130019 0x90c00642298452 0x906120800c8487) (w 0x12a006c2490019 0xefc124c3bd04d6 0x93e0c6857a849b 0x9462768923109d)) (q (w 0x162411588d10d5e 0x168410286b50be2 0xfa41f382310af6 0x93c0e184230852) (w 0x162212ec3eb0382 0x1e7428f42698456 0x134c3c0865505b6 0x1e041c1426d8c16))) (q (q (w 0x8140e081c304da 0x994214841d07d2 0x944468426d83fa 0xcc10e82310b42) (w 0x7040e1826d0d42 0x10a41f4820507d6 0x1a72128c1fd0846 0x89c128426d841a)) (q (w 0x322128c6b504da 0x8ac35a426d8e06 0x1a72128c2510d5e 0xc9c1b4428d849e) (w 0x18dc1ec83d7051f 0x185a151c4ab03d6 0x70a157c35509f2 0xcbc0c442b18c2a))))))) (q (q (q (w 0xcdc0c983cf0342 0x77425484ed0562 0x1ae4157802501f2 0x3403b808b0546) (w 0x10a413686a1048a 0x8342d085a707d2 0x15dc0fe820504a2 0x182c1f581c10af6)) (q (w 0xa32045c69d0386 0x22c0c4c3eb0382 0x64e2f982688117 0x1a742bd81fd04b9) (w 0xd7a0d0c3eb0382 0x226418783cf0446 0x94618181470756 0x7da12ec349123d))) (q (q (w 0x9c421b82d10422 0x97410182ed05e6 0x9a60e1825d8692 0xe141d587690d5d) (w 0x684352808b0d6e 0x9b412283d684db 0x9a435081d90c6e 0x9a44bc871c84d3)) (w 0x22c35b81a10d4a 0x4d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3910970977696532963332),(3,1491011),(4,32038932544244374887899155),(5,548888),(6,11812520072),(7,139102650605721),(8,212945636025492529259076435972),(10,69823915677937673893593235),(12,119860593524869),(13,127008962437172),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(25,12953264180),(26,972895730166472837),(29,544755279439118145865691381904),(30,9445746397716004724881),(31,7181353014),(32,103366039478324),(33,972885831676248197),(36,32038969482768517574107140),(37,262463238002880242658658426902),(38,34088551882759),(39,2072663),(45,37782843009592837372649489),(48,126457663250599),(49,59847953106111429574983815),(55,9731907719),(56,10268778631),(57,4612122903879489126429),(58,10268778629),(59,10268844169),(61,1040432129505288244),(62,3910970979345934680080),(63,7933027780640057204869),(64,270246217769164845),(65,67073900716079),(67,869299743725125656),(68,61964495758257750625460372),(69,84122438516868),(70,77379554490087314971697305),(71,35737819324438),(72,557139516568425717738950090902),(74,16980426945),(75,860288144343277592),(77,74357461319992923332534415),(78,68723839320093),(79,1035946124077375622),(80,869275001425002548),(81,131402243891334),(82,8523409190180356620313),(83,9076811514592278274198),(84,9076770979996205965462),(85,391848905400557593),(86,9076798003793396162695),(87,65289742454717961103401013),(88,4612163453318632841269),(89,9335183031809378451618),(94,125906699345972),(96,2535563673064042631635110694584351),(97,118761350340756),(98,563008231229005853),(99,9335160511064878801074),(100,562985691106394148),(101,127008962699471),(102,123705931047065),(103,3252323),(104,67),(109,4612122915423690072093),(113,562986241667555381),(114,1033125766064871882756),(115,65289927048272686871511094),(117,90170222338100),(119,968361341596360756),(120,8322375767),(121,10000425012),(122,7969714102104837128325),(123,86321931657268),(125,84122639835188),(127,10268876852),(128,11141415048),(130,10537312308),(131,10000310324),(132,14351864157159685283844),(134,14905532219789083598901),(136,15089828501747556081668),(137,14352044306644888551455),(143,14647106643980540108804),(144,8523368657784918974599),(145,32040113185405786705305620),(146,77378373754334913722835089),(148,47832917008403),(165,4990022473165680938130737479221394),(166,74355690162263947768733721),(167,65289927305003705429983367),(169,68726724976693),(174,262463237633904823839481896966),(183,139103657795741),(185,139102986444973),(186,1139536614907363414),(188,7563957791726800871560),(189,100616321048628),(190,11007057972),(191,990912328974688415),(192,1031441968183803928),(193,139103322161238),(194,12953370760),(195,11812503688),(196,80273342496820),(198,15369281588),(199,1040455773166428295),(200,15033098307),(201,127008761233591),(202,2150098845719558013830939430526982),(203,14966300734),(204,562980193548083220),(205,562980193548083225),(206,1365185175439756402694),(208,118207298977924),(210,60150996303330420731199540),(211,68723839246381),(212,7969961817126437175348),(213,609131789255612997773428842548),(214,14610298741269880913949),(215,8191327264457945718919),(216,499951789333135404),(217,1031441972680376372),(218,139102583488540),(219,139102583701558),(220,69218272054873963612897367),(222,262472607989711064418369134617),(224,108311694327940),(225,80273342496892),(226,135800693096500),(230,824246153117728854),(231,127008962724045),(235,17613609744134921739106963642359365638),(237,725163654659670032),(239,74356059173765447081541684),(240,6510272591),(241,10140349676439288017007724062823506619300166483993),(243,1139534415682797773),(244,1040435979339817095),(248,9445746396616225120463),(249,477434891244937247),(250,9445746397716004708497),(251,490934144717930540),(252,1040450275608289415),(253,869298643609600052),(255,4095582551216038101038),(256,4021795574921199894572),(257,563009331411722260),(259,8389255239),(260,160531650748420),(261,11611185204),(262,15369347237),(263,11074052148),(264,68723839303727),(265,15369281669),(266,76472712488368409553420340),(267,1040449723704950919),(268,139103322169492),(269,12953460909),(270,1026915284114505781),(272,161631296610310),(273,12282355879),(274,11745419399),(275,15503581351),(276,12282290311),(277,15503646887),(278,15503515783),(279,1450157),(280,1062975421309206734),(281,12953460911),(282,562986241667612725),(283,120960708714548),(284,13429792702688546693164),(285,1035927981531652233),(286,68726725025851),(287,12953460881),(288,96768164659336),(289,11812520100),(290,1581233),(291,1450129),(292,262463238002880242658993971222),(293,1450159),(294,32038969482773467121262614),(295,125909249589300),(296,64986884071754269598146717),(298,9445746397714998100125),(299,1806001728584532012),(301,1107986124788383891),(302,68723839246356),(303,1013428127618293917),(304,125906027847732),(305,123709421002838),(306,102266259734690),(308,8301692432391032184852),(314,1365185175439622160390),(316,6510329935),(318,116011228913830),(319,1040379346839592985),(322,69219341880469543971930260),(327,9298019304593834606645),(332,1040451374516011072),(333,105016045478050),(334,842263300809064500),(335,9076662876008936013876),(336,1040383196808011798),(338,2515281253486199497524266913726486),(339,860291444891828382),(347,1153027618351866013),(348,102266460979345),(351,14647012062339038109700),(363,34088551653395),(364,12282388532),(365,12550823988),(366,12013690932),(369,9076816011044274528403),(370,140754468692184),(379,1013416029903380532),(380,103366039732276),(382,97867541938228),(383,846774597487591476),(384,103365100077108),(386,68723839320117),(387,1040384846075510839),(388,8449622216636043550926),(391,104465886920854),(395,139102583783488),(396,563003283292266521),(400,123709554925715),(405,7932955736241568268438),(406,103365100068916),(408,860288146155643045),(409,83014805782536),(410,4219216619733235869011128433573952),(417,68725651234845),(421,1035947775090065607),(422,68725651185693),(424,125358352932996),(429,307041168527758110209454997532),(430,106115557072948),(431,869298643609600157),(434,139100906020916),(435,8389271631),(437,106115556941876),(438,139101174472756),(442,6420205617060791918644),(443,127008962617540),(444,139100905775156),(446,123709488029855),(447,9298023808194401632309),(449,972892981387534388),(451,15089733919008555704326),(452,7895909093815544946774),(466,869299743725289634),(467,869299742987010207),(471,860288145685758111),(474,138548733771828),(475,1153060606586519697),(477,563017027993190445),(481,139103322169540),(485,1801492083522560018),(489,1139516819469762719),(493,80273342496835),(494,2535573579304956571697381873475628),(495,201218815934542),(500,950348591616016516),(501,124804368744580),(506,30240126844959),(511,130857387475110),(512,436896996301938692),(514,117661570228358),(515,7932987261437885997188),(516,9298154361448183603253),(517,7969961819875954598036),(518,1139494274447351832),(521,563017030140936269),(524,15053020595190753755202),(528,869283245211238428),(529,932334193106534532),(531,67077591801911),(533,8523409190731656716435),(534,14161658060),(541,77379554463065167250063519),(544,5838921759),(545,90169886015539),(547,125358822285364),(548,29139004497937),(550,1787965337627672585),(553,105561505751093),(558,9445746396066468855967),(559,15369019444),(563,8523413694331284504783),(564,499942443484299308),(565,1040453574143295641),(566,1040449725315408017),(568,3579060193707360985109),(569,1135024766794563636),(578,123709487816756),(582,60478978252825),(588,309517049934656581350313017388),(597,123708212748441),(603,968361891352223894),(605,139103322169477),(606,127008962355252),(608,6510215199),(609,549710667369995814319500083332),(612,562979093835128857),(622,53330005188633),(624,35738154885168),(627,1153060606787821713),(628,139103321989273),(632,68723839246367),(639,201216936796238),(641,8523265057398753345686),(644,9335047910077265846336),(648,30238247649287),(649,50033617788953),(654,68723839246384),(662,118209782268051),(663,6510207007),(666,1040379347040919577),(671,118210654576692),(677,8264857501485405077600),(679,1153045214363574432),(684,8080520668986331078804),(685,100615985537171),(687,69823657410009289765150852),(689,3910970977696532979718),(690,127008962355364),(694,7121303503895436451997),(696,33539064520742),(698,16979828788),(702,69218973049151613246545970),(704,1324088530372313094),(707,262472003526792244406432153644),(709,391843405828882440),(711,104465886683271),(714,8389378095),(717,824242854582845526),(718,1139531664957227170),(719,1819512527936544812),(724,1108012517094465743),(727,232759023551496071958751133700),(730,201218077605934),(734,423386198158000132),(737,269902968640626434001976442908),(738,29138736037893),(749,9335178530957926088861),(751,968374536339898420),(754,1139528916379344948),(759,9076770979995400216723),(767,7382458423),(776,563017027187785773),(780,77380587633839737316589620),(783,8214613602077204696530230297436181),(784,1071986468787331217),(787,1013428126947205273),(789,68723033874452),(796,7932955736241568268447),(798,1040432130377392215),(799,1769950938648330244),(800,1013396238090027144),(801,6510190621),(802,1751958533056086060),(803,1823994134176776196),(805,1819512527466643500),(807,30240126787609),(808,869295344537821337),(809,972861641346555956),(811,1126021967331451037),(812,1040435979809603750),(814,3252503),(816,3219749),(817,3252517),(820,3252519),(821,2435177404754204606468),(822,1769972931565568044),(824,1783483730447679532),(827,14499438108649850052614),(831,8389402701),(836,14942340130748496445506),(839,1787978535861379090),(840,1013416029299310728),(841,138546787024920),(842,80273342496875),(846,125354124558468),(850,963850593599782998),(854,9076784491345179041942),(857,68723168157741),(859,684627416702812184),(860,1008886589873487968),(861,423386197420032007),(866,139103255052384),(881,16980410582),(885,262462633466165444101101944862),(895,2617450503),(900,9224412492627606724791),(901,68725987008559),(907,8265109703064537825376),(909,41875144485144063628145144922815725621),(916,689133764974657566),(922,1013428677173059744),(924,1139514621251829812),(926,1107986125392363572),(927,869295344537821319),(928,127008023109798),(929,8523409190731657134287),(930,9335047910074916995096),(932,999917878961954963),(934,1153045214162165920),(935,7084373967159050666048),(936,869283245211238424),(938,7315398701),(941,1040457421293019302),(943,563003285574262839),(945,562979092895604761),(946,77380034145971123476807814),(947,1134992872366907445),(948,391847256133115929),(950,571997215223580457516104564884),(954,47834258989081),(962,106113879220276),(966,9335160513814328991922),(969,124807187562548),(970,124805576818740),(971,6308716599),(974,801736402056486964),(975,7268841412844082880644),(984,8302003220349753483417),(990,9334903781686459678748),(993,135805122830390),(996,135802303840308),(997,7084265880767993774144),(999,123709756219444),(1001,16980426966),(1009,68723436593188),(1014,391851654649405462),(1018,14610298723676822274079),(1021,8301904128513567621172),(1025,35738154885151),(1026,8389378110),(1027,68725785419807),(1028,12617670708),(1029,1031448024223162516),(1030,108313439240333),(1031,68725986746399),(1032,130857387319462),(1033,47832447000596),(1034,125909249400884),(1035,117661570228361),(1036,51680737746969),(1037,116009483796532),(1038,51682885394454),(1039,34088551882774),(1040,4362567711),(1046,7969862721992052097160),(1047,76473265944715673285705885),(1048,869283249036984350),(1051,8389509214),(1052,9076811512392851906713),(1054,8389509182),(1055,633883637795466583818462560413),(1057,68725785501751),(1058,68725987008574),(1059,869283249036443676),(1062,7748474768760792842387),(1063,30240126828564),(1064,4362526768),(1065,8080394567646874599564),(1066,1031445275376517253),(1070,1108016365720846471),(1072,1040432130780553366),(1073,74357461301979076927676551),(1074,68725986730013),(1077,869298093987987519),(1078,9076766458802244731033),(1079,74357719596914759800504470),(1082,7674624745370176069774),(1083,2535563672762438474127347041140764),(1085,972865490711109768),(1086,139103053660188),(1087,76473782489603824617488516),(1090,6510305342),(1095,860291444891771038),(1099,1013416029299212421),(1102,9445872482559699689625),(1104,563017030140600349),(1105,4362567735),(1106,32989040254996),(1107,8389361724),(1108,8389492796),(1109,15905824828),(1110,35737819299878),(1111,554661822473859659052858130574),(1114,32989308690452),(1115,35737684926493),(1118,32989040255012),(1120,1139531116677685405),(1121,972865490711019653),(1122,34088551882790),(1125,972883632921452694),(1127,436896997308817433),(1128,8389492828),(1129,35737819324454),(1131,1013416031312691357),(1132,47830836387848),(1134,215511728767022),(1138,9076816018191838306482),(1139,130855843790957),(1152,716156463525953590),(1154,7121298999746992791697),(1156,30240126844950),(1157,118761349873757),(1159,125909249327237),(1164,8117414157133750182035),(1173,1040437078246555702),(1174,68723839262749),(1175,720660062952030231),(1180,7084252354570109820981),(1187,972895730301067411),(1188,68725315657759),(1190,8301827550826086908040),(1192,77379554463065167451390111),(1194,9445746394417134690464),(1195,74357461319966529617059902),(1198,9445602263832338882705),(1202,77378373745326065200660625),(1203,1108009218291196054),(1226,68725315739679),(1227,4362469407),(1228,9297978754048064987190),(1232,68725987065885),(1233,391848905400557599),(1234,47833118138393),(1239,8523220012051395698710),(1240,139103724937380),(1243,1153060608666992797),(1245,8412697201091672653972),(1248,6510305309),(1249,824250001945468991),(1252,8523409190178344132761),(1253,60479649538079),(1259,3691388975),(1264,8389484636),(1266,68725651243067),(1267,8187682863),(1272,9298127387684947132540),(1278,557138307421240675575851663511),(1280,876638),(1283,120960709066900),(1284,8188076111),(1285,8389140539),(1286,108312969494662),(1287,68723839295519),(1288,6510313503),(1292,125908712800453),(1295,67076719501374),(1303,9445746381771072995481),(1304,127008761110703),(1306,981897982156128310),(1307,68726859505751),(1309,9445602264933595340945),(1314,1026939476390346884),(1316,9076798001593970114583),(1318,9445746381770133381279),(1320,163427732517905444268813729798),(1321,14942340134597927993410),(1322,14610298741271156064322),(1332,138004212793406),(1333,53198639737299335484866695),(1336,130307430326404),(1337,109406776229896),(1340,6420241645857945133211),(1341,563017030878896181),(1343,6510329873),(1344,1139548160517742812),(1352,68725986549789),(1353,8301899612812734611484),(1356,74357424381469331744276614),(1361,129757876101284),(1362,129757876101316),(1363,1108004270018969750),(1369,1108010315655078054),(1375,8264965591174996852832),(1377,35737819324445),(1379,35737819299862),(1385,9445872497402972487837),(1386,141302344679488),(1390,8302007711304795758740),(1393,1108012517094187174),(1399,1677885457),(1404,131406002446473),(1405,139103590695076),(1410,1677901841),(1414,1139529467074683033),(1415,1130507972356915350),(1417,69822218365786218780942486),(1418,117661570228367),(1432,549700692145365843807275499662),(1439,1153060608063275196),(1442,1819512527936520236),(1447,9445602264933595472032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2654621 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a41f481fd0af5 0x3541f581c10d3a 0xd3401241fd84d2 0x70c0fe84ed0a1e) (w 0x6f629781bc804b 0x19b408d881d0c21 0x10041d186830cee 0x201438585f901c2)) (q (w 0x18ac375411b8a52 0x1c2c3f1811b109e 0x14a420981bd100a 0x1a9401286b90bf2) (w 0x70c04586b70342 0x1a7208dc3db0d2a 0x8141f581c10af6 0x1a541ed80b10236))) (q (q (w 0x9601286b90386 0x279c03e411b8312 0x1e5c22a81e280fb 0x1c2c51b88cf0826) (w 0x17e4294875f108a 0x8ac12041898882 0x1d6c3fe41a1848e 0x83412041bd8fee)) (q (w 0xb7c18a41c1845e 0x70657181c104ca 0x17cc2b9805f00b2 0x8a43fb87fd037a) (w 0x15cc0e041c38ed6 0x1efa0e0c76b0be6 0x9041558245132e 0x51c4f887370426)))) (q (q (q (w 0x56437c41c18382 0x78e032810b0276 0x914281820d0485 0x9a6296811a83fb) (w 0x14844b34037806e 0x1f5c0f987ef0c5e 0x9a2136c3970ffe 0x1594589426980ea)) (q (w 0x1efc01b826d0e6e 0x10140e081e303fa 0x15cc2c285b308c6 0x1fdc3fe81bd0be6) (w 0x17d443641bd8ed6 0x56c01582f28383 0x12606f83470092 0x8ac0dec1c30379))) (q (q (w 0x8bc12582648387 0x7f61a488a483c7 0x8be2d383ef0afd 0x169c12286370ba1) (w 0x14c05a426d88fe 0x110436d40538172 0x9c607681668173 0x46a146c075112d)) (q (w 0xa8e43d816b026e 0x255a138c12d04e1 0xc3c18a83850bd6 0x17cc11589af0216) (w 0xa8c038811a8557 0xbb40168208855f 0xd0416887e30563 0x8d2159c6610cda))))) (q (q (q (q (w 0x1c40a742b5872e 0x29605287b8829f 0xaee06c82d305dd 0x4ae098812b0235) (w 0x5ea098c1771099 0x84c4874177841e 0x123c0a7417b8ae6 0x3416f81e2829f)) (q (w 0xfcc29f41c18382 0xb061498562857b 0x182151c8c30545 0x83c180406188c2) (w 0x123c54c40fb81f6 0x16602c8aa68587 0x16201ac0390069 0x8ac134405580aa))) (q (q (w 0xb740c682fc80b3 0xcc400642c5888e 0x46a163c30f062a 0x84c08042c98426) (w 0x4dc09686b90fce 0x1cb2165c7e90456 0x1f1415a82351386 0x1ae2168c7e90456)) (q (w 0x1ec18a812d02ee 0x1fa411585f305b2 0x140c10d800c80f7 0x1fa411587570596) (w 0x1fbc03d82d10f6a 0x96a03dc4ad0d8a 0x1c403a811b025a 0x1fa42f9822b00f6)))) (q (q (q (w 0x99404d81ba80f7 0x34c14285e1074e 0x1ae424981710262 0x1c3c07c816300e2) (w 0x20c40bd854b018a 0x1d5c3e280e30f6a 0x1e8c220872d0fd6 0x12b436287ef00f6)) (q (w 0x6e204dc7e90ae6 0x93c07581c510ba 0xcc2b9817b031a 0x1ed421385b301fe) (w 0x1fa42fc809b0066 0x1b143f7807b0f46 0x3203dc7e7095a 0xbc427409b8456))) (q (q (w 0xd0445a402f8062 0x31621b81f68063 0x29aa098c22b0eb5 0xb1c080417780de) (w 0x6ee122889c8373 0xd740fd822303bd 0x994105818683bf 0x87202bc22500ae)) (q (w 0x1843a441fb84f6 0x584134811b128e 0x902030c07100ea 0x1864112849d00aa) (w 0x179c16d811b0c46 0x1f2418082f9020e 0x156122836d065a 0x46a0b0c22715c5)))))) (q (q (q (q (q (w 0x6600c801f0046 0xf6200fc18d0afd 0x8b4121402383d6 0x9560f28254843b) (w 0x1e212dc1e5107d 0x15c1214225844a 0x236269808c80af 0x62134c74d0031)) (q (w 0x1d342b484790a02 0x23626981eb011a 0x10ec22e89550031 0xaba13dc4cd03b2) (w 0x134c0f58271051a 0x25542a7826884e3 0x151400c4269899a 0x223c517428588ba))) (q (q (w 0x91401182710486 0x134c046874d050a 0x7a43b242af83d6 0xb1e2b985b9044e) (w 0x96a165c20d0ac9 0x1e212dc245058e 0x61c1218039045a 0xe62b9818d049e)) (q (w 0x1e62d8820d0af1 0x9603880750049 0x5242ef420d85c2 0x1ec3ed41498452) (w 0xe3c08a824c858f 0x1ffa08ac303000e 0x1d408d424d88a6 0xa741258057030e)))) (q (q (q (w 0x63407580f706ea 0x3de04c801880af 0x80a168c1dd01e9 0x46a101c03103ee) (w 0x5e0108017003a 0x6e200ec2c70ddd 0x63c115813b00b2 0x89c00640218ae6)) (q (w 0x514031424b8496 0x18e201822d00de 0x87c48480f9125d 0x51616d88e480df) (w 0x183a060c67f0181 0x1bc2116c61304e6 0xd044f242738066 0x9ce13987b685bb))) (q (q (w 0x6a2060c28b0181 0x8dc07f861b0356 0x141400c41ab899e 0x1ce1a780728517) (w 0x6408d808502ed 0x1c1203fc1c900fe 0x1e6a042c7a30632 0x5de00387050092)) (q (w 0x1fac3d181150e59 0x21604286e4822b 0x22a081c10310a9 0x2864503408b81fa) (w 0xb9e0c786f281fb 0x123c26780ff0185 0x1fbc007870e85d3 0x24e2177c349068e))))) (q (q (q (q (w 0x14b401242f18692 0x6ea0e0c22b0382 0x16c03e41bb8c66 0x3dc05b405b9416) (w 0xf4a05bc1c902f2 0x6207bc01703a2 0x5e405b82f588fa 0x109c01f40b7848e)) (q (w 0x1b6a0bcc5970b26 0x5c1e942f9828e 0x1cc42f8802085f7 0x20ba188c7230e5e) (w 0x14242d2831980f2 0x1524598431d802e 0x51c23e809910ea 0xbe204cc0170392))) (q (q (w 0x72405b42f98276 0x56c3638065016f 0x15cc18c41c995de 0x70218cc0170b4a) (w 0x26403f41c1802e 0xc4a03fc55b048e 0x5c1d7826505be 0x1c4c07c86f28133)) (q (w 0x5be0b787e88627 0x79c17281f10031 0x88c18741e78c62 0x24642b681be83e3) (w 0x5c0e5813f02e2 0x6fe0bd811a827f 0xc3e24785f110c6 0x56215bc017056d)))) (q (q (q (w 0x9420acc44d057e 0x17c443142518396 0x14f42a08308863f 0xc8e00b88d68613) (w 0x262192c63704d1 0x9440a3821b0466 0x72c17d40998bea 0x146428380188437)) (q (w 0x5c53c803a8467 0xd041a986708077 0x1fe460807e84a3 0x99217dc01712b9) (w 0x5c1d34265802e 0xca600b835e864f 0x2592197c0170e71 0x5c3cf4331802e))) (q (q (w 0xcfe00b8422867b 0x27f21a0c0170f39 0x5c261434d802e 0xd7600b89c886af) (w 0x1fea1afc0170749 0x5c5894363802e 0x2ce00b80b286d3 0x16721bac01715a5)) (q (w 0x5c203438d802e 0xe4e00b855e871f 0xa6a00ac0170029 0x5c3d8429b802e) (w 0xae600b82b88733 0xbda1cdc0170bb5 0x5c06642f7802e 0x85600b8214819b))))))) (q (q (q (q (q (q (w 0x4920d2c0170349 0x5c02b4125802e 0x96e00b825a80af 0x1520f1c01703c5) (w 0x5c0ef4055802e 0x2d40518620802f 0xd7c140828300a6 0x7b419883d70756)) (q (w 0x79a029c6370906 0x28e266850d0612 0x102c05ac0ed0049 0xc920efc135105a) (w 0x84c2bd41e783d6 0x1d2408d85e90086 0x17d42a081af0152 0x920d7c4d10276))) (q (q (w 0x3a60b5816701d2 0xa0e19f81390151 0x189c4a8843b0695 0x8ec0c3430983a6) (w 0xdf4398423b8486 0x1baa192c7e90f4e 0x14cc28988050b2a 0x15cc11585848663)) (q (w 0x8ac5598192867f 0xca41e741938be6 0xec40f8434b8396 0x181c140837e83e3) (w 0xa0632b88530ab2 0xd7e45784651629 0x12a40d1836f1019 0x68e0b884931232)))) (q (q (q (w 0x58a1b7c0f902c5 0xc9c5a7437f804a 0x6e20b9c173071a 0x17cc1158315041a) (w 0x22e076808a841b 0x156c1bf40938126 0x3b607c8133038e 0x1dc4a6809302cd)) (q (w 0x24e0e984d3048e 0x74c56e80b50545 0x4b401241c789a6 0xc5621684a48547) (w 0x1cfa1bfc2cd0991 0xe862ad811b0452 0x1b221d1c1430235 0x2de032806d016e))) (q (q (w 0x22f216fc2df04c9 0x9d616782ed04ea 0xe9639b84410f59 0x48a1d3c4711025) (w 0x15c21d4c303000e 0xd6433382530442 0x424087867b0c7e 0x9bc1818007054a)) (q (w 0x43e02685628213 0xc0c00380df0245 0x8862f9833e8247 0xd841b883270249) (w 0x1f4c3fe412585f6 0x6d60da871884a7 0x1cc2137c5f10f85 0x1b1a04cc7a70132))))) (q (q (q (q (w 0x1b4a152c7050892 0x1e9217dc7130892 0x1b4a1acc7a71546 0x86c35e436195de) (w 0x1b3c36b86bf0246 0x141417a84e686e3 0x75451d8173064e 0x18cc1db872f0c66)) (q (w 0x5ce19b82451362 0x8cc01389190235 0x18c0ea81090e32 0x1f9439b812308da) (w 0x2bbc1b881730fde 0x213c2888337040a 0xee432782cf114a 0x426319812480c7))) (q (q (w 0xdcc1ba8b3f02c1 0x1cac37d85f10a36 0xe32092c6330212 0x11bc27685cf0b72) (w 0x42439184c11422 0x722084c2470c66 0x5dc0f987231182 0x2bbc36381090f36)) (q (w 0x17ac10b4109800e 0x6141218037031e 0x2c3a01bc22b048a 0xdec1cd80190112) (w 0x22612c81471182 0xb5c026828903ad 0xb3c1c888d310a2 0x2c14023801082e7)))) (q (q (q (w 0x1b4c08d80e101b2 0x1e9c03f855b06c2 0x1c4c28d810302e6 0x1ee40f980490e62) (w 0x1f343f887e9012a 0x1ff43ef80a30fbe 0x4243d140478fe2 0x10d4539406380c6)) (q (w 0xafc2908a550996 0x2c1453f85570216 0x1cb203fc06d08ee 0xdc403f870f0436) (w 0x123c2f8864f024a 0x1c142d289b680ff 0x37c03f87a50f7a 0x11c319806301c2))) (q (q (w 0x58418e4063800e 0x48c06585730e0e 0x18c3cd87b50f6e 0xc62031c0470be2) (w 0x1c142b9851b02c2 0x18c02481730f4a 0x12600380470be2 0x9940bf81cf0031)) (q (w 0x1c64031c1610466 0x32c2b982cb0e6e 0x1eb43fb864f0246 0x11c2f880490fde) (w 0x63c5068aa48093 0x15cc2d289b105c2 0x17c414c87b70f1a 0x5ec0d086d080ff)))))) (q (q (q (q (q (w 0x2ec15d811b040a 0x132c06884030022 0x42c2aa84c10a42 0x194033806b081e) (w 0x123c2f8815b02aa 0xc62008caef0606 0x1f9c38785731462 0x28c416f80c680cf)) (q (w 0x17c42b982cb01fa 0x222035c22b0e82 0x51c00c88610b56 0x1ac388872f1182) (w 0x4406a80d103e6 0x1fc0a6887d00ce 0x8ac01b81bd0e82 0x4602385f10092))) (q (q (w 0x1c340b9821b0f65 0x1f0432781230e56 0x99421687088093 0xcfc51880b30b6e) (w 0xfbc02487a10be6 0x15cc2d282cb154a 0x443ed87e50fba 0x18140f14011808e)) (q (w 0x29c41a88a810ba2 0xf0c28684bb0146 0xc3a024c1830c62 0x19e26685430856) (w 0x193c035c1c30f59 0x1f943fb80670e6e 0x4602380110092 0x1141c6849b0725)))) (q (q (q (w 0x14843998161154a 0x15cc2d289b10f76 0x109c314864f0be2 0xfc3f087ff0fe6) (w 0x442cb85930ff2 0x11e115863c8023 0x12b412983a70f5a 0xe1412d81b480cf)) (q (w 0x1da406f8ad50f7e 0x12b412988130156 0x17c430873680ff 0x16cc2db8405091a) (w 0x1eb42f9833f0262 0x19c3f782cb00fe 0x13c3fb84ad04a6 0x17142de40118022))) (q (q (w 0x16d429283dc80bf 0x17e433f8a0907be 0xf2c20b84fe80cf 0x1aac033407f8d1e) (w 0x17e404186b30566 0x2ee1b383de80cf 0x1fe43f480670f4d 0x4fc08d40c7800e)) (q (w 0x13b40bd852110c6 0x1c5439985f1091e 0x114c4f087f31402 0x193c0cd80670fc2) (w 0x18a033c0c7000e 0x17c406585730596 0x1f6c06387e700c7 0x19c396819b0e1e))))) (q (q (q (q (w 0x7fa033c0110c9e 0x20142778367052e 0x28442608413106e 0x1e9207ec5f90a62) (w 0x1c07e872300c6 0x19c04287a30f42 0x1ee2033c011018e 0x2663ef87130132)) (q (w 0x1c9438380630f6d 0x5ec1d040c7806e 0x1c343d9872b0fba 0x2c407e8099018e) (w 0x2664328303007e 0x13c41c286390e4d 0xdc16687af060a 0x1f343e085d90456))) (q (q (w 0x17e404c83e107c6 0x218413381f68133 0x229c3968437028e 0xe5c1ca838b14f6) (w 0xdc3da8349046a 0x2643e287e90fb6 0x19e00885f900ce 0x29431b842104d1)) (q (w 0x98c3d940998a9a 0x38c3278099018f 0x26603380110336 0x1c8c3cd863704f5) (w 0x42c58286c681fb 0x150c12f89670906 0x1c8c07e83b902ee 0x7b415240fd84de)))) (q (q (q (w 0x40e31b826903ca 0x3f408182b50f35 0x1c04c803f0f42 0xbea04cc0670022) (w 0x914191803700a6 0x26403380c7014a 0xcac226833281fb 0xbb433882cd05a6)) (q (w 0x35425241038c56 0x8d41c2838b0206 0xdf4266822b0e4e 0xc0c2a68325091e) (w 0x229c27688210422 0x40e181803f0692 0x10dc108862b03ed 0xd2445385f914f6))) (q (q (w 0x5ec0e688608213 0x1f7c39587dd0596 0x3f41a488210206 0x19e03380110132) (w 0x242408686ff0c8d 0x1da43f580e101b2 0x2661d38813023a 0xd7c1ff82270695)) (q (w 0x17c2d983850216 0x28dc12281cb100a 0x1e8c3cd87230a52 0x4404c87a7010a) (w 0x2160038067095a 0x26608b853900bd 0x36448486ff0cd5 0x204c08e808301c2)))))))) (q (q (q (q (q (q (q (w 0x6c440240d98bf2 0x18ac01886eb107a 0x37c15b870481fb 0x13b401e41038c6e) (w 0x62c1aa82a5114e 0xec16587a4807b 0x143c194825503ea 0x1654290803d0e0a)) (q (w 0x76408180fd050e 0x1ea43cd87230c6e 0x26404280d90f4e 0xee0338011000e) (w 0xf638780470e25 0xcdc13e890b114d 0x72c1a583cf0446 0x11c39840858756))) (q (q (w 0xf404280d98e5a 0x24ac31e403d848a 0x21618187b90f6a 0x1c3c115837f0cb1) (w 0xa1c385834b0fd2 0x28dc3f541038756 0x37c01e410d8b26 0x36408180fd01aa)) (q (w 0x43404282450606 0x1dd41f08098807b 0x4426a803c810b 0xec0338085095a) (w 0x29343b186fa807b 0xbec1158243040a 0x18dc122832300a6 0x22a427d820080a7)))) (q (q (q (w 0xcc43d78355114e 0x18ac18184530062 0x218416587b68133 0x91c19a40d98216) (w 0x19403686c90906 0x1c1c2ad80d902ae 0x3f42ca85370132 0x1c943dc84530606)) (q (w 0xb7204cc08500a6 0x20f206cc1530b86 0x8b207ec6eb08d2 0x36407e835310ee) (w 0x3662fc85330a6e 0x16cc1c2810b10dd 0x17cc41b880500be 0xfec088805080bf))) (q (q (w 0xa542178419070e 0x16dc41e80190522 0x1eda028c0e10b66 0xa0405b8051067e) (w 0x1484299853701b2 0x37c3838a9300be 0x1c942f9809901aa 0x114c3dc892b0f5e)) (q (w 0xc0c01e854d00a6 0x214008860b0076 0x2c43d1403b80ce 0xf61dc8453000e) (w 0xda43f3817b157d 0x1cb42cf822b04ce 0x8d4058861f0fd2 0x229c21b83b908a6))))) (q (q (q (q (w 0xf42fc8a7b0692 0x21412e81910156 0x187c0d3859e807b 0x114c11a838b0212) (w 0xd2445384370772 0x153406885f914f6 0x44033803b007a 0xee0db87ac8023)) (q (w 0x1a2201ec3170f7d 0x190c4e08a5304f2 0x158c1fa812680a3 0x82400180010b02) (w 0x94432e86630cd2 0x1be401885f90106 0x213c10289b1114a 0x1b9416786f30dea))) (q (q (w 0xdc37880038022 0x4437986ed0dce 0x8144d886f880a7 0x4442786b300bf) (w 0xdc37280530de2 0x4437686f30dce 0xb3417c832a80a7 0x8d404b82ed072e)) (q (w 0x1c22033c00b0692 0x2cc132811b092e 0x1be44d880790426 0xc11582e700ce) (w 0x14c378857302c2 0x4437986ed0be2 0x18ac02f86f08007 0xc1a2801105e6)))) (q (q (q (w 0xe00886f300a6 0x58411885050719 0x17c406585730b4a 0x242422d8a4880a7) (w 0x16dc1fe821f0b9e 0x1fa02fc5f10e82 0x95c06785d9017e 0xb2c132831b0ce2)) (q (w 0x20c15986ab00cf 0x1b9416780030dea 0x17c42b98161006e 0x1bcc02986f90bf2) (w 0x1b9c37880110dda 0x1acc37c40798022 0x1b9403c86f100a6 0x1bb437986e7006e))) (q (q (w 0x21fc50340798022 0x1d140318027066e 0x39413a874114d2 0x2b0c026821f0db2) (w 0x1bcc1c888d30012 0x1bd437781f30db6 0xc06a86ed0432 0x26008800b00f2)) (q (w 0x1b641a380511689 0x1d0443085ad0112 0x24372822b05f2 0x86437781f30db6) (w 0x1bb437986f50016 0x1e400180d50022 0xd1404084e08007 0x1b6c17c88608013)))))) (q (q (q (q (q (w 0xe2c0628a7a804f 0xd244538235072a 0x2c00186f90bf2 0x9a001c01100f2) (w 0xd1400486e51042 0x1bb403c800304ce 0x2042001c0110de6 0x26c32c819315f2)) (q (w 0x914372822b010e 0x2ec20840278dce 0x17642c084b1095e 0x33c000802f0056) (w 0x213c0188671000a 0xacc33386ab059e 0x1042000c5f90106 0x81c1b3802f0052))) (q (q (w 0xa841ef8671023e 0x162fc80830f2e 0x1b6419b84fb114d 0x18dc122825b07aa) (w 0x17fc41e8587070a 0x14a42da86ef0ea2 0x1aac00080050a6e 0x252437880830566)) (q (w 0x1be437a800b0bf2 0x12b401386e7081a 0x1acc00180110de6 0x1be425686f3004e) (w 0x160088003081a 0x1bc40a1813d037d 0x1b6c0fb826710c2 0x844372838b086e)))) (q (q (q (w 0x8d445388a9132a 0xd24379800b01c6 0x14008840d0df2 0x145c14540038006) (w 0x1ff40b78712800b 0xe4408788d28023 0xa606387da804f 0x1f72015c62b0405)) (q (w 0xbe3f880030382 0x118c10681370809 0x17cc11081310042 0x13c439840318006) (w 0x6413687b90732 0x13440d785f5014e 0xc43f487df0276 0x1fa2031c003005e))) (q (q (w 0xc412987fd0146 0x1f92017c063005e 0xd5a018c2c70306 0x9403a812f032e) (w 0x24b438840638006 0x23a03cc0030c82 0x1eda03cc0790216 0x1fdc03180790d22)) (q (w 0x22c3978219073e 0x123c09087431072 0x13442f8802f0f4a 0x18e3f387dd0006) (w 0xc0a8800b01c5 0x18e03187f080f3 0xbac10288ab1545 0x8a03fc2cf0692))))) (q (q (q (q (w 0x18dc0668a2f051e 0x1eca040c003048a 0xc4165808100fe 0xc16381750f42) (w 0xb8a018c02f00c6 0x484045811b1016 0x5ec165848f04ca 0x15cc0b080cb09a2)) (q (w 0xd74188407f8be2 0x5440058235072e 0xa9c01140858006 0xd741228637145e) (w 0xc042879b010f 0xacc29d88dc810b 0x20c1cf8807107a 0x1eec359835d0e4a))) (q (q (w 0x58404385f900f2 0x58404280030be2 0x1c3a042c5f10ae6 0x19c38b81991196) (w 0x15cc0b0817b099e 0x38c3da82cf0be2 0x1aac00181510016 0x1acc2fc80830566)) (q (w 0x18c04287a30fd6 0xa033c02f0062 0xbbc45e407f80fe 0x14c4d887b5040a) (w 0x19c03f87a30fde 0x18c01780030062 0x17e41a480ae8063 0x18c0f387b880c7)))) (q (q (q (w 0x18e00184d1091e 0xb9418488b70e61 0x4427486310f72 0x1e9c26880630ffa) (w 0xc01887e90fbe 0xb4408d4011805e 0x3a40978139004a 0x8c0fd82ae805f)) (q (w 0x8e1228637051a 0x3a42cd807501e9 0xbc00140318006 0xc19e820c805f) (w 0x71c4ca872e80c7 0x13c03580030f4a 0x19e008800300f6 0xc03d82710f6d))) (q (q (w 0x1fc011879a80ff 0x44033800300f6 0x13c03c87f680cf 0xa14046407f8022) (w 0x1cbc0f586370e6a 0x20e00184d30f6e 0x20a011c0230005 0x1fc01187bf1292)) (q (w 0x13c033800300f6 0x10b41a640238022 0x83403185b706ee 0x134c0bd82210262) (w 0x35418a40638006 0x2a94015809107de 0x168421b81d31202 0xe541cb8a7b0e46))))))) (q (q (q (q (q (q (w 0x229c11a84ed070a 0x2c01d85f90692 0xc26984ad02a2 0x12ac07c871a8057) (w 0x4a452887670812 0x74c0958093009a 0xb3c1c88079074a 0x2c16580630056)) (q (w 0x44027807b02a2 0xee4011817b0006 0xc8417880ae8057 0x3540b280250926) (w 0x1acc0e987cb0002 0x1efc2fc89490e4a 0x18c040879b0f76 0x8c0bd804f0596))) (q (q (w 0xc008807b09a6 0x2d40b540018056 0x1fc2011c00302ce 0xac4064402b8002) (w 0x198c35382390baa 0xc140d387f50226 0xd243fc81c70e62 0xc03d84ad04a6)) (q (w 0x59a031c0110002 0x3541f981d30256 0x268c0fe857d0e62 0xac03187a7059e) (w 0x426982530692 0xc008807b095a 0x4ac4a487308057 0xa3413880230f4e)))) (q (q (q (w 0x134c01587b903d6 0x12b403d800104a6 0x832000c0030022 0x1e840f9872b0266) (w 0xfc00181510016 0x4ec02c81688023 0x48404587a50057 0xc00884cf091e)) (q (w 0x7e4045802a80b3 0x30c51a4063899e 0x84073808b002a 0x123c13784670242) (w 0x5ec2b98011099e 0x46000800300b2 0x76c382807706dd 0x240453f88650d8e))) (q (q (w 0x7cc02387230076 0x544005817b0a52 0x412684ad0006 0x561dc8011009e) (w 0x5429482ab0f49 0xbb2008c0110002 0xc0a882eb033a 0x9c14483be802b)) (q (w 0x1340bc80150672 0x207c5618009115a 0xc1c0088391059e 0x2600880010722) (w 0x61a008c4cf005d 0x16ba00ac077047e 0xb400181510d76 0x8616782ed05d6))))) (q (q (q (q (w 0xc0a8800b0931 0x1e5c3598a010e16 0x402787bf0a52 0xcdc12283ce804f) (w 0x20140108847070a 0xc220852901b6 0x9144358306805b 0x7442948021066e)) (q (w 0xc0c000802d074a 0x240138003009e 0x8141ce815c8043 0x5440058015060e) (w 0x280416786bb0006 0x29fc36b80010a52 0xb401080010a52 0x13c0008009004e))) (q (q (w 0x5ec3a7820c802b 0x243cd80030f6e 0xe144024021802a 0x9140008529079e) (w 0x9e010800303ba 0x116415483c70b9d 0x89c1ff881708ca 0x9c194824b0b72)) (q (w 0x91400a84ad0e0a 0xa8c04d40278042 0xc1228027041a 0x429489a10042) (w 0x56027801500d6 0x4d405486ad0531 0x123c2f8880f0e4a 0x400187b3099e)))) (q (q (q (w 0x239a010c0150012 0x8cc46885b70b52 0x17842f581a309da 0x12dc395817101a6) (w 0x9403b87290926 0x3e4122801500ea 0x1bc00640278006 0x841228003004e)) (q (w 0x1bec26781de801b 0x203c423800d0e1a 0xc01080150002 0x860ee802e801b) (w 0x17e400088a10019 0x9e5088724801b 0x13b400280a9026a 0x17c4090808b094a))) (q (q (w 0x1efc3d984cf091e 0x5400480010006 0x443f2402f801a 0x4600181bb03ba) (w 0x17c172808b1375 0x133c247814f00a6 0x4438c81b50c66 0x3400a8003048a)) (q (w 0xa4c0ff4011805e 0x221427b852f008f 0xe7c4e58a11118a 0x2c3f280f70e56) (w 0x136000800302a2 0x14c172805f1375 0x22c24782450c66 0x4402684cf029e)))))) (q (q (q (q (q (w 0xc0178015001a 0x272c02388c480a7 0x1cdc2978643073e 0x54400589c100a6) (w 0xc26781df0002 0x340178011009a 0x18c3cd400d802a 0x57c0c240118f66)) (q (w 0xc41158003041a 0x1cac548870d03ba 0x43d0822b0ca2 0x2400a800d0022) (w 0x84382402f8006 0x22c01587231522 0xbc267814f03be 0x5400680110002))) (q (q (w 0x166a017c0030012 0x44106818500ea 0xc0048015001a 0x5400687a10456) (w 0x9450681868063 0x14054812f048a 0xac3d684a7094a 0x123c0a7826f0116)) (q (w 0x440178031099e 0xc0048015001a 0x147406083bc8013 0x3b43988a0f034e) (w 0x1fe400080730e26 0xc0a8800b0f4e 0x1e9a006c3490012 0x400487b90ebe)))) (q (q (q (w 0x4602780090ffa 0x4004802d0f4d 0x13c00487fd0022 0x2400687b88023) (w 0x1c4a006c0110606 0xc00480ed1342 0x1dc53f86d2802b 0x9629480030012)) (q (w 0x61c09681370591 0xc4c0ee802502c6 0x543988a910e26 0x240a887f1048a) (w 0x9c416385290006 0x1ff40018011001a 0x1f7a006c009009e 0x1ee2006c00d0012))) (q (q (w 0x54400587a701c6 0x3c389400b8006 0x240018ac30ffa 0x1ee400487a7001a) (w 0x24005400f8012 0x84001400b801e 0x2543fe400f801a 0x1bea008c00b0012)) (q (w 0x203c26781df001e 0x44001800d10ca 0x243d380010016 0x18411481b88003) (w 0x242678023013e 0xc000813b0bea 0x7141414001801a 0x133c07f818d058a))))) (q (q (q (q (w 0xe00082bd091e 0x4841fe85ef0235 0xc00240098be2 0x2e00083b5046e) (w 0x2c1da804f0365 0x40a2400b8002 0x5841278a1904ca 0x17c42b984bd0196)) (q (w 0x1f943fe800d8002 0x21441c88248801f 0x6c3fe4011823a 0x9fc12940158076) (w 0x1be40078391095a 0x3c25680150016 0x12b4239400b8002 0x4007800b0f7e))) (q (q (w 0x3e31980548017 0x431284a105fd 0x3445187b8802b 0x17ac00a836d066e) (w 0x169400f8afb0bc6 0x6e0058001031a 0x1e9c000838f0e79 0x17ac1f98015065e)) (q (w 0x2bec00f85dd0bc6 0x40c685a5001a 0x94a00ac00b0036 0x2c00a818d1362) (w 0x4007400b8002 0x46c26d80ac801f 0xaf40e280eb0032 0x3fc00184cf046e)))) (q (q (q (w 0x3411786f30007 0x40c04015831a 0x40c680028033 0x400a80188007) (w 0x41748002802b 0x61c0f682248007 0x9a422f82430476 0x63400682450c6e)) (q (w 0xe02001c0010006 0xb6c0008057102a 0x3fc3ca830105fa 0x40c6800b0c16) (w 0x643af86e68033 0x5a200cc0150016 0x46c038824100ba 0xb6c1c083f304ee))) (q (q (w 0xbf406680eb0706 0x3fc26983011036 0x40c6800b0c16 0x41414e82648037) (w 0xd3c23486d9050e 0xb2c2d088a9047a 0x201429b86f31546 0x6342fc883d0776)) (q (w 0x1b9c00083910016 0x12b400c801d0036 0x1e4c2bc4019802a 0x229c46883370b42) (w 0x2e200dc00109f2 0x74000803305ee 0xcc3c286d90036 0x63400a84ad0032))))))))) (q (q (q (q (q (q (w 0x1fa200ac0010016 0xe244684019801a 0x2a8c3d985a10f0a 0x287c02d83be8037) (w 0xc0c00383910776 0x8b4325401d8bf2 0xa1c27c80510686 0x9143c2823b0e26)) (q (w 0x343fc801d0f72 0x17e40c68303000e 0x6600c80010016 0x1f6c3ef801d0035) (w 0x2c0c680190fc2 0x43c240198002 0xc0c00381888037 0xcdc4828038803f))) (q (q (w 0x1ed419388a9048a 0x2a8c29a82cb0b42 0x43400f872d0fd2 0x2c0c681510882) (w 0x35422140218002 0x19410f858b0616 0x63412281870486 0x52011c001023a)) (q (w 0x11a200cc0190042 0x1684132823d050e 0xa743ef8aa30596 0x6340058485020a) (w 0x3438940218002 0xeec22b80210e1a 0x17e41c88843084e 0x36005892d0016)))) (q (q (q (w 0x153400680a50051 0x98a006c0150032 0x64181800d0006 0xb541fd82c08007) (w 0x1fb41dd830d0b26 0x17e41c88427158e 0x66005800d823a 0x860f181e904c9)) (q (w 0xb6c17f80d51025 0xcdc196811b0042 0x9fc2d083851152 0x1ee4551817b0596) (w 0x64000818d0016 0xe00a80030046 0x7a00ac00102f9 0x7fa00cc54d021a))) (q (q (w 0x15440f0870b09de 0x17e42948a370826 0x13ec3aa81f6803f 0xcdc40882fe8043) (w 0x99445482270b72 0x1e9c1ac82cb0b42 0x634082829d0016 0x91410e40238002)) (q (w 0x2664196879b0142 0x16844548023066e 0x6343d3835902f6 0x400580030c16) (w 0x40414d858e8007 0x98408d82290486 0xb640c680bd002a 0xbf2001c0030002))))) (q (q (q (q (w 0x417f400b8002 0x8e00080f2802b 0xb62012c001020d 0x41b240298002) (w 0xb6000836c8057 0x14fa017c00106f1 0x419740318002 0x11e00080ee8073)) (q (w 0xd6a026c001088d 0x41a040518002 0x106000804080a7 0xd8a02ac001046d) (w 0x424240578002 0x16e000857480b3 0xa7a02ec0011011 0x42ef405f8002))) (q (q (w 0x18e00085e480c3 0x6a2032c0010ca5 0x434940678002 0x1be000847280d7) (w 0x3fa038c0010f9d 0x41b540738002 0x1e600082f680ef 0xca03dc0010429)) (q (w 0x40d240338002 0x206000820e80ff 0x3ea041c0010415 0x40a440858002) (w 0x5e0008016810f 0x6aa044c00104e5 0x11f403d40018002 0x5ac2f081ef002a)))) (q (q (q (w 0xc402280130586 0x1540028a45006a 0x4e0018073091e 0x7bc2dd847d0b8d) (w 0x5b401c861b0c3a 0x4e4522806700ca 0x1cc02a80050026 0x1b6a009c003091e)) (q (w 0x5637386f503e6 0x194042819f02d9 0x133c039848f148a 0x284201ac00300aa) (w 0x1bea01cc05509da 0x9c01c8723125a 0x154276806b006a 0x173415c81ee804f))) (q (q (w 0xac30e816d08b6 0x4033806508d6 0x48400485b707fa 0x2c3400280130be2) (w 0x1cc02a84cf004e 0x60038015091e 0x1ecc3f081f30e55 0x1f9a000c0070002)) (q (w 0x21452240058006 0x1cc2678803066e 0x1ed4377872d091e 0xc00087a30fb6) (w 0x1cdc26e87ac8003 0x13743d481f28013 0x4e001872f000e 0x4c3cd84dd0e49)))))) (q (q (q (q (q (w 0x4543da40138002 0x2912000c0010026 0xc426781350086 0x1bc4001848f00e6) (w 0xc3ee40138006 0x1fda009c013002b 0x760018179003a 0xffc18f8a0d00fd)) (q (w 0x14842d987f11022 0x15c43cb85ff043e 0x275c0bc826b00a2 0xe442478851077a) (w 0x11c01780630006 0x56a013c60b0316 0x19e40ca82ad00d2 0x19c43228119057e))) (q (q (w 0x5e4135833b0096 0xe4442883bd13ae 0xc00e80270e22 0x7600180070f4a) (w 0x190c06e81590359 0x7400940278752 0x600187dd0002 0x4e1d480d7004d)) (q (w 0x1400080030f6d 0x174020811a8003 0xfc0f9872e800b 0x7606880030606) (w 0x17c01180250235 0x740a385f5010e 0x94040800a803b 0x1f7400e80008017)))) (q (q (q (w 0x50402f401d8006 0x21c005811b0046 0x1f9a011c5f50052 0x1eca00ec003003a) (w 0x6000801d0046 0x1dc0e58327079d 0xc01986f0803b 0x91431983d08047)) (q (w 0x20c1934025805a 0x12007c00f004a 0xa42fa8087002e 0x1ccc00986fa800b) (w 0x2402d87a509ba 0x260018005000e 0x6c04182450039 0x1c4200dc719002f))) (q (q (w 0x6e00d805b0006 0x6c00787ff0025 0x8c0048005000e 0x400287a50002) (w 0x137439740098006 0xc00287a50006 0x3c00b8710801f 0x1644009400f8006)) (q (w 0x13e4002800711a2 0xc002800f0f4a 0x1f9c00080230012 0x1aa000c0150006) (w 0x1eda002c001009e 0x1400080030ebe 0x3c4008803c800b 0x641818007095a))))) (q (q (q (q (w 0x94a002c001000a 0x14a4256803b0556 0x7a002c001000a 0x14003c0010322) (w 0x12b4027806e800b 0x60038001000a 0x1600186e30fed 0x600180010fcd)) (q (w 0x1e00187f70092 0x1600384ad0009 0x123c03980710ed9 0x1fc4000800309a2) (w 0x1e00187dd0de2 0xe4402c809d0e21 0xc00280010fba 0x1cbc29088188013))) (q (q (w 0x1334026827b0296 0x18dc0a88303091e 0x243db80030002 0x1c3ee87f10be2) (w 0xeec03e40098006 0x42c1c28b05077e 0x1fcc11580610cb2 0x282c3f880290bf2)) (q (w 0x1e9400287dd000e 0x1eda003c0030012 0x243d28007006e 0x1e00187f10fba) (w 0x59c0b680750255 0x2244ca872f03a6 0x1bc4039800109a6 0x2600280070006)))) (q (q (q (w 0x360028007001a 0xd3c45380211151 0x7c2007c0051416 0x2c029855b0746) (w 0x844007400b8052 0x1e92002c005069e 0x1438880030016 0x244d2872f001a)) (q (w 0x1cba002c003000e 0x1edc003844100f2 0x2e0018001000a 0x1cbc368806d11b1) (w 0x1e9402b807903da 0x400287b70016 0x180070012 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h60 h63 h64 h92 h100 h106 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u131 := (R Z3340 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2654621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4159,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z873 65) 85),Z1810,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z286,(R u85 Z1110 85),(R u120 Z2053 120),Z3606⟩,⟨Z502,(R (R Z1340 u92 92) u122 122),(R u106 Z2356 106),(R Z3943 u20 20)⟩,⟨(R Z665 u69 69),Z1550,Z2639,(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z959 u20 20) u51 51),(R u101 Z1892 101),(R Z3206 u122 122)⟩,⟨(R Z349 u69 69),(R u85 Z1168 85),(R u106 Z2161 106),Z3756⟩,⟨Z530,(R u21 Z1456 21),Z2382,Z3964⟩,⟨Z718,(R u63 Z1573 63),Z2753,Z4055⟩⟩,⟨⟨(R u65 Z69 65),(R Z1036 u92 92),(R u101 Z1937 101),Z3321⟩,⟨(R u65 Z434 65),(R u120 Z1223 120),Z2217,Z3898⟩,⟨Z554,Z1507,Z2413,Z3985⟩,⟨Z774,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u120 Z2889 120),Z4083⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1069 85),(R u101 Z1995 101),Z3489⟩,⟨Z473,(R u121 Z1277 121),(R u101 Z2313 101),(R Z3922 u20 20)⟩,⟨Z609,Z1530,Z2477,Z4005⟩,⟨Z817,(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R (R Z906 u20 20) u50 50),(R Z1815 u100 100),(R Z3155 u127 127)⟩,⟨Z293,(R u21 Z1130 21),(R u57 Z2076 57),Z3661⟩,⟨Z506,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2365,Z3947⟩,⟨(R Z670 u69 69),Z1556,(R Z2644 u116 116),Z4036⟩⟩,⟨⟨(R u1 Z37 1),Z970,(R u101 Z1898 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z366,Z1180,(R (R u106 Z2168 106) u122 122),Z3816⟩,⟨Z538,(R u85 Z1478 85),(R u63 Z2388 63),Z3968⟩,⟨Z722,Z1584,(R u120 Z2792 120),Z4059⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1040 u92 92) u116 116),Z1957,Z3327⟩,⟨(R u65 Z443 65),(R u120 Z1227 120),Z2221,Z3903⟩,⟨Z558,Z1513,Z2426,Z3989⟩,⟨Z805,Z1640,(R u120 (R Z2907 u116 116) 120),(R Z4087 u50 50)⟩⟩,⟨⟨Z152,(R u21 Z1077 21),(R u101 Z1999 101),Z3501⟩,⟨Z486,Z1294,(R u101 Z2322 101),Z3926⟩,⟨(R Z615 u92 92),Z1537,Z2484,Z4013⟩,⟨Z821,(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121),(R Z4134 u51 51)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z924,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z323 u5 5),(R u21 Z1140 21),(R u121 (R u106 Z2096 106) 121),Z3668⟩,⟨Z516,(R Z1389 u92 92),Z2369,(R Z3953 u50 50)⟩,⟨(R (R Z692 u16 16) u142 142),(R u63 Z1560 63),(R u37 (R u21 Z2710 21) 37),(R Z4042 u50 50)⟩⟩,⟨⟨(R u1 Z45 1),Z980,(R u37 Z1907 37),(R u120 Z3304 120)⟩,⟨Z401,Z1214,Z2185,Z3824⟩,⟨Z543,(R u85 Z1488 85),(R u63 Z2392 63),(R Z3974 u51 51)⟩,⟨(R (R Z746 u16 16) u143 143),Z1596,Z2797,Z4066⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1046 21),(R u37 Z1961 37),Z3378⟩,⟨(R u65 Z450 65),(R u57 Z1242 57),Z2256,(R Z3910 u50 50)⟩,⟨Z565,Z1517,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3997⟩,⟨Z809,(R Z1654 u92 92),(R u120 (R Z2911 u116 116) 120),Z4091⟩⟩,⟨⟨Z175,(R u21 Z1083 21),(R u36 Z2016 36),Z3521⟩,⟨(R u106 Z492 106),(R (R Z1313 u58 58) u154 154),Z2333,(R Z3932 u50 50)⟩,⟨Z645,Z1541,(R (R Z2511 u50 50) u51 51),(R Z4019 u20 20)⟩,⟨Z829,(R u106 Z1756 106),(R u121 Z3039 121),(R (R Z4141 u50 50) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z930,(R u37 (R Z1888 u5 5) 37),Z3199⟩,⟨Z335,(R u85 Z1156 85),(R u121 Z2109 121),Z3742⟩,⟨Z520,Z1393,(R u106 Z2373 106),Z3959⟩,⟨Z700,(R u63 Z1566 63),(R u101 (R u85 Z2736 85) 101),Z4048⟩⟩,⟨⟨(R u65 Z65 65),Z985,(R u101 Z1932 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z405,(R u120 Z1218 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3868⟩,⟨Z547,Z1501,(R u63 Z2401 63),(R Z3981 u20 20)⟩,⟨Z769,Z1606,(R u120 Z2839 120),(R Z4072 u51 51)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1060 85),(R u101 Z1985 101),Z3417⟩,⟨Z462,(R u121 Z1265 121),(R u37 Z2287 37),Z3918⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1524,Z2466,(R Z4001 u50 50)⟩,⟨Z813,(R Z1658 u92 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4100⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1106 85),(R u120 Z2045 120),Z3545⟩,⟨(R u106 Z498 106),(R (R Z1336 u92 92) u122 122),Z2345,Z3938⟩,⟨Z651,Z1545,(R (R Z2589 u116 116) u122 122),(R Z4025 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R u63 (R u57 Z3106 57) 63),(R Z4148 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R u65 Z875 65) 85),Z1811,(R u121 Z3137 121)⟩,⟨Z287,(R u85 Z1111 85),(R u120 Z2057 120),Z3608⟩,⟨(R u106 Z503 106),Z1341,Z2358,Z3944⟩,⟨(R Z666 u69 69),Z1551,(R Z2641 u116 116),(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z32 65),Z967,(R u101 Z1894 101),(R Z3207 u122 122)⟩,⟨(R Z352 u69 69),(R u85 Z1169 85),(R (R u106 Z2164 106) u122 122),Z3769⟩,⟨Z531,(R u21 Z1458 21),Z2383,Z3965⟩,⟨Z719,Z1574,(R (R Z2776 u50 50) u56 56),Z4056⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1037 u92 92) u116 116),(R u101 Z1938 101),Z3322⟩,⟨(R u65 Z437 65),(R u120 Z1224 120),Z2218,(R Z3900 u20 20)⟩,⟨Z555,Z1510,Z2415,Z3986⟩,⟨Z775,Z1634,(R u120 Z2899 120),Z4084⟩⟩,⟨⟨Z139,(R u85 Z1073 85),(R u101 Z1996 101),Z3491⟩,⟨Z476,(R u121 Z1280 121),(R u101 Z2316 101),Z3923⟩,⟨(R Z612 u92 92),Z1532,Z2481,Z4006⟩,⟨Z818,(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z920,(R u52 (R u36 Z1824 36) 52),Z3158⟩,⟨(R Z296 u69 69),(R u21 Z1131 21),(R u57 Z2080 57),Z3663⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2366 106),Z3948⟩,⟨Z671,(R u63 Z1557 63),(R Z2645 u116 116),Z4037⟩⟩,⟨⟨(R u1 Z38 1),Z971,(R u101 Z1901 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z369,Z1182,(R (R u106 Z2169 106) u122 122),Z3820⟩,⟨Z539,(R u85 Z1481 85),Z2389,Z3971⟩,⟨Z723,Z1585,(R u120 Z2793 120),Z4060⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1041 u92 92) u116 116),Z1958,Z3328⟩,⟨(R u65 Z446 65),(R u120 Z1228 120),Z2222,Z3904⟩,⟨Z559,Z1514,(R Z2429 u127 127),Z3990⟩,⟨Z806,Z1646,(R u120 (R Z2908 u116 116) 120),(R Z4088 u50 50)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1078 21),(R u101 Z2000 101),Z3505⟩,⟨Z488,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3927⟩,⟨(R Z616 u92 92),Z1538,Z2485,Z4014⟩,⟨Z822,(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z925,(R u37 Z1874 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z331,(R u21 Z1142 21),(R u121 (R u106 Z2100 106) 121),Z3670⟩,⟨Z517,(R Z1390 u92 92),Z2370,(R Z3954 u51 51)⟩,⟨(R (R Z693 u16 16) u142 142),Z1561,(R u37 (R u21 Z2716 21) 37),(R Z4043 u51 51)⟩⟩,⟨⟨(R u65 Z62 65),Z981,(R u37 Z1908 37),(R u120 Z3305 120)⟩,⟨Z402,(R u120 Z1215 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3825⟩,⟨Z544,(R u85 Z1490 85),(R u63 Z2394 63),Z3975⟩,⟨(R (R Z747 u16 16) u143 143),(R Z1601 u127 127),Z2806,Z4069⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1050 21),(R u37 Z1969 37),Z3384⟩,⟨Z455,(R u57 Z1245 57),(R u106 Z2262 106),(R Z3911 u51 51)⟩,⟨Z567,Z1518,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3998⟩,⟨Z810,(R Z1655 u92 92),(R u57 Z2924 57),Z4092⟩⟩,⟨⟨Z178,(R u21 Z1085 21),(R u36 Z2022 36),Z3522⟩,⟨(R u106 Z495 106),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2339,(R Z3933 u51 51)⟩,⟨Z647,Z1542,(R u121 Z2516 121),(R Z4020 u20 20)⟩,⟨Z830,(R u106 Z1758 106),(R u121 Z3040 121),(R Z4142 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z932,(R u101 Z1889 101),Z3200⟩,⟨Z343,(R u85 Z1157 85),(R u106 Z2154 106),Z3746⟩,⟨Z521,Z1447,(R u106 Z2374 106),Z3961⟩,⟨Z703,(R u63 Z1569 63),(R u101 (R u85 Z2742 85) 101),Z4050⟩⟩,⟨⟨(R u65 Z66 65),Z988,(R u101 Z1933 101),Z3317⟩,⟨Z406,Z1219,(R (R Z2196 u59 59) u171 171),Z3895⟩,⟨Z548,Z1503,(R u63 Z2402 63),(R Z3982 u20 20)⟩,⟨Z771,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2842 120),Z4073⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1062 85),(R u101 Z1986 101),Z3420⟩,⟨Z465,(R u121 Z1268 121),(R u101 Z2304 101),Z3919⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1525,Z2469,(R Z4002 u50 50)⟩,⟨Z814,Z1659,(R u121 Z2935 121),Z4124⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1107 85),Z2046,Z3598⟩,⟨Z499,(R (R Z1337 u92 92) u122 122),Z2349,Z3940⟩,⟨Z656,Z1546,(R (R Z2591 u116 116) u122 122),(R (R Z4026 u20 20) u50 50)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R u57 Z3111 57),(R Z4149 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z883,(R Z1813 u100 100),(R u121 Z3138 121)⟩,⟨Z288,(R u85 Z1112 85),(R Z2059 u100 100),Z3612⟩,⟨(R u106 Z504 106),Z1353,(R u106 Z2361 106),Z3945⟩,⟨(R Z668 u69 69),Z1553,(R Z2642 u116 116),Z4034⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z968,(R u101 Z1895 101),(R Z3209 u122 122)⟩,⟨Z359,(R u85 Z1170 85),(R (R u106 Z2166 106) u122 122),Z3773⟩,⟨Z532,(R Z1470 u157 157),(R u63 Z2385 63),Z3966⟩,⟨Z720,Z1580,(R u120 Z2790 120),(R Z4057 u50 50)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1038 u116 116),(R u101 Z1939 101),Z3323⟩,⟨(R u65 Z440 65),Z1225,Z2219,Z3901⟩,⟨Z556,Z1511,Z2417,Z3987⟩,⟨Z776,Z1635,(R u120 Z2901 120),Z4085⟩⟩,⟨⟨Z141,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3495⟩,⟨(R Z481 u42 42),Z1282,(R u101 Z2317 101),Z3924⟩,⟨Z613,Z1533,Z2482,Z4007⟩,⟨Z819,(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z922,(R u36 Z1825 36),Z3178⟩,⟨(R Z298 u69 69),(R u21 Z1132 21),(R Z2086 u42 42),Z3665⟩,⟨Z513,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2367 106),Z3951⟩,⟨Z678,Z1558,Z2646,Z4040⟩⟩,⟨⟨(R u1 Z43 1),Z972,(R u101 (R Z1904 u69 69) 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z386,(R (R Z1205 u20 20) u56 56),Z2170,Z3821⟩,⟨Z541,(R u85 Z1482 85),(R u63 Z2390 63),Z3972⟩,⟨Z724,Z1587,(R u120 Z2794 120),Z4063⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1044 21),(R u37 Z1959 37),Z3372⟩,⟨(R u65 Z447 65),Z1235,(R u106 Z2250 106),Z3908⟩,⟨Z560,Z1515,Z2435,Z3991⟩,⟨Z807,Z1647,(R u120 Z2909 120),(R Z4089 u51 51)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1080 21),Z2009,Z3517⟩,⟨(R u106 Z489 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3930⟩,⟨(R Z617 u92 92),Z1539,Z2486,(R Z4017 u20 20)⟩,⟨Z823,Z1712,(R u121 Z2944 121),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z927,(R u37 Z1878 37),(R (R Z3182 u64 64) u190 190)⟩,⟨Z333,(R u21 Z1143 21),(R u121 Z2102 121),Z3701⟩,⟨Z518,(R Z1391 u92 92),Z2371,Z3955⟩,⟨(R (R Z695 u16 16) u142 142),(R u63 Z1562 63),(R u37 (R u21 Z2719 21) 37),Z4044⟩⟩,⟨⟨(R u65 Z63 65),Z982,(R u37 Z1910 37),Z3306⟩,⟨Z403,Z1216,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3854⟩,⟨Z545,(R u85 Z1493 85),Z2395,Z3976⟩,⟨(R (R Z748 u16 16) u143 143),(R Z1603 u127 127),(R (R Z2829 u51 51) u56 56),Z4070⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1053 21),(R u37 Z1970 37),Z3412⟩,⟨Z459,(R u57 Z1248 57),(R (R Z2274 u100 100) u124 124),Z3913⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1519,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3999⟩,⟨Z811,Z1656,(R u57 Z2925 57),Z4093⟩⟩,⟨⟨Z181,(R u85 Z1103 85),Z2026,Z3524⟩,⟨Z496,Z1319,Z2343,Z3934⟩,⟨Z648,Z1543,Z2586,(R Z4021 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1761 u100 100),(R u121 Z3041 121),(R Z4143 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z934,(R u101 Z1890 101),Z3204⟩,⟨Z344,(R u85 Z1166 85),(R u106 Z2156 106),Z3747⟩,⟨Z522,(R u21 Z1449 21),Z2375,Z3962⟩,⟨Z707,(R u63 Z1571 63),(R u101 (R u85 Z2745 85) 101),Z4051⟩⟩,⟨⟨(R u65 Z67 65),Z1018,(R u101 Z1934 101),Z3318⟩,⟨(R u1 Z408 1),(R u120 Z1221 120),Z2205,Z3896⟩,⟨Z550,Z1504,Z2409,Z3983⟩,⟨Z772,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u120 Z2887 120),Z4074⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1066 85),(R u101 Z1987 101),Z3425⟩,⟨Z470,(R u121 Z1271 121),(R u101 Z2310 101),Z3920⟩,⟨Z596,Z1527,Z2474,(R Z4003 u51 51)⟩,⟨Z815,(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),(R Z4125 u50 50)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1108 85),(R u120 Z2047 120),Z3601⟩,⟨(R u106 Z500 106),(R (R Z1338 u92 92) u122 122),(R Z2351 u42 42),Z3941⟩,⟨Z657,Z1547,(R Z2592 u122 122),(R (R Z4027 u20 20) u51 51)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u57 Z3112 57),(R Z4152 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z900,(R Z1814 u100 100),(R u121 Z3150 121)⟩,⟨Z290,Z1129,Z2064,Z3613⟩,⟨(R u106 Z505 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2362 106),Z3946⟩,⟨(R Z669 u69 69),Z1554,(R Z2643 u116 116),Z4035⟩⟩,⟨⟨Z35,Z969,(R u101 Z1896 101),(R Z3210 u122 122)⟩,⟨Z363,(R u85 Z1171 85),(R (R u106 Z2167 106) u122 122),Z3810⟩,⟨Z534,(R u85 Z1475 85),Z2386,Z3967⟩,⟨Z721,Z1582,(R u120 Z2791 120),(R Z4058 u51 51)⟩⟩,⟨⟨Z88,(R (R Z1039 u92 92) u116 116),(R u101 Z1940 101),Z3325⟩,⟨(R u65 Z441 65),(R u120 Z1226 120),Z2220,Z3902⟩,⟨Z557,Z1512,Z2421,Z3988⟩,⟨Z804,Z1636,(R u120 (R Z2906 u116 116) 120),Z4086⟩⟩,⟨⟨(R u36 Z150 36),Z1076,(R u101 Z1998 101),Z3500⟩,⟨(R Z483 u42 42),Z1288,(R u101 Z2320 101),Z3925⟩,⟨(R Z614 u92 92),Z1536,Z2483,Z4008⟩,⟨Z820,(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),(R Z4133 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z923,(R u52 (R u36 Z1837 36) 52),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z300,(R u21 Z1133 21),(R u121 (R u106 Z2093 106) 121),Z3666⟩,⟨Z515,(R Z1388 u92 92),(R u106 Z2368 106),Z3952⟩,⟨Z690,Z1559,Z2700,Z4041⟩⟩,⟨⟨(R u1 Z44 1),Z979,Z1905,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z400,Z1213,Z2183,Z3823⟩,⟨Z542,(R u85 Z1487 85),Z2391,(R Z3973 u50 50)⟩,⟨(R (R Z745 u16 16) u143 143),Z1591,Z2796,Z4065⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1045 21),(R u37 Z1960 37),Z3375⟩,⟨(R u65 Z449 65),(R u57 Z1239 57),(R u106 Z2253 106),Z3909⟩,⟨Z564,Z1516,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3992⟩,⟨Z808,(R Z1653 u92 92),(R u120 (R Z2910 u116 116) 120),(R Z4090 u51 51)⟩⟩,⟨⟨Z173,(R u21 Z1081 21),Z2011,Z3519⟩,⟨Z491,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2332,Z3931⟩,⟨Z618,Z1540,Z2487,(R Z4018 u20 20)⟩,⟨Z827,(R u106 Z1755 106),(R (R u121 Z2945 121) u122 122),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z929,(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z334,(R u21 Z1144 21),(R u121 Z2106 121),Z3703⟩,⟨Z519,(R Z1392 u92 92),(R u106 Z2372 106),Z3956⟩,⟨Z699,(R u63 Z1563 63),(R u37 (R u21 Z2720 21) 37),Z4045⟩⟩,⟨⟨(R u65 Z64 65),Z983,(R u37 Z1913 37),(R u120 Z3310 120)⟩,⟨Z404,(R u120 Z1217 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3866⟩,⟨Z546,Z1500,(R u63 Z2399 63),Z3979⟩,⟨Z753,(R Z1605 u127 127),(R u120 Z2838 120),(R Z4071 u50 50)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3415⟩,⟨Z460,(R u57 Z1251 57),(R u37 Z2278 37),Z3916⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1520,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4000⟩,⟨Z812,(R Z1657 u92 92),(R u57 Z2928 57),Z4099⟩⟩,⟨⟨Z184,(R u85 Z1104 85),(R u36 Z2029 36),Z3525⟩,⟨Z497,Z1331,Z2344,Z3935⟩,⟨Z650,Z1544,(R (R Z2588 u116 116) u122 122),(R Z4024 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z3105,(R Z4146 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z936,(R u101 Z1891 101),(R Z3205 u122 122)⟩,⟨Z346,(R u85 Z1167 85),(R u106 Z2158 106),Z3749⟩,⟨Z528,(R u21 Z1452 21),Z2379,(R Z3963 u20 20)⟩,⟨Z713,(R u63 Z1572 63),(R u101 (R u85 Z2746 85) 101),Z4052⟩⟩,⟨⟨(R u65 Z68 65),Z1027,(R u101 Z1936 101),Z3319⟩,⟨(R u1 Z415 1),Z1222,Z2211,Z3897⟩,⟨Z551,Z1506,Z2412,Z3984⟩,⟨Z773,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u120 Z2888 120),Z4077⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1068 85),(R u101 Z1988 101),Z3427⟩,⟨Z471,(R u121 Z1274 121),(R u101 Z2311 101),Z3921⟩,⟨Z600,Z1529,Z2476,(R Z4004 u51 51)⟩,⟨Z816,(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),(R Z4126 u51 51)⟩⟩,⟨⟨Z284,(R u85 Z1109 85),(R u120 Z2051 120),Z3602⟩,⟨(R u106 Z501 106),(R Z1339 u122 122),(R Z2354 u42 42),Z3942⟩,⟨Z660,Z1548,(R (R Z2593 u116 116) u122 122),(R Z4028 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R u63 (R u57 Z3117 57) 63),Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
