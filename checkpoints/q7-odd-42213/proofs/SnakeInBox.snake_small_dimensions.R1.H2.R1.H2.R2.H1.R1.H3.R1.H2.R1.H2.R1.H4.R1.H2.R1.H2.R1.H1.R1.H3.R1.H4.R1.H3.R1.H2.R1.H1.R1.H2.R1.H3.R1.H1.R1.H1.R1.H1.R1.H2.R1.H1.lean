import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (lf 52228882915351) (lf 12819341499) (lf 123709555343520)) (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 99517413531813) (lf 1597507) (lf 15906480301)) (node (node (lf 46732801155093) (lf 10940039198) (lf 46732801155093) (lf 46732801155093)) (lf 3288703013) (lf 5436448837) (lf 8389500989)) (node (node (lf 18143619768341) (lf 13087719478) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 1540282755446259734) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3244381) (lf 1409359877) (lf 1409359877)) (lf 18144022470673) (lf 8389107765) (lf 1062977070778040484)) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (lf 30239321546759) (lf 97926681115943859833552900) (lf 15906513073)) (node (node (lf 99516071190661) (lf 12080021539) (lf 99516071190661) (lf 99516071190661)) (lf 12684992653) (lf 7449747535) (lf 991329)) (node (node (lf 119307280490633) (lf 15301640259) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 136903762043033) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6509830161) (lf 1135011022429913260) (lf 7047274597)) (node (node (lf 927837190414786694) (lf 10939990040) (lf 927837190414786694) (lf 927837190414786694)) (lf 10920688686960707141640) (lf 56630687948871) (lf 1859763)) (node (node (lf 47830836387863) (lf 1335398) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 5436448785) (lf 3358983)) (node (node (lf 87421711769747) (lf 15772319828) (lf 87421711769747) (lf 87421711769747)) (lf 101717107957911) (lf 137453652033690) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 105015642808479) (lf 876643)) (node (node (lf 10403094675) (lf 10469269532) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034107016) (lf 647245) (lf 2056315)) (node (node (lf 118208171548823) (lf 11275124776) (lf 118208171548823) (lf 118208171548823)) (lf 97318524493969) (lf 8043744303020015894674) (lf 3408153)) (node (node (lf 85835946946058649289785356) (lf 15301656676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101716973658265) (lf 53332690001951) (lf 3227973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 86441664369572614550798358) (lf 12819325107) (lf 106993846205060452603936802)) (node (node (lf 92919001325701) (lf 3342715) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 1614019) (lf 1957999)) (node (node (lf 46732801122309) (lf 10603749406) (lf 46732801122309) (lf 46732801122309)) (lf 3020201997) (lf 7315497029) (lf 139105000063164)) (node (node (lf 1261025489527685140) (lf 125356540198966) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 6863008549520194945170) (lf 119311441748119) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (lf 53328528793625) (lf 33538661785629) (lf 61029808365607)) (node (node (lf 918828891648401540) (lf 9664225296) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540137479) (lf 125908377182341) (lf 130857454665904)) (node (node (lf 117108525670533) (lf 1597475) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 5302181903) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 876611) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846776247694688404) (lf 136904298930329) (lf 3522863))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 88521357598865) (lf 1564735) (lf 7047274537)) (node (node (lf 82209907429036952849072136) (lf 10201096216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 10920940892388331913224) (lf 113263053914246) (lf 8121147479)) (node (node (lf 30238650327059) (lf 16643981347) (lf 30238650327059) (lf 30238650327059)) (lf 12819226767) (lf 123709085573265) (lf 3195149)) (node (node (lf 102815008776339) (lf 125358687682646) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 68725718605853) (lf 3391803))) (node (node (node (lf 1140924423) (lf 3482023) (lf 1140924423) (lf 1140924423)) (lf 1859747) (lf 860289795624386718) (lf 1925347)) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (lf 483375) (lf 876623) (lf 13946297033705294348346)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 186923151433748) (lf 3244315)) (node (node (lf 88521223397525) (lf 138553766936676) (lf 88521223397525) (lf 88521223397525)) (lf 833265998702641304) (lf 1843297) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (lf 105014166282391) (lf 1548349) (lf 13134568226422340206660)) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (lf 125905692565637) (lf 1613893) (lf 1958095)) (node (node (lf 99516071190675) (lf 123155906297886) (lf 99516071190675) (lf 99516071190675)) (lf 90673421238059478307602444) (lf 14027432133) (lf 2048238)) (node (node (lf 88520954929301) (lf 136351656640566) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125460) (lf 972895731106496662) (lf 3408169))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 18143888220177) (lf 103916399665309) (lf 108203214782563847118798918)) (node (node (lf 43432789811215) (lf 123154966773776) (lf 43432789811215) (lf 43432789811215)) (lf 88859811120685952352403462) (lf 1026937276495052932) (lf 1007715)) (node (node (lf 7822122132367603810436) (lf 14228414548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243495) (lf 16040730831) (lf 3293443)) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 1117015867454570648) (lf 3309875))) (node (node (node (lf 4765048839) (lf 3457383) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 4228309023) (lf 8121032745)) (node (node (lf 7674638256168252850312) (lf 123155503644696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 128104447402121) (lf 7047012361) (lf 7986667575)) (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 14027432081) (lf 3457297)) (node (node (lf 981886983952629915) (lf 136353804124246) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552431766) (lf 68725718556749) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 3539315) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 4228259873) (lf 68726792429613)) (node (node (lf 29139004465171) (lf 117658213859356) (lf 29139004465171) (lf 29139004465171)) (lf 1433773) (lf 1679555) (lf 2056411)) (node (node (lf 118208171532423) (lf 117659824472116) (lf 118208171532423) (lf 118208171532423)) (lf 3691421747) (lf 118761551708356) (lf 3522845)) (node (node (lf 846764701413228692) (lf 16912449638) (lf 846764701413228692) (lf 846764701413228692)) (lf 4228358203) (lf 6510338129) (lf 3539273)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (lf 855771900802154638) (lf 33539064504349) (lf 13134568226422339960868)) (node (node (lf 9887797121271134814221) (lf 83572547584016) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8412526040113556504708) (lf 5704818693) (lf 16040960233)) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (lf 15906250925) (lf 1062963875027648652) (lf 16779165886)) (node (node (lf 119307280507017) (lf 14362001475) (lf 119307280507017) (lf 119307280507017)) (lf 103915996995749) (lf 136903762043093) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (lf 53328528777233) (lf 139100905971885) (lf 108203214782563847118569510)) (node (node (lf 87420906365063) (lf 138548129792016) (lf 87420906365063) (lf 87420906365063)) (lf 783718705347707014) (lf 6912860231) (lf 2056419)) (node (node (lf 30238247673875) (lf 15033720928) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 1071971074416623758) (lf 3482023)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503578646) (lf 8255168603) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (lf 1335331) (lf 11732412989545260630046) (lf 16712016041)) (node (node (lf 1812127763) (lf 15771828248) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 1477224662940811272) (lf 16712007896)) (node (node (lf 100615582834835) (lf 116559507521576) (lf 100615582834835) (lf 100615582834835)) (lf 26941055115281) (lf 14295916691) (lf 3195157)) (node (node (lf 51129237069845) (lf 15033262176) (lf 51129237069845) (lf 51129237069845)) (lf 136901614297269) (lf 105181121531399715726917660) (lf 3473729))) (node (node (node (lf 1677860873) (lf 3424633) (lf 1677860873) (lf 1677860873)) (lf 55528894275589) (lf 499761) (lf 15906676941)) (node (node (lf 29139004497941) (lf 10469859356) (lf 29139004497941) (lf 29139004497941)) (lf 1532079) (lf 1925327) (lf 8389615709)) (node (node (lf 7895918115861830975622) (lf 12080472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 118761551593620) (lf 3522847)) (node (node (lf 1302559) (lf 16913358972) (lf 1302559) (lf 1302559)) (lf 8254906427) (lf 15101264080) (lf 3260747))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (lf 52231030431767) (lf 12685107379) (lf 123709555343520)) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 95119098552453) (lf 565315) (lf 139104127590573)) (node (node (lf 29139004465157) (lf 92369580261406) (lf 29139004465157) (lf 29139004465157)) (lf 4094042157) (lf 6241787981) (lf 8389369917)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (lf 12550856883) (lf 1540295950055694358) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3277149) (lf 2483101701) (lf 2483101701)) (lf 2214846493) (lf 4094009373) (lf 1044961022799544484)) (node (node (lf 112711552868493) (lf 92368640737296) (lf 112711552868493) (lf 112711552868493)) (lf 56628540153895) (lf 125908377247941) (lf 130857723298000)) (node (node (lf 117108257235077) (lf 12080930868) (lf 117108257235077) (lf 117108257235077)) (lf 15906349229) (lf 5436465167) (lf 211114555015264)) (node (node (lf 119309428007061) (lf 15302418532) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 136904298930389) (lf 3326251))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 88521357631641) (lf 1135011022429913244) (lf 57731273498665)) (node (node (lf 927837191354310790) (lf 92369177608216) (lf 927837191354310790) (lf 927837191354310790)) (lf 10920940892388331929636) (lf 56630687883271) (lf 1728691)) (node (node (lf 30238247673863) (lf 1925155) (lf 30238247673863) (lf 30238247673863)) (lf 12819226791) (lf 6510223377) (lf 3383707)) (node (node (lf 102815008792731) (lf 136353669906516) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 53332555817045) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 1351843) (lf 12819292335) (lf 1007723)) (node (node (lf 10403111059) (lf 10940022812) (lf 10403111059) (lf 10403111059)) (lf 385069) (lf 630851) (lf 8389615707)) (node (node (lf 100615582834823) (lf 11275165736) (lf 100615582834823) (lf 100615582834823)) (lf 11879702697) (lf 1744981) (lf 3473689)) (node (node (lf 85837127663781805736280084) (lf 15301697636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 52232909938719) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (lf 86441664369572614550765582) (lf 12819325083) (lf 1053967672365564066)) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130181) (lf 1630403) (lf 61029808201775)) (node (node (lf 83417800140907063963435012) (lf 13087522846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315234853) (lf 7315628109) (lf 16980590780)) (node (node (lf 1261021641035644936) (lf 12214648886) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1482805) (lf 118211661586583) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3244383) (lf 4630683653) (lf 4630683653)) (lf 2214846481) (lf 68723570810925) (lf 56631493189671)) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (lf 88858040197222780681601030) (lf 1026937276964839618) (lf 129757943038128)) (node (node (lf 117110136348821) (lf 1335363) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 7449862223) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 1925187) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 1117015867454570708) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (lf 123705863954585) (lf 4228341815) (lf 8121032805)) (node (node (lf 6493974569610265067656) (lf 13087473688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92919941079177) (lf 117661100425350) (lf 8121147447)) (node (node (lf 47830836371475) (lf 16644333688) (lf 47830836371475) (lf 47830836371475)) (lf 16040583343) (lf 14027448465) (lf 3244301)) (node (node (lf 120407194820755) (lf 14362132566) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 53332555767885) (lf 3522875))) (node (node (node (lf 22541666164743) (lf 3359091) (lf 22541666164743) (lf 22541666164743)) (lf 1351717) (lf 4228358193) (lf 2056427)) (node (node (lf 15944596496403) (lf 10469531676) (lf 15944596496403) (lf 15944596496403)) (lf 876591) (lf 876635) (lf 2072827)) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (lf 11879686289) (lf 186922681532436) (lf 3326235)) (node (node (lf 103914654638235) (lf 876646) (lf 103914654638235) (lf 103914654638235)) (lf 1116994424628740248) (lf 53332690051153) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (lf 720663361889681550) (lf 4094124085) (lf 13134568226422340206628)) (node (node (lf 24740957921293) (lf 3178881) (lf 24740957921293) (lf 24740957921293)) (lf 125906229436549) (lf 5704884293) (lf 1958063)) (node (node (lf 117108257235091) (lf 125354929586206) (lf 117108257235091) (lf 117108257235091)) (lf 11879686309) (lf 15906513101) (lf 16779165886)) (node (node (lf 119307280507029) (lf 138550679928886) (lf 119307280507029) (lf 119307280507029)) (lf 1387137825643986964) (lf 118761685827734) (lf 3424553))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (lf 2214830105) (lf 139100906021045) (lf 108203214782563847118798886)) (node (node (lf 43433863667727) (lf 125353990062096) (lf 43433863667727) (lf 43433863667727)) (lf 100617059377319) (lf 8412670172895966150788) (lf 1007667)) (node (node (lf 7822230218758660702340) (lf 14362001443) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3154436111) (lf 16040714439) (lf 3326211)) (node (node (lf 17044376608787) (lf 16912449603) (lf 17044376608787) (lf 17044376608787)) (lf 34638307581975) (lf 1794139) (lf 3375413))) (node (node (node (lf 79187223900077411688054791) (lf 3506535) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123705863938193) (lf 4228243487) (lf 16712016101)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128105521160357) (lf 7046995977) (lf 2039929)) (node (node (lf 47832446984199) (lf 100066832859176) (lf 47832446984199) (lf 47832446984199)) (lf 3288719401) (lf 15101206673) (lf 3522833)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 855784546461073558) (lf 51132995575837) (lf 3375425))) (node (node (node (lf 1677795333) (lf 3252619) (lf 1677795333) (lf 1677795333)) (lf 55528894308389) (lf 516145) (lf 13429720636300764741676)) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (lf 1417379) (lf 1794253) (lf 2056379)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 118761551708308) (lf 3359007)) (node (node (lf 846764701413228684) (lf 16643981419) (lf 846764701413228684) (lf 846764701413228684)) (lf 4094124083) (lf 6510321745) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (lf 855771350710796430) (lf 68723570860085) (lf 130307766132901)) (node (node (lf 86321394720901) (lf 85771570872336) (lf 86321394720901) (lf 86321394720901)) (lf 1368103) (lf 6778560517) (lf 16040960209)) (node (node (lf 86321931657349) (lf 138549069316126) (lf 86321931657349) (lf 86321931657349)) (lf 12684992677) (lf 1695823) (lf 8389599329)) (node (node (lf 119309428007063) (lf 14362894422) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 119311441764505) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (lf 6509830173) (lf 139100905971869) (lf 108203214782563297027211302)) (node (node (lf 96217938927759) (lf 85772107743256) (lf 96217938927759) (lf 96217938927759)) (lf 819750800901554310) (lf 6912925767) (lf 2056403)) (node (node (lf 47830433718291) (lf 15301640227) (lf 47830433718291) (lf 47830433718291)) (lf 91277957943850287122137102) (lf 1712209) (lf 3514795)) (node (node (lf 10404369013426501156891) (lf 125358553464916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437512780695877238806) (lf 8255135771) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (lf 303139) (lf 105015911309471) (lf 136355080077480)) (node (node (lf 3422740499) (lf 136349643374616) (lf 3422740499) (lf 3422740499)) (lf 8560081976655523119240) (lf 1477237857080344584) (lf 16712007864)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (lf 3288702993) (lf 14698602707) (lf 3211543)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 101717107875993) (lf 105181121517887267174711324) (lf 3506497))) (node (node (node (lf 2751602697) (lf 3449251) (lf 2751602697) (lf 2751602697)) (lf 88253503491431971867082756) (lf 499745) (lf 15906676909)) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (lf 1532067) (lf 1794243) (lf 8389615677)) (node (node (lf 7896026205551489900690) (lf 136351522422836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 92484965266054652776169490) (lf 1761367) (lf 3178789)) (node (node (lf 52229017165847) (lf 138555109113976) (lf 52229017165847) (lf 52229017165847)) (lf 3959840795) (lf 123709555343520) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (lf 52231030431759) (lf 12685107355) (lf 1859683)) (node (node (lf 84122371432581) (lf 3277179) (lf 84122371432581) (lf 84122371432581)) (lf 125905692598437) (lf 581699) (lf 130307497500845)) (node (node (lf 46731190509573) (lf 98966650126366) (lf 46731190509573) (lf 46731190509573)) (lf 7315267629) (lf 7315529805) (lf 14020088513050138345532)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 12282388627) (lf 1540295949585793046) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3293533) (lf 4630585349) (lf 4630585349)) (lf 53328528793629) (lf 8389107757) (lf 1062975421309026468)) (node (node (lf 112710479093893) (lf 98965710602256) (lf 112710479093893) (lf 112710479093893)) (lf 56627600613383) (lf 117111747289221) (lf 130857723297968)) (node (node (lf 117110136316053) (lf 12214255651) (lf 117110136316053) (lf 117110136316053)) (lf 15906218125) (lf 6375989319) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 835651) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571348) (lf 123709622493337) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 88521357631633) (lf 1135011022429847708) (lf 8121032807)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 10920940888539839889416) (lf 98531217821735768159698950) (lf 137454121795762)) (node (node (lf 47830433718279) (lf 1335403) (lf 47830433718279) (lf 47830433718279)) (lf 11745419407) (lf 12396644407632502292496) (lf 3457287)) (node (node (lf 120407194837147) (lf 138552693194836) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 68725718605909) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 1368227) (lf 12819292319) (lf 1941739)) (node (node (lf 14161240211) (lf 92369446043676) (lf 14161240211) (lf 14161240211)) (lf 483373) (lf 745549) (lf 8389615675)) (node (node (lf 118207768879239) (lf 136350717116456) (lf 118207768879239) (lf 118207768879239)) (lf 11879702673) (lf 51132995510293) (lf 3490073)) (node (node (lf 85837127663781805736280076) (lf 15772450916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614280857) (lf 52232641437727) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 88521357615255) (lf 16845856923) (lf 1876069)) (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (lf 99517413499013) (lf 1728707) (lf 1648378493627318350)) (node (node (lf 83418980732527781374738436) (lf 116558836432926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7315365933) (lf 7315496973) (lf 139105000063164)) (node (node (lf 1261025489527685128) (lf 12214689846) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 29140480991253) (lf 118761685926086) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (lf 53328528793617) (lf 68723570810909) (lf 65428391780391)) (node (node (lf 17043571204103) (lf 116557896908816) (lf 17043571204103) (lf 17043571204103)) (lf 88859811084653856798556166) (lf 954875284410613892) (lf 1007735)) (node (node (lf 117110136283269) (lf 1597603) (lf 117110136283269) (lf 117110136283269)) (lf 4228259887) (lf 6375989263) (lf 3252619)) (node (node (lf 7969822190145161576584) (lf 1597547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 1008925627905638552) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3408231) (lf 2617434119) (lf 2617434119)) (lf 123705863954577) (lf 4228341791) (lf 66527500738601)) (node (node (lf 7674566190327676371080) (lf 116558433779736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128104447402149) (lf 5436399685) (lf 7986798679)) (node (node (lf 47832446984211) (lf 16912449571) (lf 47832446984211) (lf 47832446984211)) (lf 16040452239) (lf 15101206733) (lf 3244303)) (node (node (lf 837756402579759250) (lf 14362173526) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552530070) (lf 68725987057749) (lf 3244349))) (node (node (node (lf 1677795335) (lf 3391859) (lf 1677795335) (lf 1677795335)) (lf 29140078370853) (lf 4228358177) (lf 1941613)) (node (node (lf 29138736029715) (lf 13087506460) (lf 29138736029715) (lf 29138736029715)) (lf 876603) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 11879653521) (lf 1531274456545656852) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 1925222) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1116994424628641944) (lf 6510338141) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (lf 855771900802187414) (lf 4094124061) (lf 107598382910851810972958756)) (node (node (lf 42333143965709) (lf 3244417) (lf 42333143965709) (lf 42333143965709)) (lf 6641602578041397330052) (lf 6778626117) (lf 16040714415)) (node (node (lf 99516339626131) (lf 10604036126) (lf 99516339626131) (lf 99516339626131)) (lf 12685025453) (lf 15906480325) (lf 2048190)) (node (node (lf 88520954929289) (lf 14227767363) (lf 88520954929289) (lf 88520954929289)) (lf 11363464594523139899412) (lf 118211594469526) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 53328528777241) (lf 139100906021021) (lf 108202919607636519910162470)) (node (node (lf 9961593105863934074886) (lf 9664512016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 96218610196615) (lf 1630279) (lf 811059)) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 13893165199) (lf 3350935)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579116744491030) (lf 6376104027) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3539303) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 34638576148511) (lf 15638241449)) (node (node (lf 1543675923) (lf 10201382936) (lf 1543675923) (lf 1543675923)) (lf 128104447385737) (lf 7047094281) (lf 206716307161192)) (node (node (lf 84022336846697872777953286) (lf 11274838056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288719377) (lf 14430150867) (lf 3490067)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 68725718556701) (lf 3408193))) (node (node (node (lf 2751537157) (lf 3375481) (lf 2751537157) (lf 2751537157)) (lf 55528088969221) (lf 516129) (lf 13429788191944845393964)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 1532077) (lf 1695939) (lf 2072701)) (node (node (lf 118209782145159) (lf 125356405981236) (lf 118209782145159) (lf 118209782145159)) (lf 3557187603) (lf 972894631594852500) (lf 3440927)) (node (node (lf 846763051944411276) (lf 16644923512) (lf 846763051944411276) (lf 846763051944411276)) (lf 8254890043) (lf 12986944728738600452128) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (lf 1318945) (lf 4094074925) (lf 130307497435301)) (node (node (lf 112709673787525) (lf 86871082516496) (lf 112709673787525) (lf 112709673787525)) (lf 30239724216359) (lf 55531042086981) (lf 16040927441)) (node (node (lf 99516339658901) (lf 11274616867) (lf 99516339658901) (lf 99516339658901)) (lf 11611185293) (lf 5436465223) (lf 1024121)) (node (node (lf 101715631349909) (lf 15033172035) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 136904298930391) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (lf 2214797329) (lf 139100905906333) (lf 1908841)) (node (node (lf 113810124972175) (lf 86871619387416) (lf 113810124972175) (lf 113810124972175)) (lf 1384489) (lf 5839052807) (lf 2056371)) (node (node (lf 17044108140551) (lf 15302156388) (lf 17044108140551) (lf 17044108140551)) (lf 11879702695) (lf 6510223439) (lf 3522821)) (node (node (lf 10404369013426366930962) (lf 14227914836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512784544503480342) (lf 14698569883) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 319523) (lf 12819325111) (lf 893035)) (node (node (lf 10109040946669330530323) (lf 138548666662936) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 8560118005452542083208) (lf 1477237857751449608) (lf 16711876792)) (node (node (lf 87421443301511) (lf 123156577386536) (lf 87421443301511) (lf 87421443301511)) (lf 3288670225) (lf 14430134419) (lf 3277079)) (node (node (lf 51129505521685) (lf 136354475212896) (lf 51129505521685) (lf 51129505521685)) (lf 136901614297257) (lf 53332690034775) (lf 3522881))) (node (node (node (lf 2751668233) (lf 3506553) (lf 2751668233) (lf 2751668233)) (lf 88255274378863047984037892) (lf 401441) (lf 16980484301)) (node (node (lf 29138736029701) (lf 138548935098396) (lf 29138736029701) (lf 29138736029701)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 68727732019293)) (node (node (lf 7896026205551489900678) (lf 138550545711156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282405043) (lf 52232641372183) (lf 3227941)) (node (lf 52231030448159) (lf 8254873627) (lf 15101264032) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (lf 86440483642843358226989070) (lf 16845873339) (lf 6913040483)) (node (node (lf 92918464454789) (lf 3309947) (lf 92918464454789) (lf 92918464454789)) (lf 99517145063557) (lf 811075) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 100066161770526) (lf 46732801187861) (lf 46732801187861)) (lf 4094009381) (lf 6241755205) (lf 16980590828)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 12618104422856248573974) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3342685) (lf 4630618117) (lf 4630618117)) (lf 2214846489) (lf 8389107741) (lf 1062977070777794724)) (node (node (lf 112711552966797) (lf 100065222246416) (lf 112711552966797) (lf 112711552966797)) (lf 56628540203047) (lf 125907840311429) (lf 130857723101360)) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488437388) (lf 7449731143) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 1597542) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828761849185206420) (lf 136903762026649) (lf 3440943))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (lf 123705863954589) (lf 1135011022027194524) (lf 66527500754985)) (node (node (lf 82209907429028706310520840) (lf 100065759117336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 10920940892388331929608) (lf 118211393151111) (lf 8121147495)) (node (node (lf 47832447000599) (lf 1925283) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 15101206735) (lf 3178765)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 51133398294557) (lf 3359035))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 1466531) (lf 12819226783) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 876589) (lf 745551) (lf 8255135803)) (node (node (lf 118209782161559) (lf 138549740404776) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 186923151433796) (lf 3522841)) (node (node (lf 85837127663781805736230924) (lf 136354743648356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614182553) (lf 12913153249393756454942) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (lf 105014166282395) (lf 9224227824150620029082) (lf 55531981545509)) (node (node (lf 756683911430455428) (lf 3441021) (lf 756683911430455428) (lf 756683911430455428)) (lf 125906229502117) (lf 1859779) (lf 1648378493627121710)) (node (node (lf 86321931657363) (lf 117658348077086) (lf 86321931657363) (lf 86321931657363)) (lf 7315234829) (lf 100344827939109294114897932) (lf 16980476092)) (node (node (lf 1261025489527668744) (lf 15772074038) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 118761685926038) (lf 3375401))) (node (node (node (lf 78582687194285503361908741) (lf 3293535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6509830175) (lf 95509714816837451367415836) (lf 61029808136231)) (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (lf 88859811120682653817520134) (lf 1026932878448541828) (lf 974899)) (node (node (lf 6641530511650192507012) (lf 14227767331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449485359) (lf 14027448519) (lf 3260675)) (node (node (lf 7969822190145161560200) (lf 16643981379) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680279) (lf 1117012018962530456) (lf 3277107))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (lf 88521223381137) (lf 4228309039) (lf 7047258153)) (node (node (lf 7674638256168252850316) (lf 117657945423896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128105521160359) (lf 4765294601) (lf 7986798647)) (node (node (lf 47830836371463) (lf 16912769148) (lf 47830836371463) (lf 47830836371463)) (lf 8781505959783715618958) (lf 123709085556881) (lf 3293455)) (node (node (lf 981871590655615122) (lf 15772336214) (lf 981871590655615122) (lf 981871590655615122)) (lf 828762948696850582) (lf 53332555767837) (lf 3211583))) (node (node (node (lf 2751537159) (lf 3506547) (lf 2751537159) (lf 2751537159)) (lf 55528357437477) (lf 516157) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (lf 10994736881380318609442) (lf 1695949) (lf 16980598971)) (node (node (lf 100615985488007) (lf 116560312827956) (lf 100615985488007) (lf 100615985488007)) (lf 1466419) (lf 1531274456545656852) (lf 3440925)) (node (node (lf 720662262378037388) (lf 16643981414) (lf 720662262378037388) (lf 720662262378037388)) (lf 1116994424494424216) (lf 53332690051105) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (lf 855771900802187406) (lf 8389107771) (lf 13134550210374361710628)) (node (node (lf 9887797121270329483268) (lf 3342721) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412490009117514285188) (lf 6778691653) (lf 16040714415)) (node (node (lf 117108525670547) (lf 10604077086) (lf 117108525670547) (lf 117108525670547)) (lf 11879686285) (lf 13758931085) (lf 1949886)) (node (node (lf 101715631349911) (lf 14228676692) (lf 101715631349911) (lf 101715631349911)) (lf 1387141674136010772) (lf 123709622509781) (lf 3506473))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (lf 2214830097) (lf 103915996946589) (lf 108203214755541699262988326)) (node (node (lf 9961593105864873598982) (lf 136349106503696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 100616656707719) (lf 5839118407) (lf 1666398940256026674)) (node (node (lf 17044108140563) (lf 15033172003) (lf 17044108140563) (lf 17044108140563)) (lf 4228243471) (lf 16040714383) (lf 3416479)) (node (node (lf 50029859676187) (lf 117661971955796) (lf 50029859676187) (lf 50029859676187)) (lf 11437512784544503578662) (lf 8255152219) (lf 3473717))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (lf 725166411895472272) (lf 34638307647519) (lf 136904835899561)) (node (node (lf 3422724115) (lf 10201423896) (lf 3422724115) (lf 3422724115)) (lf 6789194545579406164104) (lf 1477237857751449668) (lf 136904835801273)) (node (node (lf 87421443301523) (lf 13087604776) (lf 87421443301523) (lf 87421443301523)) (lf 3288703017) (lf 14698586323) (lf 3178773)) (node (node (lf 1286173) (lf 15033221216) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 68725718491165) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (lf 55528894341157) (lf 4094042145) (lf 16980484325)) (node (node (lf 15944596496389) (lf 10469818396) (lf 15944596496389) (lf 15944596496389)) (lf 1433763) (lf 1794255) (lf 8389615725)) (node (node (lf 6715326495144419672198) (lf 12080431156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 117112082825364) (lf 3490079)) (node (node (lf 846764701413179532) (lf 16912449643) (lf 846764701413179532) (lf 846764701413179532)) (lf 4228341787) (lf 123709622460577) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (lf 18144022470681) (lf 4094074909) (lf 1062977070778040516)) (node (node (lf 95118293082253) (lf 9663963152) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 55531042021381) (lf 15906709713)) (node (node (lf 117108525703317) (lf 11275624488) (lf 117108525703317) (lf 117108525703317)) (lf 15906218149) (lf 6376005711) (lf 1024097)) (node (node (lf 119307817394325) (lf 15033983072) (lf 119307817394325) (lf 119307817394325)) (lf 101716973625493) (lf 123709622509721) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (lf 6509830169) (lf 851282596235411612) (lf 66527500755045)) (node (node (lf 783713206245908614) (lf 10200834072) (lf 783713206245908614) (lf 783713206245908614)) (lf 22542605918217) (lf 6912794631) (lf 1859795)) (node (node (lf 30238650343447) (lf 835619) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 6510223437) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 14227955796) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104730988573316399126) (lf 16846119067) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 12819325087) (lf 909419)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034123400) (lf 1477237857751433224) (lf 136904768684216)) (node (node (lf 100615985504407) (lf 125355600674856) (lf 100615985504407) (lf 100615985504407)) (lf 11215841098488869093392) (lf 14698569875) (lf 3375385)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (lf 136901614297241) (lf 53332690001999) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (lf 88255274414894044026257412) (lf 1441185969645944864) (lf 16980484269)) (node (node (lf 46730922074117) (lf 10603487262) (lf 46730922074117) (lf 46730922074117)) (lf 1417261) (lf 1679437) (lf 8389501021)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 1540295950055694406) (lf 3309861)) (node (lf 34636696870935) (lf 94905178124558541550665754) (lf 15101198496) (lf 3391821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15fa374c6630dd1 0x177c2bf49fd8976 0x10dc1d549ff8982 0xf32500c127051a) (w 0xa1c1d54a0386fa 0x7b2503c127140b 0x210a504c31b063a 0x204c2c04843911a)) (q (w 0x634505c75f0e86 0xe42507c5e1141b 0x284e1b88a118202 0x1f9c50ac8911025) (w 0x18dc35a83ba942f 0x1ce439d88510f86 0xa8c2c088191036 0x1ce636884bb0c92))) (q (q (w 0x1d7c39dc8910f79 0xdc40c483b91433 0x22344454a1b8202 0x28761a680c09117) (w 0x1c4250fc1470311 0xf42574a218d76 0x1c1c2b885730cee 0x732511c5570dda)) (q (w 0x7520f4c1e901c2 0x28960f781f7080a 0x160c513ca150ebd 0x28ae03c818d1453) (w 0x15ca516c6af0b05 0xee2517c7070d76 0x1c1a518c15106e2 0x5842c74a338dd6)))) (q (q (q (w 0x55c0ae801c946b 0x28e60a88584946f 0x3e41c84a3b8da2 0xd0c1e182ba947b) (w 0x1e2643187888787 0x28fe4be867712e9 0x1db2520c6070c61 0x4942b9476d911a)) (q (w 0x204c44888069487 0x291e44687d4948b 0x1c2a524c6771465 0x29142b54a4b8dd6) (w 0x1d0c43586b6949b 0xf841f2896490d7 0x1bac21c870a949f 0x294e23382fc94a3))) (q (q (w 0x295642888691031 0xf4252bc73b0f65 0x11941e64a5988ca 0x2976446880894b7) (w 0x291e23f8a470f69 0xff62dd83fd037d 0x1dbc2ddc87b1015 0x25ea52fc1e70ada)) (q (w 0x293e527895107ce 0x2752530c6eb0e11 0x1d6c0aa4a638c7e 0x299639d87d28eb7) (w 0x299e473812511dd 0xcce19b8333076d 0xeda19bc2430425 0xdc41c94a698f7a))))) (q (q (q (q (w 0x25ec09289c294d7 0x29be33b870e94db 0x1fea538c28905c1 0xbbc27687a11062) (w 0x199c34982fc94e7 0x29de15b83ce94eb 0x29e608c83810749 0x1a9253dc2810755)) (q (w 0x1c2a53ec6770d26 0x1cd43d14a7f8822 0x223443b47a385de 0xadc1e84a818f6a) (w 0x2a1635a86169507 0x240a543c43b0e15 0x47c4b74a8982a2 0x25a2533ca67023a))) (q (q (w 0x254a545c95107b6 0x2a2e54583e107ae 0x1ed2189c31305f9 0x26c400e4a8d911a) (w 0xf6c4c649b19296 0xf9c4c84a8f92c6 0x19f43874a9187b6 0x203c41b87b89527)) (q (w 0x2a5e2b58393152b 0x21a44064a9986e2 0x185c2b58a9b908a 0x2a7e3758a86953b) (w 0xbf2550c43b0749 0x20dc407445d88ba 0x2a8e1f186da901f 0x2a9612882431221)))) (q (q (q (w 0x2a9e131826505b9 0x21e2554c66d0e1d 0x297443b487990f6 0x92c2fe4aab8ad6) (w 0x2abe448884a955b 0x1b0c1e74ab19082 0x2ad637685c09567 0x18023d0c7a105dd)) (q (w 0xf9c4ee4ab78496 0x7141094ab992ba 0x157c0e385c09577 0x2404485801c957b) (w 0x5840b2815b1217 0x266c51b890e957f 0x249a51bcabf126a 0x2afe1328267079e))) (q (q (w 0x274a550c37d1541 0xf944b74ac18e3e 0xf644634ac3919a 0xf944b44ac5918a) (w 0x2712562cac507be 0x22343c84ac78e3e 0x21ec3eb4ac98f6a 0x8bc45e4acb8f26)) (q (w 0x2b3e13582c2959b 0x1c423f5c87b0fd5 0x1ec44c4ad18dd6 0x2b56439872a95a7) (w 0xbf256bc0090f3a 0x21ec3c94ad98872 0x2b662198ad88f27 0x13b40048ad50fed)))))) (q (q (q (q (q (w 0x2b6e1b8838e95ab 0x1fa256ec37d074d 0x170256fc809111a 0x1bbc3624ae1838a) (w 0xdc41db4387870e 0x10d421e82fc95c7 0x2b9e139861695cb 0x1fca399c7350e65)) (q (w 0x1cd627687471102 0x1d1e39b88090acd 0x116c574c31b05f9 0xdf450183a7074a) (w 0x2bb641b881a95d7 0x9cc1614aef8f86 0x2bce1c182fc95e3 0x15a257ac6ed0d89))) (q (q (w 0x185a57bc5cf020e 0x237257cc2730c9e 0x10845094afb8e3e 0x2bfe368857e95fb) (w 0xc6635483190d45 0x1602580c5990db1 0x1b445184b0395de 0x1a8c18c86869463)) (q (w 0x2c1637982fc8633 0x283a583caef0775 0x9144754a0f8282 0x20dc3f74b099152) (w 0x1374585c7970fdf 0x1cfc3b34b0d858e 0x159a587c18f0ecf 0x3ec4734b11892e)))) (q (q (q (w 0x16ee2dd888e9627 0x1cae396872b0011 0x1a8a396c74314d1 0x144c343488f8a76) (w 0x63a343c6a50d52 0x136a534c07d047e 0x70c10a4b158c9e 0x2c5603e8b14962f)) (q (w 0x262258cc49712e9 0xdf41d14b1b892e 0x1e6639f8798963b 0x1cfc3e24b1f858e) (w 0x2c860808a6a8f8b 0xbba39fc73f0f75 0xa3c58e47bb95ae 0x2c8e1ec8adc95af))) (q (q (w 0xeda3cec79d05dd 0x1f426d4b258d6a 0x1fde3fb84ec964f 0x2ca621b843105f9) (w 0x10ec54386bd0751 0x2cb63788ae09657 0x1d82597c6f10e21 0x63c3dac7b5111a)) (q (w 0x2cce42187e89663 0xe9259ac8430f21 0xc6c1d24b378076 0x2cee08083929673) (w 0x1d8c3f6c8690fd9 0x2c4e0808b12967b 0x2c7259fcadf0ad5 0x1e44514b4187b2))))) (q (q (q (q (w 0xf645014b4380fa 0x2d1e3418620968b 0x159a5a4ca5d0ec1 0x1c940044b4b8b96) (w 0x20242b447258e4e 0x8fc0c647278e6e 0x2d361ec86da8e6f 0x1e525a7ca150f65)) (q (w 0x2d463b1879590d2 0x16125a9c5ad0db1 0x51c50f8b55944e 0x2c1c2c24b578da2) (w 0x1b440a3837116b3 0x2d7639f8b3a96b7 0x622582c66b1609 0x2d862b48b5f9692))) (q (q (w 0x2cea5b1cb490ad1 0x63259dc25b04be 0x8a45074b658286 0x2d9e0748188941f) (w 0x2da636884510779 0xed25b5c6eb0e25 0x11241dac3bd0d5e 0x2db60a08906877b)) (q (w 0x259a5b7c073031d 0x1c7c4c94b718e3e 0x2dd607e818e96e7 0x2dde139864f0589) (w 0x1d0e3a187bd0775 0x6323dec09f019d 0x1f45bb4b3d967a 0x15641c286c496f3)))) (q (q (q (w 0x2df644887e696f7 0x2d625bfc8910f1d 0x11445714b598da2 0x2e0e2aa858e9703) (w 0x11025c2c3450195 0xd140604b87880a 0xefc57785849713 0x92406843bf8da2)) (q (w 0x2e3618d84449717 0x110e22182f5088d 0x1c5a223c5a70db1 0x295c1c84b8f8686) (w 0x2e4e2ce86d89723 0x2e5631185150c41 0x125c1638b0b09b5 0x12442bc4b0b80fa))) (q (q (w 0x3ec1198b56972f 0x2e6e2aa85749733 0x184a5cec8911081 0x30a5cfc3930d6a) (w 0x1f416340c3868a 0x6400a81789743 0x2e9607d88e89747 0x3ec5d3c5d50ad1)) (q (w 0x2eae2d186dc9753 0x29ca5d6c59d0db9 0x61a5d7c1b5036e 0x2c0bc41879692) (w 0x1fa426f4179801a 0x2b7e56f84de9763 0x2cde1be8b371681 0x15aa5d9c55b0b19))))))) (q (q (q (q (q (q (w 0x5b44d84bb5892e 0x2ee652a8584976f 0xa5c1d14bbb8c72 0x21325dec2f506fe) (w 0x1941e74bbf911a 0x2ccc26d4bc180c6 0x2f1650b84da9787 0x16125e3c0590359)) (q (w 0x1b3425d8569148a 0x6bc01983a69793 0x214c31b4bcb8242 0xefc40d86b5106e) (w 0x1c121dfc6cd0b0a 0x211a2ddc56d0b76 0x2a6c308481b906e 0x2f3e0db81e2979b))) (q (q (w 0x21425e8c66d0e11 0x2efc404485190d2 0x2f4e58c856a977f 0x212a5eac5470c01) (w 0x58c15c4b7f96fe 0xf2c1e68265067a 0x2f660578bae97af 0x6cc05680af0f75)) (q (w 0x884104820b036a 0x2f6e3448710815f 0xf3a5eeca950ad9 0x21125efc29b026a) (w 0xc40d4484590d2 0x10045c64be1835a 0xd3a5c6c3a7074a 0x1af41d2434f8176)))) (q (q (q (w 0x2f8e2b580e90e16 0x9ac35e8bd10c31 0x21d25f2c3ab074a 0x70c2074be7942a) (w 0x103e2cb8b828387 0x6b25f4c6770e11 0x2e744094beb8b3e 0x12ec24b85850c2e)) (q (w 0xcfc1894b9d8c0e 0x4745d388fa8627 0x4942ba4bed81d2 0x2fc636083a297df) (w 0x2fba5f9c6c1074d 0x1ccc0044bef8aaa 0x2fd603d84de8e67 0x18e25fbc4bb077d))) (q (q (w 0x2ec10c4bf98976 0x15fc10081e297f7 0x223443d88150ede 0x11723b7c8091016) (w 0xbe4222445d88c6 0x202e14983a69013 0x8225fec6890e25 0x1dd42b5856703b2)) (q (w 0x205c448887b100e 0x76624b85831026 0x1c4c3bac3470795 0xf3a409c6eb08c6) (w 0x205e1be8a030686 0x10e4219881305f9 0x1bbc40b82fc97ff 0x300e30386329803))))) (q (q (q (q (w 0x1f7259ccb39074d 0x117450147dd8fbe 0x301e3038636980b 0x2ffa604c6cd0976) (w 0x206c3b24bff86fa 0x61e0c3856e9037 0x302e02c805d0195 0x5ee0be801302f5)) (q (w 0x5f64258b7d09b5 0x4c6009800b0261 0x213a425c0610795 0x16a436e484f90f6) (w 0x2df60838ba690f7 0x1de2606c0350ae9 0x1c7448d47798fbe 0x264c21388e8981f))) (q (q (w 0x1c543498b049823 0x109c47b4c138e2e 0x112438a4c1593e2 0x1b8460cc3b9182f) (w 0x57c52d4c1b8d66 0x294c6094c1d86fa 0x246c0a8899294a7 0x308635c8624983f)) (q (w 0x117c38a4c238e0e 0x262a612cb0505fa 0x27a2613c91502a2 0xc7414b4c29892e) (w 0x14dc50e4c2b806e 0x30e02e80c28a6f 0x30aa50ec05d1711 0x99c1c44b8984c6)))) (q (q (q (w 0x132624584c88713 0x12aa305c48f0c15 0x12342b044ab8912 0x12ce24484b28ac3) (w 0x12ba256c4890959 0x122425844af8912 0xaee13282ba8963 0x132a15cc2650571)) (q (w 0x98c14b44cb8916 0xa561318294852f 0xf0a14cc2630531 0xf5c60e43c384ca) (w 0x2fbe2cd8bee983b 0x19d2189c2630625 0x197433946758cba 0xabe12e82ae8ce7))) (q (q (w 0xac2155c25d0555 0x97415642b184ba 0xdee12f837a855b 0x1312250c4830941) (w 0x96c13d44c5890a 0x1a3e32f868e84f7 0x1822346c65f0d19 0x96c13e46098cc2)) (q (w 0x9fe12d827e84fb 0x302259bc3d9166d 0x1b344fe4c098c82 0x27fe36689fe93fb) (w 0x2ef25b4c15116d1 0x13ec5114bbd85f6 0x2c2e3278b0a9447 0x306a5ddc6cd1775)))))) (q (q (q (q (q (w 0x205c57546ad8d5a 0x2e763668b9c95d7 0x22398c7310011 0x1cbc00447298e52) (w 0xbe39e802e8013 0x14a397c74100a5 0x1d5406e40538e8a 0x1cf63cd82ee81bb)) (q (w 0xc42177c79f05dd 0x1e9c19d43118f4a 0xcee3d4833a8e83 0xdea3a2c7af06f5) (w 0x1f1c1ff437b8f62 0x1e6e3e483fe8eab 0x13b21ffc7cb07fd 0x1fd4276479f8fe6))) (q (q (w 0x1e9e3fc84ec8f4b 0x13b23d4c7fb09d9 0x1ffc28744ed8ffa 0x1ebe41f86088a1f) (w 0x18223d8c83d0c11 0x21b435b46099076 0x1f2643886b68f8f 0x1ba235bc86f0d6d)) (q (w 0x222437447cb910a 0x1ba644386e88fe7 0x1cba3b9c8910ee5 0x22443aa472f9122) (w 0xc4644683108eab 0x143a3cdc88d0f35 0x22343e3450f911a 0x1d4643487508f8f)))) (q (q (q (w 0x1d92029c86900a5 0x20dc3bb4765906e 0x37641b80dc8eef 0x1d4a3b8c7df0ee1) (w 0x1f7c01747538fbe 0xcee3ef833a805f 0x1e0a1ffc7df07fd 0x220439e47839102)) (q (w 0x1e7e440879e8e7b 0x1d22304c8810c11 0x220c3ac47499106 0x1ca644187288eb3) (w 0x1df23d2c8830f49 0x21cc3c3477d90e6 0x1f7e43987e08f0f 0xbba004c8630011))) (q (q (w 0x218c3d342ef90c6 0x1d3e418874e8f4f 0x20ba3f0c8311049 0x20c439847f59062) (w 0x1ea641887a88e63 0x1daa3c0c7d10f01 0x1f443c6476b8fa2 0x13d627a801c8f1b)) (q (w 0x72246c48d0039 0x24a400e44898912 0x1fe64d6801c8fa3 0x72240c4810039) (w 0x123c00e448b8916 0x13c6278801c891f 0x7227dc4fb0039 0x268c00e47fb92ae))))) (q (q (q (q (w 0x1ffe4cb801c8ffb 0x72412c9b50039 0x260400e482f9336 0x20de4d3801c9063) (w 0x7241dc8cb0039 0x25b400e483d933e 0x218e455801c907f 0x13f200ec8ed0039)) (q (w 0x24b427e401b8036 0x4600884fc90d3 0x21a200bc01709f9 0x9a430544fd928e) (w 0x1f4612c87d08c17 0x12023fcc9450ff1 0x9a424744819256 0x1ebe13087ae891f))) (q (q (w 0x18223d8c2610f61 0x247c3fd460984c2 0x1ff649e87fc8ff7 0x20923ffc9310ffd) (w 0x24d44174825929e 0x20c64938830905f 0x20ea41bc941106d 0x24e441e483b9182)) (q (w 0x20fe491883e907b 0x72431c8a110c5 0x13cc511401d91c6 0x21b63208b9c90d3) (w 0x1232437c273173d 0x288434880170022 0x299423f48718ab2 0x1862439c4511462)))) (q (q (q (w 0x2a141c7488184e6 0x19f4438488384e6 0x15cc51785570cca 0x107c21088fc8ccb) (w 0xdd41b987ba90e3 0xe5c1c88271110b 0x2ce40198296910f 0x210c4414889874e)) (q (w 0x6c4d84883951a 0x22364fa8011002e 0x1222448c8430c25 0x26c2450c16302b2) (w 0xee2455c16302b2 0xee2465c45102a2 0x19ec22248ed8f8a 0xeac1d3862106fe))) (q (q (w 0x24a632a828917e6 0x10b45be876f1791 0x1dbe2ea84bb020e 0x24b633c854d0d45) (w 0x1bcc59c84450749 0x2a041c849478d7a 0x25b61c083a692af 0x11741e649818512)) (q (w 0x41c55586d4932f 0xc142848a729337 0x267e30986170cba 0x11a24d1c4bb12ed) (w 0x1bac56887150696 0x2542a0850e934f 0x143e33785d7092a 0x15062f285e30f51)))))))) (q (q (q (q (q (q (q (w 0xdf42ebc287074d 0x26d63648582935b 0x1222511c5470bf1 0x192c4ba4a658ab2) (w 0x1dbe366876e9503 0x82a542c4910c21 0x82c058820917b2 0x21ce20f88729557)) (q (w 0x11441b88b911461 0x2e7e2488576973b 0xdfc5ecc03b0745 0x3ec2b74bbd977a) (w 0x30ae5a4856e9837 0x173c07d8c2d831e 0x30c652e856a985f 0x1eea619c5990db9))) (q (q (w 0x1c5261ac29f054a 0x2ef41d24c378dd6 0x4e43954bbd86fe 0x36606c81b89873) (w 0x70a61dc2a31805 0xecc16341c386fe 0x96c1614c3d831a 0x156c5704c3f84ba)) (q (w 0x1e643b38c3c9883 0x310e07d8568987b 0x3fc07781430e65 0xee2622c18f031a) (w 0x312609c8c4786f2 0x622625c5c30acd 0x2d82626c0ef026e 0x1bbc3854c4f827e)))) (q (q (q (w 0x145401f84ae98a3 0x3156151863698a7 0x315e08c812d0901 0x137a62cc0eb0e61) (w 0xeea62dc07d092e 0x184c49d4c5d8542 0x30e262fc25b04c2 0x1f40c64c398286)) (q (w 0x318e3bc820898c3 0x5ae0b581711361 0x159a5dbc175176d 0xdf41f64c658906) (w 0x19d2633c3ab0752 0x19743cf8c6990ae 0x20063cf880098d7 0xd3a636c3050ce9))) (q (q (w 0x119461b434f88c2 0x12142418b1498df 0x31ce330861298e3 0x209263ac6b50c6d) (w 0xb1263bc17502da 0x1d1a63cc25d04b6 0x13c31b4c7b893a 0xcbc1958c0298fb)) (q (w 0x1c407f818e98ff 0x320e29586309903 0x21fa63ec04d18f9 0x1b540c68c858ece) (w 0x32262328714990f 0xeda645c50518d9 0x181c3084c8d8892 0x324603e82c4991f))))) (q (q (q (q (w 0x324e283850b0c31 0x208c07780eb0bb5 0x176e3fb87a70e56 0x32561d486bd0e15) (w 0x31f2285c50b0c21 0x246a64bc6c70c0e 0x10540f04c9988ca 0x301e3638c06882b)) (q (w 0x137264dc66d0e0d 0x19746394c9d80fa 0x327e29e84dc98e7 0x63a650c03f0911) (w 0x1ac5b24ca380fa 0x6c00b87fc96cb 0x1c41644ca58022 0x2d441644ca784ea))) (q (q (w 0x98c6504ca9831e 0x32ae28087469943 0x32b632e86610c21 0x2982657c69115a1) (w 0x2ef417e4cb18cfe 0x2f42a580ce9967 0x32d614d83d2819f 0x2b62542ca850aed)) (q (w 0x32de5258ad10d26 0x32e61a983570f41 0x1bac528845d0e29 0x32f64fa894b1977) (w 0x2b646594cbf93f6 0x33063498ad09967 0x27d44a58a511966 0x1c7c65f83ed13f6)))) (q (q (q (w 0x27d639082bd02fe 0xb1a659c6cf1875 0x1fb426f4cbf96fe 0x126c26d4cc38ec6) (w 0x331e59a82c4998b 0x332630382a30c2e 0x18da665c2a30589 0x181c3218c3b0a4e)) (q (w 0x184a293c2a30d9e 0x12d42c94c3b860a 0x118c6094ccd826a 0x296a667cb29086e) (w 0x4642b94cd182e6 0x3356377870899a7 0x30dc568834b1849 0x28646244cd794a2))) (q (q (w 0x33461be8cd099b3 0x2b1a66dc6eb0d89 0x206c0c74cdd9976 0x9ac07486171037) (w 0x333c3038b1d074a 0x23f44a789f913e2 0x10ec47149f986fa 0x199c34c8cbb14c2)) (q (w 0x33724fcc9f915a2 0xf6461989311382 0x2c7459b8296999f 0x1c7c4fc4cdd87b2) (w 0x11cc16349f9985e 0x2d3266fc7630f2a 0x193c667849713f2 0x1c7c4f449f987b2)))))) (q (q (q (q (q (w 0x279449e8cbb199f 0x19fc38449f993f2 0x1652670c2fd15b2 0x18c0bb4ce38aba) (w 0x1664669858f0b1a 0x32dc4c94ce58aaa 0x27e4493898f0e3e 0x136a4c7c07d13ea)) (q (w 0x4b43f685750922 0x12d40c6848b0ec6 0x163c2c6813502e2 0x27e62aa859919a6) (w 0x27e2669c011095d 0x11241da82a31282 0x18f426486910e2e 0x33940b8858d1602))) (q (q (w 0x1d7c39d817f075a 0x16642c78135031a 0xa8c4de49f98aaa 0x6343af873b076a) (w 0x2152672c451027e 0x119c6094ce78f8a 0x33ae21b8b2919d3 0x27044988cd7158d)) (q (w 0xed24e0cce5121a 0x63250cc18d1432 0x336661c872b19b2 0x1f44fa89f91381) (w 0x312c3d449c1931e 0x316c65c853d0a7e 0x29743ca87ed058e 0x125c32787610ec6)))) (q (q (q (w 0x131429e8c5a93eb 0x2c2c61e8cc90fe2 0x1f943ce847304de 0x2d946408c451872) (w 0x125c32789f5031a 0x30f24fac44f0896 0x27e6656884908e6 0x2c2e12d8cc9127d)) (q (w 0x2abc4d286890c69 0x121c63887e70e2e 0x27e458589f5090a 0x27d624b864f0892) (w 0x27b44a08cd71229 0x322c62d49f993e2 0x1f0442187ed0c22 0x1e741bb83b70f7e))) (q (q (w 0x332413a8cd910b2 0x125c32786070d9e 0x1e3a585ca190286 0xb1c1bb872d8e5a) (w 0x33641378b0b0f3a 0x125c3278cc904ea 0x2c2e3678a190286 0xb1c565cacb08fd)) (q (w 0xba41a9842f187b 0x9bc66c87cd1616 0x193c3678cc904ea 0x27e450c8143092e) (w 0x125c617838b0e3e 0xd4e4fa8a19027e 0x9ac2e68b2b1365 0x63c1628c6501d2))))) (q (q (q (q (w 0x1fa43b3879914ba 0x193c63888eb0fe2 0x300a4fcc497185e 0x136c3f284c50d9e) (w 0x1d9c55787ef188a 0x32b44248841108e 0x193c1a984e90cbe 0x27d450c8143092e)) (q (w 0x2cd430b435393f2 0x13a612d826118f2 0x27c44f68941196d 0x13a41a982a30e3e) (w 0x28621a9c64f092e 0x112448984e9827e 0x1c7c4f48c3719ae 0x27824f6c9e5127a))) (q (q (w 0x27041a989ed0546 0x15ca1a9c98f00fa 0x13a24c7c5550b32 0x10ec54944e988a2) (w 0xa8c65f86369383 0x27b632186070d9e 0x27d61638b510319 0xe8a335c66b0e21)) (q (w 0x19aa4fcc26704c6 0x1af41d346678cce 0x2c2e25a85948cd7 0x17344c94b35826a) (w 0x4ac096801c988b 0xd4e11f83529917 0x315265fc8430c21 0x4646454cd98d9e)))) (q (q (q (w 0x339638f88249917 0xe92305c6690c15 0x4d41da466997b2 0x33b654388e897b3) (w 0x10445e84cef8b9e 0xc66348831897a3 0x28ca678c3531581 0x32dc6784cf38cfa)) (q (w 0x273e1a98935139e 0x1c4a65bc77103c5 0x3372678c69308ce 0xe9266ec3d917fe) (w 0x32a67ac12b1652 0xc7c5a04cf78172 0x1bac5ff8cdd0e12 0x112461b4cdd87b2))) (q (q (w 0x33ee09f890e99f3 0x320a262c7e50989 0x19bc30847e58972 0x11441dc4c83892a) (w 0x14542574cfd827e 0x3406347863099ff 0x340e423880f0acd 0xeda682c2bb05b5)) (q (w 0x341e367844f054e 0x18c2684c2a90775 0x1a3a685c5210a3a 0x9ac1d34d0d90be) (w 0x121424184d69a1f 0x344e15983ca9a23 0xed268ac30b04f5 0x15ba68bc13f08a2))))))) (q (q (q (q (q (q (w 0x132268cc49f01fe 0x168436e4d1b8a66 0x243ae81549a3b 0x84c1a480c09a3f) (w 0x348e27b8d21842a 0x259a692c3470e25 0x19dc3834d278e3a 0x16ee35885ba9a53)) (q (w 0x1844423880f0ad9 0x125c26d4d2b8b76 0x28d2697c4bb1a5b 0xd1c15c4d318b3e) (w 0x2140d74d3380ca 0x59c55985909a6b 0x1cd639a80969a6f 0x26d269cc55d0b1d))) (q (q (w 0x19144b04d3b82a2 0x6a402b81ae9a7b 0x12ec5ed86309a7f 0x35065f9862297b7) (w 0xa5a29bc5370e31 0x14da6a1c3a71672 0xa3c31045378d7a 0x194c36d4d458cf6)) (q (w 0x2ec19e80ca9a8f 0x1dd61a587749a93 0x30226a5c6cd0b05 0x353e1e58d4d8536) (w 0x212e1be884b1689 0x35463758bff0e15 0xae260dc4971835 0xc2c6354d5380c2)))) (q (q (q (w 0x4ec0a287329aab 0x18c26abc4ed0b06 0x18da6acc58114aa 0x12442b84d5b94aa) (w 0x1c543ba8b049abb 0x2a726afc45d0e2e 0x181c3208d61892e 0x359650a85849ac7)) (q (w 0xae21a0c3410e2d 0x2f342b54d67867a 0x35ae35e87149ad3 0x202a56bc43715ad) (w 0x125c2b74d6d824e 0x35c62da85689adf 0x35ce12e825f076d 0x22a26bac1470b09))) (q (q (w 0x154c26c8d7780f2 0x35e624184850a76 0x16326bbcd770319 0x17f44ce4d7b8992) (w 0x1ee43b281889afb 0x15ca6c0c3911aff 0x16526c1c571007a 0x8d46174d858992)) (q (w 0x30ae6158188985f 0x361e07d82350b9e 0x8340e288eb1afa 0x4d4241817f02ee) (w 0x38c2408d83132a 0x17f26bec5bd0b1e 0x1c7c4d94d8984a2 0x361c0e288ea9b17))))) (q (q (q (q (w 0x120c09a80e302ee 0x16846bd4d8d9192 0x23226c7c5bd09ee 0x13226becd8f1afa) (w 0x36342ca4d9189ee 0x16644ce89951b22 0x16f46c78d7d0b3a 0x31962e68c649afb)) (q (w 0x120421d83e31409 0x1f40e3896b12aa 0x63447580e90202 0x26cc11f8d87143e) (w 0x1d9c0a3848318ca 0x35d440a8a5d103a 0x28164cc86d1090a 0x26060068981095d))) (q (q (w 0x361e47581c51211 0x1b441b880f91196 0x363e07c81889b1b 0x51c11f8d8d0311) (w 0x35d440e87670f8a 0x6226c8c6d1090a 0x8d46c34d93847e 0x1f44aa4d878452)) (q (w 0x30626cac3e3031a 0x260465083a706de 0x1f140c6807d12aa 0x20743b38d9518ae) (w 0x51c36884851aea 0x25ac6c38c570aee 0x13cc50289951b22 0x26064cc85bd0b7e)))) (q (q (q (w 0x28162d18c570ae5 0x30662ff853b09b1 0x36544aa821d00fa 0x315e241848507c6) (w 0x30626c3c53b0bfd 0x15aa60cc483090a 0x120c10e8c19030a 0x20643f6881514ba)) (q (w 0x61636884851aea 0xa1c1d3836f19f9 0x7140e389090902 0x25540c480fb11d6) (w 0x16f4502899500fa 0x364631e86da9833 0x365e241848509b6 0x365c60c80e916ad))) (q (q (w 0x28144ca8c57030a 0x1d9c3e281470b7a 0x35d440c87ed103a 0x6164ce86d1090a) (w 0x4044ca85a30ae5 0x15ac4ca4a0581d2 0x62410e85fd0b46 0x26740c2896b140a)) (q (w 0x20543b38a5d1302 0x120c2428d75103a 0x26640a386d10b7a 0x3ec2e7856e830b) (w 0x269462a89548b7b 0x121c242863d0cb2 0x232c484498190a2 0x25ac21f8371038a)))))) (q (q (q (q (q (w 0x281620286d107ca 0x1f1450289810db5 0xc8c368881d1032 0x28162df870b0e0e) (w 0x16140a88cf11211 0xc8c20282fd140a 0x24ac24287070e16 0x281636885bf1356)) (q (w 0x26044ca880d18c9 0x1b7436d85a71833 0x23245028d8a9b2f 0x25fc6be8999030a) (w 0x22a41ae8872940b 0x94412a890911d6 0x25ac4aa821d0496 0x26741f283e70bfa))) (q (q (w 0x23244cc8a050dba 0x36664bf8d7d030a 0x23242d48a051339 0x36644bf8d7d030a) (w 0x1b442428d74830b 0x35f62d48aac940b 0x1c5a6ccca950721 0xd3410c4d9b8d26)) (q (w 0x1694521434d8e2e 0x285443a86d49487 0x1cfc53f8a129b3b 0x120c080856b1022) (w 0x36866ba89989b3f 0x192c3084da38b2e 0x120c33686771342 0x1a4c3884da5890e)))) (q (q (q (w 0x101419182fd1b4f 0x26ac495870b0e0e 0x36ae4d98da98b7e 0x26ba6d6c5530bfd) (w 0x121451c4daf8e3a 0x26bc38e8daa9473 0x366c6704185830a 0x36ae37589ab1256)) (q (w 0x36c61f082890755 0x28d2631cc631039 0x26726d9c5550b36 0x1c744d94db58e42) (w 0x2960528a249b6f 0x36e6128824b039d 0x161e2428c630b0d 0x101438e8a4b1365))) (q (q (w 0x318e128824b03a2 0x17fc2a685470021 0x36d46318dbb9356 0x151c00d4dbd830a) (w 0x12044d585ff0a9a 0x6146da8c631b7a 0x36f6348871698c7 0x36fe00d80110901)) (q (w 0x41c1c84dc18a8e 0x121432884da9b87 0x7044754dc58906 0x121c2428c549b8f) (w 0x37062a68dc098ab 0x35d230ec61d0aed 0x165c4cc864b1b3a 0x292a6cec6cb090a))))) (q (q (q (q (w 0x36aa6e4c1d1080a 0x37240e48ce108ce 0x7264d5892b0dd6 0x722476c8ed1039) (w 0x7266db8185153e 0x15ca6d5cdc71211 0x1f0c4ca8aed1b46 0x89c09f8cfd1436)) (q (w 0x12140e0890908a2 0x368e1b880e501c2 0x26546e3c5970ae5 0x203c6ba856b1332) (w 0xe443d987b9142a 0x368c475841f01f2 0x3940708483090a 0x25ac390899d06e2))) (q (q (w 0x318c46486cb0392 0x34a44d041c992fe 0x19f43834c639b3a 0x74c1238dba9b3b) (w 0x61461b840b03aa 0x36d40e484811b6e 0xbd417c8c248393 0x26ac49581d3039e)) (q (w 0x2b9467881d4839f 0x1bac0e7870b080a 0x161a0e7c9ab1256 0x2b9a2c3c1510bc2) (w 0x26826d1c4870906 0x20344228da30ca6 0x36ee31e84830ace 0x284c6e4c4111495)))) (q (q (q (w 0x4042b588110e7e 0x1bac6784dcb8906 0x73e0c281ce9b9b 0xe4c6e7c73f1091) (w 0x374e51381889ba3 0x16126eac5990b1d 0xf941d24dd39ba6 0x8bc11d8daa9baf)) (q (w 0x161e36885869b57 0x168c4648b991329 0xe426ecc4850b52 0x2b626edc86b0f66) (w 0x1b6a6eec96b1b9a 0x373456c896b1b76 0x36ee2e789ab1256 0x377e124808b0349))) (q (q (w 0x203432b8b111341 0x1b6c6dd898112aa 0x169c4ce89950b9e 0x70447586d10b52) (w 0x6a41078c369b77 0x36ee07180e11b76 0xf9421f83231465 0x36ee20281c11b76)) (q (w 0x232c3e18aed1471 0x74421d896b06e2 0x10143688dbb1212 0x38c2d08d389b77) (w 0x36ee5258dbb1332 0x378607180e50b1d 0x378e21d8dcb12d5 0x16f42e78cb71021))))))))) (q (q (q (q (q (q (q (q (w 0x36ac6f188eb01f6 0x16742cc899d132a 0x10440d884831bc2 0x10ec5cc88ea8b7b) (w 0x207439f8a1312d6 0x2e662088485140a 0x377265bcdd90ae5 0x24ac3b38d9301f2)) (q (w 0x35d440e81471356 0x23ac0e88cb7133a 0x26543688405090a 0x161c4ce4cb79732) (w 0x15cc22882270b46 0x265465b81c11212 0x6c42de89991732 0x36ec46480e501c2))) (q (q (w 0x6144bf81cf1496 0x2672070c1c9135e 0x1b72072c9b30e3e 0x38407241cf8b4e) (w 0x1b3c3248c5481c3 0x161e11f8d9481cb 0x294a2dec40b0e29 0x16f2529c9ab1256)) (q (w 0x18f436c440d881a 0x2e661f38d468b7b 0x39432089551342 0x36563448630996f) (w 0x304a6d5c9ab1b81 0x7446ddc2f50816 0x36ac3008ab704a2 0x3840c285a91256)))) (q (q (q (w 0x36820c2c1c9135e 0x2a8c4b541d18b3a 0x74624281d09b43 0x16744cc814718ad) (w 0x36ae36c89ae98af 0x4045264dc18392 0x168c4cc8995140a 0x26926ecc4830b3a)) (q (w 0x112438986890c62 0x1f1c42883b90dc2 0x207440a88190f8a 0x35d431e8487090a) (w 0x377624286d1028e 0x3a4080898f1329 0x368c1398dd09bc3 0x378e32c89549ba3))) (q (q (w 0x378432989a11ba2 0x370431e8ddd1332 0x25fc4b583711bb2 0x26bc07081851192) (w 0x1fbc26d4dc18392 0x214c3f78b149bb3 0x26943678c551bbb 0x12145d683e312aa)) (q (w 0x35d26f0c63d0906 0x12146f2c85315da 0x31546f14de78da2 0x26643688de7134a) (w 0x31c26f0c63d1bc2 0x26643688d75142e 0x1b64551859d12aa 0x315a6f0c4851bc2))))) (q (q (q (q (w 0x207440c87670fda 0x1b4436c86db03a2 0x26946f28c5483a3 0x74431e865712aa) (w 0x1b620e8c4850da2 0x379e2ce8c578ca6 0x37844d081d11332 0x3840c288c91b82)) (q (w 0x3864bf81c9135e 0x24240c2c24d0c01 0x1f144548d170aa6 0xa8c4f6885506ba) (w 0x268431e848518aa 0x1f432989a50393 0x163a0e8c97f0b3a 0x2032031c58d00c6))) (q (q (w 0x30626e0cc651302 0x15540314c198b32 0x30646e089951bc3 0x3844bf81d1133a) (w 0x17f20e8cde31366 0x156c6e0899d1b72 0x26542d0801300c6 0x23242d08de11366)) (q (w 0x746070897f03a2 0x38460cc5991bc1 0x26741a988c89b73 0xd4e2bd859d0b42) (w 0x25ac1b881011ba1 0x26842d083531192 0x3706202870886a7 0x37040e9843b0e19)))) (q (q (q (w 0x25ac33686bb0ab6 0xd4c6d1861100c6 0x4c24384831342 0x210c32989550c7a) (w 0x18f44aa8c55109a 0x36e44ca89a50cb2 0x746070897f03a2 0x16844b58dcb1191)) (q (w 0x3921a9c6d91546 0x232403e864902fa 0xd4c4aa86d90b42 0x30644ca8483090a) (w 0x2a8c57e896a86a7 0x3944aa88110e7e 0x23246328807155e 0x1b642ce85a1133a))) (q (q (w 0x30644ca83531366 0x7460e880e112fe 0x26921a9c6770c41 0x1b3c4d241d183a2) (w 0x17f20e8c97f03a2 0x83c2fe4c55848e 0x4042b5420f8e2a 0x17ac2b34da38906)) (q (w 0x1fbc4078aff09ae 0x193c4208847142a 0x121c241848515f2 0x370632c86da9b73) (w 0x3944aa8dd187c6 0x368c4b5881910a2 0x2654502881514ba 0x37862d488c90b46)))))) (q (q (q (q (q (w 0x26726f1c6570db5 0xe6c3104de99bc2 0x37b629d85f89bd7 0x6326f7c69f0bf1) (w 0x9346bb4df180f2 0x20743b385fd043a 0x1b4424281471aea 0x35dc55688c89aef)) (q (w 0x9446dd81cc9aef 0x35e42fc4dbb9256 0x23246ba88190fda 0x12146bb85fd1b76) (w 0x37a44ce86d10026 0x7440708999134a 0xc5c5294d7792fe 0x92406680d1081a))) (q (q (w 0x242446488a90172 0x281429d854300ce 0x2bb426b84db1472 0x192407288530fde) (w 0x3363688483090a 0x22a41b680b91715 0x926041853b0a86 0x2f6c3758d971365)) (q (w 0x364426b87e7155e 0x242446483e70492 0x120c2428a39140a 0x1aa2124c6d1090e) (w 0x150c34488a906da 0x121426b86310a76 0x63218bc4870906 0xf9c464823f028e)))) (q (q (q (w 0x1a2431d829b05be 0x22a41b680810d52 0x121429d84d50a86 0xc5c40e8767090e) (w 0x20643f688511302 0x362a206c6d10492 0x232226ac6ab0cee 0xdb44548079196e)) (q (w 0x25ac2c38a709473 0x152c00b8d931b1a 0x51c03c88a90aa2 0x28e426a8cb71192) (w 0x268420684d900ce 0x21444c083170c82 0x20643e287670fda 0x3344aa8249103a))) (q (q (w 0x38424189ab090a 0x25fc0e889990da2 0xe42066cd77134a 0x16fc0e941d186e2) (w 0x47c2b942498dde 0x1c2a18bc5550b36 0x1c844d7440d8d76 0xe9416983a889ab)) (q (w 0x10146d481d285a7 0x38400982490e16 0x292c6d38ae481c3 0x3844d5892b0dd6) (w 0x265463185f881c3 0x35e4543896b1b46 0x1fb440a8a5d0dd6 0x1b2c2428d751032))))) (q (q (q (q (w 0x2a1c6cf896a8493 0x1aec03144d98dd6 0x16fe0f5870a8b0f 0x3344d780e11b6d) (w 0x1c7412489b2819b 0x26ca070c5971332 0x3844ca871d09b2 0x1bac63140e192fe)) (q (w 0x1c1a124c71d1366 0x26cc42286eb1b4a 0x3ec2b5871d101a 0x3844758249132a) (w 0x17fa070c97f0906 0x3444484853b0496 0x21f450a87ef1476 0x1b2c24286d510ea))) (q (q (w 0x384464859f1332 0x29246db40e192fe 0x38432589a10493 0x22a412a860281c3) (w 0x1f403d853b1192 0xaea26ccdc51a22 0x180e17082dd06c6 0x1b5251cc64d0da9)) (q (w 0x15642b94a538d96 0x217438e867494e3 0x9ea271c4e30f02 0x184418584e309b2) (w 0x21f442187ef0c2e 0x26843258a5310ee 0x121c24180050492 0x161c580e112fe)))) (q (q (q (w 0x335226cc0171b7d 0x1b2c51c44e38cee 0x13664d584d89473 0x69a4d5c2330311) (w 0x21dc36a4b8b80ce 0x192c5f489a097b7 0x104437d89b318c7 0x21dc1c886e10daa)) (q (w 0x201c52e873f10d6 0x120c074856b1022 0x25ac1b886cb090e 0x9440f846fb932a) (w 0x40408388c911d6 0x1b543758c62996f 0x32dc2b58a5d10ee 0x25ac36580cd0906))) (q (q (w 0x25fc00286fb132a 0x318e6cc856a8df7 0x36244754cb78906 0x32dc08081071192) (w 0xdc407086fb0822 0x2654002896b12fe 0x1bc42e040059b6e 0x32de5a783908df7)) (q (w 0x33466ac5570df5 0x15342fc4005800a 0x1451184d91aef 0x14c438b400581c2) (w 0x13661f286dc81c3 0x26926bcc6590dbd 0x146d54d8b81ca 0x194c03e81c89b1b))))))) (q (q (q (q (q (q (w 0x255446486d90d9e 0x2be20e4c3e307ca 0x26844aa80e51562 0x25ac6c686530cb2) (w 0x269424384830392 0x1b744bf8005135e 0x18a072c005135e 0x1fac3eb41c98ab6)) (q (w 0x26646f089a48fd7 0x26bc072897f0b3a 0xf9c68e4005800a 0x3636210838e81cb) (w 0x210c57c84d912d5 0x121c4bf8d8b109a 0x194c4d0865912aa 0x362a6cbc6d90906))) (q (q (w 0x31946ccc807155e 0x26742d389951b3f 0x36964bf8d97000a 0x26846d28a491365) (w 0x1b6c1f2896b1b72 0x16844cc85a7132a 0x25fc6cb8005133a 0x1fbc2f58d109b4b)) (q (w 0x206442989fd1622 0x362c4d289a1101a 0x369431e86531302 0x169c4ca8005133a) (w 0x365c2d089990da2 0xf9c36d4d1192fe 0x25546d2c6591b2f 0x2840694d119a22)))) (q (q (q (w 0x28246094da98aa2 0x22a4584836d05b6 0x2424033807911d6 0x33f40c680e901f2) (w 0xa6c224823f1b26 0x25ac1b88b5b0772 0x33449584851546 0x20743b387c5028e)) (q (w 0x1b4450288191302 0x144ce8d111192 0x1f439b40cd92fe 0x20743b380cd12aa) (w 0x23244bf8a05028e 0x336002899d1a22 0x29ba39bcb490315 0x367c4d948a98876))) (q (q (w 0x23ac06689cf1152 0x26744bf8483185e 0x3444464807d000a 0x25ac6cc8da29303) (w 0x266458089951302 0x25fc68888c9019a 0x18f40be8d8a9303 0x120c242807d1302)) (q (w 0x260668888c912fe 0x2c2632c8da31b41 0x19640668b011331 0x26ca066c98112aa) (w 0x25ac50984211b96 0x2c24408873f1ba2 0x26044aa80cd132a 0x3364bf8d111192))))) (q (q (q (q (w 0x3344d780051b69 0x1aac29886a4800b 0x25fe34a86a4819b 0x1aa24c0c2bd0cb5) (w 0x156c2c74b098d22 0x34461c283ce96b7 0x121436a8be70b09 0x35ac52d4d8b8d92)) (q (w 0xf7c6a34d6b88ca 0x1412489af1b33 0xa6c52c89088493 0x18426cfc5e1026a) (w 0x36ae3758da19936 0x73c4ca8c651366 0x210440384870906 0x36de1c687c69b6b))) (q (q (w 0x15fc2c28d9f0c6d 0x12146da8a15155e 0x19043668005090e 0x268439089af134a) (w 0xf7c26a4d9f8492 0x367e0028d9f09ab 0x26ba26ac4d50009 0x266426a87211a3a)) (q (w 0x16a436f44d59b3e 0x135443d899c9b3f 0x268226ac00507be 0x13544d782490c96) (w 0x36e61ae82c89b6b 0x26926d7c4d51b5d 0x36ee26a89af0d8e 0x36aa5edc84317b5)))) (q (q (q (w 0x120c36a88771086 0x26bc12489a1090e 0x36bc4d98dbb09aa 0x4941d342499b6a) (w 0x16402d8d3689ab 0x36ae1ef86dc9a6f 0x304a6d7c36f0721 0x1bac383867f08ba)) (q (w 0x36ee1ef81ce9b6b 0xe9a6dfc35d08fd 0x39a6e2c2890222 0xf4a073c55f038e) (w 0xf541d241c788ca 0xf541448adc8abf 0x37860808a1e9b97 0xc6627785470631))) (q (q (w 0x70a6f4ca2d0775 0x2c1459481c388be 0xd961b5836505fa 0x37ce08881210ffd) (w 0xeec22580d50f75 0xe8a6fac3b71a0e 0x136a6fbc28906fe 0x37e660484bb057e)) (q (w 0xa526fdc5a30db1 0x188430f831b007e 0x19dc53787070d72 0x18dc19a82aa8637) (w 0x186c5a04dfd8c62 0x2d343758bff0e12 0x1c2611f8acc8c37 0x2b3607a81090e65)))))) (q (q (q (q (q (w 0x4400b801b1075 0x156c55a48d991b2 0x37fe35d8714956b 0xee2700c45d16d5) (w 0x1cec0a386d1145a 0x100417e4e03942a 0x1c2c38383231c0b 0x363e10f8d8e9c0f)) (q (w 0x347a442c8850721 0xe5c1b88375005a 0x164a68fc5650722 0x9f2704c1670b3e) (w 0x1cc43be815318ba 0x161262ec7a10f3a 0x1f1450a83bb00a2 0x382e0a9887f10ea))) (q (q (w 0x363612d825f1b19 0x38363e18aed0b05 0x383e3688a3102a2 0x1b52708c7a90dd1) (w 0x24da709c189190a 0x29542c04e15975a 0x1f4270bc4bb1812 0x2b6459b83a501be)) (q (w 0x2d1442583cb0566 0xf641be894304b2 0x11741408cdc9c33 0x250c2318ad90746) (w 0x386e1ec837d04b2 0xe8c70d828f08b9 0x250c12c846315b2 0x186a70dc3d906fa)))) (q (q (q (w 0x33741ec894304b2 0x386c70c894304b2 0x38661ec86dc8c37 0x24da70dc31505ad) (w 0xf646e04e1d8e3e 0x385638f8e149c3f 0x12ec5dccbb90c6d 0x18f4499893f0d9a)) (q (w 0x98412e8b4d175a 0x186c4a68e1d07b2 0x2d4463c4e21826a 0x1f425d8a0e96a3) (w 0x1f45a8818e941f 0x247436d863d16a3 0x2e3411980e91c3e 0x250c12c8b2911c2))) (q (q (w 0xf641be88170c36 0x2d4270fce21168a 0x302a5a8c63d01d2 0xbf418987d1063a) (w 0x238444f845b022a 0x89c119823d11fe 0x1f464a18259043a 0x1b6c1668b511239)) (q (w 0x2cdc1d183cf0fa2 0x205c1be8e1f074a 0xb367108b4507b2 0xf6436e85a91c39) (w 0xb3445f861b129a 0x1b3425d8636859b 0x164230dc26104ba 0x4b42eb459182ce))))) (q (q (q (q (w 0x1f460ba8a768baf 0x252244fc2231c25 0x125c30b4a778e3a 0x2d46130825b166f) (w 0x2b42605cc85031d 0x9540684c858d12 0x1dc0c74e1f8aa6 0x1c7465d894c9c43)) (q (w 0xb344a4894304b2 0x30dc1a58e06859b 0x9643758e2395a2 0x10cc4d34e259286) (w 0x38a62a986009c4f 0x51c1dd4e2b84aa 0x302425d8de49c5b 0x186c49f4de58d9e))) (q (q (w 0x38c615e83ec9c5f 0x3472719c721126d 0x1c7c4a64e3587ca 0x1b3c49f4e379c4a) (w 0x18da71cc2cd124a 0x1cec55783bb199a 0x3336130825f04ba 0x18f4666878f1921)) (q (w 0x9742ce893f0db2 0x38e4166892504b6 0xf9445f83e3123a 0x333634487169923) (w 0x38944a68c911c39 0x387628a84ac9923 0x32447128e151299 0x21ec71688be9923)))) (q (q (q (w 0xb34492825f04ba 0x385664889331c72 0x1b6c71dc63d1c5d 0x24cc70a87c110a2) (w 0x12ec49f4e159922 0xeec3e18aed1aea 0x24cc1f288bf028e 0x249471c8e151922)) (q (w 0xb3612f825d059a 0x18f463cc07d18f1 0x224644887909923 0x38b270ac3e5039d) (w 0x24da71cc25f04ba 0x18ea166c2cd1c6e 0x1c5434486bb1616 0x2c2e130825d0e2e))) (q (q (w 0x38944a682cd14ed 0x38de118818e859b 0x38f60b180830349 0xb344908a8d1b19) (w 0x38fe324893e9b1b 0x1c7c49b8c911bf5 0x1c744a483dd123a 0x32466c68791125e)) (q (w 0x9746488e2d1249 0x32466c687bf04be 0x2adc36c869d0e2d 0x1c7449b89490b4a) (w 0x38ec36c4e2d8e3e 0x22fc716892e9c77 0x23fc6b984491922 0x1efc49283bb02a2)))))))) (q (q (q (q (q (q (q (w 0x38b612f825d1b1a 0x22fc71683df14ed 0x21347174c919922 0x324436d4d8d9b1a) (w 0x363431e871d1292 0x36362d486d89923 0x2d42716c71f126e 0x24fc6048e2f9562)) (q (w 0x18f412e86531276 0x29dc6488e2d1c83 0x390672086da9c5b 0x1964721c3dd0db5) (w 0x203c37c85689c8b 0x2cec3d987b910d6 0x2484080826104be 0x324471688bf059a))) (q (q (w 0x2534694893a8df3 0x2aa462f4c918dc2 0x210c1c7841117d2 0x1b5443f88770e7e) (w 0x1be44a6825b04be 0x3242716c2cd1242 0x1b8437c8e2d0c96 0x3246130825f10d6)) (q (w 0x6a2716c4111551 0x32444a44e478b56 0x2fa4325893a9923 0xe3c36a84110dd6) (w 0x97c64887b310ea 0x248437c894d04b6 0x24ea648c949059a 0x11ac1c74e4996a2)))) (q (q (q (w 0x1e6439f8d73187e 0x38bc30d4d738f8a 0x18f432b893f1276 0x21ea30dc3dd0db6) (w 0x29fc1c74e2f87be 0x248412d825f1c97 0x305c5714e4d859a 0x1bac72687b30e76)) (q (w 0x2534166892104ba 0x37345724c178df2 0x238647088ff0e16 0x1bac0c48af70282) (w 0x2cec3dc8765101e 0xf7c45f8101047e 0xb34490894304b2 0x253460b89251c82))) (q (q (w 0xb02720cc910df2 0x1d9403e818f08fa 0x2cec3db87b90f2a 0x24dc71788bf0202) (w 0x249430d891d1c82 0x96c12e8c91182e 0x24ba160c2cd1242 0x392a30dc2c11bf6)) (q (w 0x38e43df8a8d0dd6 0xb34490825b04be 0x238260bc6f9129a 0x6340c7814101f2) (w 0x24844a182590eca 0x2534375807d059a 0x38fc63c48e18df2 0xf7448e88e10f2e))))) (q (q (q (q (w 0x22fc11f8c17124a 0xb0449786db088e 0x15da30dc61b126e 0x1c3638687978d76) (w 0x24ba470c0e9172d 0x186a5cbc2c11b76 0x2dfc6044c178ca6 0x305c49d893f18f2)) (q (w 0x22fc30d863d04ba 0x12443864b97972e 0x185c07484110cda 0x210c1c9838f18be) (w 0x302442a884d0e7e 0x97432b893b127e 0x2484130825b04be 0x2534160892f059a))) (q (q (w 0x1c3630d863d0df2 0x317e3098e2d071d 0x2e5e3868b971239 0x35ca648c3e7039d) (w 0xb34490825b04be 0x186c5cb89250c7a 0x38ea386c70d123a 0x2154160892f0b4e)) (q (w 0x210c62f470d8e1a 0x22fc71c87bf151a 0x98412d825f0e1a 0x2e5c49282cd1242) (w 0x186c31e86f9129a 0x186c60b893a8c37 0x1c362d28aac8c37 0xb044978721126e)))) (q (q (q (w 0x54447f861b1292 0x22fc12f825d0776 0x1694206857291ff 0xe3c07484111c66) (w 0x23fc3df8a8d14d6 0xb04497825b04be 0x186c4a486f9129a 0xb0645f82cd1242)) (q (w 0x9664a182591b69 0xb0449286f9129a 0x38e412c89248583 0x10441c787b30e76) (w 0x253412d825f1496 0xb0416689210df2 0xb0635c871084b3 0x96612c86cd127d))) (q (q (w 0x2c2a206c64f16a1 0x24fc3678ae30892 0x2abc3b28189026a 0x24943d987b90e76) (w 0xf740808b3b047e 0x24dc07286db117e 0x248412e86591726 0x39612c8933059a)) (q (w 0x24dc45f810114d1 0x964499859d0b42 0x392230dc2cd1242 0x186c36c863d0ca6) (w 0x1edc3dc88450eca 0x30fa30dc0e5123a 0x1f143cc8ae308d6 0x24fc20686cf1092)))))) (q (q (q (q (q (w 0x18f432989251276 0x168468e86d907be 0x186c1c78b3b117e 0x24cc12d825f04ba) (w 0x2484072891d04b2 0x1b3c49240e5859a 0x22fc26783df0c6e 0x21141628c790c2e)) (q (w 0x1ecc3db8aaf0f2a 0x976130825b04ba 0x9741c980e90ae5 0x18f4329893b127e) (w 0x96c12f8c331602 0x16642aa82cd1242 0x96449980e5125e 0x247432c8b0084b7))) (q (q (w 0x24cc072892f04b6 0xfc25640e584b2 0x19f42a686aa84b3 0x9762aa8dc684b7) (w 0x253212fc69316d5 0x39453b42619c4a 0x92446440e584c2 0x98624387b08493)) (q (w 0x1822166c4870f5d 0xf64425440d890e 0x1826502824888d7 0x92230dc5551ba9) (w 0x4946f946f99b46 0x1ec61ea89ac8f5f 0x325a425c63f180d 0x31c412448bf8c7e)))) (q (q (q (w 0x23fe36486d49193 0x38f248ec3e11b89 0x1b44465492187b6 0x21ce11188729197) (w 0x35d2492c6eb128d 0x13e418c492f8da2 0x13e63278c5a8633 0x3592499c3d91aa1)) (q (w 0x1b4470549378d9a 0x24fe3218cc89277 0x24724a1c6d11bd1 0x190c659491d8702) (w 0x25262e88c7a928f 0xc6a4a6c5031955 0x19344f0431b8ca6 0x172c27649ad8c8e))) (q (q (w 0x181c5734a058b86 0x39407b8c5894d3 0x325435d861c94ef 0x4ac21d870b0e1e) (w 0x1aec62985768c3b 0x10ec5438c950e1e 0x194469e4ae78256 0x2b4e03e8ad29617)) (q (w 0x1b5259dcdb70ad5 0x31f43dd495792ae 0xe3c19683f101aa 0x2b8c1dd82c30726) (w 0xdc43e287990e7e 0xfc607282a30d9e 0xfc41618303071d 0xa8c1b887990e7e))))) (q (q (q (q (w 0xce439682c287e3 0xa8c367864318fe 0x354398472d928e 0x185c1dd802b18fa) (w 0x2a34421873b0726 0x141b887910f1e 0x9cc3678607075a 0x1eee07282a30c86)) (q (w 0x1cfc1f880210725 0xfc61d6800506e2 0x142463686e30f91 0x212430b8613133e) (w 0x1eec16282c307e2 0x143d0873d10ae 0xa8c3218527075a 0xdc439686070d9e))) (q (q (w 0x3944a3865f04e6 0x1eee37387c88e5b 0x142463586e50f91 0x184c182872d0f76) (w 0x141f888490c2e 0x251c32f8527075a 0xa8c32182c50586 0xe4a284c6070d9e)) (q (w 0x2b7c2b347bb84f2 0x3412381d48f93 0x2e2414b81f503ee 0x2b7e3768a86933f) (w 0x30225a8c60b0d89 0x37e430b4b89977e 0x203455787ed108a 0x2e5e3038b11100e)))) (q (q (q (w 0x250a603c5150e1d 0x28124a1c73b142a 0x394588856b159a 0x30fe09d8584982f) (w 0x185a62cc6cd0976 0x17f262dc3931b9e 0x28a40c44c5f8b5e 0xcb459286329453)) (q (w 0x1b344f7432d865e 0x12ec318432f8d92 0x62a638c607164b 0x27946524c79828e) (w 0x24f44f28e2298f7 0x167c71549e58dd6 0x329602382aa992f 0x23744c98c1d1235))) (q (q (w 0x1ad41c94cab92fa 0x4ec2608ad49967 0x2b560728d4b0afe 0x33263d288290bcd) (w 0x34f636684bb0b09 0x1b446048ce70775 0x35ce2ad85949aa3 0xeea6bac5c50acd)) (q (w 0x42a6d1c14d06f2 0x36d607287250eae 0x12dc57f851f09b9 0x3716180827e9b6f) (w 0x6a269ac1211a69 0x23fa6e3c15b0222 0x26d64da8be797ce 0x26126eac4af0aed))))))) (q (q (q (q (q (q (w 0x27426f4c6c90d96 0x37a66f489910da2 0xb5a6f9c60713ad 0x8e446f4df9856a) (w 0x8b444d4239913a 0x36d2116c239044a 0x8e60a3814d02a6 0x15c2705c54d0bfd)) (q (w 0xdf42af4e238b2e 0xd241908e048abf 0x85419b81ef03e2 0x15c02d8592866f) (w 0x28461b98a109c0b 0x632712c6bf0aed 0x38e60a08e33844e 0x2eba057c0e5015d))) (q (q (w 0x3944434baf81ca 0x30d60728c34910f 0x22392c0e50e49 0x394394400981ca) (w 0x1cce07287328e53 0x1cc2395c0e50e55 0x3943d0473181ca 0x2aae0728aaa8f43)) (q (w 0x1e723d1c0e50f45 0x39439e479d81ca 0xbbe07282ee8e7b 0x32e2539c0e514e5) (w 0x3942ed4cb981ca 0x30e60728c388bb7 0x37d26abc0e51aad 0x39468f4df581ca)))) (q (q (q (w 0x221607288849a3f 0x3172566c0e51599 0x14ec35540e581ca 0x166c4e84c5d86a2) (w 0x169c4674e3b91b6 0xb7a71dce3b0b32 0x233271ec083056e 0x26c271fc9b70b42)) (q (w 0x264a720c10f0236 0x1e82724c8dd07b6 0x38ec71f4e4b8e62 0x2b342764e3f8da6) (w 0xdc0ea81f49c9b 0x1dfa01dc00d0076 0xaaa0eac27d0e62 0x3842155c79d0f0e))) (q (q (w 0x29743e385690b6e 0x393e3038d609c23 0x28a636881471451 0x6c00880171079) (w 0x1ccc27649db93b6 0x394e2258cb89ca3 0x14f472ac4b709ad 0x396613983929caf)) (q (w 0x396e16f803305b1 0x23ba72ec6bd0e0d 0x7da72fc10101f2 0x1842192c3250646) (w 0xf5c40b4bc39786 0x59470281a69cc3 0xe4401481d49c0b 0x14bc2644e63871e))))) (q (q (q (q (w 0x12f456682cc9ccb 0x1ca43ad4e678976 0xbc417c843e8eb7 0x39ae1ea8b1c9cd3) (w 0x1fda736c0d51b69 0x2bca737c5df0bba 0x2bce1e889970566 0x39c609083d71015)) (q (w 0x17ea739c45d0e31 0x107c6e14e758a26 0x39de2498e509b87 0x2e9c2b3810501e6) (w 0x175a73cc4bd096e 0x51c1dc4e7b87aa 0xb2273ec3710da2 0x5441df4e7f84e6))) (q (q (w 0x6b406f81ae9d03 0x3a161518ae29d07 0x62a743c1010315 0x1ad45924e898ece) (w 0x3a3615182c69d17 0x354e1e58d530799 0x29ca747c123035d 0xf42564e918b6a)) (q (w 0x3a5608d81a49d27 0x1fda5e3c061178d 0x1cac6da85c70ba6 0x21d450a892e9d2f) (w 0x388e2aa8e229d33 0x29ca74dcab30b1d 0xc343094e9d889e 0x4742224e9f860e)))) (q (q (q (w 0x30d2750c3a3074e 0x29a2751c37306ea 0x31d41db4ea5892e 0x3a9e3e28aaf18eb) (w 0x3aa60b98ab30b29 0x27f2755c1610b25 0x1942644ead942a 0x3ac63248b969d5f)) (q (w 0x1e2a759ca151a79 0x3ade6fe8eb58e62 0x30c275cc26b072d 0x2ccc26b4ebb8202) (w 0xec14b4ebd8c22 0x3b0652b838e9d7f 0x1322761c273071d 0x9cc760405f80be))) (q (q (w 0x39f2762c3711d83 0x34543084ec78892 0x125c6184d158c2e 0x9ea765c1011d93) (w 0x125c6ba4ecd8efe 0x3b4661a86369d9f 0x3b4e13783570591 0x185a400c8010a89)) (q (w 0x212a76ac275093e 0x1eaa76bc2a50986 0xd7c039806d0e52 0x3b6e03e84de9db3) (w 0x3b763ce82a10e55 0x3b7e09d81450e65 0x29ca770c3d51405 0x125426b4ee38b96)))))) (q (q (q (q (q (w 0x3b9e024892e9dcb 0x6ea774c0510e65 0x1ec26e41bb87ee 0x3a560448e9487ef) (w 0x17840a88a2d1195 0x3bb60a9872a9dd7 0x18ca777c44b0f39 0xb5a19cc3310672)) (q (w 0x9ac16b4ef18112 0xfc41624ef38536 0x1caa1f8c2730c0e 0x5140c54ef58212) (w 0x1441634ef780d6 0x15fc0278e6c9df3 0x21d450a86c9136a 0x384a77dc24911fe))) (q (q (w 0x3bf636482270282 0x3b7c39984c30b09 0x1741a282b89dff 0x71c2328f018432) (w 0x2a7c4f84f03848e 0x142c2b34f0591ee 0x71c46f450b893a 0x1d144354f0791d2)) (q (w 0x21aa176c66305da 0x91c62f47458b6e 0x3c2e38e89f09e13 0x1762786c24d1b59) (w 0x1762787c7a71046 0x15fc76f8d71104e 0x120c43a8a150b0a 0x29742b4856b0a0e)))) (q (q (q (w 0x139c2ec4f1190ee 0x3c5676488769e27 0x1c742ec4f1791fe 0x23f278dc81f1e33) (w 0x1f46974f1d98de 0x34be47f887d0fde 0x1ccc2c2806b1df1 0x10bc23f4ef99dbe)) (q (w 0xb1c15882e90662 0xba60c081831da6 0xb1c484829b038d 0xdf409a81830282) (w 0x21fc3cc80051b16 0xba42c1433191fe 0x1f343c285c50b6a 0x12dc395872909da))) (q (q (w 0x25346568b15097a 0x3be427c84971622 0x1f741c586c90662 0x210c52e887f0f32) (w 0x1fbc43a8a1510ee 0x3fc07d88ff10fa 0x119438b42e981de 0xbb633082ec8663)) (q (w 0x12dc39988050a89 0x125c4a68b15097a 0x21f43f7887709f2 0xd7407780ff11fe) (w 0x21f43f788c905d2 0x16d42ed42e991fe 0x2c4425e894d195a 0x210c52e84f9092e))))) (q (q (q (q (w 0x3fc43e87ef10ee 0x34bc174442f8a4a 0x13b2174c7211e2e 0x349a3e6c7331d9e) (w 0x3c5c07d88e5153e 0x197c72842e985d2 0x232615189471b46 0x10bc4a68cad0f99)) (q (w 0x210c52e84f9092e 0x149443e87ef10ee 0xb1a3e6c0ef01fe 0xa8403583b508e2) (w 0x3c5c3e6847196ca 0x21fc3cc87670f8a 0x51c2c1892f0c12 0x1b2447f8875142a))) (q (q (w 0x2d9654f89668f9b 0x2c442da84ed1292 0x24bc29286090e66 0x3fc36481470b06) (w 0x2ed407d88e501de 0x297443a8a1512c6 0xba43e688ff10ee 0x63423a83b48c13)) (q (w 0x24bc3048ee700a2 0x1d9c50a82e9028e 0x23fc43f88750f8a 0xb2419582b085d3) (w 0x14943cf432b858a 0x35c42ec8f11103e 0x29742b4856b0a0e 0x3b7c502460990ee)))) (q (q (q (w 0x1b242f785df1c26 0x23fc43b8a5d0ad2 0x1ccc035818a9a5f 0x1441624da39dbe) (w 0x51403585851e23 0x9fc172837a9e3f 0x16dc195886b1e43 0x12dc6ab87850efe)) (q (w 0x1ca439882cd00fa 0x51409d81471dbe 0x141c50a857f090a 0x262445488e89aaf) (w 0x3c9623e82c89e47 0x3c9e012802d1902 0x51c00482ed1aad 0x15fc24281450276))) (q (q (w 0xdf40e34d57942a 0x355a794c9931236 0x15a42b584bb1e4e 0x21fc3cc87670716) (w 0x1b242bf887714ba 0x26d447f8875142a 0xb1c17182b09e57 0xac61958dc504fe)) (q (w 0xb8c183845908fd 0xb966e2827f05ca 0x3c8c1be8a9f1e0d 0x116438e8f2888b3) (w 0x1dfc17282c50536 0x60c39487310f9e 0x3cac07d80ff0302 0x1e643ee82e90716)))))))))) (q (q (q (q (w 0x4ec0a3813510fe 0x12144da8141028a 0x21d450a86c90afe 0x12ec6ab445991fe) (w 0x13b26abca150afe 0x241768c9d0a3e 0x4ec0a384831dbe 0xb47924f238afa)) (q (w 0x3c8c64080250f32 0x15ac6b88ef70a0e 0xe2c43a887d0fde 0x15a443f87670d92) (w 0x116447f887714ba 0x320623e8c809def 0x1d9c77b807d0315 0x3c6277bc8ff10fe))) (q (q (w 0x207c39580fb1cde 0x21d400482ed0e4a 0x51407f80ef0d92 0x23fc2da838b028e) (w 0x13842e585e69e33 0x50422c85b51e32 0x3fc07787291052 0x151278cc1451dee)) (q (w 0x327417282c906ba 0x5047918e6f09ce 0x200c3e7872b0afa 0x1cc43bf800905da) (w 0xe2c0a381450e52 0x20a40a085e685cb 0x139439081450e52 0x3c642b382e509c2)))) (q (q (q (w 0x1f7443a82e90d92 0x21dc52e887f0f32 0x116447f887d0fde 0x60c0c080ef01fe) (w 0x3c0c4ce41819dee 0x60e002837d1212 0x60c63288a91365 0x5040c089a111d6)) (q (w 0x21dc52e82e9026a 0x60677b80fb11fe 0x3be43998dc51e3d 0x1ba443541838f02) (w 0x1e062e884ec85cb 0x1cc43c2877f0561 0x12ec25e87cf8e52 0x3bc6c5858500fa))) (q (q (w 0x1e6443a8a1501fe 0x23ae36488ff10fe 0xddc65c8d0f0591 0xb34398886b06de) (w 0x16e403e84bb097a 0xeb41f685e709d6 0x3a40bf86d311d6 0x20cc22c85850a4a)) (w 0x3bc0c08d8b0306 0x21d450a8ef701fe 0xe2c174887f0f32 0x60639088ff0d92)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,130868728892618215167950853),(29,65893393982529255817584773),(41,128450951049373550557331463),(47,13826056335),(49,118761685926023),(82,539803820480350808250998997125),(87,389300641935207681905832873525591345864708),(97,113260906135695),(102,129757943029936),(103,7637744768021773295756),(108,10404368998033204142103),(110,15827531609519291531283),(112,14027448510),(114,231980319633811849511895247523618401842687926962634756),(115,8080475631340185878675),(152,954848893111279751),(181,9150553421901131186296),(188,963857191877664901),(189,963870386419859607),(190,1616849445528829960),(192,3671532122687995592476582287228953),(194,1013428677374107793),(195,227806659411078104409348145160),(221,10404369016175280226331),(225,9224218816401206665373),(227,824256599485046934),(228,120411020517511),(231,136903493353625),(232,1387141674270367764),(234,247607956756593339174915981316),(236,19608161693956502602497815978887585814),(244,837758051981418645),(263,1126023616397566107),(278,711654512695975969),(284,215421516141055859897210675204),(292,548888),(300,116561924366501),(301,1139538264174731440),(302,123709488275604),(303,16980099247),(304,222108194734179),(317,10773132750418941878276),(318,10773348923201055662084),(319,10773348927599370608644),(330,810742502202318980),(331,1026915284316102788),(332,1026919682631049348),(341,262460819745340580137078677510),(342,10847144907794660253702),(343,10847144912192706764806),(344,3300910509964962717898521519793856967237222404),(348,95668787273862),(349,100067236438150),(352,1949923),(358,224307217989731),(361,8597029514596345782420),(370,1022660578532829193531430486066),(372,448185073570311969668955021337),(374,124836348801953013455814674),(375,1806001728584532012),(392,126034501461787381667758092),(393,1053947328648847525),(395,118211795460249),(396,1135034664748851407),(397,1139547610291798184),(402,1067448230181314708),(405,6004321182859828938078344638955526),(406,7261870196598804012843447135625254),(407,16643973207),(408,15973408927),(409,11437512780695877312527),(411,4746484988190118898763144904229012),(412,108203214755541699262930991),(413,130870278536229392593764366),(416,12752134319),(422,855780147206545558),(423,71937838568131166416920721),(425,1139538264443338916),(434,70728838966036694736019601),(445,14905230450026009223186),(451,1139534964633067667),(452,837769598330101906),(474,1396149973036613654),(478,1396220891536605206),(479,257522661221262928768196198422),(481,105015776960646),(504,589428548463732511108972005697780283940902),(507,12101532530699875459089),(510,1270082716897075218),(511,130870721258093759498174490),(518,213861857525859),(519,123709488275606),(522,85835910052570501870682124),(535,4203859267259027951466140631726967563120484373),(545,138551150149788),(547,136904768659609),(558,1053947328447479970),(565,1121500773102297223),(568,6288279922263919320058283168022535),(576,80273342496835),(580,887298196832829572),(581,896305396087570564),(582,950348591616016516),(583,124804368744580),(592,11953940565911115702276),(597,125358554316997),(598,116561924366468),(599,125358017388676),(600,125358554259588),(601,1026937276964839556),(610,15053002578593220976646),(612,13826056326),(613,14362927238),(618,7859141737249454194841),(620,136903694655641),(625,139103590383803),(628,2029313002488157380616),(630,15053020595190753755202),(632,923326993851793540),(634,932334193106534532),(636,12101519022650443505689),(637,986377388634980484),(638,119860593524899),(644,7261835529744121302002566739337252),(645,107606942200102012205047885),(647,15385147562957692182545),(659,13208332683068297371689),(667,855782345155928198),(672,122407650373614628820762655),(687,846777347407683732),(688,981902380739747986),(707,138003206561927),(712,7969961829224420925593),(733,309517654471344368206515503124),(734,16711876713),(735,1139548155484020891),(747,7859141737249454235781),(749,168797668150216573936684183442075429158916),(769,70124486759215669168898182),(772,34438015136442600313782760830736516315251969523716),(773,1868003),(781,136903627808918),(782,1139536614101786781),(818,1139529467276050580),(819,235),(820,846777897163571333),(821,1130504673687797908),(825,1639370194458083372),(826,1639378441399271468),(835,76171108339870595208839340),(838,201218077802574),(839,201218077605934),(854,170432557146134),(859,1927607718643515442),(884,1819522427433730106),(892,186922681524277),(893,14698561690),(900,86871619936289),(902,123709353615513),(914,1751936540138848260),(915,229254349103124),(916,1769950938648330244),(917,1787965337157812228),(918,886396201694690895436865437737),(919,124824173590529663033212935),(920,1823994134176776196),(921,1842008532686258180),(922,2150158270771006118234128973406212),(923,1535741218305245192),(924,3800452665381587591190),(925,3383607),(926,1751958533056086060),(927,3547445),(928,126941269622481847775969294),(929,15237542059880044871702),(930,15237542083522430984242),(931,229254349103172),(932,3219725),(935,3318031),(936,3481873),(937,3547409),(938,124826092160020613624643610),(940,3219733),(941,163424406791147737239764647940),(946,3514649),(947,3547417),(949,3350811),(950,3416349),(951,309516142871316449359024087069),(952,3547421),(953,3383583),(954,1076461478293684399),(955,3514655),(956,3547423),(958,3252517),(960,1010196854899861889354893475906),(961,3186983),(963,3252519),(964,3285287),(966,3350823),(969,3449129),(970,3481897),(971,138003005079700),(972,3547433),(973,126035017979635242799349786),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,1842030525603495980),(978,14499618272979467206722),(979,14794766178158820032578),(980,14942340130748496445506),(983,815235655193903188),(984,824258248953725061),(986,2531609),(989,11363649242107861958661),(990,62870636653085369849487502),(994,3547447),(995,1878068122742439986),(996,3837337145231918268424),(997,1801508028924248122),(998,299612925305006169673976586265),(999,3300651863796856685990537217635618789364121604),(1000,7932928714643804070023),(1006,3547457),(1007,3252549),(1008,3318109),(1010,108203214755541699263193167),(1013,2695489),(1014,3481929),(1015,3514697),(1017,1837536825943212090),(1018,3318111),(1019,14610298737421724516418),(1020,80273342496875),(1021,756685010740740136),(1022,1026900988382969956),(1023,954843394345042004),(1024,262472305868950137102397882384),(1028,1135011021691650204),(1029,8449437547608159715461),(1031,3514709),(1033,1139511873076871343),(1035,828762948898250902),(1037,1607802660835196936),(1042,1134987379439861884),(1047,963850593599782998),(1048,819735405523927094),(1051,80273342496870),(1053,684627416702812184),(1054,1008886589873487968),(1055,810728206269186100),(1057,3416421),(1058,3481957),(1061,13208413748962578186278),(1063,3449191),(1064,3481959),(1073,657604719426961424),(1076,139102919524565),(1077,1860053724232958002),(1078,3800484190580992409622),(1079,881506399244266231986032812052),(1080,138548934582325),(1081,3209981195945246973981),(1084,3449209),(1085,136904298659993),(1088,107598382910851808959569961),(1089,126034354072493372836585513),(1090,51177427936563469212387987540404125700),(1091,51177427936563469212387987541813526534),(1092,68915560935102388437680265),(1093,3416445),(1094,1117012568181407864),(1095,130857723297873),(1096,10957852425724613115940),(1103,299617156655803052950873620500),(1104,7268841412844082880644),(1108,139103590326429),(1109,9150409303414520447096),(1119,13208413748962577801223),(1124,267915722026312647370910082562787217868614371035365380),(1125,1396163716932059167),(1132,981897982155882520),(1136,118761550553109),(1142,12654997893409333985302),(1151,206716307046487),(1157,711649014467035166),(1166,1031423831812808851),(1168,6752269527285920596103),(1170,1130504673687732372),(1172,76170776073269245562290324),(1174,1071984270032773325),(1175,1540278906014588953),(1177,9335174026259391226018),(1179,1860043276791889942),(1181,1697904891965882375),(1183,31133566403654604560826376),(1185,15237433991081509568534),(1187,13208364209366676987945),(1188,1878069770868924493),(1190,229253879308365),(1195,36574359943351278141587476),(1206,828761848245551251),(1215,1062977069301235887),(1216,136355080077353),(1223,136903627808916),(1227,70728949673531531723030678),(1229,36574359943365023043592221),(1231,37887561961829607508515083702670434452),(1233,98961885552692),(1235,139100704653470),(1237,1261023840260243476),(1238,125352446599209),(1240,1116972980930379896),(1242,544992735825420310),(1248,139101979713693),(1255,8412530502476195242009),(1261,1008926177124515936),(1266,16980410468),(1270,31133566412661804285370376),(1274,257506036793998641153001570312),(1276,103366442524835),(1278,188023401332823),(1279,1540287703919812687),(1280,828761848849604741),(1281,855785096552554646),(1282,123314344747336099095494722),(1283,6936804533563372576901),(1284,6383316631413488566420),(1285,1265563178176659478),(1286,28412966809682178847457288),(1287,3800466176179530096665),(1288,11363577188362718978073),(1289,11363577188362450542617),(1290,3383639),(1291,2810185),(1292,18740379517029239962648584),(1293,292179541232660548004851425302),(1294,113260906021007),(1295,10330568524683647590420),(1296,1949907),(1297,15101264079),(1298,65892360838755939798630540),(1299,2810137),(1300,3468379729263694389268),(1301,35666780058348179494715409),(1302,1540282755446104086),(1303,1139540462594072724),(1304,11437373172956055117855),(1305,2072812),(1306,972895731106177177),(1307,689133764974657566),(1308,1693419987123232809),(1309,1540278906014588959),(1310,11363464594523139842073),(1311,1067452076055625780),(1312,108203214782563847118823494),(1313,1013427028241064089),(1314,2810197),(1315,1391646373744869408),(1316,2072805),(1317,2072764),(1318,188571948974100),(1319,833250051756556328),(1320,16980025517),(1321,206716307046455),(1322,2941271),(1323,2548021),(1324,828762947891486870),(1325,828762948696793238),(1326,3416405),(1327,227806659411204209047674978316),(1328,16980476092),(1329,8412724170455587283040),(1330,7859263343234412232836),(1331,689132662241525788),(1332,107598235332395619655786537),(1333,1387138925356941332),(1334,9150274193224595308596),(1335,16980418748),(1336,118761551200403),(1337,262470492037476332793191841836),(1338,131404123177122),(1339,14942159953224739758086),(1340,959370087072440467),(1341,6936804533563641110676),(1342,1139538264442929327),(1343,16980590653),(1344,1026919679208005684),(1345,7010591510957722353799),(1346,881477691019384337815200112738),(1347,139104999612573),(1348,6198817625339981004823),(1349,833250047327371304),(1350,3416373),(1351,833250050884157480),(1352,833258850064728118),(1353,16980222140),(1354,2793781),(1355,3136252766445698842644),(1356,3136252767545411797012),(1357,2924885),(1358,31435797993682745161973780),(1359,16980025501),(1360,9334881264245931221140),(1361,136904768397481),(1362,725165861937872926),(1363,1044936279962443912),(1364,16980082797),(1365,3189150858733424164177580376726053472253952017),(1366,123709554942105),(1367,3383655),(1368,2941285),(1369,950360688727212182),(1370,139102919516314),(1371,1013428677374107801),(1372,8264974595073636040744),(1373,8080394567646874615950),(1374,137453651599507),(1375,101166009729078),(1376,138552827191382),(1377,9187433413538822389784),(1378,1121498015665127448),(1379,138552692973652),(1380,2531625),(1381,1337603178216423456),(1382,15089819494550180372486),(1383,10921215642752396894246),(1384,2072814),(1385,83572547723273),(1386,3813588059840283505256605402135287247885352964),(1387,8449437548707872874653),(1388,9335106447525834768546),(1389,1387141674270367780),(1390,828762948898160788),(1391,139102919237789),(1392,1126020317460029597),(1393,11437512784544503603238),(1394,9335106447525364908189),(1395,1139536064345972893),(1396,8633927509091902857378),(1397,579411555725583813176189960340),(1398,3514711),(1399,2810167),(1400,89464348029142593159110694),(1401,579413369151215735964855189654),(1402,1139534965237235890),(1403,1531277205324603421),(1404,13134536697924198768681),(1405,138548666441752),(1406,11363757346091440709657),(1407,1540282755446259767),(1408,136904768676053),(1409,1400671166997774358),(1410,138000387637410),(1411,12654997889560707645462),(1412,127557309161648),(1413,11275280489),(1414,31435023104310517017395208),(1415,1950076232515354632),(1416,186923755470933),(1417,810733700538114069),(1418,12101519014403300991001),(1419,7010605009111549714582),(1420,1026919676791791668),(1421,1026920776303419446),(1422,846777897297813668),(1423,15975348768584749072392),(1424,11363577185613537116185),(1425,1121496924677243028),(1426,108203214782563847118798935),(1427,12101532525202183102489),(1428,8633927506343123763357),(1429,1139510222534189204),(1430,120410617405597),(1431,1949915),(1432,1391629878721413128),(1433,2924873),(1434,118211593429015),(1435,13134550210374361849892),(1436,828761849185280148),(1437,8458606640826051996620017763786789),(1438,1481701871268839432),(1439,180875367579668),(1440,1121499673590669476),(1441,92368640614409),(1442,1121500773102297238),(1443,9335097462319832473764),(1444,2793753),(1445,1531277205324800068),(1446,136904768413877),(1447,2810165),(1448,137454256013490),(1449,9187523506980572004504),(1450,1265576372316192790),(1451,3210048751038095368212),(1452,3210048751039303434262),(1453,120411020517526),(1454,15975263202941212065817),(1455,1535745066797285396),(1456,3394583733124747935764),(1457,154487558414356),(1458,815243902067900456),(1459,1261089811427696662),(1460,1396163716931960863),(1461,16980492478),(1462,6715326459403781218327),(1463,1261025489527668741),(1464,138549740183592),(1465,138550679707702),(1466,10330415389651463372805),(1467,10920927384338228887560),(1468,10920927384338228887577),(1469,1126024165952250003),(1470,1531292598487392285),(1471,2941225),(1472,11437512780696078565407),(1473,118761685950614),(1474,53199193175658590463164552),(1475,1135011022027194523),(1476,1535784104560877606),(1477,7969714099905612644361),(1478,76169374120719644240347284),(1479,15973343399),(1480,1400652473018236948),(1481,136904768757975),(1482,1044961022799618212),(1483,257522661737870855769774653481),(1484,136904566972569),(1485,972895731307806868),(1486,3210003715043230998548),(1487,117112082432069),(1488,10920940892388331929625),(1489,963859941059395735),(1490,6715317451105014849557),(1491,1531292598487195668),(1492,1531292598487195673),(1493,136904298897592),(1494,136904298913976),(1495,2150128559605231334346751075393563),(1496,1873554624960036872),(1497,120411020517574),(1498,186923755413524),(1499,9150553435095270719608),(1500,292185285143130405015839358998),(1501,33249297426088228964057110),(1502,8412562077158187901096),(1503,2941269),(1504,896317493198864519),(1505,32644834507279762436161544),(1506,1544791851490902024),(1507,7969822193993922060423),(1508,3800443658184345960468),(1509,65288783476258500376731781),(1510,12581165904211053658180),(1511,703177750965524787600768081940),(1512,139104999022653),(1513,12544812889799286751252),(1514,123709555335328),(1515,57430765657770611136856217),(1516,1396198901773951014),(1517,196270946697320),(1518,1391662868097171476),(1519,828762948695810071),(1520,7969822190145161576581),(1521,102768029566522674045952068),(1522,7221164273386175812283920135528516),(1523,188574365188183),(1524,139105000005820),(1525,68010010282024888819695752),(1526,841874186793285181288087486549),(1527,968391031027835033),(1528,1022420481855627428),(1529,1022418282630906004),(1530,12101532530699741241361),(1531,31435871731106798842986518),(1532,108203214782563847118708774),(1533,7010550965916021211281),(1534,16778772591),(1535,76473192018133288295506082),(1536,5132071146352543551689834926194838),(1537,108203214782563847118823462),(1538,70728949673533180990472342),(1539,139101979844796),(1540,1612345298226176038),(1541,1697874653382606856),(1542,7969952822021810364549),(1543,138549069291550),(1544,1135007172124975158),(1545,12752093346),(1546,138548934918205),(1547,56494340006370119198547019447044317190),(1548,136903627808903),(1549,12544240884268098887705),(1550,100617461948569),(1551,9297978755151536250903),(1552,1130533264211607716),(1553,1139540463466348708),(1554,1053937981860364447),(1555,819742000445841431),(1556,1135032458745126981),(1557,27808430103891370167156756),(1558,27808430103891370167140360),(1559,3579051193653321211912),(1560,229253879201812),(1561,136903627808952),(1562,2150190453584585897409895756611588),(1563,2072766),(1564,14647012062339038109700),(1565,107598235323386769858469924),(1566,257510268735388608101024530440),(1567,12618104419006816657427),(1568,1126020317795573917),(1569,1531274456545337369),(1570,9297978721614351212598),(1571,11437512784544503349267),(1572,11437512784544503373843),(1573,1531277205727518788),(1574,10330559504839942021139),(1575,27808430045344575414018068),(1576,16980082875),(1577,130307430326437),(1578,123709554942109),(1579,16711983320),(1580,1540287703248216083),(1581,257522057164172478927826354196),(1582,129757941997617),(1583,9150598488138068525208),(1584,1261030437799796758),(1585,3136252770294190981140),(1587,74960337607122626161082516),(1588,1747464832456163372),(1589,37480722203628425615786028),(1590,1639378441399271473),(1591,16980041887),(1592,108203214782563847118823511),(1593,1603340298196131876),(1594,7261870196598804012851694345314342),(1595,9298127387684947132540),(1596,10330568524683177787400),(1597,1026940575633997924),(1598,108203214755541699262603271),(1599,108203214755541699464142895),(1600,10330559514186461945861),(1601,13134644787616005505101),(1602,2072687),(1603,36574359943335883099521032),(1604,16778715295),(1605,959366236432547868),(1606,11437841578103627202598),(1607,13134568226422474448964),(1608,136903493230745),(1609,13134550210374026240036),(1610,1139514071965794452),(1611,123709487784081),(1612,1135012121739755550),(1613,16980590701),(1614,12101532530699875459097),(1615,12101532540046328512520),(1616,108312969494662),(1617,1261030437799796756),(1618,10846928735012546469897),(1619,89464348029139843910148101),(1620,257506036793989633953746812936),(1621,9297717489193711812632),(1622,1603340298196131908),(1623,2072783),(1624,16980082861),(1625,1387163114612752404),(1626,855784546460942375),(1627,1544767661094092820),(1628,1819512527466668073),(1629,1139539360867590306),(1630,1139547057448984696),(1631,15385071003414905503812),(1632,2072751),(1633,1265568675265019912),(1634,12101532542244747280389),(1635,13171443665532405186568),(1636,262472306053458110236139733022),(1637,89464348038150891455676424),(1638,1556591),(1639,138553766740065),(1640,968375087236817055),(1641,8634103167071704154309),(1642,14698586266),(1643,1139539360733216927),(1644,108202698242201285109932073),(1645,139103389237426),(1646,626472924144776577593654968482),(1647,10367538578423382589448),(1648,76473782516606729610182818),(1649,118210788769939),(1650,1134987379439861857),(1651,2941239),(1652,96218811482271),(1653,8633927506342318432413),(1654,9335178501271581016092),(1655,626473224457558381117762609206),(1656,16778649759),(1657,2072781),(1658,579420320474669516182225436829),(1659,53198639737299335484866695),(1660,2072639),(1661,7895918079571503816727),(1662,11437512780695877181465),(1663,130307430326404),(1664,7424248315671788772765056908181550),(1665,196269000269892),(1666,574459190847246546381306921094),(1667,1396172513025081391),(1668,93696104915636158038458375),(1669,108203214755541699263078479),(1670,215511728767022),(1672,828762947891413139),(1673,7010591510958326538409),(1674,7221260807318735326679160785797124),(1675,1396146123605008409),(1676,12544240884268098854917),(1677,16040648838),(1678,136903627571353),(1679,419243330046222858619203263263967698673670),(1680,62265583384414002768642182),(1681,66194592298161547586437254),(1682,137451705589927),(1683,138549740380200),(1684,16980590821),(1685,2535568626940742411793932019531796),(1686,12101532542245754421256),(1687,164714279970289154314182705462891342102532),(1688,1013428127752511641),(1689,131404995559591),(1690,65288783476248604302254213),(1691,65289927187904617560219783),(1692,118761685434515),(1693,12618117933655130562591),(1694,188023401275414),(1695,7969822190145161560199),(1696,70126147029240945290018964),(1697,68915560935102388437680260),(1698,1044961022799421613),(1699,16711983288),(1700,52896666541324006669254792),(1701,1540287703718486038),(1702,1612380482732597335),(1703,886422498893990047433943195735),(1704,31133566489222998084861974),(1705,7010591510958326530216),(1706,37480722203628425615786021),(1707,309070329319619569970867748005003393222853956108214276),(1708,2393596711475411674350242536931350),(1709,103669742931986839857840166),(1710,118761551708229),(1711,8633904989444767056034),(1712,3837377684775725465620),(1713,463926292660912148),(1714,1860051523129098262),(1715,97318054715526),(1716,32644834507279763442794516),(1717,101167351980182),(1718,8449437547608159789189),(1719,1531279404817883156),(1720,1531276106215890964),(1721,120410953269398),(1722,1531292598890307652),(1723,15101264077),(1724,136903694680233),(1725,972895731106562182),(1726,136904298455193),(1727,1391629878721429524),(1728,18135842874288826065534996),(1729,118761551708293),(1730,968389382431228038),(1731,15100805201),(1732,123709554925721),(1734,136904768757913),(1735,10330415389101976133654),(1736,16711614569),(1737,1261061223655587860),(1738,108207678930658481849253958),(1739,136904768299161),(1740,136904567087257),(1741,1556655),(1742,16980590797),(1743,1121523865665077401),(1744,107603733124160381808033860),(1745,8296198800612104747845613456080900),(1746,16711491737),(1747,2048175),(1748,7563957791726800871560),(1749,136903694672025),(1750,15100805265),(1751,1387207095547764756),(1752,8449455562006065258644),(1753,118211795476633),(1754,163423802254450952530827460612),(1755,103375259109585343207628808),(1756,10920940888539705516040),(1757,136903493345433),(1758,1695934),(1759,11806195463339110563857),(1760,16711614633),(1761,1387155418031472669),(1762,10773348927599706152964),(1763,65289927187903518518485139),(1764,2072637),(1765,1031424932129874068),(1766,16979976351),(1767,2924853),(1768,16711590057),(1769,35666521727369953895694356),(1770,8412674679794597789828),(1771,9187325324955051303060),(1772,1932101419444764680),(1773,36876591371233337671041044),(1774,13245217146973293191193),(1775,55616823417926319323906193),(1776,84628017489329076144701465),(1777,136904567095465),(1778,3800484190578979160089),(1779,136904567431383),(1780,136353804632183),(1781,71335183677961894706487477),(1782,15101263953),(1783,130307766100184),(1784,1261025489527685137),(1785,123152081117280),(1786,3456776136663793465656812243666798028146130948),(1787,8449455565305607004329),(1788,55617081744409742328004743),(1789,136904768757973),(1790,59488916131983744046680402108340305926),(1791,1728702),(1792,9335124486663490076834),(1793,15237433991081979469849),(1794,7969961801733610045575),(1795,9335178529859555410082),(1796,1013428126947401881),(1797,15101173920),(1798,1400684361607208982),(1799,3468379733113528819743),(1800,4649874173555890826395511547684292187138703380),(1801,36574359943335883099521044),(1802,136903493329049),(1803,3800484194429417340950),(1804,136903694672053),(1805,57128534157826009028919432),(1806,130306356584580),(1807,8301827550826086908040),(1808,10330361346455935025169),(1809,123709488275652),(1810,124808865546388),(1811,1139514621788856478),(1812,123709554950289),(1813,123709554892945),(1814,16979435581),(1815,136904298651801),(1816,1116994424628510761),(1817,1261024939771871240),(1818,136903627546777),(1819,10330307299411780313096),(1820,1261055726500126728),(1821,977398225181523992),(1822,70124486763723117422649479),(1823,1121515609998917656),(1824,9150292209824074612856),(1825,136904768413865),(1826,16711606441),(1827,5030592243528567713122289458528404),(1828,9297992271997732044824),(1829,262463237744553761983627837444),(1830,2150158272886700134584118252052486),(1831,3837386693624247648276),(1832,262470492037476332790507159556),(1833,14905446627756126642217),(1834,12101532534548837556292),(1835,12101532540046865457220),(1836,11363649242107862130708),(1837,8560118009301034123397),(1838,16980476083),(1839,954848886466486293),(1840,824258249356419222),(1841,51177306242105847302383458256748167174),(1842,14027382918),(1843,247617931981227830882779701269),(1844,103915929854108),(1845,846777347407683748),(1846,163423802254450953630540414980),(1847,119687567288493311217205314),(1848,8449433044008532385925),(1849,9224444022221232767138),(1850,1067476821242126496),(1851,2150158272886700103058918511525892),(1852,56494725384530478000372341387267948573),(1853,7859137233649826865285),(1854,11437373172956055117849),(1855,89464348029142593159110664),(1856,257522661221262928768196198431),(1857,7969822190145161552008),(1858,93696104915640006664953897),(1859,10330559516384411435016),(1860,1950072384023330824),(1861,108203214782563847118708787),(1862,89464348038150891925479432),(1863,65289853400915678338285701),(1864,2150170654704944627616125928456236),(1865,116561924366485),(1866,55616823422432118175875205),(1867,144295177574126863061208438789530416365572),(1868,1697904892972556313),(1869,7969961814929762992278),(1870,2150158270771006118244577152786476),(1871,13134550210374361653293),(1872,623978001639660807331530440857),(1873,2150190453584401461496005454520324),(1874,107598235332395620796637225),(1875,8783305932520772082984367411355686),(1876,7932991765588678590623),(1877,972895730300870809),(1878,227056064118871),(1879,13826056359),(1880,31133566511758590756814889),(1881,227056064061462),(1882,1328598175166021636),(1883,3991994021096221501340137090413146846458331140),(1884,1387199398966370324),(1885,1878047778421514265),(1886,32644834507279763107266628),(1887,4624929188316085767854326434480285),(1888,11474329710398611537961),(1889,11363649245956354228265),(1890,11474329710398745780265),(1891,11437841561061196996633),(1892,229254953082900),(1893,1878056575655387161),(1894,14905203422929881440260),(1895,1531292599561445461),(1896,32702415023542671729326757736682564768141433520132),(1897,10920940921525658525704),(1898,107598235323386772274356229),(1899,108203325431501441642864647),(1900,1338760365869130634451910846971913),(1901,12101532530699741241369),(1902,17613609726801645310645872814238875652),(1903,15089828501747556081668),(1904,855784546662424726),(1905,17614238568165740802326436309092384812),(1906,12101532542245418934342),(1907,12617964789823162097671),(1908,15089756444154457636868),(1909,12618969115633971027999),(1910,119989097627488584571437060),(1911,14610298722576773791788),(1912,55617081717386495296479365),(1913,6789194545577391874085),(1914,119989023840511190087385094),(1917,2454429081982990209009982887862276),(1918,4464580488029794410516),(1919,8296352314547516503262654741233668),(1920,7010519444566987497622),(1921,68008829663386972093390998),(1922,99514124648476),(1923,53803323994527478711566364),(1924,74961702814827057291436184),(1925,16912425062),(1926,15100797073),(1927,2515281263158786803703400460992540),(1928,89464347894028006462652423),(1929,105181121531399714988720156),(1930,207264720527380),(1931,4464580495730134392852),(1933,117270269047081565216669724),(1934,824246153453207580),(1936,8194816467083355486296141260275716),(1939,732945131901623758018327027717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6040c1c07d1c71 0x60647f887f0ece 0xb1a22cc5fb13b1 0x23922fdc2c51b8a) (w 0x4d477e89031e06 0x26d40a3895306fa 0x8fc119818112ba 0x1b242bf84cf031e)) (q (w 0x21d450a887f0ece 0x23fc43b8a5d0ad6 0x3bf4781890291d7 0x51c4a9837d026a) (w 0x133c0c54c658302 0x940c74d0f8b0a 0x21fc3b38d2f0bde 0x21dc52e856b0ad2))) (q (q (w 0x31bc4b34d2f91fe 0x257463288e5174e 0x343c0a389531a5e 0x1b2477e890311d6) (w 0x21fc3b3896312aa 0x29742b58875142a 0x23ae0c088ff10ee 0x349a632cd0f0ad5)) (q (w 0x179a687c95318de 0x240a6c5c4e109ca 0x6040a381411a1e 0xe9421d8d269def) (w 0x13b42dc886b06de 0x12f4398873304c2 0x343c1d683ed0976 0x258c4aa86c90da6)))) (q (q (q (w 0x5fc48184930a4a 0x1b2450a85850b06 0x343c2678e389a1f 0x3a443f876705d2) (w 0x3ec47280ef01fe 0x285477b858511d6 0x60436488ff10ea 0x25543cf8f1a85d3)) (q (w 0x28542c2852512c6 0x2d92687c5b50d92 0xba42b38d0f0ba2 0x3ec472887714ba) (w 0x285477b858311d6 0x60436488ff10ea 0x19dc61141818e42 0xf3c4c4899305d3))) (q (q (w 0xdcc65c8ba10536 0x13ac2db886b06de 0x209c24881350bb2 0x9843b381d71b46) (w 0x12ec195826b0e62 0x4ec26787290f0a 0x28542bf8485028a 0x15a46ab81470a0e)) (q (w 0x1e6443b8a5d0ad6 0x26d447f887510fe 0x13ae78b871d0d92 0x25a44828c6f12f9) (w 0x2d9620f839691d7 0x343e4748f1d11bd 0x23e468785c509d9 0x133c0c784b70466))))) (q (q (q (q (w 0x21fc3b38da309d6 0x26d40a0813b028e 0x2854364857f090a 0x15a42b5850710ea) (w 0x3c9c47f887714ba 0x21fc3cc87670ad6 0x13ae47f887714ba 0x404687c71d11d5)) (q (w 0x5040a383ef09d6 0x1b4c0bf8181136a 0x87422c84ec89d7 0x16bc0c7853b0a3e) (w 0x15f476f807d193a 0x3194241817f0af6 0x141c6b88a150ac6 0x1d9c36485690ad6))) (q (q (w 0x21d443b8a5d10fe 0x1b4c47f887d0fde 0x504475445989d6 0x16123e6c7cd0202) (w 0x285436487cd085e 0x4044b588ff10ea 0x28fc383442f8e3a 0x10bc3e6c97d0dd6)) (q (w 0x604275871d0202 0x1d9c640442f88b2 0x3fc2b5802d0592 0x21fc3cc887714ba) (w 0x10be217807111fe 0x10ba22cc4b709d9 0x9dc1cb442f8e42 0x10844ab44eb883a)))) (q (q (q (w 0x31bc52d896706de 0x319409a814712a6 0x1b241f78efd1206 0x21d450a887f0ece) (w 0x297421789510202 0x5fc0c088ff10ee 0x2a7c46e41818da6 0x22f2640c8c51176)) (q (w 0x1e82693c8c718de 0x1e1c1584d5786ee 0x368e3cf87f70ef6 0x2a8608e83d71541) (w 0x3bde43583b10bf5 0xb343bd878d0561 0x16dc6d1440d881a 0x1f3c06d840d10d6))) (q (q (w 0x1dfc2db8ef6881b 0x1ccc39884ed059a 0x133c25d840d029a 0x13c2838249096e) (w 0x1e361eb83ce881b 0x1e644da84990819 0x21d450a857f10fe 0x3942206c6c911fe)) (q (w 0x15aa3e7c499096e 0x21dc52e8569081a 0x10360c08f1711fe 0x29246d1c71d13ed) (w 0x3c5c2068ef793c6 0x3be61fa886a881b 0x1bac5248a8711e9 0x30063338c009e2f)))))) (q (q (q (q (q (w 0x4142e385d31ca1 0x8401482c89e33 0x23741eb89929e37 0x33b63758cec9e3b) (w 0x33b478fc37d0f19 0x36b2791c6f51902 0x22ec44c8f2584a6 0x3c7c4c94f2791a2)) (q (w 0x137a795c71d1e53 0x3c9a796c4b71002 0xd7414d8f231e56 0x840148f1b058a) (w 0x1e644da81351df6 0x3c62791c8ff10fe 0x41400482ed096e 0x13c06a82491e46))) (q (q (w 0x23fc43a8a150afe 0x36b2791c9b50d92 0x237c44d8f2f8496 0x1bd46408a9f11e6) (w 0x277c79788b89e63 0x19844354f339236 0x171479686638cc6 0x3cc47938f330ba2)) (q (w 0x3c6c162835d0762 0x92477d80210052 0x21fc3cc89b50aca 0x1b242bf887d0fde) (w 0x21d450a8f231a76 0x32b44f14f2d91fe 0x159452484b71e32 0xb32798c04f01aa)))) (q (q (q (w 0x3c643ce826f0982 0x1ba433182c310d6 0x112c22783af0766 0x171c0ef81dd08fe) (w 0x1cc439587330baa 0x77602780d5020a 0x15fc43b88431e61 0x26d447f8875142a)) (q (w 0x23720efc6c90492 0x7741ae81df1e66 0x3c8c69d8f2d0baa 0x26d420681810492) (w 0x15fc43f87990fba 0x1b2447f8875142a 0x77e3c2832a83bb 0xebe136841d072d))) (q (q (w 0x220a186c30d0ce9 0xcaa69dc8811c5a 0x2c6a791c4cf0976 0xba44f04f319492) (w 0x17144f882e98922 0x9ac13984bb0f9e 0x1ca43c28f230a0e 0x15ac43f87990492)) (q (w 0x13c43b8a5d0ad2 0x23fc43a8a150afe 0x244a79ac9b50d92 0x29bc79bc98918de) (w 0x153400b80c09e73 0x17fc10c85470aa6 0x1bc4349824b0cce 0x246c23287150e2e))))) (q (q (q (q (w 0x3ce44ef899311ba 0xe4413984110e06 0x4d41ba814b0726 0xe5c23c82c88183) (w 0x30479a8271004a 0x21dc52e85690ad6 0x23fc43f87990e7e 0x21bc77b40c1936a)) (q (w 0x21fc39f80c10cba 0x30647f88771086 0x176440f84b70f3d 0x1ea41304ef78a0e) (w 0xb9279ac4b70976 0xb9625b8f350f52 0x3060c080c10819 0x1b844f88d2913c1))) (q (q (w 0x1b2425d8e6710d6 0x21d4139838d0e3a 0x278279cc24911fe 0x1c744f88f3b9492) (w 0xc344414f3d8976 0x3ce479e8c930c32 0x217447f88771086 0x1594124804f159a)) (q (w 0x17143fb430d8e3a 0x2b9447b4f398ba2 0x19dc5f4862504d2 0xba47854f3d8cce) (w 0xc342b3826b0976 0x3c8c47f887714ba 0x1ca43c2887f0f32 0x92407a8109009e)))) (q (q (q (w 0x21dc52e830d0ace 0x29244fb42e991fe 0x125c1744f3f93c6 0x28542bf830d0ace) (w 0x29744da86c910ea 0x3040c088ff10ee 0xc360ee87cc85d3 0xc2423f81ff03c9)) (q (w 0x88c13f8dc50846 0x1cc43c2877f1e46 0xac736875b0e52 0x604124830d0ace) (w 0x30406a871d05d2 0x21fc3b887990fba 0x15fc027887714ba 0x1b2447f8875142a))) (q (q (w 0x13044bb41ff936a 0x60412481dd1e32 0x28542bf804f01aa 0x26d436488ff10ea) (w 0x1134229879c8847 0xbb42118b108983 0x9240148e6d0012 0x30406a82e90302)) (q (w 0x15fc027887714ba 0x1b2447f8875142a 0x25da176c1ff136a 0x159430b84238c0e) (w 0x210c17480c103ba 0xbb40ff88ff10ee 0x21dc52e81ff1622 0x138478940c191fe))))))) (q (q (q (q (q (q (w 0x1f3c130874483bb 0x15a42b582730a0e 0x1b241b8866314d6 0xafc26f41ff8976) (w 0x1764225850315c6 0x399c43585b70fe6 0x1594413837104e6 0xb0c14e879c85d3)) (q (w 0x11e420e841305db 0xcea3a2c371071e 0x32e4227829d0666 0x124c3e786e701ca) (w 0xba4733856710d6 0x12dc25d868d03fe 0x1fbc43b8a5d0f8a 0x1b2443a866310fa))) (q (q (w 0x370c39988670e62 0xdc447f887f0e7e 0x37d2174c26d04e6 0xba43a243338546) (w 0x21fc39f87990e3a 0x23fc43a83710cc6 0x1fca174c72b0d92 0xba21fac5b707ea)) (q (w 0x54c0a681810492 0x4241388a6a85d3 0x104c65c82ec8d1b 0xbb61b8838f083a) (w 0xba2373c2bf15c5 0x23fc43f873f0d1a 0x1d166d688b285d3 0x17f42d78a491e65)))) (q (q (q (w 0x2752571c6d30e8a 0x87457189df1492 0x31c16383b308fe 0x3c642b384cf099a) (w 0xb9c1838309016e 0x158c13f8dc505c6 0x1e643ee81510af6 0x21dc52e887f0ea6)) (q (w 0x1dfc395874d11fe 0x54c0a68731096e 0x159c3318f18816f 0xb2416184cf0762) (w 0x7941fe886a818f 0x124c16280970762 0x11f41868567099e 0x1dc40a8847906ba))) (q (q (w 0x98439587690e96 0x2dc06384bb0e62 0xba42068efb096e 0x21dc52e8a150afe) (w 0x5340a9887f0f32 0x3044da88ff10ea 0xd5c36481810492 0x21fc3cc80b7018e)) (q (w 0x103477d887714ba 0x604124815305d2 0x15fc25b89b5029a 0x30447f8875142a) (w 0x1b8c73c40b78d92 0x17ec1d8866310d6 0x2dc2ea8567099e 0x297443f879904c2))))) (q (q (q (q (w 0xba42068efb10ee 0x9240a687310efe 0x12ec4da81530302 0x23fc43a8a150afe) (w 0x3c6205bc6c90182 0x31e24b8b11195a 0x53412484b7016e 0x21dc4218a5d02a6)) (q (w 0xba420681811df6 0x23fc43a8a150afe 0x2de06089b50d92 0x2412063c4b7018d) (w 0x3cb445289731e5e 0x159c1ae8f2706ba 0x2dc0158f1b020a 0x28542bf82e9081a))) (q (q (w 0x21d40a8879914ba 0x23fc4da887f10ee 0x2de0c086c90182 0xdd41728ef90721) (w 0x2da060cf350f9e 0x2d942ec40b78e42 0x1e9c399882304e2 0x17940a5814f09da)) (q (w 0x79652489e31e6e 0x17fc45c853b07ed 0x80c6df427f9b5a 0x92c60788711172) (w 0x9fc10e825104aa 0x15f40f289df11ba 0xdcc65c41e58492 0x107c6e1822308fe)))) (q (q (q (w 0x208c61b85d90892 0x278c79b87a90f4e 0x12f406042e59492 0xb94173c9f70183) (w 0x1b240f285850a4a 0x21fc39f87dd0492 0x21f43f78875142a 0x15ac2b485071ae2)) (q (w 0x79647f887714ba 0xae2174ca491e6d 0x1a4c1e9830780ba 0xc3638a87170d7a) (w 0x246c05c83f71171 0x13742d58b8a87ef 0x7041fb88250236 0x119412182150432))) (q (q (w 0x23744c9891b11fa 0x158c09a857d05d2 0x17ac2f085e90af6 0x161417482e687ef) (w 0x7942f08af707ee 0x1cfc12486c90da6 0x1fbc43a8a1510fe 0x15a42838d7110fa)) (q (w 0x23fc43b8a5d0ad6 0x104475c8c2283cb 0x1d12173c67714de 0x23d426f825100f6) (w 0x140c52489d511a6 0xba42f085e505ca 0x41c12485650b6a 0x1a6c572870e85cb)))))) (q (q (q (q (q (w 0x94456885ff0d26 0x2754469893d11ea 0x12f43e743f78cce 0x18c479e43fd8926) (w 0x1a9c30286890d26 0xd44135853b0c4a 0x11416382c509ba 0x9242be875b009a)) (q (w 0xfda206c6770dd6 0x11e608383f79492 0x161469e89eb07f9 0x3cdc2488249081a) (w 0x159c23c85e10bba 0x41c5578a1505ca 0x2b32172c0f50212 0xff42768585029e))) (q (q (w 0x178c206c0f50926 0xc3410c44798bca 0x2fd2186c15f08ca 0x36b42ff88b90a76) (w 0x944186891b08f2 0xc3608388fd13ee 0xc34266c72113bd 0x1b2417288dd1326)) (q (w 0x1cfc3cc87dd0492 0x285443b8a5d10fe 0x23fc43e87ef10ea 0x7960c080b703ca) (w 0x216c2ef87e103b9 0x324c33a8c6b083e 0x21bc6b883af072e 0x2442172c2730ad2)))) (q (q (q (w 0x237a2f5c98718de 0x12478847458496 0x125c4218d3a8e9b 0xb123f0c8ff10ee) (w 0x1834614485b808a 0x324c20e8c6a95c7 0x2b8c2b388811106 0xc344ef85df0bba)) (q (w 0x1b243f088dd1326 0x21f43f78875142a 0x297442182e504e6 0x23fc43f873f10ee) (w 0xb960c08249016e 0x1d342c2804d10b5 0x79617281e4861b 0xf2a172c72b10b1))) (q (q (w 0x13723a6c26704ca 0x10a41cb47e180de 0xdd4399485b84da 0x16140a6872495c7) (w 0x141c2ec8ef7103e 0x2e2e0a680dc96cb 0x21ac295863904c1 0x1f2c0ff84ed053a)) (q (w 0x24398873301ca 0x21f420c81db1716 0x198c3468aaf0f8a 0x35c449d86c910ea) (w 0x15ac28383710722 0x9b443b8a5d0ad2 0x23fc43f873f14d6 0x3040a6858483ff))))) (q (q (q (q (w 0x7fc5b28e6f0e56 0x15a42b58d710a0e 0x1a3450a887714ba 0x21d4331887f0e7e) (w 0x23fc1b8893b0d92 0x112c37384dc8183 0x179c3f985250a3e 0xb3443585b91066)) (q (w 0x232c176826d0666 0x21f43f787990f8a 0x2b3436488750cc6 0x30407a872b0e62) (w 0x1a3412483711276 0x2dc47f887f0e7e 0x306390818103ca 0x3d4398872b05d9))) (q (q (w 0x24ec060827314d6 0x7941b8868d0cc6 0x21d40c082490d92 0x23fc43f873f0f32) (w 0x5542c240c18e3a 0x13b43ae85250bca 0x4241248acd0012 0x1bc26d400981ea)) (q (w 0xa8c31c41e5897a 0x34f426782b083ff 0x1ccc06d82b18b0a 0x176423e81e0859b) (w 0x92416487a71046 0xdec1fd83f30bda 0xc0168025004e 0x13b43bf878b059a)))) (q (q (q (w 0x285412486c90f52 0x35c443f87710f32 0x29742b4856b0a0e 0xcaa001c8ff10ee) (w 0x1d7401680250f12 0x18c406d81550eb6 0x149429585e50b0a 0x1ad412486c90006)) (q (w 0x21fc3cc8aaf142a 0x23fc43b8a5d0ad6 0x36e3bf8f208007 0x1ea4292851f0fc1) (w 0x1c000830d01b6 0x15ac6b885070006 0x1e6452e87ef0ad2 0x23fc43f887710fa))) (q (q (w 0xe50a82490d92 0xa06dc1631079 0xe06080b70302 0x263433389451975) (w 0x25e4166c9f702ab 0x21d447f42ed8182 0x372001c2ed0006 0x105206ec1b30296)) (q (w 0xa7c1ab8cb9175e 0x9c19582c50592 0x374399802d004a 0x1e2c41485e70446) (w 0x1ea43d284ed1e1e 0xba465540278a0e 0x9e12480270bca 0x39a4377826315d1)))))))) (q (q (q (q (q (q (q (w 0x28fc38787071846 0x9a06ec66712ea 0x1e6443e80c10302 0x21d4331887f0ee2) (w 0x2dc6b886c90006 0x21dc52e85690ad6 0x11426e402791fe 0x116292851f0b0a)) (q (w 0x1bc2fd804d0b09 0x1143d4877f097a 0x141c01380458002 0x1fbc2b4856b1ae2) (w 0x1e6452e8a150cc6 0x21fc43b887510fa 0x60412486c911fe 0xe00180c1016e))) (q (q (w 0x21dc52e85ed0ad1 0xe05b800311fe 0x3c3c07981e51e31 0xfdc2e981550aca) (w 0x1fbc2f285b50492 0xba447f87cd10fa 0x5640b18824804f 0x202c59c8263180a)) (q (w 0x264c78e837d15ba 0x199c4be88dd13d2 0x17940228e50809b 0x1e2c15842ed8bc6) (w 0x150402280d50efe 0x124c2f1802b05da 0x3a4026824902aa 0x21fc3cc86c90f9a)))) (q (q (q (w 0x21f43f78875142a 0x3a402680270ace 0x9e47f887714ba 0x9c07482e90099) (w 0x11635c861e804f 0x9a06ac0f31e31 0xc06080b70302 0xde43e740038e42)) (q (w 0x9e0a888cb0b0a 0x9fa079c14d188d 0x21f43f78cc90a4a 0x277c48d824b13ee) (w 0xac615189f084ff 0x21d450a8d3d1e75 0x1c5a176c57d11fe 0x18dc34486b5191a))) (q (q (w 0x3cec186c2a303fe 0x21d443f87c5155e 0x2dc17686c911fe 0x34f44f842ed8006) (w 0x23fc43a8a150afa 0xcac18689f08657 0x2abc43f87c50d92 0xc17688ff10ea)) (q (w 0x199c17e4003816e 0xbf63338aea85db 0x2b92186c6670d0d 0x199c594432b8cce) (w 0xc4e33383128667 0x2b621bdc66708b9 0x199c61243f38cce 0x10563338bfe87f7))))) (q (q (q (q (w 0x265a22ec6671809 0x199c00846638cce 0x5e33380168023 0x32ea00dc6670035) (w 0x199c66b46878cce 0x1b9e3338ce08d1b 0x334a3adc66719d5 0x199c67a475d8cce)) (q (w 0x208e3338cdc8fc3 0x357a499c6671265 0x199c70349978cce 0x2b663338e00947f) (w 0xcda1b2c66706c9 0x199c73943378cce 0x199e3338af295cb 0x36a574c37710d5))) (q (q (w 0x1b9457440db82b2 0x2bae008883e95d3 0x2bce4748c1d11bd 0xa594c44f0f41) (w 0x2b92001c2bd0e3a 0x4741d34b658eea 0x261c479837d07ae 0x15aa5ffc8d112e6)) (q (w 0x3b544644c0581aa 0x181c2938ed70a16 0xaf421782490d92 0x210c52e887f0f8a) (w 0x28e443a8aaf10ee 0x297458848c98006 0x303e47f88771473 0x6c4184c238006)))) (q (q (q (w 0x98c4cb4c258022 0x231a623cb39074e 0x230446288dd0d0e 0x334e6d688b89977) (w 0x23f44a6825117ea 0x15940f280d51e1e 0x1fbc43b842f0492 0x277c2da88ff10fa)) (q (w 0x2dc2f287210e3a 0x30a42b54cd7857a 0xc3068cab19ae 0x32ec47f887714ba) (w 0x10bc060871d1846 0x24e43434cd7857a 0x135a66ec9870d0f 0x3324292851f092e))) (q (q (w 0x7e44d34ce18492 0x292c2e9843319c2 0x17f2670c5b519da 0xe9c3c681910326) (w 0x29444cb826304ca 0x3384675c3d706fa 0x1fbc0018cd719ba 0x308c65d88ff10fa)) (q (w 0x30405b871d0e42 0x142a66bc2bd085e 0x108e4218a5d0846 0x2c640f280d517a5) (w 0x23ac2f284231e1e 0x10bc12480c119ae 0x297438e80030c1a 0x23fc43e87ef10ee)))))) (q (q (q (q (q (w 0x2dc61185b50e42 0x36b44534423857a 0x337600d882499af 0x113c22582ef1059) (w 0x8e446583b90bce 0x9d4137856b0d6a 0x3c3c649849d0a16 0x10bc12480c10d92)) (q (w 0x21fc3e2871d0006 0x23fc43b884314ba 0x2dc2da84230e42 0x179413f42ef857a) (w 0x3b5439544e189c2 0x232c07982a10d6a 0x9fc3fb845116d2 0x16d427082ef0ba6))) (q (q (w 0x2dc36488dd1846 0x1c74001842f0492 0x21dc421887f0f8a 0x108c39082bd11fe) (w 0x6c00b883684ff 0x9c2b544e18022 0x3cc15085d31e32 0x17942288b6905de)) (q (w 0x1f1421782490d92 0x285443b8a5d10fe 0x16d421188ff10ea 0x9e15e80b71846) (w 0x22f2177c46707f5 0x23044628c938d1a 0x17fc34d8ad099c3 0x33d637587070496)))) (q (q (q (w 0xeb45258433134e 0x9c39089d719c2 0x9fc61185b51192 0x10bc06080b70846) (w 0x16d44648977057a 0xaf405b80c11846 0x251c0aa40278846 0x23fc43a8aaf13d6)) (q (w 0x3044bc865f0006 0x1c7401389f7057a 0xc0c088c28007 0x2de00a890a804f) (w 0x135a060c3711275 0x2b320aac5250a3e 0x291469e41818182 0xa2432a8d4084ff))) (q (q (w 0x6c00b8aea8847 0x232633d8626885f 0x28c249dc655050a 0x35aa575c87f0f8a) (w 0x1f946644c2382be 0x369a2dcc6b10b72 0x24a41d383330d7a 0xb82670c2891b62)) (q (w 0x86269dc4ad0112 0x119452d8ddf0a6e 0x1fea29bc92102be 0xfea6a0c0110036) (w 0x119c6cd4d5f99e2 0x184a6d3c3f31ad7 0x10542af4dbf8c0e 0x377e1bf89a69b8b))))) (q (q (q (q (w 0x1af41bf8a750e31 0x25a408088c694eb 0x22f408089049c03 0x37f663e8dfc9c0f) (w 0x1612020c09b0081 0x9a733c7330092 0x38e2736c3d707aa 0x1b2407781411cce)) (q (w 0x3cc77485849ccf 0x13b4228815116d2 0x19c6db4e739992 0x5c66e4db7834a) (w 0x16bc3004cdd8022 0x91c7058cdd0a8e 0x39cc2d985e31236 0x3ec49788fd0a4a))) (q (q (w 0x1b4c2bd856311ba 0x30a2300c9df0d92 0x39e624883e10846 0xac73c84930c01) (w 0x28542b4856701d2 0x21dc43a87c514ba 0x259c4c988ff10fe 0x1439080030e3a)) (q (w 0xab631582ac8c03 0x15f41dc83bb089e 0x104c20e87a08c57 0x85422f84409cf3) (w 0x337409a81c503e2 0x39cc3e7851b0b0a 0xdc4465891b0d92 0x253c176444192fa)))) (q (q (q (w 0x1a4438b846708be 0x24ec22085b319ba 0x246c6c58e0b1852 0x23f441988cb04a2) (w 0x604060837111ba 0x277c080810701ea 0x1c744b3899312fa 0x159c07484910056)) (q (w 0x1f1452e8a150ad2 0x1b5443f887710ea 0xc36480050c02 0x399c27644418e42) (w 0x109c47245b39992 0x234408089728c03 0x20941998a068f9f 0x5bc0b48eb98566))) (q (q (w 0x119452d874d0796 0x178c2d94ed786fa 0x23f476b891b0bca 0x159c68c80fb093a) (w 0x1d9c52e8a150ad2 0x23fc43f887710ea 0x26cc00189670e42 0x34662208e6d0e3a)) (q (w 0x27c2774c4bb13e1 0x4d4795829b1096 0x3ba41d686c90b0a 0x159c4038a15155e) (w 0x183468c88dd1852 0x23fa425c4410e3a 0x3a42b48a5d10ee 0x212c4f48dcb1a33))))))) (q (q (q (q (q (q (w 0xc38e89670882 0x14dc23c891a9097 0x237472488fd04a2 0x159c0748101020e) (w 0x21d452e8a150ad2 0x212c36a897d10ee 0x1c744b389b313be 0x1b243908441075a)) (q (w 0xef438a44418006 0x24e46af8910877b 0x226a425ca510dd6 0x19dc313489b847a) (w 0x159c24886551def 0xa2447f887714ba 0x303c013844111a6 0x3bee25d88f69df3))) (q (q (w 0x33b449786eb150e 0x3ec43a8a150882 0x23fc43b8a5d0ad2 0x3a46234ef99df2) (w 0x23fc43b8a5d0ad2 0x311e77c837d1cda 0x18ac22586e90f8d 0x1c06b80f30b0a)) (q (w 0x1e124810b0472 0x39ca06bc4bd0b09 0xe9a085c5e50bc6 0x1a34315c26704c6) (w 0x3be630386168dd3 0x18ac5f2868d1c4d 0xfcc6e68dde9e23 0xa243158db1074e)))) (q (q (q (w 0xfcc15a82dc9b63 0x540418be90caa 0x24746d881211062 0x2a2c4c486eb0512) (w 0x3c4e1c5800312a6 0x36c21a6c4670699 0x34f44f04db187c2 0x34f42338a889e33)) (q (w 0xfcc34989610e2e 0x247c4af86eb17d2 0x2a246d889e49513 0x297450a856901d2) (w 0x3c4c47f887710ea 0x311c2208003181e 0x2d963758b649513 0x1a1a6d8c62b1b89))) (q (q (w 0x2a24390868799d6 0x2312544c441188e 0x311e58988bb020e 0x3c4e4ba810111a5) (w 0x3c4c703849d0215 0x311c62f8a49048e 0x158c70087210f9e 0x110436486d30af6)) (q (w 0x285443f87c5000a 0x15a42b3802b10ea 0x2a2447f887714ba 0x297479885668057) (w 0x3c6e22088ff10ee 0xcac1a681351e31 0x303c49e89131496 0x2c641b888cb154a))))) (q (q (q (q (w 0x21d450a887f0f8a 0x23fc43b8a5d0ace 0x1c84220802b1512 0x2c4447a402b9e36) (w 0x159c0158b19020e 0x23fc43b8a5d0ad2 0x54c06b402b9512 0x2a943a288f2981f)) (q (w 0x1104524802a8e8b 0x2a96195870e8057 0x89c33f8e13188e 0x23ac462837b0282) (w 0xeb437a86c91246 0xcac6584f1988c6 0x4044608f1b86f6 0x21dc52e8569188e))) (q (q (w 0x30dc2318f1911fe 0x159c5df8c709e33 0x25dc30686c91632 0x2efe34486f50f9a) (w 0x159c23c8b1105d1 0x21d452e8a150ad2 0x2b445df88ff10ee 0x5fc12483ad0d92)) (q (w 0x1104544802b1e32 0x64007890a8057 0x237c4908a4b0656 0x118c63787451206) (w 0x3b9c2ed42e9986e 0xaa220c0ff031a 0x3b5c47e44798bda 0x2d941f945db9236)))) (q (q (q (w 0x2d965f3892e9513 0x3fc3b38a150b65 0x23fc77e887f10ea 0x1794002802b0b6a) (w 0x3fc77387328b67 0x54450f818d189a 0x1cac07f8c64977f 0x7f407983b500a2)) (q (w 0x1d9c52e8a15177e 0x21fc43b88750f8a 0x5443648b6511fe 0x2efe03c88b883fb) (w 0x51c10e8253031a 0x317c47f887f0ece 0x264c46e89df11fa 0x1b4c2bd85630e3a))) (q (q (w 0x149410f8cc897cf 0x3ec5b281471c26 0x17542e9899311ba 0xac2da86c917ce) (w 0x249c346421f800a 0x1caa5f3c21f120e 0x15ac07f80ef181e 0x141c4158a5d142a)) (q (w 0x3c3c2f3887710ea 0x32045b2852511fe 0x1bd401585b50d92 0x2d944608c929057) (w 0x20ac2e98cc90a4a 0x1401585b517ce 0x16ca415c479043e 0x87c4638ced0ba6)))))) (q (q (q (q (q (w 0x142c78b45b38056 0x297442188cb0d6a 0x23fc43f88770f8a 0x1bd423c85b51e1e) (w 0x15aa5f3c5e50056 0x292408288d3093e 0x1f1452e8a150216 0x23fc43f887710ea)) (q (w 0x174c3fb84ed03fa 0x20ac2f285b317ce 0xac2da86c9043e 0x32aa10fc00508f2) (w 0x87c0bf8ced0e3a 0x175434689928b67 0xac48389270b66 0x20ae01084de8b67))) (q (q (w 0x28543f7856b000e 0x21d443e87c514ba 0x1e2447f887f10ee 0x20a441687f50eb2) (w 0x179c2e885030a0e 0x16d400186c91992 0x16cc0bf80050056 0x189a003c21f08f2)) (q (w 0x19542ff82e10d42 0x1c9424c84d68d43 0x1fbc2c28153029a 0x23fc43a887d142a) (w 0x147c38e81dd103e 0xac36480070a4a 0x1e2d9800508f2 0x24e44ef868d1221)))) (q (q (q (w 0x1e267138a4a8eb3 0x240a3fac24b1236 0x20a648f89670d1a 0x4d441483e11b6d) (w 0xc36485250b0a 0x30a414486a0905b 0x20a41f088250106 0x124409081110006)) (q (w 0x1fbc41680e90ad6 0x297443a8a1510fa 0x2a9a350c8ff10ee 0xd344d34be78d3e) (w 0x10cc0d08be707e6 0x1c1c38585ff0bfa 0xf8441686a10dd6 0x1fbc2c281351052))) (q (q (w 0x23fc43a887d142a 0x332429287590fea 0x16cc00385d50ba6 0xac2da80030d92) (w 0x1e10f800508f2 0x15aa0d0c71d13bd 0x3cc2c2810507fa 0x1f1452e8a150216)) (q (w 0x23fc43f887710ea 0x264a2d9c5d308a2 0x1c7400381f90f12 0x1444158db48d43) (w 0x2da4079856b0b0a 0x1f1452e8a150fde 0x21fc43b887510fa 0x140c283845111fe))))) (q (q (q (q (w 0x5fc00286c91e1e 0x1a840a885b302a2 0x87c00385e50e3a 0xac2da86c9000a) (w 0x2eec4eb400788f2 0x14ac1e581350536 0x33242328a5b0a4a 0x399a10fc99d1222)) (q (w 0x21fc43a8767142a 0x13b477e88ff01fe 0x16d42e8821f0bca 0x1c736837d0056) (w 0x16ce23c88d1133a 0x23cc77e85d3043d 0x277c6d88a9f01d2 0xac2da88d10b66))) (q (q (w 0x25740038e6d06fa 0x117210fc4790006 0x24e4140828701b6 0x39ac21c8a8881b7) (w 0x36c5ff85d513be 0x257449c821f02fe 0xeb423c802b0006 0x87e0038e6d06fa)) (q (w 0x10dc199837b1a25 0xf3a2afc37d0abe 0x29ea2d9c2651746 0x1a86231837b0666) (w 0xa043acce1b0755 0x1e341e5819506f6 0xadc3c6478986fa 0xa0404487588feb)))) (q (q (q (w 0x20ae0b187f48eb3 0xc4b38ceb004d 0x3bf4074855e905b 0x2a7c76b85db0b66) (w 0x176e1be857b03ae 0x238c53dc4151495 0x4d452d4a8991fa 0x1b2477e891b1c26)) (q (w 0x31bc2d989969747 0x2e8a5ddc37d14a2 0x2a2407d8bbb0466 0xeb42bd8cbb0bb6) (w 0x176e4168e6d06fa 0x9ea5d1c3c90e29 0x210c2b58617020a 0x30a4604884d14ba))) (q (q (w 0x181c5d1845d05fe 0xc3c4829b13e2 0x94473689251b96 0x253c0bf83ad009a) (w 0x6443fa88248f13 0x1dfc3c481110242 0x94454485d30a82 0x9244168e6d06fa)) (q (w 0x176c0bf8ceb1956 0xeb4015821f0e3a 0x56475c4541800e 0x1a844908ee10796) (w 0x1e264a7837d023a 0x5641bd87591049 0x253c1be878d0796 0x214c0338dd88eb3))))))))) (q (q (q (q (q (q (q (q (w 0x2e8c60484bb034a 0x125c3ac829b13e2 0xeb40268921124a 0x1d66736878902fe) (w 0x444090882b1049 0x176c67585410eb2 0xdf410f871d105a 0x7f46644007800e)) (q (w 0x17342e88f3909da 0x2d94292802b0b6a 0x172c2208d2e83fb 0x14940a385b50bde) (w 0x285443f876716ca 0x1f3210fc8ff10ea 0x241467e86b50a16 0x3ec6238f0f048e))) (q (q (w 0x16d4364821d143e 0x1d9c3e28b650a4a 0x21dc4218a5d10fe 0x7f410f897311fe) (w 0x317c015896b118a 0x23140fe821f12e6 0xac369857b0ac6 0x25ca0fec00712d6)) (q (w 0x87e003802b0bda 0x21d450a89a30b09 0x92c482815111fe 0xd3448244418d92) (w 0x268c69e8a3b026a 0xcac525454192ee 0x35424c856a8bb7 0x1b2460785b51ce6)))) (q (q (q (w 0x125c06e45ed8ba6 0x239c2f681550922 0x297443f87c512d6 0x285443e87ef10ee) (w 0x25f42f488ff10ea 0x1c10f802b0e3a 0x21d450a85410bb6 0x25f410f844111fe)) (q (w 0x1c49181fd0e3a 0x1c542318a3e81bb 0x1c744be81fd8dd6 0x1c49180dd12d2) (w 0x33240a08c64800f 0x3762e885cd0b6a 0xbb210fc1631505 0x2e2a220c36306d2))) (q (q (w 0xb439580f30376 0xdc40c083930ad6 0x1f1443e86c90182 0x21dc52e887f0e7e) (w 0x51c63240f38ed6 0x11ec1cb41bb8d92 0x1824012802d031e 0x21dc52e856b0e7e)) (q (w 0x1b2436a887f0ece 0x17ac4ef4541933a 0x17b40a08d8e8bdb 0x297450a81bb0a82) (w 0x21fc43b88750ece 0x11e446887cf0daa 0x1c74003838b0d92 0x259c29b891a8377))))) (q (q (q (q (w 0x15060bf89671c92 0xdd41c884131c21 0x15ac24f86070e56 0x46c41245ed94ba) (w 0x296c2a0821f070a 0x39240af824308ca 0x87e0bf89671236 0x29741fb8df30a15)) (q (w 0x3c3c47f88771086 0x5fc124802b0b6a 0x1c744ef85eb0bca 0x29ca1fbc1bb08f2) (w 0x275c23f837318fe 0x27542248dc309d6 0x30dc3ee873f155e 0x23fc43f88751492))) (q (q (w 0x41c2e9841f0446 0x1b242f585e507ee 0x924003802b0b6a 0x11e44ef81bb02fe) (w 0x2b342b543f78e3a 0x33242f385071066 0x3cc41045418b6a 0x16d42a081dd104e)) (q (w 0x3ce43b8a5d0182 0xdc40bf82491196 0x1cfc6e1887f0f8a 0xfdc529837110fe) (w 0xac38e81bb08f2 0x349c46e41bb800e 0x1cf4157833a87ef 0x11dc236841d0f06)))) (q (q (q (w 0x14ac40f83730c62 0x32cc1cb85250a5a 0x3c3c2ec818f0726 0x141c012802d0002) (w 0x2abc37c856b0c12 0x21d43b3873f14ba 0x40436a887f10ee 0xc364871d07ee)) (q (w 0x17a4003802b0b6a 0x285463240018376 0x21dc43a876714ba 0x40436a814110fe) (w 0x3c6a157c0070d92 0x237419dcc3708c6 0x230445d88c70e3a 0x27c2000c001055e))) (q (q (w 0x317c12b898b18de 0x7841848097018a 0x1cac3a58769037e 0xe5c35a802d0c62) (w 0x107c6e182331422 0x14ac2c281450276 0x1be42b58cc90a4a 0x1dc452e8a15155e)) (q (w 0x21fc43b88750e7e 0x15ec2b183f70daa 0x17a42da86c90da6 0x1c08381d70376) (w 0xac00085d30baa 0x1b240a0889e837f 0x17b42618a4083c3 0x1cfc55788d311aa)))))) (q (q (q (q (q (w 0x21fc43b88751492 0x1fdc568868911fe 0x17940f0824911ba 0x41c2ea85d3037e) (w 0xac2da86c90002 0x7f447e4001800e 0x6fe47488e30e3a 0x3cc44c941e184a2)) (q (w 0xc2625d898a855f 0x17fc29d82af09ae 0x23fc43e87ef0e3a 0x7860dd800103c2) (w 0x2b8a06bc14f01ad 0x242b583910932 0x179427686c901ae 0x2dc0fe40098492))) (q (q (w 0x31bc174810f0236 0x7f205bc5e9043e 0x135c25d8ee91282 0x179478785030a0e) (w 0xc0f0871d016e 0x5fc12485e90b6a 0x447f887d0fde 0x36ba05bc02b0376)) (q (w 0x57c29b8a5b01d2 0x2de05b81be83c3 0x5fc00180091205 0x297443f873f083e) (w 0x23fc43a8a1510ee 0x14ac3188914837f 0x17a410fccc90a4a 0x24125817f0492)))) (q (q (q (w 0x28545578dc30d6a 0x21dc43a873f14ba 0x1b2420f88ff10fe 0x40bf81bb0b6a) (w 0xac05b85d3000e 0x254c637890285d3 0x31bc0df43f792ce 0x6fe001896712a6)) (q (w 0xf6c0f08009043d 0x370c35a81bf055e 0x1cfc52e8a15155e 0x23fc43f887710ea) (w 0x174c174841f1336 0x5fc12480b70baa 0xac2da86c90002 0x60dd85e9000e))) (q (q (w 0x1fcc3c282ad10d5 0x42407a81810e52 0x115c22a85070ad6 0x28c478783bb0b0a) (w 0x1c7407985e502a2 0xac2da80030d92 0xdc406081bb0bd2 0x21fc3e283ad000a)) (q (w 0x21d450a887714ba 0x26003800114a6 0x1dec435860f04f9 0x2e2c39987250fe6) (w 0xb420c81db0852 0x175453583910ad6 0x1cfc52e8009020e 0x21fc43b887510fa))))) (q (q (q (q (w 0x294c0608371000a 0x1b240038001075a 0x601585b50006 0xbb2003c2891cd5) (w 0x232a004c46108b6 0x51c4da402b86e2 0x3062998710816f 0x28ca079c37b0ccd)) (q (w 0x1a4c55241818cfe 0xfd443541bb8d36 0xe443dd87330c1e 0x39aa0dfc56b0726) (w 0x5c00e41db8502 0x32d20f0c0110036 0x25841768c030706 0xdec56c86890d26))) (q (q (w 0x247c524818112be 0x9f65d288c6843f 0x1c2a156c1c1066d 0x1a3448342af87e6) (w 0x2afc46389930282 0x50446e42e9826a 0x296c6e283bb9236 0x4d455f82e906fa)) (q (w 0x9c38e89b51a32 0x49c41d42e98002 0x241a1fac8bb022a 0x231c47481411e12) (w 0x2b544c544198af6 0x8cc2b5818f004a 0x33b42e985c701f6 0x13c24288c71326)))) (q (q (q (w 0xeea214c6c90afe 0xdf40798a5b14a2 0x297450a8abf0852 0x21dc43a81350ece) (w 0x1c7447f89b510fe 0x9e013800105d2 0x26d4174c1411a1d 0x9e0008027118a)) (q (w 0x264c2148c4319d9 0x26d4736871d118e 0x21dc52e887f0ece 0xeee47f8875142a) (w 0x26d41dd82e91189 0x2372013c001004e 0x2314460871d0d1a 0x2dc4da8151117a))) (q (q (w 0x1fd2013c001004e 0x10e41d142e986fa 0x24e41be845d01b6 0x54442540db87c2) (w 0x26d409a80db130e 0x36e001895d13be 0xeee24884231635 0xeec6e58db11851)) (q (w 0x254c34389668777 0x371477444298006 0x201c50a857f0612 0x2afc36483bb0ace) (w 0x115609a80031516 0xf3c15b8a511049 0x15fc184837d08ba 0x4842b48807142a))))))) (q (q (q (q (q (q (w 0x10a422a80e90222 0xc3648a8b157e 0x257a214c9b5026a 0xfcc5308b110cee) (w 0x259c481824b069a 0x12ec6134455923e 0xf84774862b0d1a 0x15a42bf80e908aa)) (q (w 0x21dc43a8a5d142a 0x10a41d6815111fe 0x1b2406d89b5026a 0x1c84013871d0006) (w 0x2c443e644298002 0x10a447f887714ba 0x28fc50144298e3a 0x26d43758135102e))) (q (q (w 0xc48f895312ce 0x115e15b882488ab 0x116e4298aed0afd 0xa6c4f88c090976) (w 0x5fc364804d1e52 0x26244218f10809b 0xc242bf8d29102a 0x371437586c90776)) (q (w 0x4d455f804d08aa 0x2a2c000871d136a 0x3ca2026c003004e 0xb5a1ddc99308ae) (w 0x20c404182b506c6 0x292c20a83a107e6 0x13408881210776 0x11544da8135157e)))) (q (q (q (w 0x9c38e80031516 0x31c2b5404d8002 0x1ba446f8913092e 0x9243758a871a52) (w 0xff2063c3e102fe 0x92467a88df0b8e 0x15ac3758a8702fe 0x20a477480c701d2)) (q (w 0x29744218a150afe 0x21d40a8814d02a6 0x13447f89b510ee 0x1c7400186c901b6) (w 0x10a40008721004e 0x12dc1fe8c04809b 0x116c60440c78b8e 0xa6c4bb86c91346))) (q (q (w 0x19fc3e68e5d079e 0x2544545896901e6 0x4d44be89230006 0x9c38e804d136a) (w 0x176c47340db8002 0x28541a6857f018e 0x21dc43a824b14ba 0x5340a988ff120a)) (q (w 0x26d409a80db02a2 0x134491897312fa 0x5fc124871d0852 0x1c8400086c9004e) (w 0x15fc25d89d6804f 0x1b2436a8875142a 0x30da026c7210002 0x7f446e40db86f6))))) (q (q (q (q (w 0xe2c0808e011182 0x23521ddc0270e3a 0xf4c344829b0c66 0xdbc460837b15b2) (w 0xe42214c1810d6a 0x237421488dd1b92 0x21fc39f8135118e 0x1b2443a871d155e)) (q (w 0x23fc1dd8001136a 0x1b4c20c4429804e 0x13c37c8563018e 0x1b2443a8a150afe) (w 0x23fc43b8a5d0ad2 0x2452063c9b50276 0x1c747748c6f0976 0x1b2443a8a150afe))) (q (q (w 0x31c4da814111fe 0x9c02683bb0852 0xd342ed40c78002 0x4d438e88dd0777) (w 0x370c45d82471182 0x23fc43f873f06e2 0x26d40a888bd009a 0x406380b7004e)) (q (w 0x254c10f8966816f 0x94477d40c78d92 0xc961928a328833 0x2afc0798ee91df6) (w 0x31c20c830907b6 0x21d455781350006 0x41c074871d11fe 0x240c1dd88e4818f)))) (q (q (q (w 0x2452184c91f12ce 0x3ba425d89410776 0x5443a281350e3a 0x21d450a857f018e) (w 0x26d402686c911fe 0x1c8401381070002 0x15fc0838efb016e 0x1b2447f8875142a)) (q (w 0x3502026c0270002 0x4d410f40c7802e 0x1c740018967155e 0x26d436488ff10ea) (w 0x87e00189530002 0x347a20cc0171849 0x28fa214c2491b92 0xf6c1e68abf1026))) (q (q (w 0x21ac1b7898b0dd6 0x10a40a5873104c2 0x126478785b713e2 0x92425d84b7092e) (w 0x141c027813502fe 0xff2130c56b0ad2 0x9846e185c706ea 0x1cfc0bf8249043e)) (q (w 0x28542bf871d10fe 0x44da86c910ea 0x15ac2b48721016e 0x23fc43b8a5d009a) (w 0x10740ea421f804e 0x29ac1c881bf005a 0x15ac10f8371029a 0x13c38e804d0ad2)))))) (q (q (q (q (q (w 0x1cfc52e8a150afe 0x26d443f887710ea 0x2dc0bf824911fe 0x400186c9004e) (w 0xe13586228003 0x9e041815d0349 0x39da026c1570559 0x5bc41e40b78932)) (q (w 0x3fc39941bf82d2 0x6402641d581de 0x2974303850a843f 0x1d140d242619086) (w 0x17fa156c0e9020e 0x2c5c17644298a8e 0x1cac79c44558012 0x15ac2b380f50212))) (q (q (w 0x12ec5e2857e88af 0x195433b804488b7 0xc7c17640459a52 0x2abc59289ea88c3) (w 0x197c36488ff10ea 0x71a000c0010cc2 0xc940794477826a 0x57c12581a8864b)) (q (w 0x248c591894a82bf 0x2954604447984c6 0x1fa426d45039a7a 0x23ec07d88da8a5b) (w 0x290452a8d3c8a6f 0x16de4bb89a30d9a 0x176612885a90351 0xf2c16b831506f5)))) (q (q (q (w 0x23cc07d88d08bcf 0x17b6455845c8bd7 0x22f22f7ceb51949 0x3c3a304c8df01f6) (w 0xccc0ed45078a0e 0x127404a8a5e83b7 0xa1c2f640958ba6 0x26c2307c94b0502)) (q (w 0x48408888ab0fea 0x25d45c48bd28ccf 0x199e1be86668d0f 0x26c234dc285168d) (w 0x15aa0abc15702ba 0x19c26d46e98e6e 0xa6c40c82d70fda 0x21b42818d3d04d6))) (q (q (w 0x41b189ef0976 0xd8c18646f9892e 0x2c140e1430d8d26 0x3fc08541c385da) (w 0x252439d8a150ad6 0x38e43b0875f14ba 0x51c24b80791456 0x94c2fe410b844e)) (q (w 0x1d665a48a1e8e6f 0x356c497476b8ad6 0xd8c15a82de8f07 0x8cc5af8ba68f13) (w 0x2e9c11987588f1b 0x1d6647d853711b6 0x27bc4368ef30a05 0x21b44f747f386c6))))) (q (q (q (q (w 0xe0408883a704d6 0x1fcc04480831362 0x26c23f9c94b07e6 0x44409083a11bf2) (w 0x72c69147f5834a 0x223416a825a8397 0xe0408881cb074e 0x1fd404480831362)) (q (w 0x92c4a583f306c6 0x19f444641cb93f6 0x72c385870f0dda 0x36b412589fb0852) (w 0x8cc5b041cb8496 0x236c47d853705ab 0x173c54388fa8feb 0x208613f8b10903f))) (q (q (w 0x188428a83631a75 0xeac5f984230666 0x108e32a8289023a 0xd8c16c8347171d) (w 0x26c21a3c94b0666 0x45417082d900b2 0x37dc1d58a070882 0xa244a58655068e)) (q (w 0x20a625d89ee868f 0x2fb44038a150b0a 0x252c2b184231252 0x2244d8482b8dea) (w 0x1882013c027034a 0xbb2416c6770caa 0x173c3fa484b8d06 0x2d1c17647f591f6)))) (q (q (q (w 0xcf41f98df717e2 0x2da435c2dd05c2 0x369c1d5489f829a 0x224041882491ff) (w 0x252601482389243 0x28542b586171a7a 0x1fa43f38a5d1086 0x266e30384bb09ae)) (q (w 0x26d608e83330755 0x269a50fc72b1cdd 0xeac219862b11fe 0x135c2ee889e91ff) (w 0x12ec4fe89ff1a7a 0x2f8a44fc6d1181e 0x3a5a515cbe51536 0x136c58881550042))) (q (q (w 0x28543f7880f15fe 0x5340a98841108e 0x12ec727886d0c2e 0x185a010c4970c0e) (w 0x2a9c4354a559a06 0x1a24447486b8512 0x223e25d8c7109ae 0xee252fc1d509d9)) (q (w 0x3a2440e4a6b8f7e 0x3ec119876a9507 0x188401e8e1c9513 0xaa41df403d8c46) (w 0xa041764a8b8986 0xccc1d283ab06fe 0x268c5e28d3c9537 0x2f342b34aa592ee)))))))) (q (q (q (q (q (w 0x2c4472b8a04954f 0x20643998a5d0fda 0x27f422d8023102a 0x246256ac6d10042) (w 0x22dc0858ae398aa 0x15ec2b185af0e6e 0x446d875913ba 0x2c445228c0e8217)) (q (w 0x303c25e8bc4948b 0x2f144974b478da2 0x2d96661818c96bf 0xfea5c5c7ed09b9) (w 0x183c1d34b8f99d2 0xf541be80010cce 0x183e000899111b6 0x183a333c5a91af1))) (q (q (w 0x76c1bd460f9ba2 0x26c415b83cb08c6 0x76e2af8115024e 0x44a585d511f6) (w 0x24622afc3d506fa 0x2e8e09a814114b6 0xf541be894b03b5 0x2f244f741db8002)) (q (w 0x157c5d181db0a6e 0xf541be800102fe 0x157e759875e83b7 0x27ec1ea894b14f5) (w 0x44c881db0002 0x2abc52041db9ba2 0x2e9632b8aa294f7 0x32fa0edc1db0c1d)))) (q (q (q (w 0x33c448c460f8dfe 0xe9c37c86bd02a2 0x44a5811d136a 0x1adc1d88c088df3) (w 0x201c40786f7155e 0x17545888821154e 0x8413586f911f6 0x279c4f784970c0e)) (q (w 0xeb400286d10caa 0xec60bf81db0002 0x1be454d82810619 0x44f3894b023a) (w 0x223c3368aa6861b 0x201c55784970c0e 0x27bc588880d0fda 0x279c18688fb0baa))) (q (q (w 0xc3637a86d10002 0x1c5422f844105c1 0x1ae424789190106 0x24a401e81510242) (w 0xa2448e84231056 0x1b442b183b1061a 0x40ed86f51296 0x42c1a389e6861b)) (q (w 0x14368830d0eb2 0x42e00081db075a 0x20b40448083091d 0xa2448e865510d6) (w 0xd1e41089ee861b 0xc344f387f31495 0x5440e589188763 0x44fd83b1026a))))) (q (q (w 0x17f410e876a8397 0x23ec21d8a2b01d2 0xec600084971512 0xa2441686b91a51) (w 0x236c2d783b113ce 0x27ec2bd85630396 0x42c00089dd0002 0x34f44f7410b83b6)) (q (w 0xec63af81cb942a 0x8f403c8423831a 0x158c2d78737116e 0x1d640a389dd0af6) (w 0x35bc00111b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1044961022799544357),(2,1491011),(3,1031427681043259561),(4,860288145685758111),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,144297005627761391776149103903480511496216),(19,41209800251171560145372891901750034552),(21,1396163716932083743),(23,130868728892618215167950853),(29,65893393982529255817584773),(30,8560320698774942154901),(32,59243416400319521383055493),(34,139103590449321),(38,48967399368654731315675283),(41,128450951049373550557331463),(47,13826056335),(49,118761685926023),(74,250089580450382447322631143441),(82,539803820480350808250998997125),(87,389300641935207681905832873525591345864708),(91,262470492295739758674184388614),(96,16778911943),(97,113260906135695),(99,981897982156013608),(102,129757943029936),(103,7637744768021773295756),(106,262471398990104467994314973190),(107,1540295949585473543),(108,10404368998033204142103),(109,139100503244962),(110,255945842735258194862160674779593890403189181603061780),(112,14027448510),(114,231980319633811849511895247523618401842687926962634756),(115,8080475631340185878675),(121,6789226072426266509462),(133,41209800280884839215740573529110388788),(152,954848893111279751),(170,1477237858758156356),(171,9150301217023463555192),(175,68010047175525681025196180),(181,9150553421901131186296),(188,963857191877664901),(189,963870386419859607),(190,1616849445528829960),(192,2072749),(193,1261055727171264537),(194,1013428677374107793),(195,227806659411078104409348145160),(208,138553498476640),(221,1139542111391334557),(223,8264965591174996852832),(225,56826192026963158104268957),(227,824256599485046934),(228,120411020517511),(229,1860122993599635478),(231,136903493353625),(232,1387141674270367764),(234,15089819494548301324294),(236,19608161693956502602497815978887585814),(237,6678482520200327110710),(238,12839492374438441771036),(239,7951437456570546440298380358909958),(240,981897982155915292),(242,12101532534548031938567),(244,837758051981418645),(254,16980041890),(255,886400735498763035595321565225),(263,1126023616397566107),(271,5903674262249740075155),(278,711654512695975969),(284,215421516141055859897210675204),(292,548888),(300,116561924366501),(301,1139538264174731440),(302,123709488275604),(303,16980099247),(304,15385052988466640101453),(317,10773132750418941878276),(318,6715317487940734992405),(319,187473645461526),(330,810742502202318980),(331,1026915284316102788),(332,1026919682631049348),(341,262460819745340580137078677510),(342,3732342222063664866699353446924309),(343,1139548156826337442),(344,1134975279509610535),(348,95668787273862),(349,100067236438150),(352,1949923),(358,99514124689462),(361,8597029514596345782420),(362,3394583731475480494100),(370,1643850149081956356),(371,11364333886018043682836),(372,6752323575429251383431),(374,102266259734690),(375,105014904504479),(382,55617340025844523399823508),(387,95668787273871),(388,50780788057526128905273372),(390,9335083926778918805657),(392,126034501461787381667758092),(393,105015844151461),(395,118211795460249),(396,1135034664748851407),(397,1139547610291798184),(402,5131905246972921613737127125893268),(405,1139514621251829917),(406,7261870196598804012843447135625254),(407,16643973207),(408,15973408927),(409,851279847053607069),(411,401140935628019559488103301268),(412,108203214755541699262930991),(413,139100503163037),(416,12752134319),(419,74957828489598844862636054),(422,96218006151318),(423,71937838568131166416920721),(425,1139538264443338916),(434,6678518580888015708305),(445,105015642783906),(451,1139534964633067667),(452,837769598330101906),(471,1387137825308483604),(472,1265647842786730006),(474,1396149973036613654),(477,9334782172408268955798),(478,1396253327129624598),(479,257522661221262928768196198422),(481,105015776960646),(504,589428548463732511108972005697780283940902),(505,1139514621721690274),(506,6678405983748827086872),(507,756672910743371806),(509,95669055668383),(510,262470492369558261266127536146),(511,130870721258093759498174490),(518,3813588059840019816599085891077015276278243349),(519,123709488275606),(522,9334903782793958301858),(524,981897982156128310),(529,74957828426515460569350152),(532,15101190304),(535,981897982156111924),(544,102266461036706),(545,138551150149788),(547,136904768659609),(554,453138648998012049449500778646),(555,6896328782291059806809152731652102),(556,123314344715807602564980802),(557,35667149065321336745263112),(558,6789226077374270161046),(560,1067455377946484898),(565,1121500773102297223),(568,6288279922263919320058283168022535),(571,824256599485046807),(572,824248351939559476),(576,80273342496835),(580,887298196832829572),(581,896305396087570564),(582,950348591616016516),(583,124804368744580),(592,11953940565911115702276),(597,125358554316997),(598,116561924366468),(599,125358017388676),(600,125358554259588),(601,1026937276964839556),(608,1783483730783207455),(610,15053002578593220976646),(612,13826056326),(613,14362927238),(614,138553498501241),(618,7859141737249454194841),(620,136903694655641),(624,119860593524838),(625,139103590383803),(628,2029313002488157380616),(629,1387164214124453908),(630,15053020595190753755202),(632,923326993851793540),(634,932334193106534532),(636,12101519022650443505689),(637,986377388634980484),(638,119860593524899),(641,463926292795146262),(643,2515281263158786803703399991230492),(644,7261835529744121302002566739337252),(645,107606942200102012205047885),(647,15385147562957692182545),(659,13208332683068297371689),(662,1873554624288948232),(667,9150287705672744869909),(672,462801633230767019114191628351637750530054),(687,154488296628246),(688,981902380739747986),(707,138003206561927),(712,7969961829224420925593),(729,64684320575458385245487256),(731,54405720634784421385764886),(732,487304788704805880716195716177236995883038),(733,309517654471344368206515503124),(734,16711876713),(735,1139548155484020891),(747,7859141737249454235781),(748,75263934134592488791523476),(749,139099899183261),(755,3833831032339546779526326211854472),(757,8264843990133075779605),(758,5030493198955106028512255415451768),(759,1338772745269375909794621639671812),(765,6004316231099598000573751083728900),(768,756690507694317608),(769,70124486759215669168898182),(772,5829873772402676318229),(773,1868003),(775,126035128849273412012187716),(781,136903627808918),(782,1139536614101786781),(789,101167217795220),(817,6789226075725002719382),(818,1139529467276050580),(819,1121520014622793881),(820,846777897163571333),(821,1130504673687797908),(825,1639370194458083372),(826,1639378441399271468),(835,564555063376437202751345442836),(838,139100368945311),(839,201218077605934),(845,9335097462319832473769),(848,472948712347041113383357358228),(854,170432557146134),(859,614064203278848417829636186167),(883,9335178503470605254818),(884,3136252751050656874504),(893,14698561690),(900,86871619936289),(902,123709353615513),(914,1751936540138848260),(915,229254349103124),(916,1769950938648330244),(917,1787965337157812228),(918,886396201694690895436865437737),(919,124824173590529663033212935),(920,1823994134176776196),(921,1842008532686258180),(922,2150158270771006118234128973406212),(923,123709554925713),(924,3800452665381587591190),(925,3383607),(926,1751958533056086060),(927,3547445),(928,126941269622481847775969294),(929,15237542059880044871702),(930,725163659088871452),(931,229254349103172),(932,3219725),(934,104465954168995),(935,3318031),(936,3481873),(937,3547409),(938,124826092160020613624643610),(941,851279846248276125),(942,1026940575633998021),(946,3514649),(947,3547417),(949,26297272829385728552280084),(950,3416349),(951,309516142871316449359024087069),(952,3547421),(953,3383583),(954,1076461478293684399),(955,3514655),(956,3547423),(958,3252517),(960,1010196854899861889354893475906),(961,2393581855892524277889757169893401),(963,3252519),(964,8560118008751278063751),(966,4612068840340310900756),(969,3449129),(970,3481897),(971,138003005079700),(972,3547433),(973,126035017979635242799349786),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,1842030525603495980),(978,14499618272979467206722),(979,14794766178158820032578),(980,14942340130748496445506),(983,815235655193903188),(984,824258248953725061),(986,2531609),(989,11363649242107861958661),(990,62870636653085369849487502),(994,3547447),(995,1878068122742439986),(996,3837337145231918268424),(997,1801508028924248122),(998,98964368818228),(999,8264952076524132671509),(1000,7932928714643804070023),(1006,3547457),(1007,3252549),(1008,64382089111547529435299997),(1010,108203214755541699263193167),(1013,2695489),(1014,3481929),(1015,3514697),(1018,74959156884871126780125206),(1019,14610298737421724516418),(1020,80273342496875),(1021,756685010740740136),(1022,1026900988382969956),(1023,954843394345042004),(1024,262472305868950137102397882384),(1028,1135011021691650204),(1029,8449437547608159715461),(1031,3514709),(1033,1139511873076871343),(1035,828762948898250902),(1037,1607802660835196936),(1039,626473226892528611492075642965),(1040,3800484193329906098198),(1041,76473745596095335159365794),(1042,1134987379439861884),(1044,136347495620679),(1046,1139536614974103716),(1047,963850593599782998),(1048,819735405523927094),(1051,80273342496870),(1053,684627416702812184),(1054,1008886589873487968),(1055,810728206269186100),(1057,3416421),(1058,3481957),(1061,9335119980315284979874),(1063,3449191),(1064,3481959),(1069,11363433064927097757716),(1073,657604719426961424),(1076,139102919524565),(1078,3800484190580992409622),(1079,881506399244266231986032812052),(1080,138548934582325),(1081,3209981195945246973981),(1084,3449209),(1085,136904298659993),(1088,107598382910851808959569961),(1089,126034354072493372836585513),(1090,51177427936563469212387987540404125700),(1091,51177427936563469212387987541813526534),(1092,68915560935102388437680265),(1093,3416445),(1094,1117012568181407864),(1095,59489606026102803654481591278815076420),(1096,10957852425724613115940),(1101,702640708921819161),(1103,465560778445863940217352858378621157916727),(1104,7268841412844082880644),(1108,139103590326429),(1109,9150409303414520447096),(1119,13208413748962577801223),(1124,1044961020786090148),(1125,1396163716932059167),(1132,981897982155882520),(1136,118761550553109),(1141,810716106271916062),(1142,12654997893409333985302),(1151,9334881263696175464596),(1157,711649014467035166),(1168,9297920205609078169724),(1170,1130504673687732372),(1174,1071984270032773325),(1175,1540278906014588953),(1177,1139547607204798626),(1179,1860043276791889942),(1181,125907236135081),(1183,31133566403654604560826376),(1185,15237433991081509568534),(1187,13208364209366676987945),(1188,215421516141055864845348560917),(1190,229253879308365),(1195,36574359943351278141587476),(1206,828761848245551251),(1215,1062977069301235887),(1216,136355080077353),(1223,136903627808916),(1227,828762948696899746),(1229,141574580498294928820907294337747239993372),(1231,37887561961829607508515083702670434452),(1233,98961885552692),(1235,139100704653470),(1237,1261023840260243476),(1238,125352446599209),(1240,1116972980930379896),(1242,55617266207344130883035289),(1248,139101979713693),(1255,8412530502476195242009),(1261,1008926177124515936),(1266,16980410468),(1270,31133566412661804285370376),(1274,257506036793998641153001570312),(1276,103366442524835),(1278,188023401332823),(1279,1540287703919812687),(1280,828761848849604741),(1281,855785096552554646),(1282,123314344747336099095494722),(1283,6936804533563372576901),(1284,6383316631413488566420),(1285,1265563178176659478),(1286,28412966809682178847457288),(1287,3800466176179530096665),(1288,11363577188362718978073),(1289,11363577188362450542617),(1290,3383639),(1291,2810185),(1292,18740379517029239962648584),(1293,292179541232660548004851425302),(1294,113260906021007),(1295,2150175607069896720337864199553028),(1296,1949907),(1297,15101264079),(1298,65892360838755939798630540),(1299,2810137),(1300,3468379729263694389268),(1301,5131915150795910010459567774408772),(1302,1540282755446104086),(1303,1139540462594072724),(1304,11437373172956055117855),(1305,2072812),(1306,972895731106177177),(1307,689133764974657566),(1308,229254953140309),(1309,1540278906014588959),(1310,11363464594523139842073),(1311,1139548157497426082),(1312,108203214782563847118823494),(1313,1013427028241064089),(1314,35667038335313450161856519),(1315,1391646373744869408),(1316,2072805),(1317,2072764),(1318,188571948974100),(1319,833250051756556328),(1320,16980025517),(1321,206716307046455),(1322,31435797993686594593783844),(1323,2548021),(1324,828762947891486870),(1325,828762948696793238),(1326,3416405),(1327,2150158272886700134584116373004294),(1328,16980476092),(1329,8412724170455587283040),(1330,7859263343234412232836),(1331,689132662241525788),(1332,107598235332395619655786537),(1333,15348222528170928521238),(1334,9150274193224595308596),(1335,16980418748),(1336,118761551200403),(1337,262470492037476332793191841836),(1338,855783447016603810),(1339,14942159953224739758086),(1340,959370087072440467),(1341,124825944802264998271033414),(1342,1139538264442929327),(1343,16980590653),(1344,1026919679208005684),(1345,1544748417559986184),(1346,881477691019384337815200112738),(1347,139104999612573),(1348,3210116312180875042841),(1349,31435871731106798842855431),(1350,3416373),(1351,833250050884157480),(1352,833258850064728118),(1353,16980222140),(1354,2793781),(1355,3136252766445698842644),(1356,3136252767545411797012),(1358,31435797993682745161973780),(1359,16980025501),(1360,1139511323186667673),(1361,136904768397481),(1362,54405499197276198914932744),(1364,16980082797),(1365,3189150858733424164177580376726053472253952017),(1366,123709554942105),(1367,3383655),(1368,2941285),(1369,950360688727212182),(1370,139102919516314),(1371,1013428677374107801),(1372,8264974595073636040744),(1373,8080394567646874615950),(1374,137453651599507),(1375,101166009729078),(1376,138552827191382),(1377,9187433413538822389784),(1378,1121498015665127448),(1379,138552692973652),(1380,2531625),(1381,1337603178216423456),(1382,15089819494550180372486),(1383,10921215642752396894246),(1384,2072814),(1385,83572547723273),(1386,649855940775864581857919540781274698720377047815135838214),(1387,8449437548707872874653),(1388,1139541559890772130),(1389,1387141674270367780),(1390,828762948898160788),(1391,139102919237789),(1392,1126020317460029597),(1393,9150598489233888837662),(1394,1126030761008660642),(1395,1139536064345972893),(1396,15237573619715274137655),(1397,13909236878833135034399),(1398,3514711),(1399,2810167),(1400,89464348029142593159110694),(1401,6678424000340991131676),(1402,1139534965237235890),(1403,1531277205324603421),(1404,13134536697924198768681),(1405,138548666441752),(1406,11363757346091440709657),(1407,1540282755446259767),(1408,136904768676053),(1409,1400671166997774358),(1410,138000387637410),(1411,12654997889560707645462),(1412,127557309161648),(1413,11275280489),(1414,31435023104310517017395208),(1415,1950076232515354632),(1416,186923755470933),(1417,810733700538114069),(1418,12101519014403300991001),(1419,7010605009111549714582),(1420,1026919676791791668),(1421,1026920776303419446),(1422,846777897297813668),(1423,15975348768584749072392),(1424,11363577185613537116185),(1425,1121496924677243028),(1426,108203214782563847118798935),(1427,12101532525202183102489),(1428,14905446627756328017964),(1429,1139510222534189204),(1430,120410617405597),(1431,1949915),(1432,1391629878721413128),(1433,2924873),(1434,118211593429015),(1435,13134550210374361849892),(1436,828761849185280148),(1437,8458606640826051996620017763786789),(1438,1481701871268839432),(1439,180875367579668),(1440,1121499673590669476),(1441,92368640614409),(1442,1121500773102297238),(1443,3837314617886254366727),(1444,2793753),(1445,1531277205324800068),(1446,136904768413877),(1447,2810165),(1448,137454256013490),(1449,9187523506980572004504),(1450,1265576372316192790),(1451,3210048751038095368212),(1452,3210048751039303434262),(1453,120411020517526),(1454,15975263202941212065817),(1455,31435281358738545006813192),(1456,3394583733124747935764),(1457,154487558414356),(1458,31435023095294520595759112),(1459,1261089811427696662),(1460,1396163716931960863),(1461,16980492478),(1462,6715326459403781218327),(1463,1261025489527668741),(1464,138549740183592),(1465,138550679707702),(1466,10330415389651463372805),(1467,10920927384338228887560),(1468,10920927384338228887577),(1469,1126024165952250003),(1470,1531292598487392285),(1471,2941225),(1472,11437512780696078565407),(1473,118761685950614),(1474,53199193175658590463164552),(1475,1135011022027194523),(1476,1535784104560877606),(1477,1914087021606387720),(1478,76169374120719644240347284),(1479,11544051871),(1480,1400652473018236948),(1481,136904768757975),(1482,1044961022799618212),(1483,257522661737870855769774653481),(1484,136904566972569),(1485,972895731307806868),(1486,3210003715043230998548),(1487,117112082432069),(1488,10920940892388331929625),(1489,614073876825560926979906281495),(1490,136904567070889),(1491,1531292598487195668),(1492,1531292598487195673),(1493,136904298897592),(1494,136904298913976),(1495,2150128559605231334346751075393563),(1496,1873554624960036872),(1497,120411020517574),(1498,186923755413524),(1499,9150553435095270719608),(1500,292185285143130405015839358998),(1502,8412562077158187901096),(1503,1134986279256268809),(1504,896317493198864519),(1505,32644834507279762436161544),(1507,7969822193993922060423),(1508,3800443658184345960468),(1509,65288783476258500376731781),(1511,703177750965524787600768081940),(1512,139104999022653),(1514,123709555335328),(1515,57430765657770611136856217),(1516,1396198901773951014),(1517,196270946697320),(1518,1391662868097171476),(1519,828762948695810071),(1520,7969822190145161576581),(1524,139105000005820),(1525,68010010282024888819695752),(1526,841874186793285181288087486549),(1527,968391031027835033),(1528,1022420481855627428),(1529,1022418282630906004),(1530,12101532530699741241361),(1531,31435871731106798842986518),(1532,108203214782563847118708774),(1533,7010550965916021211281),(1534,16778772591),(1536,626473526762809314453939830934),(1539,139101979844796),(1540,1612345298226176038),(1541,1697874653382606856),(1542,7969952822021810364549),(1543,1540295949585670151),(1544,1135007172124975158),(1545,12752093346),(1546,138548934918205),(1547,56494340006370119198547019447044317190),(1548,136903627808903),(1549,12544240884268098887705),(1550,100617461948569),(1551,9297978755151536250903),(1552,1130533264211607716),(1553,101167351980185),(1556,1135032458745126981),(1557,27808430103891370167156756),(1558,27808430103891370167140360),(1559,3579051193653321211912),(1560,229253879201812),(1561,136903627808952),(1562,2150190453584585897409895756611588),(1563,2072766),(1564,14647012062339038109700),(1565,107598235323386769858469924),(1566,257510268735388608101024530440),(1567,12618104419006816657427),(1568,1126020317795573917),(1570,9297978721614351212598),(1571,810733705034899477),(1572,11437512784544503373843),(1573,1531277205727518788),(1574,10330559504839942021139),(1575,27808430045344575414018068),(1576,16980082875),(1577,130307430326437),(1578,123709554942109),(1579,16711983320),(1580,1540287703248216083),(1581,257522057164172478927826354196),(1582,129757941997617),(1584,1261030437799796758),(1585,3136252770294190981140),(1586,6937425968304746540062227531218964),(1587,74960337607122626161082516),(1588,1747464832456163372),(1589,37480722203628425615786028),(1590,1639378441399271473),(1591,16980041887),(1592,108203214782563847118823511),(1593,1603340298196131876),(1594,7261870196598804012851694345314342),(1595,9298127387684947132540),(1596,10330568524683177787400),(1597,1026940575633997924),(1598,108203214755541699262603271),(1601,13134644787616005505101),(1602,2072687),(1603,36574359943335883099521032),(1604,16778715295),(1605,959366236432547868),(1606,11437841578103627202598),(1607,13134568226422474448964),(1608,136903493230745),(1610,1139514071965794452),(1611,123709487784081),(1612,1135012121739755550),(1613,16980590701),(1614,12101532530699875459097),(1615,12101532540046328512520),(1616,108312969494662),(1617,1261030437799796756),(1619,89464348029139843910148101),(1620,257506036793989633953746812936),(1622,1603340298196131908),(1623,2072783),(1624,16980082861),(1627,1544767661094092820),(1628,1819512527466668073),(1630,1139547057448984696),(1632,2072751),(1634,12101532542244747280389),(1635,13171443665532405186568),(1636,262472306053458110236139733022),(1637,89464348038150891455676424),(1638,1556591),(1639,138553766740065),(1640,968375087236817055),(1641,1135030811893923856),(1642,14698586266),(1643,1013409982454349840),(1644,108202698242201285109932073),(1645,139103389237426),(1646,1135026966690889852),(1647,10367538578423382589448),(1648,623990997592221659646685028500),(1649,118210788769939),(1650,1134987379439861857),(1651,2941239),(1653,1139534413065265305),(1655,626473224457558381117762609206),(1656,16778649759),(1657,2072781),(1659,53198639737299335484866695),(1660,2072639),(1661,7895918079571503816727),(1662,11437512780695877181465),(1663,130307430326404),(1664,7424248315671788772765056908181550),(1666,574459190847246546381306921094),(1667,1396172513025081391),(1668,93696104915636158038458375),(1669,108203214755541699263078479),(1670,215511728767022),(1672,828762947891413139),(1674,7221260807318735326679160785797124),(1675,1396146123605008409),(1677,16040648838),(1678,136903627571353),(1680,62265583384414002768642182),(1681,66194592298161547586437254),(1682,137451705589927),(1684,16980590821),(1685,2535568626940742411793932019531796),(1686,12101532542245754421256),(1688,1013428127752511641),(1689,131404995559591),(1690,65288783476248604302254213),(1691,65289927187904617560219783),(1692,118761685434515),(1694,188023401275414),(1695,7969822190145161560199),(1697,68915560935102388437680260),(1698,1044961022799421613),(1699,16711983288),(1700,52896666541324006669254792),(1701,1540287703718486038),(1702,1612380482732597335),(1703,886422498893990047433943195735),(1704,31133566489222998084861974),(1705,7010591510958326530216),(1706,37480722203628425615786021),(1707,14905446623357811671084),(1708,2393596711475411674350242536931350),(1709,103669742931986839857840166),(1710,118761551708229),(1711,137450497523871),(1712,3837377684775725465620),(1713,463926292660912148),(1714,1860051523129098262),(1715,97318054715526),(1716,32644834507279763442794516),(1717,1433759),(1718,8449437547608159789189),(1719,1531279404817883156),(1720,1531276106215890964),(1721,120410953269398),(1722,1531292598890307652),(1723,15101264077),(1725,972895731106562182),(1726,136904298455193),(1727,1391629878721429524),(1728,18135842874288826065534996),(1729,118761551708293),(1730,968389382431228038),(1731,15100805201),(1732,123709554925721),(1733,1576312652513779742),(1734,136904768757913),(1736,16711614569),(1737,1261061223655587860),(1738,108207678930658481849253958),(1739,136904768299161),(1740,136904567087257),(1741,1556655),(1742,16980590797),(1743,1121523865665077401),(1744,107603733124160381808033860),(1745,16912425067),(1746,16711491737),(1747,1139514621721591967),(1748,7563957791726800871560),(1749,136903694672025),(1750,15100805265),(1753,118211795476633),(1756,10920940888539705516040),(1757,136903493345433),(1758,1695934),(1759,13134568226422474448932),(1760,16711614633),(1761,1387155418031472669),(1763,65289927187903518518485139),(1766,16979976351),(1767,2924853),(1768,16711590057),(1769,35666521727369953895694356),(1770,8412674679794597789828),(1771,9187325324955051303060),(1773,36876591371233337671041044),(1774,13245217146973293191193),(1775,1139510773431034014),(1776,84628017489329076144701465),(1777,136904567095465),(1778,3800484190578979160089),(1779,136904567431383),(1780,136353804632183),(1781,71335183677961894706487477),(1782,15101263953),(1783,130307766100184),(1784,1261025489527685137),(1785,123152081117280),(1786,3456776136663793465656812243666798028146130948),(1789,136904768757973),(1790,59488916131983744046680402108340305943),(1791,1728702),(1793,15237433991081979469849),(1794,7969961801733610045575),(1795,6641539518845151330325),(1796,1013428126947401881),(1797,15101173920),(1798,1400684361607208982),(1799,3468379733113528819743),(1801,36574359943335883099521044),(1802,136903493329049),(1803,3800484194429417340950),(1804,136903694672053),(1807,8301827550826086908040),(1808,10330361346455935025169),(1809,123709488275652),(1810,124808865546388),(1811,1139514621788856478),(1812,123709554950289),(1813,123709554892945),(1814,16979435581),(1815,136904298651801),(1816,1116994424628510761),(1817,1261024939771871240),(1818,136903627546777),(1819,10330307299411780313096),(1820,1261055726500126728),(1821,977398225181523992),(1822,70124486763723117422649479),(1823,1121515609998917656),(1824,9150292209824074612856),(1825,136904768413865),(1826,16711606441),(1827,5030592243528567713122289458528404),(1829,262463237744553761983627837444),(1830,2150158272886700134584118252052486),(1831,3837386693624247648276),(1832,262470492037476332790507159556),(1833,14905446627756126642217),(1834,12101532534548837556292),(1835,12101532540046865457220),(1836,11363649242107862130708),(1837,8560118009301034123397),(1839,954848886466486293),(1840,824258249356419222),(1841,51177306242105847302383458256748167174),(1842,14027382918),(1844,103915929854108),(1847,119687567288493311217205314),(1848,8449433044008532385925),(1850,1067476821242126496),(1852,1819512527668027438),(1853,7859137233649826865285),(1854,11437373172956055117849),(1855,89464348029142593159110664),(1856,257522661221262928768196198431),(1857,7969822190145161552008),(1858,93696104915640006664953897),(1859,10330559516384411435016),(1861,108203214782563847118708787),(1862,89464348038150891925479432),(1863,65289853400915678338285701),(1864,2150170654704944627616125928456236),(1865,116561924366485),(1866,55616823422432118175875205),(1868,1697904892972556313),(1869,7969961814929762992278),(1870,2150158270771006118244577152786476),(1871,13134550210374361653293),(1872,623978001639660807331530440857),(1873,2150190453584401461496005454520324),(1874,107598235332395620796637225),(1875,8783305932520772082984367411355686),(1876,7932991765588678590623),(1877,972895730300870809),(1878,227056064118871),(1879,13826056359),(1880,31133566511758590756814889),(1883,3991994021096221501340137090413146846458331140),(1885,1878047778421514265),(1886,32644834507279763107266628),(1887,4624929188316085767854326434480285),(1888,11474329710398611537961),(1889,11363649245956354228265),(1890,11474329710398745780265),(1891,11437841561061196996633),(1892,229254953082900),(1893,1878056575655387161),(1894,14905203422929881440260),(1895,1531292599561445461),(1896,32702415023542671729326757736682564768141433520132),(1897,10920940921525658525704),(1898,107598235323386772274356229),(1900,1338760365869130634451910846971913),(1901,12101532530699741241369),(1902,17613609726801645310645872814238875652),(1903,15089828501747556081668),(1904,855784546662424726),(1905,17614238568165740802326436309092384812),(1906,12101532542245418934342),(1909,12618969115633971027999),(1910,119989097627488584571437060),(1911,14610298722576773791788),(1912,55617081717386495296479365),(1914,119989023840511190087385094),(1915,1139538264443093156),(1916,13134550211474074664996),(1918,4464580488029794410516),(1919,8296352314547516503262654741233668),(1920,7010519444566987497622),(1921,68008829663386972093390998),(1922,99514124648476),(1923,53803323994527478711566364),(1924,74961702814827057291436184),(1925,16912425062),(1926,15100797073),(1927,2515281263158786803703400460992540),(1929,8412526029114077519893),(1930,207264720527380),(1934,9297992278594801811480),(1935,824258248752439446),(1938,15100780689),(1940,76169005104757981714546742),(1948,119688268305299409180672066),(1951,8322375780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc119882916ad 0x236c3758a8711f6 0x42c52786b713f6 0x42e00081db057a) (w 0x27bc56a85f1113d 0x28543f68347029a 0x2c445228807101a 0xeb400286d1092e)) (q (w 0xf8418689e70002 0x27ec375881f02fe 0x40ed810b0e3e 0x2b7c657888c8be3) (w 0x17c446d81470fea 0x42c38f89fb19e6 0x1842085c00103b6 0x183c40a41db8dfe))) (q (q (w 0x42e6e8810a8be3 0x183e0008dc112f5 0x183a37bc71f12e5 0x2c4c3c646f98216) (w 0x17c469e475991ce 0x13722f8c6071042 0x36b429d88a500f2 0x20643f687f38bfe)) (q (w 0x22923fac1471a7a 0x874129818d00f2 0x20743b387f5103f 0x1d644bb89a31a7a) (w 0x25a452788c5028e 0x1c7c4b982bd07ba 0x44bd897d0df2 0xdb445246f98216)))) (q (q (q (w 0x1a2403c853b0d52 0x25dc2db8aa51336 0x44bd865912d6 0x2c6454488c5028e) (w 0x25ec722896912ea 0xee22dbc8c50002 0x20643e288511d16 0x1d663688d3d103a)) (q (w 0x1bd43e6860d0b6d 0x42c37c860f149e 0x1d62085c2bd0002 0x30dc56884490d12) (w 0x205452e8b3a8b6f 0x181c24b8d3d10da 0x15ac1c686168c1f 0xe3652e88430f8e))) (q (q (w 0x62a37cc2791531 0x134013475980ce 0x8f445b40279296 0x1fd6111876e809b) (w 0x16142c184b71991 0x1d944078c649053 0x284c3d987b9142a 0x27ba435c1471057)) (q (w 0x37248ec29b1812 0x2f0424540dd8a4a 0x2d1c0238b589253 0x285c2c1499b897a) (w 0x1cac5028e6f1cae 0x172c07a8109159a 0x395c2258e9c948b 0x9dc3e287ed0772))))) (q (q (q (q (w 0x15ac54c8811101a 0x266c2e585c3148a 0x370a522c371092e 0x2a6e57b8a99952a) (w 0x29344fe4aa786e2 0xcf415d4ad5892e 0x2cee2288e0e867b 0x1fb444f4bbb8bc2)) (q (w 0x227e403880d142a 0x29ca5e0c7c51cf9 0x18425e2c5d10b8a 0x125c30788210dfa) (w 0x34f440a88430c0e 0x18e45828bfc8dfb 0xa6c15983c906d2 0x195414582dd05c2))) (q (q (w 0x206442886fd13ce 0xcbc4f784bb1a7a 0x22409a80011296 0xf6c4fd810b1156) (w 0x279a5e6c00111b6 0xb5c32a826b1c9e 0x43c4d882b71c7a 0x94474a81a501d2)) (q (w 0xda44f787f511f6 0xf6c000894b01e6 0x125c0be891c8feb 0x1534256417d8002) (w 0x279c33d893b0d56 0x27bc16884bb02fa 0x20c4d88385079e 0xda43fa80670112)))) (q (q (q (w 0x24644a580f30ac6 0x42c00083db1846 0x2f3400089dd13f6 0x27ba0bec00111b6) (w 0x1fd600089fb0dfa 0x279c32a828b0c05 0x55c0ae80890fea 0x4d42bd8de90002)) (q (w 0x103406b84568c07 0x17942f18a5d15da 0x28c470787bf0f86 0x10362108b9d08a2) (w 0x42c20686031231 0x44c889fb135e 0x2df222bc57b1bd2 0x1fd61b886039532))) (q (q (w 0x94422b819b0bf9 0x27ec4c887f511f6 0x5f400089dd0216 0x2c5a22bc00111b6) (w 0x3a40134a9988be 0x24ec4f3849718c6 0x24642b18e95095a 0x44ee82511c16)) (q (w 0x7142a3888c804f 0x382c4a583370bfe 0x17f401381a304a2 0x9441a68a9905da) (w 0x44a5891913ba 0x37a421089af081a 0x1fd447d83710af6 0x42c4fd817d1322)))))) (q (q (q (q (q (w 0x1c7c22b800111b6 0x622013c00113f6 0x1cdc45b823d0762 0x16bc080878d11f6) (w 0x5f62b1817f0af6 0xb3c2a686810d55 0x1a445d181c7111a 0x1c5c1b486bd0de2)) (q (w 0x24642328c130e2a 0x26440be81350282 0x42c0bf894b0d6e 0x9c4fd800113ba) (w 0x44fd871f0002 0x199a0bece45004f 0xc840f741a387ce 0x318c6af80e903e2))) (q (q (w 0x236424b86f1038a 0x382c460831911a6 0x1fb472a84ec83e3 0x266c29d8819159a) (w 0x17142b285ff1052 0xdc436885e90ba2 0xc8669e88d4859f 0x112c227830b01c9)) (q (w 0xee4356838f0e0a 0x20543e2873f1116 0x1b441678321103a 0x3d4306842106e2) (w 0xd468242cf8212 0x24ec14284ad0016 0xd3454c83fb0882 0xc841678cb68763)))) (q (q (q (w 0x158c0f883b1026a 0x230400281f90cb2 0x22ec705842106e2 0x42c72288c70fea) (w 0x262a0f8c0270346 0x1ad46b4866d111e 0x318c3f4884d0d5e 0x4044c48b1b1d96)) (q (w 0xc8669e898a859f 0x1d9c0c4823d19ad 0x2c921d8c321103a 0x1a2475d8605109a) (w 0x1a9424886211316 0xda449d82850cf6 0xec409a834d07f6 0xb3e16789270202))) (q (q (w 0x196416786cd1315 0x1b4443542cf9c8a 0x42c0808027059e 0x160c06e8568859f) (w 0x28543b2880f125e 0x51c50987b30f72 0x108416740dd8da2 0x40441542cf8216)) (q (w 0x7c21d8c1470da2 0x1b4420641f1859e 0x92445e817d118e 0x7c401381a30216) (w 0x115e1138188859f 0x6243af8a150641 0xec44838141044e 0xc860be84210202))))) (q (q (q (q (w 0x7c608581f1059e 0x22ec123840d1179 0x5f446386d10fea 0x9c0d1810b0492) (w 0x2c3c40842cf83e2 0x229c5be80790ccf 0x108408083b111d2 0x8747228247049a)) (q (w 0x1ab4190810a8d5b 0x9c08581f1059e 0xb3e11e8cd283e3 0x113c24984b71d21) (w 0x1dac5ab8a2916c2 0x107420982cf1436 0x1b4408089b30762 0x2a346e142cf828e))) (q (q (w 0x91c0c488fd0ec2 0xdc40a382cf043a 0x23740808e451326 0xac4c942cf8346) (w 0x6243af873b1c8a 0xb3c48d8141044e 0x68c0f888dd0202 0x390a0f8c0270216)) (q (w 0x1b444c542cf8cae 0x2bbc46543218d9a 0x40443546ad9476 0x20442368bc08d6f) (w 0x125c1d8856b0ed6 0x114450d476b8202 0x1c7c4eb478d844e 0x20ae38f89d49053)))) (q (q (q (w 0x362c1c68aaf0b71 0x136c22d87e90fce 0x2b34156883300ce 0x181c09a815318c6) (w 0x1bf425d8371081a 0x261c4eb83e7092e 0x42c210800511a2 0xab6013871f0642)) (q (w 0x2342206c71f11a1 0x1b622dcc9d51732 0x1c7c2dc46fd8cae 0x261a156c2ad004e) (w 0xab4080871f01ba 0x140f8810b0842 0x369446e40dd82fa 0x264a0bec0dd004e))) (q (q (w 0x9c3b582ad9c8a 0x16e6085817d01ba 0x1074209844f1dc5 0x286c5b085250bba) (w 0x51c5ab8a290d6e 0xb3c4c986b78da2 0x40411f85b913d2 0x3744ef89b302fa)) (q (w 0x9e013810b03e2 0x39ba06ec5d51175 0x11c26e417d8f0e 0x2a2c566839083e3) (w 0x1e9c3e5844b0826 0x2a3413087c709da 0x42c1b880270dea 0x383446545b98c0e))))))) (q (q (q (q (q (q (w 0x16e4535476b8bc2 0x1daa2dcc10b06e2 0x1fb40f8476b82a2 0x303c25e881916b2) (w 0x1ccc24f86f883e3 0x23b42c146f9959a 0x1e9e4a581fc8f0f 0x7742a084510b71)) (q (w 0x1bd40858b110b6a 0x26bc4f7827f004e 0x72c40341dd8002 0xe520e5c4970ad6) (w 0xee213fca9d0d6a 0x15ac40887c519f2 0x318a2a0c371092e 0x209c0ee45b9892e))) (q (q (w 0x14ec1b881f1159a 0x1e9c2ff89911bd2 0x15ec08388fb04a2 0x236c4d780270216) (w 0x72a0eec00113ba 0x16e20e5c1dd0002 0x15020eec8fb083e 0x24620f8c9911bd2)) (q (w 0x1e9c4c881510776 0x252c08388fb04a2 0x9fa2a0c1350002 0x127c13c856b152a) (w 0x53c0a584ed0e66 0x107c04a85e30bca 0x92c47d88b71232 0x26bc10e825104aa)))) (q (q (q (w 0x361c26b40958002 0x15ac40687ed029f 0x150404a849713ba 0x42c4ee81cb0afa) (w 0x25600088db004e 0x72e15484c316b1 0x26bc0858a45068d 0x9c6378de91322)) (q (w 0x15ec00085e11232 0x2904683868e84ff 0x201c3e28aaf13de 0x13b424e85671022) (w 0xdc44d78867140a 0x15f40a9814d0df2 0x31bc4c88de904fe 0x17842ef85dd1232))) (q (q (w 0x9c085857b012a 0x3bba04ac001135e 0x21b43c3872b04ee 0xca44f783711336) (w 0x7f42ed89911bd2 0x252c4d7857b092e 0x9c08480f5012a 0x4085810711f6)) (q (w 0x252c0fe802684ef 0x9dc0f8827f8002 0x4013810b0af6 0x2644548832483e3) (w 0x252c1dd891902a2 0x41c47d8251026a 0x236c013810b01d2 0x9de0f8800113ba))))) (q (q (q (q (w 0x2abc48e8a3f07a1 0x9dc24b856b100e 0xf6c07982f10dd6 0x236c0f881351296) (w 0x176a192c001004e 0x92c09a834d1296 0xdc40a8891903ba 0x9c08583251322)) (q (w 0x7c400089dd11b6 0x112c59441dd84ee 0x19c22d89ee84ef 0x42d58497034e) (w 0x158c72383db1bd2 0x3a409a85e90af6 0x3cc21e8cb0864b 0x24640a889911522))) (q (q (w 0x41c47d83250486 0x44a580270216 0x2b544f74325826a 0x7740f883250002) (w 0x25600088db012a 0x2544f38a49004d 0x29244f340958002 0x7c62488c6283bb)) (q (w 0xc963858cf10655 0x25fa1ddc68314c1 0x116e21a832b0882 0x116c27184410199) (w 0x2642066c6550cee 0x1c5213fc00104fe 0x1506734845b947e 0x3c22283c5250a0d)))) (q (q (q (w 0x27740bf857b0ac6 0x207439f8a128a4b 0x28a42c1878708da 0x51c1b886d10202) (w 0x370c3da8de088db 0x24622d5c3710466 0x51c368878d0a4a 0x284a292c5ab11f6)) (q (w 0x113c54687a3083a 0x2d843b08a050896 0x8fc6c985df1436 0x51c23685250b73) (w 0x44d7827f0da2 0x25608580950202 0x9fe4c381a3118d 0x14964c58e2f13ad))) (q (q (w 0x1be632c8e431315 0x1b723d1ce450009 0x391413f47cb87ba 0x1b844218da084ff) (w 0x1b3469e860f102a 0x3682307c607092e 0xe36421838d0dc2 0x1cc4426878b1bf9)) (q (w 0x9e41c6813b028a 0x393c24b86070c1e 0x1b8625d86cd0202 0x3914413ca491311) (w 0x9fc15e87a30dc2 0x42c01380950df2 0x115e0a0845684ff 0x1e8e7228da5118d)))))) (q (q (q (q (q (w 0x1437086fd1311 0x1e8c0bf85ad0f96 0x158c13f85e90df2 0x25408582bd0af6) (w 0x23042ed427f804e 0x21ec4eb46e1988e 0x31c237ec8d507ce 0x125c1c6884d190a)) (q (w 0x2752419c6d10c0e 0x21ae1f3887b1bc6 0x21ac3708dcd1c0d 0xe2c25d86ad1066) (w 0x107c0f846e186e2 0x1a0c14288bb0c4e 0x37341fd85db0cae 0x21ac45e88c111a6))) (q (q (w 0x12ec41986e10d5a 0xc920f8c3710dfa 0x22f446086e18dd6 0x2a9c3b58da51176) (w 0x1b4404a802703e2 0x7c6085827f06e2 0xeb400286d10b71 0x16e60a3846d0202)) (q (w 0x15a46b88507125d 0x1f0c52e8aed0ad6 0x30dc2248e7d0f7e 0x40423685ab0b72) (w 0x9fc1d6800503e2 0x9e01386f50216 0x7c630384970719 0x27f46fe853f02f9)))) (q (q (q (w 0x1fa440a884d09ae 0x98c416417d83e2 0x9fe00584ac83e3 0x160a1c6caaf0a11) (w 0x54c0e5446d960e 0x9cc24b8a968397 0xa8425e8b588a0f 0x16e62a18bf48b57)) (q (w 0x2622416c65313c1 0x1e641c6486b8ca6 0x9cc30988491082 0x1b121c6c3710c0e) (w 0x125c515488f8812 0x25d458c8b9691db 0x266e35a8a9c923b 0x141e13984970a0e))) (q (q (w 0x2da514ca831a79 0xa8c6f240b78906 0x21ba515c97712d2 0xfea437c3971c5a) (w 0x30dc23383f30776 0x291624b8d689477 0x1b345924a6b93c6 0x257432689d49507)) (q (w 0x19341a9893c9517 0x18f41318269123e 0x25d432689509523 0x1e544288508953b) (w 0x2bbe1b882730f82 0xe5a53eca7d12bd 0x193c2834b078f6a 0xe36321838c962f))))) (q (q (q (q (w 0x230458dc43d01b5 0x1a4c56c4b25988e 0x2d863218dbe9653 0x23ca5bec69915b1) (w 0xf7c2d64b978466 0x2df25ccc6db0db2 0xdcc7684b7d8cfe 0x2f0635a8ba386ea)) (q (w 0x2f363758b7d0e0d 0x1bac383869915a1 0x158c2bd85e91732 0x23d419289128d33) (w 0x26243758aa71776 0x2632192cb17127a 0x7941c78c1706e2 0x1fa439f880f1cae))) (q (q (w 0x18644418849108e 0x143278273092e 0xcac6e68912954f 0x24f44c488f51776) (w 0x295435a838e9777 0x1ccc4088a050e7e 0x1fa472b81e5182e 0x125c55388830cba)) (q (w 0x424002864f04e6 0x41c2088bbb01ea 0x140a192ca4b064a 0x842e786871292) (w 0x25dc515891d0546 0x193c4b48979000a 0xc9634c832512ea 0x136a34ccb7d14c1)))) (q (q (q (w 0x149446a494995a6 0x24e458d88f28a4b 0x4040838b251c5e 0x292c4f2864f0a0e) (w 0x225c37a8722940b 0x220c3f481e5159a 0x1424b8a4b0822 0x193c2838325140a)) (q (w 0x504552450793ca 0x231403e86f511d6 0x25cc58c83ad1c5e 0x184244bc9750c9e) (w 0x174c421872518d2 0x8e44268153029a 0x9d43438c090a06 0x8430382a304de))) (q (q (w 0x25a44bb8a2b123a 0x25d458c864f112e 0xc94283897912d6 0x301c12c40218dea) (w 0x2fa435c861f0c42 0x269a192c6530cee 0xc6c0104435886a 0x183c303817c8043)) (q (w 0x18f44b086cd0976 0x15ec2b185e91732 0xeb424b895512c6 0x1d9c22b83f682fb) (w 0x15ac1d686f51022 0x38bc46184970202 0x20ca0bec17d12ba 0x5f44a989610c82)))))))) (q (q (q (q (q (q (q (w 0xc6c4af417d92a2 0x305a010c02102fa 0x1fbc4078e5703ca 0x18620bec4970c9e) (w 0xe3c208864f1552 0x125c4238af90d6a 0x27cc4d7817d0f72 0x1a7c2ff417d84e6)) (q (w 0x211c3f7814e87ef 0x9444f784bb1d4a 0x236c47d817d13ba 0x125c58b8101020e) (w 0x25ec4b281dd0c9e 0x326c30940218042 0x1dc11e8ca8829f 0x141e377884a82fb))) (q (q (w 0x1c3a035c06b0319 0x141e195870b0a0e 0xe3a2e9c3711b85 0xa7c163460f84da) (w 0x16ae0a985aa8c33 0x39c2343c37d1cf5 0x190c534484b86fa 0x7c613481f0912f)) (q (w 0x3a32475c6cd18e1 0x193c752491d8c8e 0x28163678e8492d7 0x16ca0ffc6cf03fd) (w 0xccc0e145b384ce 0xc361f0830c8387 0xff217ec62b05f9 0xdf46ef43fd890a)))) (q (q (q (w 0x1a861ea86a0890b 0x35623c6c13f0f19 0x90c19b4a2b8d9a 0xcb6153832c866f) (w 0x1e1a236c6d108d9 0x9cc28447878da2 0x29563668efe8a13 0x3382110c2211555)) (q (w 0x1b3c6fa4a6987c2 0x39636880e4954b 0x23aa30ec61d15cd 0x125c75848eb8c82) (w 0x29d61338a74954f 0xcb210fc10f043d 0x1b443b5432d8d9e 0x29a61868a688ed7))) (q (q (w 0x31e2554c3e510f5 0x64c2d94aab80fa 0x11e61d68479157e 0x208c20a83bb06f5) (w 0x204c6a9846508f2 0xdf41ec838b0dba 0x11e6010857b0777 0x16ce03e81471451)) (q (w 0x28fa566ca511abd 0x2b9e5688c370696 0x28ec4d34b259282 0x2e666e689a696fb) (w 0x2abc5ddcc85128d 0x2a1c45d4bd3900e 0x2f4c2b44be38b9e 0x1b9a5e9c6eb17c6))))) (q (q (q (q (w 0x373422d445f88be 0x1f45148141120e 0x21aa514c9270dd6 0x1b6c4c38cef154e) (w 0x28a44638ac510f6 0x28a6375838b1316 0x28a437585b31649 0xfcc5de86e68b67)) (q (w 0x2854775891519e2 0x2ed440888070f8a 0x351c4a086eb13c2 0x23541f2887b13ae) (w 0x22f451d88d2964b 0x117a5e9cbd31182 0x1bac49e891308ce 0x2e265c48bb488bf))) (q (q (w 0x2f4c1f28d4708bd 0x30dc22483bf02a2 0xa8c5c486490976 0x2aa44ea43bf964a) (w 0x1144740445f91a6 0x230451d88bc97a7 0x2f941f28d4697cb 0x2e241df845f17a6)) (q (w 0x2c9415184bb0c92 0x23921dfca290b66 0x1bac5ab8233150e 0x177429f8c6a8b67) (w 0x227c522830b0bbe 0x2ed43038d6315aa 0x227c6a3895e913f 0x21ec36d895d0c7a)))) (q (q (q (w 0x12ec2d988c307ca 0xefc4b1896112a6 0x8437a8479000a 0xf642d686dc877f) (w 0x16ce2da8f0e88f3 0x1aa22dac467147d 0x12b431346958d2a 0x9c32086f8913f)) (q (w 0x29aa37cc98d104e 0x1976013865d0cc2 0xf7436d82cf0c7a 0x32b401346f98df2) (w 0x211449784d1104f 0x1ba4403880d142a 0x13460a38497176a 0x1bd43e68a7f0761))) (q (q (w 0xec637c84d10dd6 0x9a268c63d104d 0x17a437e46e993c6 0x9c36c86410b5a) (w 0x1be62bd856311ae 0x1be237ec641004d 0x13441df83b11b2e 0x125c5da880d108a)) (q (w 0x292446944d1877e 0xec43e6c6db07ce 0x1ba21d8c4d1077e 0x13441d8863d0cae) (w 0x1e40c743b1877e 0x195c32e44d1847a 0xefc1d88aa30c7a 0xefe52b8a048763)))))) (q (q (q (q (q (w 0x142655787950a11 0x304a32ec3e70db9 0x1af41e946e986f6 0x25432089ee904f) (w 0x7741d889f30042 0x2fec22a4a298762 0x3a9c40344558012 0x252c5664a459022)) (q (w 0x217433a4a578dd6 0x24646d38be890bb 0xa8c5c48bd313ce 0x252c4f784bb0c92) (w 0x28a465e89910dd6 0x19040ee4a298762 0x259404ac09513de 0x7761d889f31452))) (q (q (w 0xe8c5308bbd08c1 0xec61eb8813082a 0x852230c7430ebd 0x38ac45b4743838a) (w 0xdf41d8481386ba 0x8ec11f88ba8763 0x1e0c35a8b589453 0x140a3c1c1470da2)) (q (w 0x2a9c4c54a6b8546 0x1b6470c886b19de 0x1bac2b1857b0b5a 0x5c1fd890a90d7) (w 0x1a4c27e80110036 0x1784566cad10d22 0xa5c006856095ab 0x1e1c1b783a90d8a)))) (q (q (q (w 0x270461b844915aa 0x158c2bd843b15be 0x238a2b0ca510dd6 0x23523c3c8c101f6) (w 0x2c965f188d3154e 0x51c47a8a6b11ed 0x21ac54f8b2501f6 0x194c5a9486b8dd6)) (q (w 0x21ac592c56314d7 0x21ae01081dd0af6 0x1b9a5abc4331779 0x18ac1d886eb1732) (w 0x2e261f28b5701d2 0xbb4530831f0755 0x2e225dec62b07e6 0x77443583e51a8e))) (q (q (w 0x182c2b0486b8042 0x51c4728b2512a6 0x11e4461895301f6 0x77407485630af6) (w 0x240a23cc86b0042 0x1f1450a8eeb1b9a 0x173c5888811100e 0x23b45de843b11ca)) (q (w 0xec44af8b5712a6 0x1b6c6a3863d123e 0x3a4435847907ca 0x246223cc02103ba) (w 0xdbc5de84670ed6 0xfb43348b57186e 0x294465e82971322 0x8429b843b18ce))))) (q (q (q (q (w 0x22a423c81dd01d2 0x11e401081dd0a6e 0x252c1d880208ac3 0x23b654f802090d7) (w 0xd5c24e8523175d 0x82410585670bea 0x1de452e883508fe 0x207440a8a150fba)) (q (w 0x17842288151145a 0xca46b589190ed6 0x27cc525841107e6 0x173c11d894b135e) (w 0x21ac4c888ed11f6 0x11e44b2802113ce 0xcfc38b449d8ac2 0x148e349863d0d4a))) (q (q (w 0x12ec5e98dcd1231 0xfcc4f782a30a46 0x32f433b8be91322 0x17b2291c94b0dd6) (w 0xf5c1be884b1672 0x2140d345619296 0x2594291849c8bdb 0x276a23cc4790042)) (q (w 0x17ac56f89c1195e 0xa8c5e98910893b 0x1b9c4eb84bb1b9a 0xf9436d8b570c7a) (w 0x261c4ae86eb093a 0x27740ee89391046 0x2c9224ec02108f2 0x12742bd8d4707ca)))) (q (q (q (w 0x11e623c89dd0042 0x3254377831f133d 0x2a1c21d8adf0e1e 0x148e0378b46893b) (w 0x17ae46180fb11c9 0x2fda3b5c2470bfd 0x2eea41ac2a30c92 0xa8c1de87c110a2)) (q (w 0x3ec0a388f511ee 0x1a3430443bd8dd6 0x193c15184bb17a6 0x9f41de845f11aa) (w 0x2aa43c385eb1046 0xef63758a870bd2 0x235222fc3f31495 0x54441a8f0501f6))) (q (q (w 0x9f451d860908a2 0x2a1c37a87870bd6 0xeec55483bd0dd6 0x11e40ee857b0042) (w 0xef608388e884fb 0x11a23c3c10711ed 0x3a424e486b8802 0x11e6010847903ba)) (q (w 0x23b6010827d14ad 0xd1c0ec85e501a9 0x2464111815108a2 0x193c24b852311da) (w 0x279c4b289af13e6 0xec46f4899111f6 0x11e429b894b0042 0x8613e857b03ba))))))) (q (q (q (q (q (q (w 0x20643e2885118e9 0x292401040d5903a 0x76632089768043 0x844bc810b1e26) (w 0x2e6213ec1dd0202 0x390c13e850705f2 0x25e4491810b0c7a 0x77462380210202)) (q (w 0x9c31e86f883bb 0x9f60ee802111ae 0x235c013863d0f99 0x77613e81dd0042) (w 0x278a13ec17f0f45 0x18f401389eb1066 0xf9c13e86db1bc6 0x42a13ec02103ba))) (q (q (w 0xf9c13e89791b22 0x84551802103ba 0x820eec0210cb2 0x860ee89f3012a) (w 0x26b44af863f12c1 0x257432389d6812b 0x3ce1ed80f283bb 0x213eca6313ad)) (q (w 0x27821a3c0210c96 0x41a383b18c8a 0x25da010ca490042 0x314417643478c8a) (w 0x192c1d8447987e6 0x141e00483d28763 0x9cc546884310dd 0x4ec6bf83928a47)))) (q (q (q (w 0x282c0c446f986ea 0xe5c13c88848f47 0x8742fe44eb89d6 0x1cc42098cb88f9b) (w 0x99c13283ce9067 0x23b605e821890df 0xb6472d831f0531 0x267e19f82ec8533)) (q (w 0x13aa4d6cb8b0ec5 0xdcc1c849c19cf2 0x1cec67c8e7c86e7 0x1cfc72c4a0b8ebe) (w 0x5c00d84889477 0x298e25484a309fa 0x1d7400d848d0aed 0x1d7627e80170022))) (q (q (w 0x283603684bd1419 0x1aa0efc72903bd 0x155c570406b828a 0x9b40724aa98dda) (w 0x8f46f840e584e6 0x141b880e495c3 0x2af400d40e5875a 0x2c960a38b6c957b)) (q (w 0x92439287570219 0x74420f88f2821b 0x17f23abc0e9023e 0x3a45cf4b478b4a) (w 0xe5a5b6c5231106 0x15c2470c88311c2 0x2b241cb4b89895e 0x2e2e1b88ec29593))))) (q (q (q (q (w 0x116a518cec11461 0x250a22dc6eb1296 0x157c4d549438546 0x39a422d4b9981f2) (w 0x28b41c84b9f9636 0x1d843af8a8d142a 0x2bac5294a2d8312 0x250e0a8894294a7)) (q (w 0x232a575c53f1dc9 0x2c0e1b881511606 0x12ec5818b9f1321 0x24644a5838b13de) (w 0x1bac48c85e10e16 0x2e7c6b5845a973f 0x1d3c65c4b9f8e42 0x6d4294804b016a))) (q (q (w 0xd74104820b0b02 0x1f0c23f877715da 0xa8c4a18b690fa6 0xca44f7845102a2) (w 0x252c4f9841107e6 0x187447d82250bc2 0x246465e899112ca 0x15da025c97b1496)) (q (w 0x4942eb80b599fe 0x15ca105c2bd149e 0x97c1f943298b62 0x33fa12fc94b12f6) (w 0x15dc10583991de2 0x82e09282bd149e 0x185424a849b1ca1 0x20c3c4851b0c7a)))) (q (q (q (w 0x26c4446826b0086 0x15642ab84d50bae 0x6cc0db820b0d86 0x20543bc88430412) (w 0x28cc3368583103a 0x187447d89f3135e 0x5442bd8de919e6 0x11041f98cbd1322)) (q (w 0xaf4527894b0866 0x25ec18689e70c0e 0x82e03c88b68413 0xc360748a210651) (w 0x236c701875f08ae 0x23ec112857b0412 0x32f44c884510c3a 0x12c12f83430d26))) (q (q (w 0xfcc2f489190bc2 0x292c4f7894b12f6 0x25ea025c721173e 0x12c5cf872114ae) (w 0x8262ab86c48097 0x896133826909fa 0x5c4d3848d111d 0x1bac112801b0022)) (q (w 0x182c657825f986e 0x111c6d5865310d2 0x2d21ccccf30b4e 0xe2421f800d022e) (w 0x60451986c50806 0x351c305825f0aae 0x45e67986eb07d2 0xe6408b8b1b0a81)))))) (q (q (q (q (q (w 0x45e3758cf3044a 0x10d4734886b186d 0x1c2c08b8e4504bf 0x45e0258caf0dd6) (w 0xe260a881471179 0x28fc11284f71599 0x7e43758181186e 0x45c1cccdcd19e6)) (q (w 0x100e37585b4822f 0x241a21ac0f91459 0x26b40c74495941e 0xe345e88ec28a53) (w 0x11bc761454186e2 0xdc43e2873f140a 0x30245bf8b7688df 0x175e583818e8b6b))) (q (q (w 0x137230ac41f01f2 0x1bb4531474f967a 0x16da022cd29008a 0x293c0e745b78c92) (w 0x22f23c4c6d31186 0x1ce446a486b8732 0x17841c5878902a2 0x231a39cce1510d6)) (q (w 0x15ec70a87390776 0x82406347398da6 0x1a3c1dc851b06de 0x1f145b588650892) (w 0x2074344833514ee 0x160451587a31c2e 0x51c36886eb141a 0x182c25d83ad000a)))) (q (q (q (w 0x8264af86070c82 0x247c2f08d5f1205 0x30dc19f8a7c8a37 0x18343298be907e6) (w 0x247c472851b0412 0x294467986eb0b6e 0x1ce40a3861d047e 0xdbc2ab8b508413)) (q (w 0x112470183b915aa 0x6343af873b186e 0x33cc375896100fa 0x51c368823f14a2) (w 0x82652487390412 0x254c4938d5f0929 0x1bac369857b0776 0x208c4c5433f94a2))) (q (q (w 0x2924104833f1282 0x337c50c42098e72 0x82408b433f831a 0x339c4a342098096) (w 0x8246e881168777 0x1244440404b8096 0x45e35d866d0aee 0x3b0c35d86b5029d)) (q (w 0x53e139884316da 0x104438781170e15 0x210c29180e9029e 0x53e35d8570822f) (w 0x21fc43b873f022d 0x12566e783968413 0x24f4104c2090da9 0x24e406d451b9522))))) (q (q (q (q (w 0x261c1c689d68a47 0x604519866d0a46 0x2754025858192e6 0x16de524804b12ba) (w 0xc244a9845114a5 0x2c6c55481eb02f6 0x21a421f85a503ae 0x15ec37a86fb080a)) (q (w 0x8244f2417b8aae 0x19fc04a86c902f6 0x31c3268208812b 0x19f404a8caf18f6) (w 0x146c48f40958d92 0x16dc3648a33012a 0x231474c8968812b 0x10fc2d28b1b0daa))) (q (q (w 0x1bec20288691346 0x604657842f0aae 0x2544918a9d19e6 0x264204ac5b70d92) (w 0x27bc734838d1636 0x252c519866d08b6 0x5ee4f3897b12ca 0x5ea08bca8d022d)) (q (w 0x2565248a4b012a 0x21dc4218df30c21 0x4942bb84910daa 0xa8c604417b8d92) (w 0x21d455789d70413 0x2b644c386c90daa 0x294449c83f30d26 0x2a2c4ae8a4b13ba)))) (q (q (q (w 0x12c04a89dd13aa 0x169433243099492 0x288c112451b824a 0x28bc35d85150cca) (w 0x4942d28a430af2 0x3408c80b48b6f 0x2d62ab86fb039a 0x28cc3468caf11b2)) (q (w 0xfb44608b5719e6 0x2541d6861d0b6e 0x2ca423c46118612 0x16dc46088c70e73) (w 0xc2404a861114a2 0x32bc05a80c68b6f 0x247c6798a330d1a 0x314c47f40b58c3a))) (q (q (w 0x32bc3ae85570aee 0x384a308ca3319e6 0x78463d82330c9a 0x1a3465781cd19aa) (w 0x384a0f0ccf30c3a 0x78454888e30466 0x187430880e90232 0x7860bf83ed16ae)) (q (w 0x51c1f68b57016a 0x1e260bf86c9075a 0x1ce21f6c3ed0c21 0x1bac5288caf044a) (w 0x1a34592461199e6 0x2d4308892703c2 0x1e243648a4b0866 0x146a05ac0950b6e))))))))) (q (q (q (q (q (q (q (q (w 0x73437d41e19296 0xfb444681190aae 0x33cc52b8611195e 0x252c23c82f90c3a) (w 0x126c30b43ed94a2 0x16de327851b84ea 0xc2405a81e107d9 0x2a1204aca49012a)) (q (w 0x275c4ed86070aae 0x1d5c48884031b7a 0x1f1439f88431196 0x24e436a887f10ee) (w 0x28cc3368cf30d92 0x148c4c3827d06e2 0x2d60c089d512e6 0x28cc3368a2102f5))) (q (q (w 0x60449c84790d26 0x2d64ea80b504fa 0x33f42ed8dcd1221 0x21fc07c87c511e6) (w 0x234449c86d512ae 0x1bac385841113ba 0x261c13e897306e2 0x5ee0c089dd0a46)) (q (w 0x1b242bd830d1c25 0x2b644c381470c96 0x11e447986930466 0x24e40c0817b0c3a) (w 0x277446889d50d92 0x2d602589dd016a 0x1a6c220897f05d9 0x195433b86b90dde)))) (q (q (q (w 0x384200844082f7 0x2fa434886a30d4a 0x19dc32a804502f6 0x12c49c80b501c3) (w 0x19f43ae40b5812a 0x1b520bdc869145e 0x74454688770762 0x292c208817b01d2)) (q (w 0x35ac45e41e18b4a 0x10143e282ed1196 0x1b542ab86fb10fe 0x292c0c0864b11b2) (w 0x1b240f088d319e6 0x101437d41e186e2 0x604217843f0aae 0x2d1c1288cf31496))) (q (q (w 0x10620f0c1e1118a 0x644679818101e6 0x16945a3886902f6 0x3cc0fe88c681e7) (w 0x1f1476340f383c2 0x1b54349887f0e2e 0x1bec20283b105da 0x255a0f0c6c90aae)) (q (w 0x1d7463d80e90c96 0x1044364837103c2 0x10fc0f587f283c3 0x21f420287ef1346) (w 0x10bc36a85570df6 0x292c0c081e11502 0x38e20f0c6c919e6 0x241c66b876700f2))))) (q (q (q (q (w 0x35ac58d81eb10fe 0xec4176843f0daa 0x1b242ab86fb080a 0x4ba0fec1811496) (w 0x443ae801b1636 0x33cc52581fd0832 0x28b20fec0f302fe 0x7840fe427d8282)) (q (w 0x33cc11240f381e6 0x3ce07981e18dd6 0x73400681191ba9 0x20ea0fec5570df6) (w 0x192c074890b1dfa 0x1d7400b801b024a 0x1a340fe8c7b0022 0x11e417c861d19e6))) (q (q (w 0x3ce07981e114a2 0x2e220f0c0f909a1 0x32bc07942259b06 0x7ac1fb829881e7) (w 0xa66202843f07d6 0xd0c14c861d03f9 0x1a4c6b58ad90e2e 0x116c20285a506c6)) (q (w 0x22342ab86fb10d2 0x33cc5198a4b0302 0x25405a80f31296 0x7c407040b5995e) (w 0x1e0a04ac095016a 0x333205ac2a30976 0x37c09740e18892 0x4be5c88e7c81e7)))) (q (q (q (w 0x606701875f1c71 0x1c2c1cc8e270b01 0x25741d689d50dd6 0x11bc42a820883e3) (w 0xa6615189d683fb 0x1c2a0f8c04b03e1 0x1bac1cc8aa304be 0x7c404a8659075a)) (q (w 0x24e4499858083e3 0x7c44c38e4512ba 0x7c602589d5012a 0x8cc07c8a0b0311) (w 0x9cc30a425f828e 0x1ae46f543098466 0x34a46a38a6f0636 0x2540f886530cee))) (q (q (w 0x97c5518972861b 0x261c06688d111e6 0xc3472280451922 0x12c49c80950ca6) (w 0x1aec112404583e2 0x1c2c67f814e819b 0x7c61ce812d0e1e 0x5ea12fc35d10e5)) (q (w 0xfa45a3819d195e 0xc362d18bab075a 0x36ec0ce89270cc9 0xc6e5d585a3168e) (w 0xd0e46085a30cc9 0x1aec39f8a7f072d 0x19f45b082251092 0x225a1ccc2730cda)))))) (q (q (q (q (q (w 0x15c43db8491108a 0x104435d84eb07d7 0x3a41cc870f0e0e 0x302414f82a50686) (w 0x230c46b8117109a 0xc3456285250636 0x1145d585a30096 0x2f32025c249012a)) (q (w 0x288c0bd430d923e 0xe5a18dc5a302f7 0x1c1c20886bb07d6 0xc6c0748def0e1e) (w 0xfa436c830d04e6 0xc362d18bab02fe 0xd741238e291169 0x23dc71c82c9122a))) (q (q (w 0x45c18487610f22 0xc344b0807d04e6 0x248c5e641178b46 0xfa42d186d9022e) (w 0x1145d5804b02fe 0x7c40bd404b812a 0x168c5d5804b022f 0x23d2025c095008a)) (q (w 0x262448988b304be 0x36ec125825504a2 0x37b464e417b968e 0x3a40c787630fda) (w 0x234c3e6807d0636 0x20b425d897502f6 0x2eac08b85a30db2 0x114025895f0b46)))) (q (q (q (w 0x168c36c8659012a 0x37ea025c095008a 0x11402581178ca6 0x13f4246404b812a) (w 0x168c2de804a82f7 0x28c2022c095008a 0x1bac573404b86e2 0x1140f8c931012b)) (q (w 0x192405a40458042 0x1e6415183f0816b 0x12e228804a861b 0x36e218dc3bf0a81) (w 0xd44353434380f6 0x53c38543998a76 0xefe4fc8922829f 0x2dd21f5c0711dbd))) (q (q (w 0x341c4e043ed80e2 0x53477643f18e62 0x197c47589ea87ef 0x1e9419a8d0c8833) (w 0x106620c88eb1812 0x137426b80250941 0x10fe25d8e98804b 0x116e07e80ed0e65)) (q (w 0x11be48b8c6f1319 0x11e628985110c3d 0x37fa275c4bb164d 0x155c59644038806) (w 0x148e0398cc48a27 0x149625d8c591d6d 0x2abc49b83b30c71 0x1ca453b8b6e8767))))) (q (q (q (q (w 0xba2c0c7850f16 0xbe422f402f84ea 0x2abc29245db85f6 0x2e1416b4525942a) (w 0x26c14389b506c2 0xf84045824f001e 0x187639089d886c3 0x18e6080861b137d)) (q (w 0x358233ec5a11b55 0x1b7234dc2730c9e 0x1a8e35d8715078a 0x368a377c72113e5) (w 0x18c264853315a2 0x191436a47398b1a 0xa6c31d8aaf10ea 0x197c25a858b1d36))) (q (q (w 0x28fa2c5c6c70cc2 0x1c4438a89f70eea 0x1aec36189450e3a 0x2aca31dc98d0e72) (w 0x1f42f745898b12 0x4d4709818d01fe 0x89c62685890b2a 0x12fc14d8ea9122e)) (q (w 0x2abc3188633096a 0x1b5443f88750ece 0x26a4330865f05d6 0x26fc32286c7131a) (w 0x27ac30e863b0b2e 0x4b44054589939a 0x1ce638f89f68c77 0x278a3abce451319)))) (q (q (q (w 0x1d5c4b1869b1a8e 0x198461989bf0202 0x2d3420a86988eaf 0x1d5c4bc87390ebb) (w 0x16244f98bad13b2 0x16264e6898d128a 0x36c341843d14c1 0x1d8452e8af711f2)) (q (w 0x1a6c03e89e3031e 0x40411f8661128a 0x28ea06dc71f13ee 0xdbc1e088490c72) (w 0x182c1398cdb18e6 0x25e41ee896313c6 0x18f4329873907b2 0x36c4df85551602))) (q (q (w 0xf741ec896312f2 0x16244c689cd0dde 0xb341f740db91ae 0x278a166c6d30e3a) (w 0x26fc5c986530d36 0xf0633086390c36 0x1c5c31ccd1b0b19 0xf040ba83c50d46)) (q (w 0x27cc1ec859d12f2 0x235c4c682bd059a 0x1bac4a28a3e859b 0x1cc2f743c1986e) (w 0x1d9c557818f0c66 0x21fc43a813d026e 0x40432286d51c26 0x89c1e2840f137e))))))) (q (q (q (q (q (q (w 0x1c744fb846f186e 0xf544f989790d8e 0xbac166896307ba 0x235c4d486610cbe) (w 0x118c1e042cd931a 0x165c2c642eb986e 0xb344ec43c18aaa 0x273446b858901b6)) (q (w 0x382430e40db93d6 0x21d45578631096a 0x27cc32386c70daa 0x198432f83df151e) (w 0xbac4c642cd931a 0x27cc2c5858e85d7 0x59c5d6859f1c12 0x11bc39c89d888df))) (q (q (w 0x27ac06d82cd05d6 0x1b5206dc9cd131a 0x2ac463942cd9816 0x197c32182731482) (w 0x11be080818885d7 0x4322c4c29d1db9 0x1cac3fb8f390b92 0x3941c7410d8492)) (q (w 0x3961b887c50e7e 0x15fa04bc50d012d 0x193c0ed450d8a3e 0x2a5a0edc4971622) (w 0x7322c5c2710932 0x834071840503d6 0x1b620f5c70b01c7 0x83637687070d3e)))) (q (q (q (w 0x100a107c6ed041d 0x83c55a85c1126a 0x384a107c0450dda 0x4c2644403827e) (w 0x101407181cd0b26 0x9441078ab50e16 0x38e37684f70bfa 0x21dc4e586c70da9)) (q (w 0x323a0e6c1071862 0x33ac4e58de917b6 0x19b469489c90da6 0x125c0e689710e0e) (w 0x38c47889c90c96 0x17f437682511a52 0x16fc55a40e38042 0x2b420e6c6ed0bfa))) (q (q (w 0x73401089350376 0x38c10785fd04ae 0x2d6a071c5f90aa6 0x2ad42fe86ed03d6) (w 0x6ec10689d08377 0x38e07180210bf2 0x7a20e6c045136d 0x155c2b985c1080a)) (q (w 0x6ec38581cd0dda 0x38c10785fd0dda 0x63459a84dc81c7 0x21fc43e87670fde) (w 0x99c13486c48377 0x8f4113889c839b 0x83624b8c8e83d7 0x1e0a107c5330d4d))))) (q (q (q (q (w 0x183a2dfc2a90986 0x12431b442b8856 0x11e45f818d008e 0x1a62024c59d0c71) (w 0x2b2c16445ef9636 0x38fa307c35d00f6 0xf7c36e817f008a 0x38bc4dc871f138a)) (q (w 0x3b0c28d8ea28c3b 0x1e3c3d988411da6 0x16d449b86410c0e 0x1084722895900fa) (w 0x187446689bf132a 0x26ec0f889c50976 0x146e2af818c83e3 0x24342328d6b1aa5))) (q (q (w 0x256403e851b044e 0x25bc1be83d91c8a 0x7c630e88cd03e2 0xf744ac807d0b69) (w 0x1af414d896f079a 0x119438a8827168a 0x7c409a8141121a 0x26f44dd861d119a)) (q (w 0x4be1b8812e83e3 0x98c13382f31d41 0x346c2c943cd85f6 0x16840b08ad10cbf) (w 0x1a0e329893c8cc3 0x198448584510636 0x1fec2d086eb0db2 0x20c41f2883f07ce)))) (q (q (q (w 0x540078d1d07be 0x1a0a330c9410032 0x2e043df8a8d1d86 0x1c42341c42106e2) (w 0x28dc51a86bb0cbe 0x16842bd86831202 0xf9441f83e70ff6 0x5400783df1062)) (q (w 0x19844a786d90032 0x20c44a082a30d9e 0x34741f383df0ff6 0x168400a800f0032) (w 0x281467382088cbf 0xf3401087ae8cc3 0x5413383e5074e 0xf3632f893504c6))) (q (q (w 0x213420c87e513f9 0x220c2e885c5102a 0x125c01387fb154e 0x10840e789310c82) (w 0x25144958045129e 0x640078015107e 0x392341c6070d9a 0x21540a680750842)) (q (w 0x16d44a7844f0896 0x11433082091aa2 0x1fec41883710546 0x251434183e707be) (w 0xf3441f865f126a 0x250400c800f002a 0x111c25640e59296 0x188c3108515001e)))))) (q (q (q (q (q (w 0x24f413482630ca6 0x396460894b01ca 0x253a0e6c5550399 0x197e02283cd8e3a) (w 0x24e20e6c6eb0399 0x197c07246618e42 0x1a0e25c84d68cbf 0x7344a746999a16)) (q (w 0x1982351c71d0d3f 0x1aec06046618b3e 0x542c9858f0992 0x3c41781670cc2) (w 0x253a060c019002a 0x2ab2330c71d186e 0x11a439089390b3e 0x6441782fb05ee))) (q (q (w 0x197c0608015001e 0x39433088c101ca 0x39607a8ef48183 0x361217bc6470da9) (w 0x1c5438b86bb0d22 0x9a41318b948cbf 0x248c64583a88cc3 0x1b160808bb48d4f)) (q (w 0xdc43d985090f6d 0x1bbe5a7892e8a13 0x9cc3628a951641 0xe9c09584448e73) (w 0x98c13382f3077e 0x1a9a179c92305f6 0x99c2088421084e 0x388217dc263002a)))) (q (q (q (w 0x5cc22a43bf847a 0x1a9e2ce858c88ab 0x1d5e07780ff0e61 0x3a1a3c2c5990ae9) (w 0x2d245da478980fa 0x15e23d1caab0f17 0x1144fd47e58b4a 0xba60b182e88fe7)) (q (w 0x15aa3fdc1250749 0x1ca2411ca5d020e 0x1bbc509483f81da 0x9f6080827c8ddf) (w 0x1cc03686cd0a49 0x185611986148a4b 0x219611f84210bad 0x21ae32986790c3d))) (q (q (w 0x220615184bb16b1 0x1b415484610319 0x1e162aa878488c3 0x332a299c5330b25) (w 0x1f4166488f80fa 0x2366295868e9183 0x7da10fc243043d 0x1282471c1ef170e)) (q (w 0x194c36f44a18a02 0x15ac24882e68a03 0xdc42848ec285cf 0x23fe3298b008a13) (w 0x26e23f2c11f0fc9 0x158c2f481cf10f6 0x15cc01a8a649257 0x9443f28d3f035e))))) (q (q (q (q (w 0xf1402487169267 0x167435d85870b1e 0x35dc217493d975a 0x1c441e2853316b6) (w 0x16745d6893d0e2a 0x250e2518578927b 0x2924a2c6531b19 0x28842c640a589e6)) (q (w 0x10ba298c52f0a62 0x17e42a6869d165e 0x38bc4b449579446 0x25dc4d1807b13da) (w 0x68c4a8894512ea 0x1b7a4b9c8a506ba 0x25ca4abc5a912ae 0x68c4a885a91c56))) (q (q (w 0x164c39d8bd892e7 0xb1c4bfc4b50f1e 0x18f4151807b13da 0x25cc4b886d912ee) (w 0x255c562835d08a2 0x38ac4a88905114a 0x16a40bf81a31afa 0xfa24abc94512ea)) (q (w 0x1f461749738cb2 0x26b61a582ec9353 0x1b745c9893d12e5 0x213249ec59d12ae) (w 0x248c51f49739472 0x269a491c97d0dd6 0x248c17c8dcd08c6 0xbe64be8c3712fa)))) (q (q (q (w 0x181c3248ddd0c6d 0x151c2a6842e9247 0x1aec2c38048885f 0xc8c4d640498b3a) (w 0xc8e20086ab0d52 0x329a4d3c3770b11 0x2aaa448c2751122 0x72426449ad96c6)) (q (w 0x1b439549c19766 0x11944b449e580e6 0x27e60a08147120a 0x282e2cc85550b19) (w 0x3552506cc7d1a11 0x210c59b820d04c2 0x28ae2498b4a84c3 0x303222ac24508a9))) (q (q (w 0xd744f64a2d8246 0x186c06f848a9463 0x263c06fca0b1832 0x282e2aa85991b06) (w 0x271251ace650bf1 0x28de498871d012a 0xe601c85170959 0x145e4b383e711b9)) (q (w 0x110241fc0fd107d 0x110635487110de6 0x1ffa286c51d0a19 0x267a379c16302b2) (w 0x62a4cfc401062a 0x27428c4a3b9686 0x4f4395409d894a 0x1c7c4e34137826e)))))))) (q (q (q (q (q (q (w 0x294e2ad8af4947f 0x295e14984a70c49 0x29861be8b390cc5 0x29964668021119d) (w 0x244253ec871071d 0x8b611688b10456 0x274253fca630c3d 0xc4a540c9c30042)) (q (w 0x1c7c4ee43138706 0x2a2e07c8e36950b 0x99c5298d9d09f9 0x54010882f04d2) (w 0x32bc4988019001e 0x1bac022882f039a 0x73600a800f0032 0xf32133c6451281))) (q (q (w 0xc3c04b4269839a 0xc3e2d18570812f 0xbda1e6c64b1a59 0x3405242f78d8e) (w 0x13ae32484ea814b 0x352191c99f0645 0x1b3c52240d58d9e 0x1436366850c89fb)) (q (w 0x2982447c649111d 0xd740be462b8c56 0x1be607686f882fb 0x28321d9c6cf0765) (w 0x190c18649318d9e 0x162e084858a861b 0x1492230c14308c1 0x18fc023452580fa)))) (q (q (q (w 0x18fe32289f0808f 0x25f2506c6451315 0x381a522c8dd0202 0x39a530cc47048e) (w 0x51c16a40e7870a 0x27a4326896685ab 0xb841e187148c9b 0x4401a86f105b6)) (q (w 0x151c2a684ad0016 0x19ec49d82850d56 0x18f458583b106d2 0x24ee3228f0a8787) (w 0x41e182670dd1 0x1c7460f4a8f8ac6 0x153459780169523 0x2a441dc4a9d8a8e))) (q (q (w 0x29f653e87b30e76 0x2c2c31e8a9d0881 0x1382220c00104ce 0xdb405f4a918c8a) (w 0x151c29c86a90692 0x843648a7c817f 0xd1c27d8abd06e2 0x2c2c13582890516)) (q (w 0x45488a0d0762 0x2fc5978a908693 0xbbc22084cb125a 0x99c31e857b0e2e) (w 0x158c1e183b11616 0x191447b40bf8002 0x1c745ce891a8883 0x1104083802110e2))))) (q (q (q (q (w 0xe40fa44418002 0x1bec35f803d0c46 0x1bea265c4010816 0xd1c1d4803d0d7e) (w 0xec431e84cb0882 0x1a445488a8f141a 0x1024200840b05de 0xf0c05f869305da)) (q (w 0x102600082670ac6 0x7cc0fa82510265 0x4c2208f250152 0xa241458349068e) (w 0xbbc20584010812 0x28341d88b0b0892 0x1a4c58282ed151e 0xf0c05f869104ce))) (q (q (w 0x99c60980010ac6 0x2a600085630786 0x9441258441068d 0x17e42d7819f14d2) (w 0x99c2bd86d30bfe 0xec42a68a8f141a 0x42b18b0b0152 0x2fe32889668153)) (q (w 0x20c2099c2f11011 0x7ce245848d0b22 0x7d64e480211375 0x29c133c6810a31) (w 0xd1e180861285df 0xd26009816d1b09 0x31521d8c42d1479 0x1144e543c38b46)))) (q (q (q (w 0x102e26486a68813 0x1384220c5310bf1 0x122e20480e31aee 0x13262a6842909c1) (w 0x125c265cebb0ec1 0x4044f084d10a73 0x1bb456f89771a52 0x167c46a85ff0992)) (q (w 0x122c2048597137a 0x1342264cf25116a 0xb4c34a45918f16 0xec14b84e106c6) (w 0x294464a8a930d7a 0x10ec5438adf0bb6 0x3a4080897708be 0x91c52489e10b22))) (q (q (w 0x26f42cf88d50bee 0x122c79288b50b2e 0xee26489410812 0xa5e26e84a109b5) (w 0x167c4e280a913a5 0x16a42fe42d38b4a 0x122e26c82f888bf 0x186c45c825f13a5)) (q (w 0x9440cb825511fa 0x36ec4c9891b08be 0xf944be817f0a2e 0x16742fe425f9256) (w 0x13860d189668993 0x33745d981c91469 0x15342ce85f90a62 0x17e20e4c59d0bf2)))))) (q (q (q (q (q (w 0xf7c5d645318d3a 0x1c5402487168b23 0x17de5268d3c8093 0x23740a38e431325) (w 0x1a564e9896709c2 0x1a9e4b389f7004d 0x23740a387cb1325 0x1a9c4e285a31256)) (q (w 0x274c34a863d12ce 0x17dc269818a8d2b 0x19044f48ba5148a 0x34f440e876711ba) (w 0x134e4f88027138a 0x259c4fb89c509c2 0x2eb45d5869513a6 0x19646fd89c489c3))) (q (q (w 0x158c269469592ce 0x7244e981470d2a 0x145c1f383dd1326 0x134e4fb896709c2) (w 0x606228807d0301 0x27f2270c64f1cfd 0xa8c32484bb01aa 0x2c4454485b28d2b)) (q (w 0x26cc4fb89e91852 0x13e42c184b7129a 0x1b440a3807d16be 0x297424b864f0c1a) (w 0x2bb43e087ed0f7e 0x94443845838f86 0x16a424585fd1106 0x17a43df858311ba)))) (q (q (q (w 0x160e24b84d30c9e 0x122c0158d7d1235 0x27c2245c5830b52 0x122c46e8583816a) (w 0x160c269448b89a6 0x16cc4a288dc8b67 0xf7c4c9848b13d2 0x122e0e489d310f6)) (q (w 0x122c4e28d7d04bd 0x122e2a68cdc84bf 0x134c0e4858313a5 0x27d20e4c25f11ba) (w 0x27c203bc077047a 0x9ac315813510da 0xf644e980e91646 0x27c22c1c9e905f2))) (q (q (w 0x2ed440687ed09d6 0x134c4f48c290b06 0x16744e9825f11ba 0x7244c985a3138a) (w 0x2456b81308b07 0xf3c48d82b905fa 0x4d40a08a03102e 0x4c61be88dd129e)) (q (w 0x38e445c834f1235 0x1dd41a8835d0536 0x9ac19982c9058a 0x3ec59183a511fa) (w 0x1d7c3c7818b01d2 0x19240988d3d142a 0xf641be858313e2 0x264c15e894f05f2))))) (q (q (q (w 0x2374269807d0392 0x27142ce89d304be 0x289c3c441318b46 0x147c05b42c99a7a) (w 0x15ac4fe8c9d1ae2 0x1d8c52e8a150fda 0x12ec32487610ebe 0xe9659f84ea85fb)) (q (w 0x147e64486bd1e05 0xbf40c7823311fa 0x4ec0a281411236 0x27dc4f882c9026a) (w 0x1f40e48993057a 0x4042ce89d309a6 0x168c4e2825f11ba 0x1ad45ae41318262))) (q (q (w 0x9cc362869b1022 0x386417c413b8202 0x134c0e489930276 0x27a4098825f11ba) (w 0x2be459984ea828b 0x263c2bc89d30922 0x38644f8897d0c0e 0x264c12f88dd09a6)) (q (w 0x27144f481310392 0x32a20a2c0e9028a 0x38644be82730f9a 0x193c12f88dd00fa) (w 0x264c09884d313d2 0xa2c1450392 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1044961022799544357),(2,1491011),(3,1031427681043259561),(4,860288145685758111),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,16979255381),(18,812186592599971418776158175302),(19,761166618121920597),(21,1396163716932083743),(23,1072086601907026440054445768709),(28,14228693133),(29,139103321694310),(30,8560320698774942154901),(32,59243416400319521383055493),(34,2072663),(35,59488632185681164399388925888896901127),(36,136904298913982),(37,30528586948984429892411423),(38,1116971880478416921),(41,128450951049373550557331463),(47,13826056335),(49,118761685926023),(53,10330568516987066195975),(59,31433842382079911780335633),(74,2072738),(75,1207024624592855044),(78,8707822583874506072197),(82,7563885733033251340421),(84,123703179010133),(87,389300641935207681905832873525591345864708),(90,463918594066292761),(91,32039855016569794759639046),(95,1134999473396588649),(96,1335320),(97,113260906135695),(99,981897982156013608),(102,1130528865292820684),(103,7637744768021773295756),(106,103669226418631032005124134),(107,1540295949585473543),(108,10404368998033204142103),(109,7181353014),(110,5756068766866458976280),(111,9187446939736102576260),(112,909375),(113,139103322202328),(114,14647097636781151133702),(115,8080498149338322731155),(121,6641530511650326749316),(133,6235476935654773530676),(134,20771337599837721755763337266649415684),(139,136904567431381),(151,26296424243129542303227924),(152,1135044010396295292),(153,138551150108828),(155,14647012049144898576388),(157,454910295165706265),(162,9298280534816255344688),(167,1139529467276329148),(170,1477237858758156356),(171,9150301217023463555192),(175,68010047175525681025196180),(181,9150553421901131186296),(188,963857191877664901),(189,65894242622850078675615876),(190,3837107434709196111889),(192,3468379729264298418201),(193,1261055727171264537),(194,1013428677374107793),(195,227806659411078104409348145160),(208,138553498476640),(209,136904298537113),(221,933471777132081942893951131656),(223,8264965591174996852832),(225,6678505075586893078685),(227,824256599485046934),(228,1135044010395533367),(229,463918594066366471),(230,2072739),(231,136903493353625),(232,1387141674270367764),(234,15089819494548301324294),(236,98963093758004),(237,107606942294677604379828265),(238,1008898683628757088),(239,402911604467305548626650698080924291088388),(240,1261037034668236817),(242,12101532534548031938567),(244,837758051981418645),(245,86871082541081),(248,9187505485982911357012),(249,534855082711522775972787028022),(250,1139536064413335652),(254,3800484190578979282985),(255,108202919607636518030991401),(260,13208332683068834242601),(261,1116971880478351369),(262,13134568226422474448981),(263,1062963875161890992),(271,87421711753363),(272,389300641935232441916208542080267184160785),(274,1026939476592181452),(278,1008893188419747873),(284,215421516141055859897210675204),(292,548888),(300,116561924366501),(301,1139538264174731440),(302,123709488275604),(303,1135044010395771004),(304,69288524556602254420141391493078827074),(307,936861435589664908),(308,1335417),(315,1819512527802261548),(317,10773132750418941878276),(318,232759024658444847513057091609),(319,116561924366471),(330,810742502202318980),(331,812186592599971418775486529540),(332,1008859096780447783),(341,262460819745340580137078677510),(342,1135044006637436982),(343,1139548156826337442),(344,1134975279509610535),(348,95668787273862),(349,100067236438150),(352,1949923),(356,31133049971380634846961686),(358,36574359943335883099504648),(359,136904567087273),(361,9298172442373052661881),(362,27808503967441503322841108),(370,1643850149081956356),(371,102770059001129490444623892),(372,824258248953766023),(373,35667259745789626152296489),(374,102266259734690),(375,936861435589664925),(377,1135024216435089460),(379,206716307038249),(380,12080611380),(381,117108928127037),(387,95668787273871),(388,3726481016211514793992),(390,1072164276793168497290850508841),(391,1121520016569286852),(392,126034501461787381667758092),(393,860288146155643045),(395,118211795460249),(396,1135034664748851407),(397,626473221542612510257459929129),(400,12214788183),(401,1044949475578585250),(402,1139547610292060348),(404,74961665921339463050657940),(405,1139514621251829917),(406,108210298305266000844955695),(407,16643973207),(408,15973408927),(409,851279847053607069),(411,48967362466157735374405780),(412,108203214755541699262930991),(413,139100503163037),(414,100067437764742),(415,257508152414182966754057306120),(416,12752134319),(417,1333122667058069521),(419,107598382910851810972803117),(420,968389382431498387),(422,96218006151318),(423,71937838568131166416920721),(425,1139538264443338916),(432,6678482549341814923397),(434,6678518580888015708305),(441,1387141674538803220),(445,105015642783906),(451,1139534964633067667),(452,711652309847171095),(454,3984960646211910934569),(460,130857722060849),(466,31133049971388881184170004),(471,1387137825308483604),(472,11363757328498918924313),(473,1022571721747150195295640870967),(474,1396149973036613654),(477,11474370266437979136041),(478,6715317451105015078933),(479,1261030437329993745),(480,123709488275654),(481,1121520016568869021),(486,12101609103439419719688),(501,123615875086324775648419849),(502,10330415394599735599109),(504,28320028682343657189770624113516424199377566875652),(505,1139514621721690274),(506,6678405983748827086872),(507,14647106643980540108804),(509,95669055668383),(510,32039855025580842439712786),(511,130870721258093759498174490),(513,299617156655911140991600631828),(516,16980295782),(517,9187491976835109601414),(518,123155503882264),(519,123709488275606),(522,9334903782793958301858),(524,886396201694835028218805321794),(529,74957828426515460569350152),(532,15101190304),(533,11363757328498919055401),(535,1013429776953016372),(538,232759023736076107085114449942),(543,1697913690206429209),(544,123709555400911),(545,138551150149788),(547,136904768659609),(554,64986515087325502857519249),(555,1261055726500126740),(556,123314344715807602564980802),(557,15089733919008555704326),(558,6789226077374270161046),(559,136904298463385),(560,35667111955636214265225223),(565,1121500773102297223),(566,3468379729264902455318),(567,10330559516384881221654),(568,6288279922263919320058283168022535),(571,824256599485046807),(572,1044961022799651021),(576,80273342496835),(578,139100369084574),(580,887298196832829572),(581,9298172442926567243900),(582,950348591616016516),(583,124804368744580),(586,1607818055877165076),(590,76472970819332340091953300),(592,11953940565911451246596),(597,125358554316997),(598,116561924366468),(599,125358017388676),(600,125358554259588),(601,1026937276964839556),(608,1783483730783207455),(610,15053002578593220976646),(612,136904298913952),(613,1265558229099126809),(614,138553498501241),(616,153933305774097),(617,1135044010395533352),(618,7859141737249454194841),(620,136903694655641),(624,10920927384338698674184),(625,139103590383803),(628,2029313002488157380616),(629,12101528030948404568089),(630,15053020595190753755202),(632,923326993851793540),(634,932334193106534532),(636,12101519022650443505689),(637,986377388634980484),(638,103064763508823717417771046),(640,136904567357624),(641,463926292795146262),(643,55314924062969931588952214),(644,3800484175735572308009),(645,107606942200102012205047885),(646,1540287703248674895),(647,15385147562957692182545),(649,120410818732189),(651,9298280511169976664088),(653,3800421109945612812296),(655,8301859084270755356822),(657,12101532542244747419653),(658,8376892688969767052951997208797193),(659,13208332683068297371689),(660,31435023104301719850483720),(662,1873554624288948232),(664,131407277727960),(665,1076479072627450006),(667,9150287705672744869909),(668,1265567026332999705),(672,762647537981720837778584281129),(687,154488296628246),(688,74961850249151015686406264),(704,730469250420861735095045865478),(707,138003206561927),(708,2150098843603716459575852614696964),(709,382835108740407301),(712,1121520016703283353),(725,391843407506776071),(730,31133566489221897969254408),(731,1603336999258103813),(732,12101532540045590077457),(733,309517654471344368206515503124),(734,16711876713),(735,3837386685925652897799),(745,1387155418165714973),(747,18135842811238431282331656),(748,75263934134592488791523476),(749,16980074677),(755,3833831032339546779526326211854472),(757,6198808653876867432469),(758,65287897906426778783719557),(759,1139538811111620765),(760,309516445693139239664316088342),(763,3800421139085556629524),(765,6004316231099598000573751083728900),(768,756690507694317608),(769,562996686222671901),(772,5829873772402676318229),(773,1868003),(775,31434358976484018573541393),(776,139102516601013),(778,238710573406298120),(780,89464348038147043567673352),(781,136903627808918),(782,1121512867729973332),(789,828762948898046100),(796,1076479072627474566),(797,8449568153646822473861),(799,138546787590249),(806,9298185926231953711209),(814,136903694557337),(815,118210251899014),(816,127558718431395),(817,6789226075725002719382),(818,1139529467276050580),(819,1535745066797269000),(820,846777897163571333),(821,1130504673687797908),(825,1639370194458083372),(826,1639378441399271468),(830,136903627563161),(833,12101532543344930578500),(835,959367338091946117),(838,139100368945311),(839,201218077605934),(842,3800452665382057467945),(844,886464204399440708808225710148),(847,118211795509372),(848,57732960210173972947640468),(849,118211795509369),(854,391851654179602463),(859,17614238553308948472547489982871445524),(880,139099093852317),(883,9335178503470605254818),(884,12282331298),(887,26297272838395678129823769),(889,7822243730107432730708),(891,123157382930484),(892,3209972179399069605907),(893,14698561690),(894,6235476935105957257301),(900,86871619936289),(902,123709353615513),(914,1751936540138848260),(915,229254349103124),(916,1769950938648330244),(917,1787965337157812228),(918,886396201694690895436865437737),(919,124824173590529663033212935),(920,1823994134176776196),(921,1842008532686258180),(922,2150158270771006118234128973406212),(923,123709554925713),(924,3726625139097782788121),(925,3383607),(926,1751958533056086060),(927,3547445),(928,126941269622481847775969294),(929,8080529676185585819798),(930,725163659088871452),(931,229254349103172),(932,3219725),(934,104465954168995),(935,31435023104301719850500104),(936,3481873),(937,3547409),(938,124826092160020613624643610),(939,14942245541958624911366),(940,1261083213888143380),(941,851279846248276125),(942,9335173998771600531618),(946,3514649),(947,3547417),(949,123709018071197),(950,3416349),(951,309516142871316449359024087069),(952,3547421),(953,3383583),(954,1076461478293684399),(955,3514655),(956,3547423),(958,3252517),(960,1010196854899861889354893475906),(961,31435871731111196889497625),(962,1121514519011033236),(963,702617622667501589),(965,154488162394132),(966,4353814437603907461145),(969,3449129),(970,3481897),(971,138003005079700),(972,3547433),(973,126035017979635242799349786),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,30528587061574419771236372),(978,14499618272979467206722),(979,139104865411192),(980,14942340130748496445506),(983,815235655193903188),(984,824258248953725061),(986,2531609),(989,11363649242107861958661),(990,62870636653085369849487502),(994,3547447),(995,1878068122742439986),(996,3837337145231918268424),(997,136903694672041),(999,8264952076524132671509),(1000,7932928714643804070023),(1006,3547457),(1007,3252549),(1008,64382089111547529435299997),(1010,1013427027301343385),(1013,2695489),(1014,3481929),(1015,3514697),(1017,136347764326487),(1018,562996686356914205),(1019,14610298737421724516418),(1020,80273342496875),(1021,7859159753297432559769),(1022,1026900988382969956),(1023,954843394345042004),(1024,262472305868950137102397882384),(1029,8449437547608159715461),(1031,3514709),(1033,74961702823801818335027241),(1035,828762948898250902),(1037,1607802660835196936),(1039,693314430718719309225184665622),(1040,3800484193329906098198),(1041,1878047778421514269),(1042,1134987379439861884),(1043,1130507972356915350),(1044,15033409638),(1045,125359358976100),(1046,136904834859108),(1047,963850593599782998),(1048,819735405523927094),(1049,2150098844510337059828526384988164),(1050,3800421126440300650518),(1051,80273342496870),(1053,684627416702812184),(1054,1008886589873487968),(1055,14499438108649850052614),(1057,3416421),(1058,3481957),(1061,1031424932129742981),(1063,3449191),(1064,3481959),(1069,11363433064927097757716),(1070,1837536825003573292),(1073,657604719426961424),(1074,37782510770018034500403208),(1076,139102919524565),(1077,1121522216464916676),(1078,3800484190580992409622),(1079,101167352012950),(1081,3209981195945246973981),(1084,3449209),(1085,136904298659993),(1088,3800421122591674408982),(1089,126034354072493372836585513),(1090,51177427936563469212387987540404125700),(1091,51177427936563469212387987541813526534),(1092,68915560935102388437680265),(1093,3416445),(1094,1117012568181407864),(1095,10920936392636995239961),(1096,267426484283635801780595662853),(1099,13134545706772720951337),(1101,702640708921819161),(1103,71335183677954199131553924),(1104,7268841412844082880644),(1108,139103590326429),(1109,9150409303414520447096),(1119,13208413748962577801223),(1120,36574359943340831371632660),(1124,1044961020786090148),(1125,1396163716932059167),(1132,201218077745198),(1136,69292256797301140698157940413340917796),(1137,76168968238295280820322444),(1141,1612349146651205719),(1142,7637807818416556523665),(1151,136904567349461),(1157,711649014467035166),(1166,89464975227449398050234376),(1168,9297920205609078169724),(1169,292184982837762413826834481177),(1170,1130504673687732372),(1172,60150848751903525773131908),(1175,1540278906014588953),(1176,886458763716739102561779728391),(1177,557138307531822040482724389012),(1179,1860043276791889942),(1181,16912425065),(1182,1121520016703258676),(1183,31133566403654604560826376),(1185,1031443076219510932),(1186,136904567431321),(1187,13208364209366676987945),(1188,99137525667173525673771049),(1190,229253879308365),(1195,1121520014354227252),(1205,13134545706773861802025),(1206,828761848245551251),(1209,197369115934805),(1215,89770712068139015456874534),(1216,136355080077353),(1223,136903627808916),(1227,828762948696899746),(1229,31435797935126603016470548),(1231,105016045478050),(1233,98961885552692),(1235,2150098842696874520912291057254404),(1236,3579051193654126551065),(1237,1261023840260243476),(1238,27808503967441504128147476),(1240,1116972980930379896),(1242,55617266207344130883035289),(1248,120411020517582),(1255,8412530502476195242009),(1261,1008926177124515936),(1266,1787965337627672585),(1270,31133566412661804285370376),(1274,257506036793998641153001570312),(1276,7047466931922221080599),(1278,188023401332823),(1279,1540287703919812687),(1280,828761848849604741),(1282,11437445230550093045801),(1283,6936804533563372576901),(1284,6383316631413488566420),(1285,136903627808930),(1287,3800466176179530096665),(1288,11363577188362718978073),(1289,11363577188362450542617),(1290,3383639),(1291,2810185),(1292,18740379517029239962648584),(1293,292179541232660548004851425302),(1294,113260906021007),(1295,2150175607069896720337864199553028),(1296,1949907),(1297,15101264079),(1298,65892360838755939798630540),(1300,85772108308513),(1301,186923486978125),(1302,7969952822022145908869),(1303,1139540462594072724),(1304,31133566412661803815411720),(1305,2072812),(1307,14228070484),(1308,229254953140309),(1309,10330933365181262250004),(1311,123159664631894),(1312,108203214782563847118823494),(1313,1013427028241064089),(1314,9297969744653746610197),(1315,1391646373744869408),(1316,2072805),(1317,2072764),(1319,833250051756556328),(1321,1139534965237276850),(1322,1012738319093439244299231444996),(1323,8707894651364148945029),(1324,828762947891486870),(1325,828762948696793238),(1326,3416405),(1327,2150158272886700134584116373004294),(1328,68008718906352535110664213),(1329,1031444175731146949),(1330,1139528367697231896),(1331,689132662241525788),(1333,9187509996181689893016),(1334,9150274193224595308596),(1335,16980418748),(1336,118761551200403),(1337,262470492037476332793191841836),(1338,104465752809644),(1339,14942159953224739758086),(1340,959370087072440467),(1341,124825944802264998271033414),(1343,71335183677961896652873934),(1344,1139547059529613432),(1345,13208364209916567371863),(1346,136354475253880),(1349,10330415388002196004872),(1350,3416373),(1353,16980222140),(1354,2793781),(1355,3136252766445698842644),(1356,842261101920100502),(1357,436895896656298013),(1359,16980025501),(1360,1139511323186667673),(1361,136904768397481),(1362,421967749342159458715783104809592705564676),(1363,3800484193329906098217),(1367,3383655),(1368,2941285),(1371,1013428677374107801),(1372,8264974595073636040744),(1373,8080394567646874615950),(1375,101166009729078),(1376,138552827191382),(1377,9187433413538822389784),(1378,1121498015665127448),(1379,138552692973652),(1380,1337602078234935316),(1383,10921215642752396894246),(1384,2072814),(1385,83572547723273),(1389,1387141674270367780),(1390,828762948898160788),(1391,139102919237789),(1392,153933305790481),(1393,9150598489233888837662),(1394,1126030761008660642),(1396,15237573619715274137655),(1397,12101532542246559785030),(1398,3514711),(1399,11474338740137988890665),(1400,89464348029142593159110694),(1401,6678424000340991131676),(1404,13134536697924198768681),(1405,138548666441752),(1406,11363757346091440709657),(1407,1540282755446259767),(1408,136904768676053),(1409,3468379737511575330847),(1412,127557309161648),(1413,11275280489),(1414,31435023104310517017395208),(1415,1950076232515354632),(1416,186923755470933),(1417,810733700538114069),(1418,12101519014403300991001),(1419,454910295165706260),(1420,1026919676791791668),(1422,846777897297813668),(1423,15975348768584749072392),(1425,1121496924677243028),(1426,819741999438700567),(1429,1139510222534189204),(1431,1949915),(1432,1391629878721413128),(1435,13134550210374361849892),(1436,828761849185280148),(1437,423386197420056607),(1440,1121499673590669476),(1441,92368640614409),(1442,1121500773102297238),(1443,123709353623705),(1446,136904768413877),(1448,137454256013490),(1449,9187523506980572004504),(1450,1265576372316192790),(1451,9335079424828760301736),(1453,120411020517526),(1455,31435281358738545006813192),(1457,154487558414356),(1458,31435023095294520595759112),(1459,1261089811427696662),(1460,1396163716931960863),(1461,16980492478),(1464,138549740183592),(1465,138550679707702),(1466,10330415389651463372805),(1468,10920927384338228887577),(1469,1126024165952250003),(1470,9335083927878497640610),(1471,2941225),(1472,11437512780696078565407),(1473,118761685950614),(1474,53199193175658590463164552),(1477,11363649245956488470569),(1478,76169374120719644240347284),(1479,11544051871),(1481,136904768757975),(1483,1008892084880678937),(1484,3800421121490753363990),(1485,972895731307806868),(1486,3210003715043230998548),(1488,10920940892388331929625),(1489,32702415023542671729326757736682542253991788879876),(1491,1531292598487195668),(1492,1531292598487195673),(1493,136904298897592),(1494,136904298913976),(1495,2150128559605231334346751075393563),(1496,1873554624960036872),(1498,186923755413524),(1499,9150553435095270719608),(1500,292185285143130405015839358998),(1503,1134986279256268809),(1504,3991994021428548795075370103158827757202644996),(1505,32644834507279762436161544),(1506,2535563671855448907461402672087084),(1507,7969822193993922060423),(1508,3800443658184345960468),(1509,65288783476258500376731781),(1511,703177750965524787600768081940),(1514,123709555335328),(1515,57430765657770611136856217),(1518,1391662868097171476),(1519,828762948695810071),(1520,7969822190145161576581),(1524,139105000005820),(1525,68010010282024888819695752),(1526,841874186793285181288087486549),(1527,968391031027835033),(1528,1022420481855627428),(1529,1022418282630906004),(1532,108203214782563847118708774),(1536,626473526762809314453939830934),(1539,139101979844796),(1540,1612345298226176038),(1544,1135007172124975158),(1545,12752093346),(1546,138548934918205),(1549,12544240884268098887705),(1550,100617461948569),(1552,1130533264211607716),(1553,101167351980185),(1556,1135032458745126981),(1557,27808430103891370167156756),(1558,27808430103891370167140360),(1560,229253879201812),(1561,136903627808952),(1562,2150190453584585897409895756611588),(1563,2072766),(1564,14647012062339038109700),(1565,107598235323386769858469924),(1566,257510268735388608101024530440),(1567,12618104419006816657427),(1568,1126020317795573917),(1570,9297978721614351212598),(1571,810733705034899477),(1572,11437512784544503373843),(1573,1531277205727518788),(1574,10330559504839942021139),(1575,27808430045344575414018068),(1578,123709554942109),(1579,16711983320),(1580,1540287703248216083),(1581,257522057164172478927826354196),(1582,129757941997617),(1584,1261030437799796758),(1590,1639378441399271473),(1591,16980041887),(1595,9298127387684947132540),(1601,13134644787616005505101),(1603,36574359943335883099521032),(1604,16778715295),(1606,11437841578103627202598),(1607,13134568226422474448964),(1611,123709487784081),(1612,1135012121739755550),(1614,12101532530699875459097),(1615,12101532540046328512520),(1616,108312969494662),(1617,1261030437799796756),(1620,257506036793989633953746812936),(1623,2072783),(1628,1819512527466668073),(1632,2072751),(1635,13171443665532405186568),(1638,1556591),(1639,138553766740065),(1640,968375087236817055),(1644,108202698242201285109932073),(1646,1135026966690889852),(1649,118210788769939),(1650,1134987379439861857),(1651,2941239),(1657,2072781),(1659,53198639737299335484866695),(1660,2072639),(1661,7895918079571503816727),(1662,11437512780695877181465),(1664,7424248315671788772765056908181550),(1667,1396172513025081391),(1669,108203214755541699263078479),(1672,828762947891413139),(1674,7221260807318735326679160785797124),(1675,1396146123605008409),(1678,136903627571353),(1680,62265583384414002768642182),(1681,66194592298161547586437254),(1682,137451705589927),(1684,16980590821),(1685,2535568626940742411793932019531796),(1688,1013428127752511641),(1689,131404995559591),(1690,65288783476248604302254213),(1691,65289927187904617560219783),(1692,118761685434515),(1694,188023401275414),(1697,68915560935102388437680260),(1698,1044961022799421613),(1699,16711983288),(1700,52896666541324006669254792),(1701,1540287703718486038),(1702,1612380482732597335),(1703,886422498893990047433943195735),(1704,31133566489222998084861974),(1705,7010591510958326530216),(1707,14905446623357811671084),(1709,103669742931986839857840166),(1710,118761551708229),(1713,463926292660912148),(1714,1860051523129098262),(1715,97318054715526),(1717,1433759),(1718,8449437547608159789189),(1719,1531279404817883156),(1721,120410953269398),(1722,1531292598890307652),(1723,15101264077),(1725,972895731106562182),(1728,18135842874288826065534996),(1729,118761551708293),(1732,123709554925721),(1738,108207678930658481849253958),(1740,136904567087257),(1741,1556655),(1743,1121523865665077401),(1746,16711491737),(1748,7563957791726800871560),(1749,136903694672025),(1750,15100805265),(1753,118211795476633),(1757,136903493345433),(1758,1695934),(1760,16711614633),(1761,1387155418031472669),(1763,65289927187903518518485139),(1767,2924853),(1768,16711590057),(1769,35666521727369953895694356),(1771,9187325324955051303060),(1773,36876591371233337671041044),(1779,136904567431383),(1780,136353804632183),(1783,130307766100184),(1789,136904768757973),(1790,59488916131983744046680402108340305943),(1794,7969961801733610045575),(1796,1013428126947401881),(1797,15101173920),(1802,136903493329049),(1803,3800484194429417340950),(1804,136903694672053),(1807,8301827550826086908040),(1809,123709488275652),(1810,124808865546388),(1812,123709554950289),(1813,123709554892945),(1815,136904298651801),(1816,1116994424628510761),(1817,1261024939771871240),(1818,136903627546777),(1820,1261055726500126728),(1821,977398225181523992),(1823,1121515609998917656),(1824,9150292209824074612856),(1826,16711606441),(1829,262463237744553761983627837444),(1830,2150158272886700134584118252052486),(1833,14905446627756126642217),(1836,11363649242107862130708),(1839,954848886466486293),(1840,824258249356419222),(1841,51177306242105847302383458256748167174),(1842,14027382918),(1847,119687567288493311217205314),(1850,1067476821242126496),(1852,1819512527668027438),(1854,11437373172956055117849),(1857,7969822190145161552008),(1863,65289853400915678338285701),(1865,116561924366485),(1868,1697904892972556313),(1871,13134550210374361653293),(1873,2150190453584401461496005454520324),(1877,972895730300870809),(1878,227056064118871),(1879,13826056359),(1885,1878047778421514265),(1886,32644834507279763107266628),(1887,4624929188316085767854326434480285),(1889,11363649245956354228265),(1890,11474329710398745780265),(1892,229254953082900),(1893,1878056575655387161),(1894,14905203422929881440260),(1895,1531292599561445461),(1897,10920940921525658525704),(1898,107598235323386772274356229),(1900,1338760365869130634451910846971913),(1901,12101532530699741241369),(1904,855784546662424726),(1915,1139538264443093156),(1916,13134550211474074664996),(1920,7010519444566987497622),(1921,68008829663386972093390998),(1923,53803323994527478711566364),(1926,15100797073),(1930,207264720527380),(1934,9297992278594801811480),(1935,824258248752439446),(1938,15100780689),(1940,76169005104757981714546742),(1948,119688268305299409180672066),(1951,8322375780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2445c873711f9 0x38640a2897d06ba 0x97c46e84d300fa 0x7244c9813113d2) (w 0x2a5a098c13118ae 0xfe43e341459336 0x1cf439283771892 0xa41858d150ef6)) (q (w 0x210c3038ef9191e 0x11141bf83a68053 0xa1c1d582d7062a 0x4cc15d41c98242) (w 0x2c14381c90756 0x193436a41c98242 0x21e41dc836f1016 0x11fc3e987d70e76))) (q (q (w 0x114436583ab0822 0x251c5bf82c284bf 0x1c444f886890546 0xa4c4f4864d124a) (w 0x259c1ae825f04d6 0x274c0b389930392 0x22e410e81350152 0x944125891b04aa)) (q (w 0x7261698121035e 0x97e09880a913f5 0x2092149c9fb099a 0x27ea169c1210222) (w 0xfe64ef82fd8e42 0x134e4b3864913e1 0x9b44fb82771409 0x160e4d982710e62)))) (q (q (q (w 0x2bb45158e6f13f9 0x160c3df87c314ba 0x27dc440814d07ee 0x277c1b881cb1366) (w 0x25f44b3827104be 0xb0c08488328b07 0x2a343ca838f0726 0x26cc4fb87bf0f82)) (q (w 0x72c4b382a309a6 0x16ce2c1897d06e2 0x10764fb841d04ed 0x1edc3ca8e530585) (w 0x424398841d15b6 0x3ab220ec9b313ee 0x1ecc24c8493143e 0x281420e8a970726))) (q (q (w 0x134c4d989f70b66 0xdc40e589670546 0x160c12f89df12fa 0x72c0a688808397) (w 0x27c44be837112ce 0x27c405a89668397 0x184c63682c28727 0xed419c87a104de)) (q (w 0xddc3e288510e62 0x11b440e881906f2 0x1b444d989f71a96 0x201c285878f0546) (w 0x134c4b388411daa 0x30ea19cc9f10c0e 0x10764fb827704de 0x1074161826f04ed))))) (q (q (q (q (w 0x259c15184d313ee 0x1e3c4f889e90c0e 0x53439886951082 0x259c4208ed51366) (w 0x27a44f8860709a6 0xce41bc82e4883b 0xa8c4d9841d08da 0x134c4b388411daa)) (q (w 0xb964f889e90c0e 0x1b4426181531771 0xce475682e48673 0x259c15189e90c0e) (w 0xa4a172c4d313e2 0xe4c46e83e51a8e 0xb9617281cb0526 0x181c60482611099))) (q (q (w 0x134c4d98d4713d2 0xf944b389f10546 0x72c149839311ba 0x277c17285dd0bbe) (w 0x9ac43641cb84be 0x4743158b23026a 0x16b455385cf11fa 0x351c70c89e913e2)) (q (w 0x97c4ef85630af6 0x264c17c83d912ce 0x1c52172c2930396 0xf7c36d43398de2) (w 0x2d4c14981cb1326 0xa4c12f85630af6 0x2abc4ff84188397 0x21042e185cb142a)))) (q (q (q (w 0x27c44f4896b154e 0x26cc17281cb0ca6 0x259c149825f13be 0x27a437e89f08397) (w 0xaf428b89f71a8e 0x1ada172c2930396 0x27dc156823f0202 0xa4c12f89df1366)) (q (w 0xbe212fc2e50396 0xa4c0e5825f1ba2 0x28b43618bca8397 0x21403f882484bf) (w 0x5940ad88248527 0xb962ab8a42855b 0x4942bc85110bf1 0x169451143938b4a))) (q (q (w 0x277c172839319ba 0x1c8470a89fa8727 0x44449443938726 0x133220cc37d0242) (w 0x25b4490441d8392 0x1072236c3e10356 0x274c23682ad032a 0xf841c989c50396)) (q (w 0x6bc6e38920883b 0x27140e589d3083a 0x133220ec3e10726 0x274c20e846d8b3e) (w 0x10761c989c50396 0x1c844ef859f0b1d 0xa1c15688250aba 0x27140e589d3083a)))))) (q (q (q (q (q (w 0x11b40d5441d8726 0x274c20e81650106 0xf841c989c50396 0x11b671a89fa883b) (w 0x27140e589d3083a 0x38d44e9441d8726 0xbf41c989c50396 0x131c6bb8cdc85fb)) (q (w 0x274c156859316b6 0x48408888250396 0xe4c4e2841d033e 0xfe20cfc2fd13be) (w 0x67c0d6859f0b42 0x48408882ad1242 0x72c4e983e1083a 0x277a0cfc393138a))) (q (q (w 0x4742cf88fd0b9e 0x72c4e981a5035a 0xf3a1fcc393138a 0x56c69c441d86fa) (w 0xed2263c59f0987 0x1f144b384510562 0x264c36586d510fe 0x4d40b081671236)) (q (w 0x72c4e9819f017e 0x2472269c393138a 0x1c42285c87f0f32 0x134c2c786bb0a66) (w 0x72c4e984cd0b3e 0x27a2299c393138a 0xa4c04783cd14ae 0x67c0d38e0500ce)))) (q (q (q (w 0x12d42c786bf098e 0x14cc66e8e750b26 0x274c2cf84d316b6 0x13341c989c50396) (w 0xfe41cf8624811f 0x15a402d89e90922 0x3a41698bb50ad6 0x21f452e87ef011e)) (q (w 0x163c35f859310ee 0x2d6c2998cdd1cea 0x72c4e9859f09a6 0x23e2668393138a) (w 0x259c04782f713e1 0x72c4e9846d033e 0x274a047c393138a 0xe4c4e281cb08da))) (q (q (w 0xab40ca81c88527 0xe4c4e281cb13a6 0x1b520e4c293011e 0x1b2c4f8807b0a16) (w 0xd745108d331e52 0x72445c858f0b26 0x2fc047896704aa 0x72c4e98293033e)) (q (w 0xa4c2668393138a 0xea43cc8ace855b 0xa8c0ff840110aa 0x27c4344869308d2) (w 0x12d41ae8a210e2a 0x164c45c86bb0d86 0x23c05f82550b1e 0x72c4e9819f12ce))))) (q (q (q (q (w 0x2fe1498393138a 0x67e04781970391 0xeb405f819d0559 0x72c4e9859f033e) (w 0x23c17e89df0496 0x18aa047c393138a 0x23c4c98f1d0832 0x277c2cf819f0b26)) (q (w 0x274c0bf894f05fa 0x23e1c989c50396 0x1d842ea85c704c1 0x12e4119818f185a) (w 0x266403e892301f6 0x1b3c1518607092e 0xb1c1cc84de817f 0x1a245688ac0833f))) (q (q (w 0x35bc4038aaf128e 0x1c4c1b78c8c8393 0x722130c66b074e 0x3a408e88f10b9e) (w 0xa4e33587108393 0x185c4b8826b0392 0x181c327884512d6 0x24fc1358292855b)) (q (w 0xab2149c49700fa 0x72413042ad892e 0x25ac59b897104d6 0x1f0430386cf0546) (w 0x28ac3d242d3855a 0xb0c196868f10be 0x25c40e4826104d6 0x2abc4a38527061a)))) (q (q (q (w 0xb4c42488410f32 0xab43e0880d1896 0x27344cc85a9138e 0x272424b86cf0546) (w 0x203c5da41c99a8e 0x1fb40cf4261908e 0x2ed4408880d0f32 0x3a4130820d0cda)) (q (w 0x1ce403e89710526 0xa8c24b81c9119e 0x2ed20cfcd471392 0x21341d58a5d01d2) (w 0x1a4c47889470666 0x24d40cf80bf0d12 0x9cc4b8826b0c92 0xaf4306865b0dae))) (q (q (w 0x67e1198c2c817f 0x11ac41741c98baa 0xccc093811508c6 0x3a44e981c911e2) (w 0x26145918b410eba 0x9ac24b8935017e 0x196c36b827312e2 0x1b6c15e807d0c1a)) (q (w 0x5fc2d7864f1df2 0x272c13084970ac6 0x7263c5818e817f 0x23c2149c07d0466) (w 0x25c44e98293153e 0x174440042938276 0x15bc767851d055b 0x203c1df84f9162a))))))) (q (q (q (q (q (q (w 0x212442387670fde 0x171415642d3892e 0x141423d85ba855b 0xba17ec4971906) (w 0x200c3a487290132 0x4e415682fd0a8a 0x147405f83d9130a 0x13e458a8233009e)) (q (w 0x63c0c583bf1da6 0x20343b387990fda 0x1f424b864f1022 0xb4c09d89710b5e) (w 0x5fc2d685e90526 0x2ed44cc89cd0ac6 0xa6c6638ef8805f 0x5e400483cb1396))) (q (q (w 0x18ac6a18b3904d6 0x24d41ec837d1646 0x2e82004c60d057a 0x1f2204cccb90b12) (w 0x139c27285c50a8a 0x193c11381b9017f 0x201407d807d092e 0x3bc395876903aa)) (q (w 0x3620bcc35d01fe 0x5e40c6813f017e 0x3ec3b3849706ba 0x1cac3b481d5100a) (w 0x193c03e80ff01de 0x2e8415189ca817f 0x1b941bb83ff017e 0x273c4e682770132)))) (q (q (q (w 0x3b4c306813b12e2 0x3bc327807d0f32 0x2fe4cc875701fe 0x2614004871d13a1) (w 0x125c32780bf01b3 0x4ec4b8807d02fe 0x26406c40bf81d2 0x26643ab80bf082e)) (q (w 0x25c40bf8497139a 0x1f43cc8ed30276 0x3fc07780e90c9e 0x26140a184708133) (w 0x26438e89d10012 0x5fc24b864f01d2 0x1f1409d897100fa 0x22ba004c7990ece))) (q (q (w 0x63c1df821d1c52 0x1f4004802f805e 0x4ec4b889cf138e 0xba004c7670c1a) (w 0x25c44e789c700fa 0xbe3b3860d0276 0x3a407d849d11e1 0xaf400489d3005e)) (q (w 0x4ec4b889cf138e 0x12744e340098c1a 0x3ec4b888f1139e 0x183415e80e90202) (w 0x26603e81c8805f 0x2fe00488111769 0x2c42017c9d3005e 0x1474027872b1e72))))) (q (q (q (q (w 0x1fc440884f9162a 0x266407780ff0012 0x13e0178497139a 0x181c25f8c8314bd) (w 0x5e60ea84c481b3 0x27d20dcc5d11621 0x200c2a2823d06ba 0x5e402881b90f4a)) (q (w 0x2c54767851d01b2 0x1fc4408884909f2 0x2fc0278009139e 0x1f409d8971005e) (w 0x193c30689cd1332 0x1c7c0e54009892e 0x6241f5818e805f 0x2fe38e897a809f))) (q (q (w 0x359206cc4b7193d 0x12942bc41798da2 0x7263ba8d528373 0x37ea149c49109d5) (w 0x36b445242d38cb2 0x2ea4473881f15c2 0x29743b3814705f2 0x268c497881d102a)) (q (w 0x255c46282d312de 0x7644ba42fd92d2 0x25bc08582fd059e 0x2aea0ecc97905a6) (w 0x2c4c53089050156 0xefc71c80c9026a 0xd743b387530e9e 0x327445287f1047a)))) (q (q (q (w 0x1f429d8553085e 0x25dc32489a3118a 0xbf65b1818e859f 0x2ea2186c76b1209) (w 0x23144738c470cce 0xcb4167830c865b 0x2544462807d047a 0xc3617c895703b2)) (q (w 0xcb60a08b551c71 0xc34452824d0bfd 0x25bc167832d120a 0x255c462807d1bf6) (w 0x1b344d181d912a2 0x29842ff430d92ee 0xb3c58c832d074a 0x25444ab88c500fa))) (q (q (w 0x25dc36689a303b2 0x1c5a167c30d0ca6 0x146c4fc83938a62 0x25bc2d185fd043a) (w 0x1f44bb830d059e 0x7644a88957118a 0x76449e897083b3 0xb3e3ab87a083b3)) (q (w 0x15ca006c00d02ed 0x1bda06fc55501be 0x32720ecc2f903b2 0x209c38c430d8ca2) (w 0x2fe0ec80be8733 0x17b20ecc039064d 0xa6c1cc439f8236 0xe6631886370d12)))))) (q (q (q (q (q (w 0xbe21e6c44f0e79 0x14d402f40bf817e 0xd64049831080bf 0x210c3388e9f04de) (w 0x107c52383908127 0x25217cc10706e2 0xd664e98311926a 0x244db43eb8e3a)) (q (w 0xffe2cb85fc87f3 0xc9a217c3d70c55 0x249405f446984d6 0x6640ca825e88db) (w 0x97e1bc89a6832b 0xde64e981cb1389 0x2a2a238caef1409 0xa21d8c3b10f6a))) (q (q (w 0x1b1c4e5447b8f8a 0x2a4477449d8d92 0x15c1e844a591e2 0x2a44de44bf80b2) (w 0x1b9c05f44c59396 0x134e04788dc898f 0x261a26fc045138d 0x104c50844e58e3e)) (q (w 0x141609889de89cf 0x2fa285c38b07d1 0x2a3447045279c6a 0x3ec0cf453384e6) (w 0x75422c419f8baa 0x237222cc1e5162a 0x4ec47a4535808a 0x15be09d89e88a8b)))) (q (q (q (w 0x2fa2c1cb311cb1 0x2d3405f4589939e 0x7c60f889b68b5f 0x10b40838bdd072d) (w 0x7da2d9c5d504e6 0x168436f45bb8666 0x173e13981448b8f 0x2fa017c021005d)) (q (w 0x4641d445dd9546 0x1fc24645df8702 0x15c203fc1a7073e 0x421cfc5550b32) (w 0x12f472645718372 0x1ab45ce85e30bca 0xdc41d680051676 0xee412f83b48bdb))) (q (q (w 0x1d1a309c3ad000a 0x17b43df85d10926 0x136405f45ed8056 0x16e451c87e88c2f) (w 0x19362a586a88b73 0x2562328cdd7017d 0x1e54578465b892e 0x2ec23382168ccf)) (q (w 0x7b404f81c2842f 0x51c67d41ed842e 0x5ee008817a88cf 0x23c2300c60112cd) (w 0x28842b9466b884e 0xfe61fc89c88d1f 0x26b234ac13f1c65 0x286234dc0fb0baa))))) (q (q (q (q (w 0x1cec30946a7844e 0x5ee00b817a8c27 0x1cc5ba87b50f75 0x160e03e85828d6f) (w 0xde235bc0fd0d6d 0x1ed40e846bf8e3e 0x4bc23a86c58312 0x72c08081470842)) (q (w 0xf8c05f46c98042 0x1b5e119889a87c7 0x72a1e6c44b0799 0x117a373c021174e) (w 0x38bc4a946ed84a2 0x239405f860306e2 0x14142d486ed09b2 0xe6237bc5e90042))) (q (q (w 0x2abc48184650b7a 0x201c35a81350282 0x17545d486031792 0x17a401085050d9a) (w 0x16f608089610976 0x4d40a0851f1205 0x1d9c39b8a3a8a3f 0x239428f8585103a)) (q (w 0x258425d86cd0b7a 0x89c48145bd8202 0x1d9c51d81891e1a 0x1b3428f8585103a) (w 0x265a28fc9610976 0x2fc1ec837d1672 0x247c28f80e90202 0x385405f451f9186)))) (q (q (q (w 0x127c13c8c5a8b0b 0x127e33480be84f3 0x100a2bac6bb0ae9 0xaa416744038d96) (w 0x16c73242cf854e 0x17c04f87bd0196 0x17e09580be80b7 0x12d4510863d1b29)) (q (w 0x4d42c9858f0db2 0x2abc4af83b90c0e 0x256c3d98de70e76 0x2fc1b88b9d03a2) (w 0x16a44b084d90d9e 0x1c7c38e895d12ca 0x65c22f466988a2 0x16f41f4445f90f6))) (q (q (w 0x11ea2dec8c30716 0x207440a85f7054e 0x24bc0a385bf0f06 0x16f405f8e1912a6) (w 0x258c4aa84bb0d9a 0x11ee24b88c312c2 0xa22dec2530991 0x1d7c15382a90e76)) (q (w 0x8f45708a190ec2 0x17ac2de88a31686 0x125c461896312aa 0x832014c9610d9e) (w 0x1d8461688430dfe 0x228c51d8b43047a 0x313a2fbc49712c2 0x239448182330baa)))))))) (q (q (q (q (q (q (q (w 0x17dc2de8553030a 0x38644a988c30052 0xa638f895d017e 0x4d42c785311441) (w 0x194c4af863d0052 0x1c7c4ae80490892 0x290435786028053 0x28842de868911ca)) (q (w 0x164c2c788a3096a 0x1d8442683c509a2 0xe2c0808ebb07d2 0x11ec4ad80490052) (w 0x18f4329895f092e 0x230c4b089590db2 0x32014c71f12ba 0x37c02483c50422))) (q (q (w 0x247c2fe840f00c6 0x25642aa8c330b3a 0x37e48f8094801b 0xa64b380290db9) (w 0x1674006856301be 0x256c0228028801b 0xd7c33883468053 0x11fc22b8a770f5a)) (q (w 0x5e43e9875f1082 0x2394300890308a2 0x1e45a18253049a 0x16fc3c1851b054e) (w 0x87425d8955028e 0x6164b0860712ce 0x2d0a1f4c4650725 0x2e6428d88e504a6)))) (q (q (q (w 0x2fc1f489030282 0x257c0c289531c32 0x17f431e8653043a 0x258446180291bf6) (w 0x13b2014c95b008a 0x88439985e30bca 0xd6c28787770552 0x3c43df87c31aa2)) (q (w 0x11440a888730206 0x228c4728b9d0056 0x954128895f1206 0x37ec2fe86530496) (w 0x10844b0896312aa 0x254c3698a4f06e2 0x25620c2c87b07be 0x259c01481850dee))) (q (q (w 0x81a014c95b008a 0x1c1405585c5037a 0x11fc1a8830501a2 0x27941678769084a) (w 0x3134359837700ce 0x11441968b6908ae 0x51c36682270d5a 0x1de43b387c50fba)) (q (w 0x29745d4888b103a 0x2ae25d892f102a 0x94c055876b1205 0x2ea445188e50aa6) (w 0x20543b38a5d15c2 0x25540a3892f103a 0x25644b084bb12c6 0x93406940ab92b6))))) (q (q (q (q (w 0x19c048836b0aa6 0x79c6b583fb1146 0x1dc448184d1031e 0x2f2440881410ece) (w 0x180411985d51752 0x254c28f88e50bd6 0x16a44ac88c30156 0x1144b380290b46)) (q (w 0xa64b0891f12b6 0x240c47281070cd1 0x256434e8ab70dda 0x103c36c8a2112a6) (w 0x21ec22f858f07be 0x3426c80bf0842 0x1d52055c0290b3a 0x224c3914185836a))) (q (q (w 0xee449881490e4a 0x9e43d9873b155e 0x239422881071b86 0x92c12886071206) (w 0x25546f385fd12be 0x1b6431e86d30bd2 0x254c1b889610d9e 0x136405f80ab1c5e)) (q (w 0x2ae014859d001a 0x6744ac85550ae5 0x3468e85fd0156 0x31a006c0290b3a) (w 0x259c0718caf1aee 0xa600689650e3a 0x257c05f865b1d75 0x256448f8a49055e)))) (q (q (q (w 0x1b1c36a88770dd6 0x30dc1a589611616 0x165c2cf88c315a2 0x256c00689650052) (w 0x259438e8967008a 0x37c5b8400d801a 0x2fa006c00d12ba 0x2d1405f4029823a)) (q (w 0x31e27b89c08157 0x16ea06fc381017d 0x48c0dc411d8256 0x119419c412b8b4a) (w 0x6760a888808293 0x2fa0dcc437017d 0xa0405f41bd851a 0x9e61f280be8443))) (q (q (w 0x2fa140c3a3017d 0x280405f428d874e 0xabe1ec80be8553 0x2fa092c125017d) (w 0xeac05f42cf8752 0xd2e50380be865b 0x2fa093c127017d 0x44405f4115822a)) (q (w 0x46608c80be8223 0x2fa090c121017d 0x4b405f436b873a 0xe061f080be825b) (w 0x2fa143c287017d 0xf5c05f439d87aa 0xdf61be80be8747 0x2fa1bfc37f017d)))))) (q (q (q (q (q (w 0x10cc05f43a78862 0xa2614480be8753 0xfba147c28f017d 0xe2c14a43ab8716) (w 0xf561c58442852b 0x2fa1cdc39b017d 0x10ec05f43a18742 0xf6621c80be87af)) (q (w 0x2fa1f0cb1d017d 0x2c8c05f43338666 0xfa660e80be87cb 0x2fa1f7cbef017d) (w 0x2e3405f44259672 0xfce1f980be8863 0x2fa219cbed017d 0x117405f4415882a))) (q (q (w 0x10e640b80be886f 0x2fa21dcbf1017d 0x1ec405f444397e6 0x117e44480be88bb) (w 0x2fa23dc68d017d 0x1f8405f44d98eb6 0x11ae23580be89db 0x2fa28fccd1017d)) (q (w 0x1ebc05f45319ada 0x135626a80be8b77 0x2fa2decadd017d 0x22a405f436586ca) (w 0x17de56f80be8bd7 0x2fa300cdc7017d 0x1a1c05f465b9a6a 0x1a1e73080be8cd3)))) (q (q (q (w 0x2fa346c84b017d 0x300405f469d9dc2 0x1ace55080be8d5b 0x2fa365cb2b017d) (w 0xe2c3e746f79e3e 0x121624280be8dfb 0x311a38cca75017d 0xfd405f47298716)) (q (w 0x70e0e180be87eb 0x2fa003c007017d 0x2bcc05f46a18d42 0x1d264da80be8e73) (w 0x2fa3a7cb7d017d 0x2d5c05f45618ac2 0x184630880be8ea7 0x2fa2edc5db017d))) (q (q (w 0x1d7405f436186c2 0x1d6e70c80be8eab 0x2fa079c38b01e5 0xe2c471475d8ff6) (w 0xba617480be8ed3 0x29123baca79017d 0x18ac05f47798716 0x1e266a280be8c57)) (q (w 0x2fa1c5c38b14c1 0xb9405f463b8c76 0x107620e80be85cb 0x2fa047c08f017d) (w 0x134c05f44198832 0x10be21780be89a7 0x2fa2efc5df017d 0x7b405f4195832a))))) (q (q (q (q (w 0x2fe08e80be83db 0x10208ec59f018d 0x144431340418236 0x272a08dc6790d56) (w 0xb3a288c9bd0042 0x1c921d3c37f074e 0x24ca3c5c77b0366 0x85c19947a18b4a)) (q (w 0x1c7c4fd41ed83da 0x382a3d2c045042f 0x1ad466c47af848e 0xcb21dbcaaf076e) (w 0xd1a3d8c1210702 0x178470b4305860a 0x840e5434782a2 0x1ed60b3842e8397))) (q (q (w 0x2612252c4a511f5 0x1c3c4e947bb9c5e 0x19b428484110842 0x272c4ad87bb071a) (w 0x27442d4865d1392 0x1eee13c887a8cbb 0x27444a289d10cba 0x1ef66d289d08cbb)) (q (w 0x23c23e3c8451df1 0x272458b81070bde 0x17be36d89351a8e 0x1a965b5899f0d49) (w 0xdc41958a9b11e1 0x1a944c28e3f0d26 0x19dc5f483df0db2 0x5fc49a8d470ca6)))) (q (q (q (w 0x19744e386eb13a2 0x11cc33387b68657 0xc6e151831b0a82 0xf7c6d585ef1c7d) (w 0xcac4e4831b130a 0x27444e5817f0dd6 0x271c56087bd12b6 0x256c4e586490cba)) (q (w 0x3304263431b8f7a 0x274c6a387530dd6 0xc6c13c87bd126a 0x19744e3871f13a2) (w 0x6ba239c3eb0657 0x1141f544c78052 0x3ce0798b828a83 0x17be59284671309))) (q (q (w 0x155e2ac855702f5 0x1b120d0c4df0341 0xa3c31344df828e 0xa8c4f746678cf6) (w 0x1bae02289d08d4b 0x13e027806b08b5 0x17a035c2af0ea9 0x1af41948a5b0756)) (q (w 0x6f4167405f8d76 0xb3a194c1b9037b 0x40426843ab851e 0x1d4e1808ada88b7) (w 0xb9a3aac59d1381 0x13dc3aa42e7820e 0x1d56072856889ef 0x3b323dbc0e9059d))))))) (q (q (q (q (q (q (w 0x134445f80ff0eae 0xf5c387475795c2 0x175407d82d48f93 0x3ec5da42d58396) (w 0x1f3e5a38a808f9b 0x1f8672f87291199 0x2eaa3fdc3eb13a1 0x19b4519480387c6)) (q (w 0x20164e58641041a 0x2014130c0fb04c1 0x233c3fd8803136e 0xf5c02289c911e2) (w 0xfac3de48039496 0x27423dec0451006 0x22ba401c04505a6 0x1d84402c45b1e1a))) (q (q (w 0x1b3c3c6890f1d76 0x299402289b7092e 0x7d454085110346 0x1141f587bd1006) (w 0x1c2c60380cc8347 0x37bc51740cd829e 0x1b64066850b06d6 0x1144e88bab0b46)) (q (w 0xfe405a8510819b 0x341d680cd14ca 0x11432e40cd8346 0x2032066c541019a) (w 0x35bc24b86410f8e 0x20043ef8024829f 0x1c00640258fee 0x234479288ba8347)))) (q (q (q (w 0x7d60fc87090446 0x1c920fcc6410419 0x260a0a1c1390286 0x1c42eb420d988a) (w 0xe6c6a3407181fa 0x19642ee436b864a 0x3704006439b801a 0x144613b847e87f3)) (q (w 0x1506509849117b9 0x136a2eec1011b01 0xb84006405180a2 0xa26144800c8cbb) (w 0x1c2e08880df0519 0x22da3decce719b1 0x5944d847c78cb6 0x125c2dc415b82b6))) (q (q (w 0x2c7c40845b98c9e 0x323efc6e700f6 0xa8c58640838106 0x130e2d084c29003) (w 0x200e474850911e9 0x202641885090ff9 0x202e4c3850913a9 0x203e1398ac909c1)) (q (w 0x3208fc11f0f41 0xe8c21b42dd85ba 0x1b3c4e547a182ce 0xfcc15985e6902f) (w 0xdf422e849f0062 0x23f222ec287073a 0xacc199481f9356 0xe741be874d0796))))) (q (q (q (q (w 0x23541f489148e9b 0x26c04280ca9067 0x58c0ac83451216 0xdec3a68bd70796) (w 0x1944212862b0666 0xa4269871b1232 0xe8c39c889d0d66 0x3041be83ad07d2)) (q (w 0x26c0198d48868b 0xf94212883b0386 0x2ac1e583f502d2 0x11941be82af08d6) (w 0xbc405c82b88067 0x2e623284550432 0x17e02f8d25017d 0xd3c34b85b10ae1))) (q (q (w 0x1c8446d40bf8a26 0x1c2444c8a290066 0x8ec1178241068a 0x236a019c0c1043a) (w 0x9c0e4422f8e3a 0xabc36d87170c7a 0x235c1be80a911b6 0xabc5d5402788ca)) (q (w 0x9c466822f0393 0x31bc2698173119e 0xf4a013c03311a2 0x1194013869d1e02) (w 0x2262013c21d06fa 0x9c45e822b03ea 0x6e404f81f6804f 0x7de0b38bea83eb)))) (q (q (q (w 0x23e4479810b11e2 0x243a117c3a311de 0x245c486810b03ee 0x18f411782231222) (w 0x88417084d50e92 0x8741be82f106ce 0x2082085c08b0746 0x134c489890d0baa)) (q (w 0x242c22e868d0cd2 0xba41118833121e 0x10dc0ac81350f42 0xe8c01983e90216) (w 0x12920fbc0270182 0xd8414388f307ca 0xdb40618e1e845f 0x22e045883d09ea))) (q (q (w 0x22c0908669045d 0x10dc1e5815903ee 0xdf4085837b0f42 0xe8c1f480330182) (w 0x8b2045c02705d2 0x59c1e4874d094a 0x1ec40d283e50bce 0x48414386690112)) (q (w 0xe8c1f4821d06fa 0x218c115890a8187 0x564088842e8217 0xba41f480c30216) (w 0x8dc111889c8187 0xfa4060808b0186 0x2a448c408b804e 0x16942d4890f121a)))))) (q (q (q (q (q (w 0xae40328bc71c12 0xe8c1f486870dee 0x243400089188187 0x244c2d285a90c86) (w 0x243c485868d0cb6 0x30c0b3816302b2 0x88c4888833113a 0xfa4019821d046e)) (q (w 0x22c00680270746 0xf2c14d85028217 0x1a34154891306f6 0x58c0ac890f1216) (w 0x237c061813502ce 0x3041be89111066 0x26c2061c3a307d2 0x1f9437941f78f8e))) (q (q (w 0x5640b1801d1142 0x196c0ca88ac845b 0xe8c53381af045a 0x22bc32d882e832b) (w 0x1d6c0fb81950152 0x5640b181670746 0x9c0b38472832b 0x26ec1bd8d4e83ef)) (q (w 0x21d434682a9155e 0x131405482f7045a 0x169425283a306fa 0x102116c1670b52) (w 0x29443684ab04d6 0x270c4f7856113ce 0x7dc11689b1116e 0x64c0cc85a9094a)))) (q (q (q (w 0xfa406081950b4a 0x42c061822b001a 0x4d410e80330116 0x9c0ac816302ce) (w 0xf2c5c28d528083 0x7d4042837b17ae 0x22c441e80290136 0x58c0ac804111e6)) (q (w 0x8ac1d180c106fa 0x9c045810b0186 0x1292020c21d0066 0x4944798e090b52) (w 0x1945e381a50052 0x1a1c37b82b900b2 0xe8c045810b0082 0x9e10e8033004e))) (q (q (w 0x86434e80bb060d 0x1b5c46f8f0708ca 0x89c10e837d075a 0x7aa019c0270466) (w 0xcc78180419e4a 0x242a032c02706fa 0x1a8415b82a9022a 0x296c43783cf086e)) (q (w 0xcc032839d0d3a 0xce013822706fa 0x284000805f1371 0x27744ed89c703ba) (w 0x2ac476869d0172 0x244423281c70e86 0xcc47989391162 0x8f40bf821d06fa))))) (q (q (q (q (w 0x9c1198227047e 0x2ec22f80ca8067 0xf1c6b382b90a62 0x26c093816f06fa) (w 0xd0405f405f837e 0xdf41e582af024e 0xccc0de406588ca 0x44dc80650386)) (q (w 0xf2c15789dd03ba 0x119449c837d00be 0x5cc4e381bf024e 0xe743a6834a80bf) (w 0x24440df846500be 0x218a02fc8f31162 0xce400840659e1a 0x5a40328dbd0f5e))) (q (q (w 0x8cc019805f02de 0x5fc11e823f044e 0x104232821d004e 0x89c119803300be) (w 0x9c0bf823d047e 0x3c3446f4041843a 0xcc02f80410dae 0x8f411f82270466)) (q (w 0x9e10e802702fe 0xce053854d04cd 0x1c24488822711a1 0x17e0d089dc8083) (w 0x1965148b9711a1 0x22b2042c0290c55 0x22e45788b70152 0x29644c823f1161)))) (q (q (q (w 0x2ae11e824111a1 0x2e648c822711b5 0x2ee47d823311b5 0x245205fc67f0f91) (w 0x2442061c00d0c8e 0x1142c4890f175a 0xabc7228d47001a 0x182412e890c8197)) (q (w 0x1c84488410b81d2 0x1b2c2ed8ebe8327 0xf5c2f580bf0bee 0x5fc0c980e90216) (w 0x32c48c8045121e 0x42e3638914817f 0x3406180bf1181 0x32c48c810b004e))) (q (q (w 0xe1c17640bf9236 0xf8400382210c16 0x5b42ae843907e6 0xe743e8845d1216) (w 0x2404022890f017e 0x102a003c37d1236 0x12c4257855509de 0x2d44a040bf9bce)) (q (w 0x30e4178489001a 0x1222065c71d1049 0x379c085c9b104d2 0x2fc35189b08327) (w 0x2fe0c984b10912 0x190429987e909d5 0x168c3e58941001a 0x124438e894b0392))))))))) (q (q (q (q (q (q (q (q (w 0x209417d80c10ffa 0x2fc41784a3008a 0xb4c4a541938912 0x190425d8e990daa) (w 0x20c436880c3106e 0x2fc41780c10326 0x30e24484a30ffa 0x12ba0c9c2691361)) (q (w 0x11406540c38186 0x20bc06181171362 0x198425640c3817e 0x1ffc054894b0ca6) (w 0x122405f882f0186 0x339205fc0c30962 0x145405f883d1466 0x1c7c41e40c38966))) (q (q (w 0x1a7c0cac0bf0197 0x66641780c30912 0xbca0d0c0c10911 0x249c4218897055e) (w 0x20dc27580b50fd2 0x30c3fe84890922 0x26c2061c1a10332 0x11441280c30e36)) (q (w 0x30e0cc80bf107a 0x20f4022871b1049 0x218a0dec199017e 0x19c16d836d00f2) (w 0x19640d082651942 0x6f44a580c3001a 0x51c28d41bf8912 0x6840cc8e451062)))) (q (q (q (w 0x252c41b80c3001a 0x8fc0df8489037a 0x2fe0d080bf107a 0x2092061c71b1079) (w 0x2fc3298353032a 0x2fe085848f1942 0x11ba085c1cd1049 0x65611f84970996)) (q (w 0x6665d685891079 0x5ea0d0c6d1102d 0x114188417b8036 0x42e00c810a837b) (w 0x2920dfcba90395 0x15741a440a58156 0x7361d184188157 0x29b20eec76f0395))) (q (q (w 0x1ac3a741eb8866 0x7de367846083eb 0x1fa10cc5cd0559 0x1a6c0e5407f849e) (w 0x7b612281ec845b 0x11a117c5ed0395 0x2afc33140478c0e 0x3211dc37d075a)) (q (w 0x97636f824187ce 0x125c0e586410be1 0x99e32c800c84cb 0x32134c3670019) (w 0xa0c00642ad86d2 0x886110800c8507 0x32169c6570019 0xf7400642e18caa))))) (q (q (q (q (w 0xbce1b6800c85d3 0x3217bc3630019 0x21c00640898112 0x206040800c810f) (w 0x32143c2870019 0xe7400642fb87b6 0xb46168800c860f 0x32159c2b30019)) (q (w 0xa1400642b5856a 0xa2e145800c850b 0x32165c2cb0019 0xe0400642b7856e) (w 0xd061f1800c8623 0x3216cc2d90019 0xb7c00642d785ae 0x3616d800c85bf))) (q (q (w 0xa5215cc2bd0571 0xaf42854295857a 0x20940858094857b 0x276c1a2c71f05b7) (w 0xd2e38e82da8693 0xa24311434f9362 0x13ec6f3834886c3 0xd264d884f109ea)) (q (w 0xa521b1c71d1361 0xc7e30f8623063e 0xd221b3c5a104b9 0x2ac459b43498696) (w 0x2f021b4c6071812 0xe8c3ae436d84e2 0xb841b0438186fa 0x9041338d9e86c3)))) (q (q (q (w 0x26c416d80cb070f 0xc7c13c40cb8696 0x2a9c3fe8d470ca6 0x20bc41e87ff0b9a) (w 0xb6c2d085a90b4e 0x26c441b848f017e 0x28121cec0cb0696 0x1cec557872d0896)) (q (w 0x2e2c1c687b30ce2 0x20c418f84210ffa 0x2fc16d83df04f2 0xd2c4d88837091e) (w 0xd2c4d886df0196 0xe7430b438d873a 0x20f21e3c34b1362 0x173409a80e90bb2))) (q (q (w 0x2a9c132801d028a 0x36ec3ff84970b66 0x18f441b880907be 0xf1c13982db0842) (w 0xe3432987fd0196 0x7ca00ec34b1362 0x108400e831b0a12 0xe3432987fd078e)) (q (w 0x30441b80cb073a 0xb6c0bf834b1362 0x3065c9883c803b 0x32e00e813b1075) (w 0x64c0a2c653063d 0x2fc06587fd0692 0x98c31140cb891e 0x2fc17083490327)))))) (q (q (q (q (q (w 0x1ff20f9c0cb091e 0x1b1c41b42638c96 0x3c540f982630daa 0x1ff400e883b0202) (w 0xd1406041f383e6 0x26c406580c184ce 0x99c58040cb83e6 0x21920f9c0cb0ffe)) (q (w 0x5143fe827300fa 0x3a4187883d03e6 0x123c05f82db0f0a 0x1ffc2aa801d1076) (w 0x7ce1a780cb8196 0x3a8c61a86e51bb5 0x1fa440a8c3f0a46 0xd5c25d85b50c0e))) (q (q (w 0x1ff403e8533101e 0x1b6431e865304ce 0x1fe424088370d9a 0xb6c21081f3105e) (w 0x15e4074801d1076 0x98e16d8363017e 0x98e13185a3069d 0x98c187c3451079)) (q (w 0x20dc25d86ee84c7 0x1ffc21081f3105e 0xb6c00e883b04c6 0x201c292852c8637) (w 0x181c24b8ecb0976 0x351c3fe8641176a 0x20dc18d883105d2 0x98c3ff81010902)))) (q (q (q (w 0x7441d81f3105e 0xb6c05480c28637 0x98c3ff81f3105e 0x51409d87fc8187) (w 0x1ffc06189b10636 0x20ec24780bf04c6 0x2f7c49140c3803a 0x351c3fe849704ca)) (q (w 0x2d4418837d055e 0x7441d86cd0186 0x9920a2c8370976 0x16bc3fe8831028e) (w 0x2fc0a2826706c2 0x30c00e883b091e 0x30c1cd4145906e 0x20dc00e883b016a))) (q (q (w 0xabc5d5830e83e7 0x7cc41881450ffe 0x20ba0a2c9b10186 0x3064d881450182) (w 0x2fc1a486530325 0x51441789b1091e 0x20ec1578198817f 0x20bc06189b1003a)) (q (w 0x64e05f80c1028a 0x124264821102ed 0x20f42ce85550b1e 0x2fc06081930b12) (w 0x514417801d1076 0x218a0ccc0c31362 0x167410e823d1c52 0x2fc0608589107a))))) (q (q (q (q (w 0x514417801d1076 0x164a0f9c0c31362 0x248c25a859d026a 0x1b3c0cc87ff092e) (w 0x5144178589107a 0xa8c05f87fd0186 0x26c441b81931062 0xcfc060801d1076)) (q (w 0x20c4151807d03e6 0x2fc3fe86430326 0x7441d88370182 0x274a060c34b017f) (w 0x4d40a089c5081e 0x27ec4608c8701f6 0x32098c07d0262 0x1ba20a2c2ad050a))) (q (q (w 0x133c4114193929e 0x87412982cd11fa 0x22e443b817f0ef2 0x1b5443f876708b6) (w 0x31dc67188248333 0x33720f9c081010e 0x37f2108c5491ae6 0x1ad41ba806d0b02)) (q (w 0x207c1198dc3059a 0x1d9c0bf87791366 0x21d4557887f0e7e 0x98e0eb86c70daa) (w 0x1e445c8f250999 0x1b1c0bf8779059a 0x34c2a78210859b 0x9a404f805b03e6)))) (q (q (q (w 0x246c4ef817308aa 0xb3410e8227047e 0x253c4c9826311fa 0x116c45c856306f2) (w 0x1b1c36a887f0ece 0x8460dc82ce83e7 0x98e35e81270651 0x9a647d8537179d)) (q (w 0xb3615682f705d9 0x1e4403780510589 0x10840e840518fd2 0xb4468880c083a3) (w 0xb4617d80890106 0xb6e2ea84971a55 0x189a187c59d0881 0x24ea18dc6790946))) (q (q (w 0x19142518e230812 0x22dc17986aa863f 0xe5c3dc876509a2 0x3a42a688db0842) (w 0x3894194c70713f6 0x9ac1448a7f0d72 0x27bc324831b0cf2 0x13cc277863d063e)) (q (w 0xc7e2d185a50946 0x13742e4850d0049 0x1fb4213802583ce 0x1d8c4fd876d142a) (w 0x63c54987610ebe 0x17a427f80e90742 0x1f425d89af13e6 0x28543f68024867f))))))) (q (q (q (q (q (q (w 0x1d843af87630eda 0x141a012c4bb031e 0xb1448c81350536 0x1d9c3cc8183031a) (w 0x1ccc3f182970fe2 0x109c01280f701d6 0x156424689fb0086 0xcfc3cb85770e0e)) (q (w 0x13fc135829506fa 0xc7c30685630bd2 0x12ec4d7894b13e6 0x236c05a899100fa) (w 0x388c4e889ef0b4a 0x92075c5a30946 0x1c1c07489fb084e 0x3ac3128c211c4a))) (q (q (w 0x28405180bb11f6 0x13fc04e85190122 0xc7c30685630bd2 0x27444f789af13e6) (w 0x236c03e84a31c46 0x153c06285a30b4a 0x308464440258cf2 0x1ba4053831d04ae)) (q (w 0x153433c85190bfe 0x252c05a8991004a 0x27444f785a511b6 0x962d184a31c46) (w 0x389413583290511 0xb8453f86270d72 0x169427984ef0cf2 0x9601285a30946)))) (q (q (q (w 0x146418e80370529 0xde2a686790c4a 0x3a0c0d681630181 0x27604180c08123) (w 0x6a469b810f0181 0x29e5f08167035a 0xe62062c2d306cd 0x3ae31686290c5e)) (q (w 0x2b9207bcc5713a9 0x194c4ee410f8d12 0x95e24b85b282c7 0x73e4ee8ab9039d) (w 0x2e6a18ec26704b9 0x1ef4502431f8952 0xcfe25483ee8653 0xcb2048ce8f0121))) (q (q (w 0x6ba1a2c121050e 0xcf416e43498112 0xb4c36d433d8cba 0x77611181dc8697) (w 0xf441e7831305bd 0xf4415982ec8447 0xb7e331837b0706 0x99c189c2ad0cb9)) (q (w 0xe1415b80be869f 0xfe205fca5b14b2 0x373c59b43578482 0x27541c786070c82) (w 0x884142842106e2 0x1a64086436184d6 0x14455787ef06c7 0x174442088471086))))) (q (q (q (q (w 0x25ac24b810901ea 0x26e458b81cb154e 0x9cc0fe89871b76 0x1924366817f13b2) (w 0xd9e4eb860706ae 0x175409a808511e5 0x277c4dc8aa704ca 0x275c49c806b1b76)) (q (w 0x2161b3827906ae 0x2ed476a85d50471 0x19240e58aa704ca 0x21344218a5d0c0e) (w 0x16144dc43838412 0xd9c04289870706 0x2161ab89d7133a 0x27543698163088d))) (q (q (w 0x3ce43824163810a 0x7fc310852b0cda 0x2144358860515fe 0x1f0419480d51116) (w 0x2a9413b826b0f7e 0xa8c0e8842b15b6 0xd9e0e5842106e2 0x341c57f88d903fd)) (q (w 0x1ecc39d8a15155e 0x194c1b341ff86e2 0x534430873103fe 0x162c44085ab07ee) (w 0x19244ec899d06e2 0x351a0ffc9d70976 0x58c4dc81ff04f2 0x58e04289d506ae)))) (q (q (q (w 0x1b341528d5b01ad 0x261a0ffc4bb0c92 0x2144ea81631b32 0x58e14485bc810b) (w 0xdca1abc28b05b9 0x21402f43678836 0x20467b405f8af6 0x88e11182dc810b)) (q (w 0xdce1e5899f05b1 0x252107c52f041d 0xe0e38e89df1272 0x42a1c6c693165d) (w 0x1972085c00f002a 0xad402c82ed0442 0xe0e3908382856b 0x4400b801b0181))) (q (q (w 0x1bd408580948023 0xd4c12d8258802f 0x101c35c82cd0c3e 0x1bd40858a6f1a52) (w 0x247200dc2e10cee 0x1ed204ac07b06ba 0xfc14a41cd839a 0x298c6798224807f)) (q (w 0x38c71185550882 0x288c24542258b2e 0x4762cf811d0bf2 0x246c2e9813103e5) (w 0x3c3447e821d0332 0x134445c8f251b5a 0x21fc3b3873f0ef2 0x237436383830daa)))))) (q (q (q (q (q (w 0x1aaa098c71d002e 0x666170867b055a 0x33f4201836f0f6d 0x304c4c9891b0646) (w 0x8740cc86e9171e 0x1c7408583830bfe 0x7ce144801705c2 0x156c03c823d0375)) (q (w 0x15342a98cdd1172 0xdf410841bb8a76 0xd0c4c9826b0326 0x23f479288b9012a) (w 0x7cc46080e901f6 0x21fc3cc87c50e3a 0x17fc10e86c70daa 0x22e204ac383002e))) (q (q (w 0x1f343ab88fd1e4a 0x5c38e89b30706 0x2abc52e887f0ece 0x2cdc0fc830b10ea) (w 0x1b5443b88430c0e 0x253442e41938d8e 0x64c46084f903aa 0x7e459b80470616)) (q (w 0x87404a89e90c0e 0x1c744d983830bfe 0x210c43f8767002e 0x1fbc43a8aaf10ee) (w 0x11e36386d510fa 0x1b5402385470375 0x1b1c08e88dd0262 0x1c7451b89f10c7e)))) (q (q (q (w 0x35ea023c0170706 0x1c741bc409580c6 0x252023c017008e 0x165c08ec5551446) (w 0x64e1c180470263 0x153426b85571ab9 0x169451185f90a76 0x1fbc25d80470706)) (q (w 0x127431f86d510fa 0x1c744f8819307d6 0x1f8c25041bb802e 0xc34275804f07da) (w 0xe0c2ff8199043a 0x1372027c60d0976 0x13c29d8553177e 0x1d9c3f789930dd2))) (q (q (w 0x1b5443f887d087e 0x127402385630706 0xfac25d89b30216 0x5c38e89f10326) (w 0x127421f86d4809f 0x1c744f8819307d6 0x50464341d5802e 0x30846de8a6283e7)) (q (w 0x8460a484651912 0x1e40cc85531171 0x9c48d81f300fa 0x1ba4147867b0422) (w 0x42c24e80470706 0x5c38e819307d6 0xcc448d4047809e 0x14944758e390d12))))) (q (q (q (q (w 0x21fc43a8767155e 0x11c4f486d50c0e 0x26cc0c9849d07d6 0x5c0ea899313e2) (w 0x1c7431f85350e3a 0x64c1f581bb002e 0xc6018808c808f 0x13e4e2856f11b9)) (q (w 0x3082046c6ff03f1 0x42e3428291094e 0x64e4f880b51325 0x420ddc2b505b1) (w 0x128c01b41d58a8e 0x22406140378d72 0x8841f041f38106 0x564088862a84b3))) (q (q (w 0xadc0ba841c8223 0xf6412c425b860e 0x17c4e34259860e 0xad611087488523) (w 0x1c5c35d85870c71 0x199c5c7430b8e2a 0x224060430d85c2 0xe9c17b81bb0cba)) (q (w 0x1c2c17080290e92 0x22720ddc2890622 0x4217bc253048e 0x167c6c443319aee) (w 0x36f419c80108707 0x2f605e8010873b 0x46c00885471611 0x31021d0c2e10512)))) (q (q (q (w 0x5406043c78de2 0x70a007c019001e 0xeca00ac311056a 0x227a00cc449199a) (w 0x297417342b58cf6 0xc4e110831285cf 0x73600781cd1c11 0xb5a1d9c251098d)) (q (w 0x23421ebc3c9133e 0x39444243d98522 0xeae0dc83aa87b7 0x13020f6c1c503d9) (w 0x264a1edc45307b6 0x1bc05b43dd9932 0x32bc071833080df 0x2b4434983f287c7))) (q (q (w 0x1e476c43e594de 0x7bc0e080c287cf 0x36a40508081010e 0x1842ca408185e6) (w 0x4c0e940619d5e 0x48c00e40138436 0x166c0928572803b 0xc5c47940c38aaa)) (q (w 0x2f40684123883e 0x4205ec2451b52 0x2f66d480bd0a96 0x1bc26e40d185e6) (w 0x914068406f89ae 0x9ac1708ef681a3 0x30c41cb89e70922 0x70654681011d96)))))))) (q (q (q (q (q (q (w 0x85a0e9c2e90db5 0xba41a541ef802e 0xc5e25c87f68437 0x31340c784d713ca) (w 0xfe21f4c7610fd2 0x190475e43eb85d2 0x11e44f48c290c0e 0x12e433a86810d56)) (q (w 0x215c35c80110a7a 0x36f438a833914e6 0x26cc224844f079a 0xce617f89f113ee) (w 0x19d429e84b91d79 0x1adc61c88590fee 0x26cc4f48c290c0e 0x189a1e6c37113ee))) (q (q (w 0xab433d828503b2 0xf3419c8a1a83b3 0x104c0ec89e90c82 0x1b3c11f82670822) (w 0xab417f89c513e2 0xf9c39885108673 0x1f54683818f00e6 0x2a3409c873b0eca)) (q (w 0x284c6c087b30f72 0x246c5c782ff0672 0xdc436781f70f1a 0x40411f83eb041a) (w 0x170c4f889f71366 0x99c58089c50b96 0x171c46e4339801e 0x1c7c13383390a2e)))) (q (q (q (w 0x225a19cc01703de 0x209a1e6c273092a 0x1c5432f86bb00c2 0x18623281731b7a) (w 0x29e2d083df014d 0x5ce38f801713e1 0x2712053c167014d 0x59e0078a0b002e)) (q (w 0x1ae41a9803f0c3d 0x59c0f7403f9a52 0x19dc01f41678e3e 0x32e430c403f8ca6) (w 0x137425c87a914e6 0x1fb427383af0be6 0x1d843b18a8d0f2a 0x8fc324807d031e))) (q (q (w 0x26cc4fb877911ba 0xf9e2e585c3002e 0x315a1f6c6430b9d 0xfd61f383ef8b42) (w 0x17cc26b80e5062d 0x211c42187ef00a2 0x924614889707da 0x190c13989f702fe)) (q (w 0xfd42e185cb13d2 0x5cc0b383e7002e 0x39619c871f03de 0x1b6201dc03b13ad) (w 0x3c505416785a6 0xc3c27b833085a7 0xc5e4dc830f8b3a 0x1e32198c0e505a6))))) (q (q (q (q (w 0x19ec08743398d9e 0x188c31386330d72 0x124435786b51d46 0x2a346188aaf0722) (w 0x9b413887610ebe 0x1042eb818f04d6 0x194c6a382bd00c2 0x4ec03e864913aa)) (q (w 0x26744ec85050842 0x3c46886fd13ae 0x32c09a8ce2821f 0x3403380870316) (w 0x23444eb805b06c2 0x1bf40e887b90eca 0x91404f80850576 0x2164c382ad04ce))) (q (q (w 0x1d94042845b1161 0x1844c381d10f72 0x234437e8b8f1ad6 0xa6c31a4085801e) (w 0x19c09a85210446 0x62426882190a3a 0x1d8442683e9031e 0x181c7658641092e)) (q (w 0x261c1748d4713aa 0x21448880410672 0x17442e2810f04ce 0x275c4ce89d90a0a) (w 0xcc400b88d10dfa 0x315c405408581ca 0x275c2108243014e 0x2bbc07b40878b42)))) (q (q (q (w 0x261c36782a31702 0x275c04389110cfa 0x168418e40878b42 0x5c2828085010e) (w 0x1412042c30f01ca 0x360c0794087802e 0xc5c2aa8599131e 0x23cc2ea8086814f)) (q (w 0x3940538087861e 0xf3407b40a7810a 0x124409189d70b42 0xe7c4c780e9039e) (w 0x29c043830f1372 0x270a042c0e5010a 0x39404289dd0262 0x29e79288b6810f))) (q (q (w 0x1ebc00840f388b6 0xf1c087c2470852 0x39404289dd0247 0x1ba4019839c8317) (w 0x11fc4c884910892 0x27ec2108afd1d76 0x4ec1ae89e71492 0x1d943ed8761151a)) (q (w 0x3c79288b708b6 0x124417088c8839f 0x175c75d89e704d6 0x1ba44fd84211d96) (w 0x27bc19c89910676 0x82c22d8761039e 0x236c0808f25116e 0x62c48c80b9001e)))))) (q (q (q (q (q (w 0x21407289dd010e 0x21407289dd0706 0x279c54682e6810f 0x328c09d89fb0ec2) (w 0x27742cb89c30baa 0x236c07c80bb01ca 0x62e042808711f6 0x35dc07184410021)) (q (w 0x175408e89c281c7 0x62c071c0e313f6 0x3944ee808711f6 0x38c47d411d810a) (w 0x21407289dd010e 0x4dc44a872281c7 0x22dc0398f0d1232 0x1d844d5845b031e))) (q (q (w 0x270c2ea89fb0382 0x26bc08e80e30b2e 0x236c07c80bb083e 0x3944ee808711f6) (w 0x31c0084087810a 0x38e2fc8a230a9a 0x2774043811d8b3e 0x260a042c0e5010a)) (q (w 0x21e4de89bb08e2 0x206a072c539031d 0x2ec209bc89700fa 0x62e24b86411d96) (w 0x56a06ec0dd1199 0x8142fa41c18112 0x313c48c40c98192 0x81600b89fa839f)))) (q (q (q (w 0x1cd210cc1ef13b9 0x78c0f38271036e 0x2a3442d876d0bae 0x6de07c818f0ec2) (w 0x90e39387611945 0x3c17642e79386 0xc5e007833285db 0xfca198c00f06f5)) (q (w 0x3c1fd4333801e 0xdee0078c1286c3 0x19921cfc00f0829 0x3c23d43c7801e) (w 0xf9e00784d8879b 0xd921f4c00f09d9 0x3c19b4365801e 0xfb600786ac866f))) (q (q (w 0x1d220e1c00f0385 0x3c0fa43f3801e 0x1ae007806a83eb 0x267a191c00f0645) (w 0x3c37443f5801e 0x1fe007807e87f7 0x47a201c00f171d 0x3c370411f801e)) (q (w 0x6ee00781ba8817 0x5219dc00f0675 0x3c1eb4015801e 0xb3600782cc87af) (w 0xdca186c00f0619 0x3c16f4373801e 0x7b600781ec85bf 0xb1a007c00f07c9))))) (q (q (q (q (w 0x89400d43e59d46 0x4c410c42258432 0x264419c89188827 0x7641fd840313de) (w 0x8941ea84131386 0x323a112c8db05c2 0x1d2c4f780970c82 0x370c0f3837513ca)) (q (w 0x1dc4422807300f2 0x20444068c2d0e7e 0x3e44d78c1b092e 0x270a04bc41f11b6) (w 0x8944f380970826 0x25e04288fb0176 0x404393876101e5 0x86404284131386))) (q (q (w 0xb9a04bc09711b6 0x23ec05d80f90262 0x236c04b8219010a 0xb9c11e80a681e7) (w 0x3cc20989c30202 0x236c10c8085012e 0x3ce08981f2812f 0x25c0f7811d13b9)) (q (w 0x47629e8682812f 0x150c03d80c908fd 0x157403f40c986ba 0x1bf46b7407f8b1e) (w 0x8cc17e41e79372 0x18744c141ef8202 0x26242c889d4844b 0x10442a0862685cf)))) (q (w 0x4040ec867b050a 0x278409d89bc8827 0x3a8c3ca8b78882b 0x160c24d83030ec6) (w 0x4dc2eb8ca9031e 0x26e209bc07d04e6 0x2622181c9d50276 0x13b8276)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,1044961022799544357),(2,1491011),(3,6752219967892031258649),(4,7895661374394757095449),(6,8560081975006121230376),(7,16980418612),(8,14631420108),(9,539799287967762448274496274567),(10,6420183096313606733864),(11,253),(12,124825428261896388948254775),(13,1139536614907346984),(14,959350843269857414),(16,16979255381),(18,8449622214986440482936),(19,12281348129),(20,86321931657268),(21,1396163716932083743),(23,6510272597),(24,684629066641383558),(25,1013422629254963357),(27,75868544803030767591923753),(28,14228693133),(29,139098757840992),(30,8560320698774942154901),(31,9335174023509872910377),(32,123155906756641),(34,2072663),(35,121),(36,136904298913982),(37,30528586948984429892411423),(38,1116971880478416921),(39,76170739305865941770215465),(40,15348159481073740578823),(41,128450951049373550557331463),(45,7342596869989313257617),(47,123155570753623),(48,14429905055),(49,118761685926023),(50,123155772538913),(53,139104932519988),(55,54500498020118270004728277602044026898),(56,18135842833758628912242693),(59,31433842382079911780335633),(63,65289927066290934745563281),(64,507603779006562259830355435560),(65,84121834545192),(66,118205553811509),(67,68916593957222431639117865),(68,84121834528808),(69,9150598488138068394000),(70,13134644787066249650261),(71,138548733771828),(72,65289853400928323191906440),(73,8458074321168365905515481684746257),(74,118761685926094),(75,136353871233077),(76,3726625131399791976468),(78,689131016531509288),(82,123155504037921),(83,1117016413183082512),(84,123703179010133),(85,118211325911187),(87,389300641935207681905832873525591345864708),(90,463918594066292761),(91,32039855016569794759639046),(92,1116979579208007713),(93,1116978479696379937),(94,65892951143574597874622600),(95,55617339926758732715720744),(96,9798992004),(97,118211795427380),(98,1121522215726293032),(99,14698610903),(100,58492522859078168159146846157692723217),(101,9187446902900583858229),(102,1139536065151549495),(103,7637744768021773295756),(104,8043496574799511093288),(106,103669226418631032005124134),(107,1540295949585473543),(108,12101532540046865457160),(109,7181353014),(110,7822122132365992763416),(111,12013690932),(112,909375),(113,15101264087),(114,30528513130470291399671816),(115,8080498149338322731155),(117,886422498856947903665248460839),(121,7859002108066067292200),(123,1121519467013898336),(133,1130529414310109317),(134,20771337599837721755763337266649415684),(135,123709689159837),(136,828762947018973236),(138,86321663205428),(139,136904567431381),(140,117107988783156),(141,1044961021390094500),(142,12101532543346071429188),(143,1013427026496037017),(144,84122639835188),(145,123709487833245),(146,117108257234996),(147,86321663090740),(149,1013427027905290373),(150,117107988668468),(151,26296424243129542303227924),(152,15101255893),(153,138551150108828),(155,17614380569795090994642071130776739860),(157,68915486715712351932588057),(161,14351864157159685283844),(162,8560320669634796781608),(164,14698340511),(167,3800484193329771479060),(170,1477237858758156356),(171,9150301217023463555192),(173,9150553418602596302968),(175,68010047175525681025196180),(177,8449437548705657290792),(179,136904567357480),(181,9150553421901131186296),(185,835681),(188,1860034479557894166),(189,119860929085644),(190,3837107434709196111889),(192,3468379729264298418201),(193,1261055727171264537),(194,1022575346974888866813080494109),(195,227806659411078104409348145160),(197,31133566480229542926688264),(201,9297978736457355173913),(202,3726679198785985519638),(204,125908041441320),(206,3800421122591674408991),(207,4612068861781056102408),(208,14362271799),(209,1031427681042202664),(219,79327021365469935418116363277563995498527570048188424),(220,103915459944500),(221,1031410636598706216),(222,2072790),(223,1531271707766267929),(224,74961333605192469249458216),(225,783720903834050612),(227,824256599485046934),(228,1121520016569065524),(229,8322211925),(230,1013428125940523060),(231,5030428807029197617490431284813844),(232,1387177408398270484),(233,136904768413736),(234,123709689569484),(236,8560320691076750221352),(237,107606942294677604379828265),(238,3800421139084550070301),(239,402911604467305548626650698080924291088388),(240,1261037034668236817),(242,12101532534548031938567),(243,841866934382061096093178626101),(244,837758051981418645),(245,102767844941436704781172788),(246,8080390062947131596852),(247,3394583744669888487432),(248,9187505487084369928276),(249,689131016530862120),(250,1139547610291847220),(251,3800277004653611393031),(252,1603340847884836949),(254,3800484190578979282985),(255,3800470679779157467143),(258,16644014200),(260,13208332683068834242601),(261,1116971880478351369),(262,9298113876332685008950),(263,129756265242800),(264,8707894644215846830239),(267,138555109081185),(268,16644833400),(269,136904567087144),(271,87421711753363),(272,95118829191208),(273,70124486763717618589302824),(274,1121512865716142134),(278,3210116305033109938201),(279,32039744336095455958442015),(284,215421516141055859897210675204),(285,828762948294066228),(288,136901614051368),(289,3394583738073020047380),(292,548888),(299,4612140928722553610269),(300,1139511322648936488),(301,968374534258720808),(302,1121523865060843560),(303,262463237633895815541051154436),(304,1607840598012960793),(305,1130498624762978356),(306,463926292795531286),(307,16712015912),(308,386601978054487695099226113023435073650719),(315,1819512527802261548),(316,136901614051380),(317,10773132750418941878276),(318,232759024658444847513057091609),(319,116561924366471),(320,846777896962129972),(321,95118829854760),(322,125905692565544),(323,90718635196456),(324,125905154768936),(325,125905155432488),(326,828760198978109492),(327,125905692565556),(328,123159664861280),(329,12101951378110745485337),(330,774709854475821097),(331,812186592599971418775486529540),(332,1008859096780447783),(340,828757449729155124),(341,262460819745340580137078677510),(342,11879686184),(343,136901614297140),(344,1134975279509610535),(345,100617059360808),(346,70126147101309533907353732),(347,100616522227752),(348,95668719894569),(349,100067236438150),(350,833265996822650921),(352,1949923),(356,31133049971380634846961686),(357,91820295004200),(358,12483698728),(359,846774597487591476),(360,8597006981203166830632),(361,16711868629),(362,391859900516638745),(363,6789194543930004275240),(364,8560118009300832780328),(365,309517654655852341339720228884),(366,8560118003803140194344),(367,828762948294066216),(368,15638241320),(370,1013430326977044532),(371,75264044954666316916850742),(372,136901614297128),(373,35667259745789626152296489),(374,12483674284),(375,936861435589664925),(377,11879456808),(379,1013398437380734992),(380,25691961310803129731907613),(381,101717107744808),(382,3394583733124747919368),(385,68917036814194785955160089),(386,13134550210374361554989),(387,101717106917416),(388,3726481016211514793992),(389,14497276094),(390,1031432077478101032),(391,16711950551),(392,101715093651496),(393,8560118007649551155240),(395,103915527053364),(396,1135034664748851407),(397,1044961021927202980),(398,136903694426152),(399,8449581681490282053765),(400,12214788183),(401,127557309030589),(402,1139547610292060348),(404,257522661627091298389806456873),(405,117658012811350),(406,846777896022474804),(407,16643973207),(408,12819292332),(409,139100905914420),(411,5866771765253798805652),(412,3800412115392620912665),(413,16980041885),(414,70124486759212918510764072),(415,8449577176787116400692),(416,136901613223976),(417,1333122667058069521),(418,6936804518167793008680),(419,31133566534276586880155679),(420,65288783381669163501133864),(421,136904567095336),(422,96218006151318),(423,9187307306157555646504),(425,1139538264443338916),(427,70126146975187851136770088),(428,14362312790),(432,11678351519),(433,17979630097843954299642039335984448344812415767741499304886276),(434,797224555756265524),(435,1387177408666705940),(436,31435871794170939534786596),(437,9335174023512558182452),(438,3991994021428548795075370103158827757202645029),(441,574461306762619314506298589224),(444,138552828133500),(445,1556652),(446,12282388532),(447,12550823988),(448,959370087005102132),(449,123709487816857),(451,136904298405928),(452,711652309847171095),(453,68008017889508501714354197),(454,1794223),(457,128108205899966),(460,7261573110636117258350912783269958),(461,16710533160),(462,1671358),(463,1139514621923090484),(464,8449622215533712015400),(465,101717107744820),(466,31133049971388881184170004),(467,842263300809064500),(468,139100906020916),(469,8449410521610939695156),(471,1387137825308483604),(472,37780887443024900887027720),(473,68010047175511386971242548),(474,1396149973036613654),(475,68627683121558699099494753616242483238),(477,11474370266437979136041),(478,6715317451105015078933),(479,1261030437329993745),(480,123709488275654),(481,1121520016568869021),(483,139102718173332),(486,16979845172),(490,138551149953077),(491,472950223541218124266982146088),(492,123159664394264),(493,419245490041708580560566654965516429475844),(494,1135012117779759134),(496,846777897297674292),(497,16980386008),(498,3300654586388159899672982579552849538878341124),(499,103914520420404),(500,7859141735599918260276),(501,16711606312),(502,76473819184913245789143092),(503,136904567349401),(504,28320028682343657189770624113516424199377566875652),(505,6789185535630768283700),(506,12819341489),(507,14647106643980540108804),(508,16711614504),(509,1499308),(510,32039855025580842439712786),(511,123709488275616),(513,1409183),(516,16980295782),(517,16979845277),(518,123155503882264),(519,123709488275606),(521,38552257074500662640020803708720054297),(522,8412670116811208204313),(526,828762947891413044),(529,74957828426515460569350152),(530,828760199582089268),(532,15101190304),(536,76169374120717993496444980),(538,232759023736076107085114449942),(541,1022420481855488052),(545,1022418281489924148),(555,1261055726500126740),(556,29961965646353279914391517415375372036078223695893),(557,1261054628464893969),(563,963857185367072791),(564,8707709976289488240677),(565,1121500773101920308),(566,1130504672009945140),(569,14362550358),(571,824256599485046807),(578,139100234694708),(591,846777896961876020),(594,9150598488138068492316),(598,116561924366468),(600,125358554259588),(607,855785096552194183),(609,136903627317395),(612,136904298913952),(617,138546787024920),(618,7859141735599247138868),(623,26296350433634148407255060),(624,10920927384338698674184),(625,139103590383803),(626,123157517148214),(628,2029313002488157380616),(629,12101528030948404568089),(638,103064763508823717417771046),(640,136904567357624),(642,138555176222816),(644,3800484175735572308009),(647,15385147562957692182545),(649,120410818732189),(653,3800421109945612812296),(655,968375087236636724),(658,8376892688969767052951997208797193),(659,136903627317300),(660,31435023104301719850483720),(664,8449437545957482864692),(665,1032507282617047744532183425065),(667,9150287705672744869909),(674,68914527485019968474677273),(683,117112150016204),(687,154488296628246),(688,74961850249135622187843636),(698,1130522268021588116),(706,136903493099572),(708,8412152194057900466201),(727,136904768413748),(730,31133566489221897969254408),(731,1603336999258103813),(732,3726679202636423831569),(733,689132665597231156),(735,3837386685925652897799),(745,1387155418165714973),(747,18135842811238431282331656),(750,25691887514817985297719318),(751,959370085729984564),(759,963870386418819095),(765,6004316231099598000573751083728900),(768,65289927187891973176582196),(769,562996686222671901),(773,1868003),(775,31434358976484018573541393),(776,139102516600884),(777,8376927352196233098610075601387524),(778,238710573406298120),(779,136903694426164),(781,136903627808918),(782,1121512867729973332),(789,828762946817654836),(797,8449568153646620778548),(806,1071984268555976849),(814,8560118009300698333224),(819,1044961020786090036),(821,963856090553565245),(825,1639370194458083372),(830,136903627563161),(838,1031424930250530868),(839,130856380965012),(842,1261038134314082312),(844,886464204399440708808225710148),(850,1116958681976872999),(851,18740379517028690206834696),(859,3726481021159518445573),(863,138552828133473),(866,18135916674775919785852948),(868,391859900516835353),(883,1531271707766267924),(885,139104865665144),(886,136904298438809),(891,824250001542791220),(892,3209972179399069605907),(893,14698561690),(894,8264825944947502260245),(901,828752501658509364),(902,123709353615513),(908,104465618534452),(914,1751936540138848260),(915,229254349103124),(916,702645110458195989),(917,1787965337157812228),(919,124824173590529663033212935),(920,1823994134176776196),(921,1842008532686258180),(923,123709554925713),(925,3383607),(926,1751958533056086060),(927,3547445),(928,126941269622481847775969294),(930,725163659088871452),(931,229254349103172),(936,3481873),(937,11363464595622852960301),(938,119998431797099967476572166),(940,1261083213888143380),(941,136903694671924),(946,3514649),(947,3547417),(948,76168673036345256067563573),(949,123709018071197),(952,3547421),(953,3383583),(954,959370087072161844),(955,3514655),(958,3252517),(960,1010196854899861889354893475906),(961,31435871731111196889497625),(963,702617622667501589),(964,1044961022799355956),(965,88556251396616849887117316),(969,3449129),(970,3481897),(972,3547433),(973,126035017979635242799349786),(974,1783483730447679532),(975,14352044320389790793794),(977,30528587061574419771236372),(978,136347495702615),(979,139104865411192),(983,123708816744605),(989,136904298405940),(990,93997819861729392307134505),(994,3547447),(999,76473708689113429878972536),(1006,3547457),(1007,2109586026038054119168770050261009),(1008,954848893110493205),(1013,2695489),(1014,3481929),(1015,3514697),(1017,136347764326487),(1018,562996686356914205),(1021,16644751446),(1024,257522660963008507887502041096),(1025,564555669794773925729354981404),(1026,693314431973088860007731470361),(1031,30527590793275403088855048),(1033,74961702823801818335027241),(1043,1130507972356915350),(1044,15033409638),(1045,125359358976100),(1046,136904834859108),(1050,3800421126440300650518),(1055,14499438108649850052614),(1057,3416421),(1058,3481957),(1063,3449191),(1064,3481959),(1076,139102919524565),(1077,1121522216464916676),(1081,3209981195945246973981),(1088,3800421122591674408982),(1089,126034354072493372836585513),(1091,51177427936563469212387987541813526534),(1093,3416445),(1094,1117012568181407864),(1095,10920936392636995239961),(1096,267426484283635801780595662853),(1109,9150409303414520447096),(1125,1396163716932059167),(1141,1612349146651205719),(1151,136904567349461),(1169,292184982837762413826834481177),(1179,1860043276791889942),(1183,31133566403654604560826376),(1185,1031443076219510932),(1186,136904567431321),(1187,13208364209366676987945),(1188,99137525667173525673771049),(1190,229253879308365),(1209,197369115934805),(1215,89770712068139015456874534),(1216,136355080077353),(1236,3579051193654126551065),(1240,1116972980930379896),(1270,31133566412661804285370376),(1278,188023401332823),(1282,11437445230550093045801),(1284,6383316631413488566420),(1287,3800466176179530096665),(1290,3383639),(1291,2810185),(1292,18740379517029239962648584),(1294,113260906021007),(1296,1949907),(1297,15101264079),(1298,65892360838755939798630540),(1304,31133566412661803815411720),(1311,123159664631894),(1316,2072805),(1321,1139534965237276850),(1322,1012738319093439244299231444996),(1325,828762948696793238),(1326,3416405),(1327,2150158272886700134584116373004294),(1329,1031444175731146949),(1333,9187509996181689893016),(1336,118761551200403),(1337,262470492037476332793191841836),(1339,14942159953224739758086),(1341,124825944802264998271033414),(1344,1139547059529613432),(1345,13208364209916567371863),(1346,136354475253880),(1350,3416373),(1354,2793781),(1356,842261101920100502),(1363,3800484193329906098217),(1367,3383655),(1371,1013428677374107801),(1377,9187433413538822389784),(1378,1121498015665127448),(1379,138552692973652),(1385,83572547723273),(1389,1387141674270367780),(1392,153933305790481),(1393,9150598489233888837662),(1396,15237573619715274137655),(1397,12101532542246559785030),(1398,3514711),(1399,11474338740137988890665),(1404,13134536697924198768681),(1405,138548666441752),(1406,11363757346091440709657),(1408,136904768676053),(1409,3468379737511575330847),(1415,1950076232515354632),(1416,186923755470933),(1419,454910295165706260),(1435,13134550210374361849892),(1448,137454256013490),(1449,9187523506980572004504),(1453,120411020517526),(1455,31435281358738545006813192),(1458,31435023095294520595759112),(1459,1261089811427696662),(1460,1396163716931960863),(1465,138550679707702),(1469,1126024165952250003),(1472,11437512780696078565407),(1481,136904768757975),(1484,3800421121490753363990),(1488,10920940892388331929625),(1489,32702415023542671729326757736682542253991788879876),(1493,136904298897592),(1494,136904298913976),(1495,2150128559605231334346751075393563),(1498,186923755413524),(1499,9150553435095270719608),(1500,292185285143130405015839358998),(1505,32644834507279762436161544),(1506,2535563671855448907461402672087084),(1508,3800443658184345960468),(1514,123709555335328),(1520,7969822190145161576581),(1532,108203214782563847118708774),(1540,1612345298226176038),(1544,1135007172124975158),(1546,138548934918205),(1549,12544240884268098887705),(1552,1130533264211607716),(1553,101167351980185),(1556,1135032458745126981),(1557,27808430103891370167156756),(1558,27808430103891370167140360),(1560,229253879201812),(1561,136903627808952),(1562,2150190453584585897409895756611588),(1564,14647012062339038109700),(1566,257510268735388608101024530440),(1572,11437512784544503373843),(1575,27808430045344575414018068),(1578,123709554942109),(1579,16711983320),(1580,1540287703248216083),(1582,129757941997617),(1584,1261030437799796758),(1591,16980041887),(1604,16778715295),(1611,123709487784081),(1617,1261030437799796756),(1623,2072783),(1628,1819512527466668073),(1639,138553766740065),(1644,108202698242201285109932073),(1657,2072781),(1660,2072639),(1662,11437512780695877181465),(1664,7424248315671788772765056908181550),(1669,108203214755541699263078479),(1674,7221260807318735326679160785797124),(1675,1396146123605008409),(1680,62265583384414002768642182),(1681,66194592298161547586437254),(1684,16980590821),(1688,1013428127752511641),(1694,188023401275414),(1699,16711983288),(1702,1612380482732597335),(1704,31133566489222998084861974),(1707,14905446623357811671084),(1713,463926292660912148),(1717,1433759),(1719,1531279404817883156),(1721,120410953269398),(1722,1531292598890307652),(1728,18135842874288826065534996),(1732,123709554925721),(1738,108207678930658481849253958),(1741,1556655),(1750,15100805265),(1753,118211795476633),(1757,136903493345433),(1758,1695934),(1769,35666521727369953895694356),(1779,136904567431383),(1780,136353804632183),(1789,136904768757973),(1797,15101173920),(1807,8301827550826086908040),(1810,124808865546388),(1812,123709554950289),(1813,123709554892945),(1815,136904298651801),(1816,1116994424628510761),(1820,1261055726500126728),(1821,977398225181523992),(1823,1121515609998917656),(1824,9150292209824074612856),(1829,262463237744553761983627837444),(1841,51177306242105847302383458256748167174),(1842,14027382918),(1847,119687567288493311217205314),(1852,1819512527668027438),(1854,11437373172956055117849),(1865,116561924366485),(1873,2150190453584401461496005454520324),(1877,972895730300870809),(1885,1878047778421514265),(1889,11363649245956354228265),(1890,11474329710398745780265),(1892,229254953082900),(1895,1531292599561445461),(1897,10920940921525658525704),(1901,12101532530699741241369),(1926,15100797073),(1938,15100780689),(1948,119688268305299409180672066),(1951,8322375780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10666578cf30021 0x260a114c229026d 0x8a4486413b8276 0x8a632489951376) (w 0x30cc6de83c50c35 0x106e2728992878b 0x278401d830911ed 0xaf45d589868077)) (q (w 0xaf41e280948857 0x16645808c3304ce 0x1c7c4f843c58aaa 0x10ce2098ac6885f) (w 0x2b1c38f83391235 0x106c21784330806 0x17a46a382e9002e 0x23da219c267078a))) (q (q (w 0x1cfc48a85d30816 0x35bc6158811027e 0x262c4de8101092e 0xfc221bc23f13c2) (w 0x204409c87c50e7e 0x35bc35b81950273 0xce4489891703ee 0x656080823f06e2)) (q (w 0x35bc35b81391855 0x1c7c4f489f71852 0x8fc1b881f70202 0x17a4002841b158e) (w 0x4d41a782de8273 0x30b4615826b00ce 0x1c7c4f48c29029e 0x4e41748ac70202)))) (q (q (q (w 0x8fc2198017085e 0x14fc0db4139878a 0x3242488edb023a 0x1fb43ed88390c4e) (w 0x1d943b3826b0ea2 0x19240c785d70ec6 0x265448688ef00fa 0x1f84121823f137a)) (q (w 0xc9433b833b0822 0x18432983c5047e 0x351c15e83ad01b6 0xbf2064c57b0272) (w 0x32403e8ac70202 0x32609c83c5047e 0x7ba043ccf9010d 0x102c08ec54500fa))) (q (q (w 0x53c0ca813a829f 0xf140028437010e 0x25c04280c90272 0x47411489bc810f) (w 0x18419d80db0fc2 0xf142bd8087075a 0x21404b80c90272 0x21c38f804e810f)) (q (w 0x25c1e281390192 0x100c488404f810a 0xba44c383390826 0x275c4dc86531a8e) (w 0x10417e40879bce 0x21c15e807d00c2 0x351c6f389b90dfa 0x19c0724087878a))))) (q (q (q (q (w 0xba4030865d0082 0x22c44c3826b05e6 0x1cfc22d8afd072e 0x1c9c0f387611022) (w 0x2e4c4dc89d50dfa 0x99c00b85050842 0xc0a030c087078a 0x13c0438061061e)) (q (w 0x13e04b8085078a 0x2262030c01715f5 0x95c30788bb04a6 0x112410e82730842) (w 0x234c31e826711ba 0x2e4c1f180490992 0x184468859d1bce 0x25c02783c5119a))) (q (q (w 0x13e57d88d08093 0xffc5d581970b1d 0x2e02043c5550b42 0xa8c48d89e915de) (w 0x2dcc064c71f0d9e 0x2c0420c8267085e 0x31c62b8db30cfa 0x112419440db8b42)) (q (w 0x324755830b096a 0x5c66786070c86 0x5cc2d0831d18ae 0x32c04d8a248193) (w 0x93c03f816102ca 0x16e407483bd114e 0x31c2618989162e 0x8942d0831d18ae)))) (q (q (q (w 0x281203fc0db0192 0x261c22884211d8a 0x244428289d701ee 0x31c6d98419010e) (w 0x21e33e85a1063a 0xe0c282825711ed 0x275c4de89e107c6 0x168418e8c57010e)) (q (w 0xd7422482f88137 0x22cc18588f5046e 0x27541738c970706 0x315c18e80871376) (w 0xe0c47440c78b42 0x1424112898704ae 0x5c2828421018e 0x19f403f80870136))) (q (q (w 0x25c02485a1063a 0x1fcc4e84049810a 0x250a042c04900ff 0x107c21a4025804a) (w 0x157c22b4087847e 0x25e02489d10282 0x9c41368aaf1745 0xec42eb875f0d6a)) (q (w 0x192403e823103c2 0x1baa04dc42d01f2 0x32610b80c78092 0x1244ee871f00fd) (w 0x66447589e680ff 0xe7438b854d0d12 0x2abc1fd846513de 0x137c4c8807f0ebe)))))) (q (q (q (q (q (w 0x2ec4e888fb01f2 0x21421088db0092 0x1194051839c8197 0x154c17980d307f6) (w 0x63c45b8067049a 0x264403f80cb03c2 0x274447d80f909be 0x108446d80490176)) (q (w 0x25c4f740a3810a 0x3e405180979232 0x43a051c8db11f6 0x17744e180cb8a26) (w 0x27444c88371028e 0x108403f88db0092 0x1ebc1ce40d3810a 0x28c06980db88ca))) (q (q (w 0x154c3b540e580fe 0x39411e88b701ef 0x396051807f11b6 0x274446d81410845) (w 0x3c94105411d8092 0x39448c80b9023a 0x28e03f88db0146 0x19ec4f782931841)) (q (w 0x1d8c1fd8c890fda 0x63c4f3826b1322 0x3e4184861509be 0x1244e888fb0176) (w 0x28c03e80850842 0x13406940e591b6 0x236c07280db01ee 0x2e644f7404d80fe)))) (q (q (q (w 0x13446d89190282 0x236a069c04913a2 0x223204bc04d012e 0x1c5401b80e58de2) (w 0x138422489e71b7a 0x3c9445b835d08fe 0x23ec04b81011386 0x1d943ca87db01a6)) (q (w 0x246405c81830ec6 0x2744051807d009a 0x108403f88db0092 0x44c00e4037810a) (w 0x32438689dc803b 0xa6c029404d806e 0x3425e80ad00d2 0x14e30682e11cc6))) (q (q (w 0x29cc5d786e50f35 0x179402989e70a1e 0x22dc05783550bc6 0x27cc4d781a704aa) (w 0xdc406489dd006e 0xd443e0815108a2 0x3c407487c30eee 0xc0413581d10206)) (q (w 0xac3df8a8d15b6 0x21cc20f804513f6 0x1a602489d11322 0x27742d28a7103e5) (w 0x74407480370192 0x27ec01587bf151a 0x26440268919008a 0x27ba03fc04913a2))))) (q (q (q (q (w 0x14c14d89e71aa2 0x9540cb88b705ae 0x3244ee8037135e 0x9ac3e0815106e2) (w 0xac3df8a8d15b6 0x17f44c8804913a2 0x3c4180807f00d2 0x27ec54681d115b6)) (q (w 0x21cc02287bf06a2 0x107c02689190056 0x16944c8804913a2 0xae01b80c913ba) (w 0xac026cd8911f5 0x3244ee80370b4a 0xaec13f86268057 0xb840a282850cf6))) (q (q (w 0x74454a8bb480a7 0x71419b40698396 0x1a4074807f821e 0x2a64176805313ce) (w 0xdc3d78d6b0e8a 0x10844f9822f1232 0x180c47d80c913ba 0x270c0e5899106e2)) (q (w 0x21602489d10056 0xaec4f382e106ad 0x55c0ae819b04ca 0x35ac4f78085026a) (w 0x27cc1178919006e 0x1244e881cb0842 0x21601589c31322 0x23ec042821f03e5)))) (q (q (q (w 0x246401b83710c06 0x72c21089f3045e 0x274401589c31322 0x246447d8c550092) (w 0x72c210822f0c06 0x27444f9802b1386 0xdc402480c913ba 0x3cc048402b9322)) (q (w 0x169417d824b02be 0xaac3728184810b 0x2abc5418637066a 0x9ac30383950f66) (w 0x18f417082d713ce 0x88c17f82ad06de 0xf4422482df079e 0xcbc02182b70976))) (q (q (w 0x6ac074801d13de 0xeb402489d113e6 0x23ec20f80851232 0x169417d809104a2) (w 0xdc06489dd0056 0x36f40728714803b 0xab414182d70792 0x74455812b07f6)) (q (w 0xac17d80c713f6 0x7601b80c913ba 0x740f9811314e1 0xdc06489dd0b4a) (w 0x9ac6b189e6803b 0xadc11182d705c2 0x9440d280e91c82 0x246415681dd11f6))))))) (q (q (q (q (q (q (w 0x27744f78c2305be 0xdc01582fb0192 0x1244e8801d1386 0x197415683fa8087) (w 0x9944f382e10516 0x10c09a88ab13de 0x270c01b802b05f6 0x10e02489d1003a)) (q (w 0x2232042c11b0569 0x21425883190066 0x77447d8e4101ce 0xf3c48c82ad0596) (w 0x27bc61182df05a2 0x20c0448159070a 0x270c540804303e6 0x277402489d1003a))) (q (q (w 0xdc01582fb0192 0xae25d8800803b 0x1244e8881310e5 0x1c3448c85a5003a) (w 0x13401b80c913ba 0x3244ee80370b4a 0x192401540339322 0x1ec1ae89ef0057)) (q (w 0x3c342ff88b70a76 0x108411780439232 0x72c30188fb04a2 0x26441b880331386) (w 0xdc02489d113e6 0xce06489dd003a 0xdbc48c829b08ed 0x180c0ee87df1792)))) (q (q (q (w 0x1364e181070baa 0xdc02489d10b4a 0x23ec01980c913ba 0x24600e835d0c92) (w 0x25e27085330f21 0x1bec2b981e90bf9 0x153417a888d0aae 0xdc38685f907f6)) (q (w 0x3244ee8a230066 0x1144fd8091009a 0x23ec019804913a2 0x27bc00e835d0c92) (w 0x2462d28e2a809b 0x213409a84650731 0x1c9c5e486b51232 0x41c2ea860303ba))) (q (q (w 0x13445b80911386 0x27bc19784bb0c92 0x277400e803713a2 0x1e9c4fd88fb0192) (w 0x11fa026c0490066 0x192422484dd0fd6 0x1bc44f787150976 0x17fc705853b111a)) (q (w 0x1ec1ae822b0852 0x27ec210801d13a2 0x36c48c80490f9e 0x277402682510066) (w 0x13405380370192 0x6f200ec0c913ba 0x36ec30e40338092 0x1361388070806f))))) (q (q (q (q (w 0x672038c32b119d 0x1c7c1ec40a386e2 0x2fc0b480c0815b 0x2332057c0bf02de) (w 0x38bc48340bf844a 0x149426d40c7917a 0x99c6fd8a3e8193 0x7402489b706b2)) (q (w 0x298c712886a81a7 0x5242328dbd0022 0x12438f835881cb 0xd7439b88ae81cf) (w 0x168c1ac8421012e 0x12400e89cb0c92 0x3cc30a88f081e7 0x194c4e4827300fa))) (q (q (w 0x26dc07389c71bf6 0x34e0698049003a 0x1ee448787651009 0x28fc4e58afd0672) (w 0x39e02480d306b2 0x12407383eb1309 0xf941c840e7803a 0x1d8c1368a8d0f2a)) (q (w 0x116c0be804d0ec2 0x1924080823d06ba 0x3c9447840f380fa 0x63c3b087270baa) (w 0x22bc786890f044e 0x27344cc807d01e6 0x108407381011396 0x1241ac80d3147e)))) (q (q (q (w 0x12420489f081a7 0x34a435c835281cf 0x1e406888b881ef 0x5e43af410780ce) (w 0x51c2898107031a 0x178458141078976 0x23f411f81071236 0x2e6425d80330a0a)) (q (w 0x34c0a3801d01ce 0x99c0bf804916a6 0x1d640684107803a 0x10405287650a26) (w 0x74426f87b900ca 0x196210814702fe 0x398c60482a706bd 0x1ecc428847f15c2))) (q (q (w 0x5e43e087d30ebe 0x12ec0a382771cfa 0x11fa068c37103ee 0x2a343e9838f0602) (w 0x33f422887bf0e76 0x34417f84031222 0x7dc41f87310f56 0x276407680fd06e2)) (q (w 0x44348864c8227 0x29428982f30102 0x23cc089821d0082 0x3a407c871f13ae) (w 0x14133817f00ca 0x108400e80d30642 0x19456389b880cb 0x264a032c1070dea)))))) (q (q (q (q (q (w 0x1940248081837a 0x19603289870e3e 0x1240668dfb0035 0x37ea00dc01d04ce) (w 0x41e00e80a584ce 0x1f4c3d9875308fd 0x11241bd411382f2 0x1eac06882ff0226)) (q (w 0x3f4076883f0e62 0x51c1b881f70d8a 0x34625d89bf0842 0x34411e8f251159) (w 0x41c4de8b9911de 0x74002801b0a0a 0x34c0a380650bd2 0x6c08389828037))) (q (q (w 0x7413381d300ca 0x4bc23a84de8037 0x108438f8101130e 0x2622032c0d30396) (w 0x201c0ec85250c82 0x6fc1ea81ef0d6a 0x158c0eb85d50c06 0x34600281cb0042)) (q (w 0x2c4c4826b0109 0x1e4690818b0bae 0x17fc45381c50a76 0x158c786810f0852) (w 0x34447482470202 0x10846b58361055a 0x374c09a85ef0396 0x40413380490976)))) (q (q (q (w 0xc84364898b00ca 0x34600e80d30036 0x8f44748f25114d 0x19436480d10466) (w 0x99c0e9801b01a6 0x168c2fe401b803a 0x21aa068c21d00cb 0x39a076c01114c6)) (q (w 0x1c7c0c940e78e3e 0xc24474840b020f 0x283c4838d471312 0x34c00e80e7016a) (w 0x5fc00d82bd00fa 0x351c5d58414821f 0x44e00d801d13ae 0x2d46a3842b0275))) (q (q (w 0x7415e810f0226 0x43e00d80d302fe 0x74387843d007d 0x1944ea403f8cee) (w 0x210c57c89a08227 0x13ac6fd87e90ca6 0x34c2418487133a 0x1f8a08ec01d0036)) (q (w 0x1fb462c829714aa 0x63c3af8763142a 0x3e411a8137009a 0x3e625d864900fa) (w 0x5240088cf3085d 0x4ae08784651b7a 0x21c47b803f085d 0x4ac48a81410bc2))))) (q (q (q (q (w 0x21e00d80d313c2 0xc2447b833b085d 0x6c03e810f010e 0x3cfc20f80f8810f) (w 0x34c00d80870e3e 0x4ae52488fc81f3 0x14a414a853b05dd 0x39418d80e90252)) (q (w 0x5246de8a630022 0x4ac01f891b07ba 0x1f408783ad0ca6 0x23d201fc01d0036) (w 0x43c01f89e90676 0x1c7c507823f01f2 0x6c04386490976 0x29ac0f8403f81a6))) (q (q (w 0x5fc00e8049007e 0x3b0a01fc5e9021e 0x1e6439f8ed31d46 0x215406c8d0081cb) (w 0x219c73c80e50fe2 0xa9407e87330e62 0xbac09b86f9053e 0xfc13986070b6a)) (q (w 0x1924366823f00fa 0x34c04384bb0036 0x18dc09a80ea807f 0x1d9c5578c610c62) (w 0x13ac23287f10fce 0xfc24184871212 0x1b3432484bb141e 0x6c069823f010e)))) (q (q (q (w 0x1d840c1403f821e 0x23dc06d89150a66 0x18f428283090842 0x37ec2d1803b13c2) (w 0x34c4de89d7022e 0x6c03e801d021e 0x1ae438a403b807e 0x11940a48dbd01da)) (q (w 0x22ca043c1171222 0x36c12688f50136 0x278c4ea89130226 0x5c28286cd010e) (w 0x6c087803b0976 0x21e00e803f01a6 0x5040c189370ebd 0x12ec00d808701b3))) (q (q (w 0x22b2043c0d30076 0x3c341bc88ef0136 0x1b3400d8c6f01b6 0x26fc069803b0976) (w 0x21c4dc810f0092 0x364486409b807e 0x12ec00d80870136 0x1c4a043c0d30076)) (q (w 0x39441388551b2a 0x192428d804d026a 0x1b3425d82eb0c0e 0x108403e85b50536) (w 0xbbc3f88292809b 0x3a407e876901ca 0xbac03e85b50c92 0x203a04dc6cd0976)))))))) (q (q (q (q (q (q (q (w 0x1544050809b08fa 0x8f403288b111e6 0x1414210804d043a 0x5246de801119e6) (w 0x12430681f108ca 0xec0438309021e 0x34c00d807d007e 0xbdc714404d803a)) (q (w 0x108404b835d113a 0x237c2d1833b0a0a 0x6c03e810f1222 0x89c28d4097803a) (w 0x7c402680970282 0x124043860d0612 0xfc03e810f003a 0x34c01d801b0c92))) (q (q (w 0x13408e8994809b 0x7ba01dc03f0076 0xff46e9403f8baa 0x178c35783751d76) (w 0x60c13e8d810ec2 0x36c48a8141044e 0x43c4f589d711ee 0xfc38f84210202)) (q (w 0x1f401d80d30396 0x1ae4644404d8036 0x11946de801110d6 0x36c2a240878292) (w 0x6c00e80870606 0x72c38f8563021e 0x3c9444e408781a6 0x244446f891701e6)))) (q (q (q (w 0x5042488483010e 0xfc02682c9074a 0x72c08084210e3e 0x6c069807d0076) (w 0xee2d3825c8037 0x18201fc1d3118d 0x6c00e82670076 0x233412086da8077)) (q (w 0x7400d803b04ce 0xaf46a388d28077 0x1c400e83ad03fa 0x42026c0490036) (w 0xcc57d4061995e 0x21a403040338036 0x169c62b8ccf19e6 0x202030c01d0066))) (q (q (w 0xdc03081fd0e3e 0x12400d80710066 0xce073803b003a 0x12401981bd0d7d) (w 0x6c05283d88067 0x19201dc01d0092 0x12c48a40618496 0x12400d807113c2)) (q (w 0x28c0fe89128097 0x108415e80610096 0x741d680cd0a0a 0x12400d83d900e2) (w 0x18f4299404b8076 0x168c62b88d30db2 0x17e2040c01b003a 0x1e441a188990aa6))))) (q (q (q (q (w 0x9cc36c863d0102 0x742d18c5711a6 0x392a040c01b0842 0xa9407881030126) (w 0x203c3c88453089a 0xd741a1860f0b6a 0x95440188a700f6 0x1084124821d04a2)) (q (w 0x12400d8071131a 0x262c4c4860704e6 0xdc03089070bfa 0x12c1f185050102) (w 0x315c36c86dd0c7a 0xcc1ec85a30076 0xde00e80490036 0x2fc0fe8c571375))) (q (q (w 0x16a40248071137a 0x7400d88cd070e 0x6c01983d9006e 0xbc03840338092) (w 0xbe01980490036 0x14c04280350c4d 0xd8415682850cf6 0x22ec45e87af1ad6)) (q (w 0x158c1d687f5045e 0xf641c388d704ce 0x72c210801d005e 0x12400d80710066) (w 0xdc10d88c6806f 0x6c01783d9070e 0x3201bc01d0092 0x348c5048a1d00aa)))) (q (q (q (w 0xb340e28f250426 0x35ac54c801106c2 0xe2c39483191c16 0x1a4117838901d2) (w 0x108446b82670042 0x234c13281350396 0xe1c46a8071006e 0x74024802f07b2)) (q (w 0x99c01f80330036 0x6c01783d9070e 0x2352006c01d0092 0x2782010c01b009a) (w 0x8201bc01d18ae 0xf64006801d128a 0xee00d8049005e 0xdc01d8d891005))) (q (q (w 0x72c3fa83ad0842 0x3401085a900e2 0xbc1ec801d0066 0x1e1a01bc0490036) (w 0xdc58b81fd1b12 0x3400e80210b52 0x1c4019802f07b2 0x1d02010c0490036)) (q (w 0x213c3458cb90166 0x2dc398888707b6 0xdd475181ff0c6e 0xebc1b384990d6a) (w 0x9245468c310722 0x235c01981cb0842 0x12403884bb0d9a 0x3400d88d50c92)))))) (q (q (q (q (q (w 0x3c9405b8948806f 0x34f406b85e50296 0x1b343f4881513fa 0x79201dc6490976) (w 0x192436680d7142e 0x2fe415f838e807f 0x136c34c85210d6a 0x20643f6885109ae)) (q (w 0xfc08685e513fa 0xdc07a81090aca 0x36c45e803b151a 0x158c2e885c501ba) (w 0x72c210802f07b2 0x8446388d70066 0x12403884bb0d9a 0x3400d88d50c92))) (q (q (w 0xe5c1d7836c806f 0x2044426873f0722 0x108412485690e4e 0x1b3446b80330396) (w 0x192402480710976 0xfe006801b11aa 0xb8c42886051a01 0x19b433988190c3e)) (q (w 0x1b8c2f1870513fa 0x1d5405b885910c2 0x235c0e584210492 0x235432484bb0d9a) (w 0x744698653001a 0x1ca406d88bd01ea 0xf6401088c7007e 0x124c248888b005e)))) (q (q (q (w 0x1240388a5d0ace 0x12e019801b006e 0x1ad43028003071d 0x13747928ad28007) (w 0x20643f688511a16 0x7fc02585e513fa 0x29742b384910006 0x1b340e58421151a)) (q (w 0x235432480710976 0x744698653001a 0xfc39480db117a 0x844638033006e) (w 0x6c024802f07b2 0x11fc33d8c5c8007 0x80c0fd83fb00de 0x27f469e85e50bc6))) (q (q (w 0xc3ea87e9102a 0x3d439480db117a 0x234c3298037007e 0x72c210802f07b2) (w 0x8446388d70066 0x192402480710976 0x3400d801d11aa 0xc01b8aa68007)) (q (w 0x6c038803311aa 0x77a001c00d0092 0x9443c881af00ce 0x4243c3888300a2) (w 0x125c13980e901ea 0x1b7c31e882d162e 0x34124898b07be 0x1c401981cb0842))))) (q (q (q (q (w 0x7400185a90042 0x12400d802f07b2 0x77437688f4806f 0x26241ef8c23018e) (w 0x84019807118ae 0xf6400e80030b52 0xdc024801b005e 0x1fa442683628007)) (q (w 0x42444180510ba2 0x181c55382eb01ea 0xc58b849704e6 0xdc36684bb0c92) (w 0xcc0e5800d0842 0xe024801b00e2 0xa006c71f00bd 0xacc1e54003808e))) (q (q (w 0x762a681d48037 0x86737857d15d5 0x23a017c0030a4d 0x1612019c0031492) (w 0x23fc4fd40378006 0x4b418f403f808e 0xc007803e8093 0xa2417080f6807f)) (q (w 0xfc375404b8006 0x351a026c04713f6 0x134028c0030682 0x194c2d7819280ab) (w 0x237401f804d06b2 0xce00180550066 0x13600183a909c5 0xce01f81bd0065)))) (q (q (q (w 0x111201fc473119d 0xc17081bb0f12 0x17e02388da80ab 0x152030c5a51b11) (w 0xcc37a84d506fe 0x4941448443065a 0x163a02ac0030622 0x38ec2aa833f02b6)) (q (w 0x30f2034c00300e2 0x1ec1ae82a30c92 0x22dc10e89ef084e 0x1847158bd511f6) (w 0x16941728025111a 0x4940198451001a 0xd74015400d8006 0x1cec1db402580f6))) (q (q (w 0x18638f80328057 0x2464386857b0522 0x1540238069001a 0xee414e8d56801b) (w 0x3402f4055876a 0x37c08c828c801b 0x126001804880d3 0x11c037c06113b9)) (q (w 0x399419185de8103 0xe7403183c11362 0x155414482e10636 0x274404085970092) (w 0x1a2043c003008e 0x2d9c16740698006 0x1bec1bf8405043a 0xe8417685571b5a))))))) (q (q (q (q (q (q (w 0x66435486930d22 0x2b8445b82f30aa6 0x51c25d81790ebe 0xa2418d800d010e) (w 0xc023808105c2 0x1a2040c04713de 0x1e54447826b1c62 0x36f422483b50f82)) (q (w 0x5dc151817f075a 0x18c04a813502d6 0x340bf83ad081e 0x165c02485550102) (w 0x11c4e8806113ba 0x27ba031c04713de 0x340318087816a 0x12fa006c0470102))) (q (q (w 0xc1c16c82dd07ea 0x302031c003056e 0x103c024816d02ea 0x4942b040498b2e) (w 0x11c006899111b6 0xb8403140818006 0x1a431d89b1011f 0xdf414483070346)) (q (w 0xc023800d1322 0x2744024806e80d3 0x126023800d1322 0x2462037c4bb01b1) (w 0xa3c33d806f0422 0x124040806907f6 0x11c006899113de 0x12647f800d8006)))) (q (q (q (w 0x271a034cc570019 0x3403485a300c2 0xe6c00640498092 0x1ad45dc40618006) (w 0x20625d82a31102 0xcc03485a30159 0x2d400680490af6 0x45c414804900c2)) (q (w 0x1392024c00d0066 0x340248033022e 0xb1401684da8067 0xb63f3878f00ea) (w 0xcc00682af1a8d 0x22419e400d8006 0x1b041d540338182 0x27ea024c0030f12))) (q (q (w 0xc38f8061801e 0xc0304069808e 0xc00784d280c3 0x7d2044c71f00eb) (w 0xc00689c5009a 0x3a45878854809b 0x23f434480490c66 0x1ae430289a90e22)) (q (w 0x100c33387890922 0x1b3c32484e91236 0x1f400789f10562 0x134329823f00a2) (w 0xdac07b400f8006 0x224006800f1326 0x1c7c00180690ca6 0x1360e58358801f))))) (q (q (q (q (w 0x233456185a90a01 0x270a034c003001a 0x26e40348093808e 0x6e2034c00f001a) (w 0xc14040978006 0x286001828c8137 0xb3a051c0030551 0xc19640a58006)) (q (w 0x31e0018118816f 0x4b2069c0030241 0xc13d40d78006 0x37e001837c81b3) (w 0xa3a072c00306fd 0xc1f040e78006 0x3b60018ac481d7 0x16ba078c003062d))) (q (q (w 0xc21240f38006 0x3e6001843081eb 0x7aa07ec0030665 0xc1cf41018006) (w 0x426001843a8207 0xf32086c00308d9 0xc1f3410f8006 0x45e00185888227)) (q (w 0x11aa08cc00307d1 0xc24f411d8006 0x4a6001851e8243 0xd92095c0030a61) (w 0xc11c412d8006 0x4de0018600825f 0xfb209cc0030d19 0xc2fd413b8006)))) (q (q (q (w 0x52e00186f6828b 0x1c620a7c0030909 0xc0e141578006 0x57600183f282b3) (w 0x18420afc0030ac1 0xc03541658006 0x5a6001875a80d7 0x18aa0b5c0030ee9)) (q (w 0xc68a416f8006 0x5d6001878882e7 0x134a0bbc0030839 0xc172417d8006) (w 0x4560018114830b 0xe8a0c5c0030b75 0xc157418f8006 0x65600187ba8327))) (q (q (w 0xa20cbc00304f1 0xc09240298006 0x49e0018126824b 0xe9a0cdc0030c2d) (w 0xc333419d8006 0x69e001836a834b 0xa220d5c0030681 0xc18841af8006)) (q (w 0x1e0018006836f 0x9a0dcc003050d 0xc0e440278006 0x70e001823a8377) (w 0x8820e2c003060d 0xc38541c98006 0x74e00183a083a3 0x58a0d1c0030345)))))) (q (q (q (q (q (w 0xc1c041638006 0x75e001834483ab 0x520eec0030765 0xc08840158006) (w 0x77e00182588223 0xc320f0c0030625 0xc12d41e58006 0x7a6001826283cf)) (q (w 0x7b20f5c0030755 0xc06141ed8006 0xe00181cc8187 0x17a0e6c04713b9) (w 0x101c38a41ef9bce 0xb34072809b0802 0x74401980830cba 0xce17081af036e))) (q (q (w 0x3c4688b9300bd 0x236a041c03305c2 0x20c46780a900a2 0x1a4007803311a2) (w 0x11c1f789dc8067 0x30f2041c00f07b2 0xd7411b807b084e 0xc2c45b88fb0892)) (q (w 0x11c3248c970706 0x26e151802f0b3e 0x2b8a072c1970a01 0x394324808102a2) (w 0x1fc48c41978d9e 0x1924040813502a2 0x1b3c01481970b52 0x14ec012808a80ff)))) (q (q (q (w 0x54448c8ab71c56 0x3407286490102 0x1b3c01540258d9e 0x36b445b402b8546) (w 0xac3c7814500f6 0x1b9c08287310efe 0x12ec151860d09fa 0x2464125814d02a6)) (q (w 0x1b3c324808102a2 0x9ac20280a48057 0xbfc16182ed02ae 0x40439882771972) (w 0x8543c78807005a 0xac224844b0032 0x53448c824b1ad6 0x20409a815302a2))) (q (q (w 0x27cc25286490976 0x1b3c03f80250b52 0x1402380710546 0xcc041809b001a) (w 0x234200cc06900ea 0x96007801903de 0x159c39981550f01 0x1fbc016857f1aea)) (q (w 0x214c55780d509fa 0x181438a8cd90892 0x6940ba84910d72 0x194c1518d6b06c2) (w 0x2040a681530976 0x2041c486cf0c92 0x233c05488db0c92 0x6446b88d1004a))))) (q (q (q (q (w 0x1a400780050066 0x275a00cc0750d9e 0x27ba012c019001e 0x11c01289450032) (w 0x3da00cc01911aa 0x96329800d034e 0xae20182c102e9 0x5fc488804109d1)) (q (w 0xc9c1a88ba08067 0x23cc42a80970f32 0xe4302819f0c66 0x6940ba86890922) (w 0x100c01580e70cf6 0xa8c03e86490066 0x6401289df00a2 0x1b3c329800d1372))) (q (q (w 0x3c02389dd13ae 0xae0d583f8804b 0x379c025804713f5 0x6c41034039804a) (w 0x156c37885c10162 0xd441ad81d3178a 0x33f41bb870308fe 0xa9c3b9873b0fb6)) (q (w 0x1a54274875f0eca 0x8f40918919027e 0x1b3c792820b116e 0x379c00689c313e6) (w 0x100c08981d88083 0x74a025c2e1001a 0x67416682ed071a 0x1a617081af0092)))) (q (q (q (w 0x11440748041189d 0x12c48c80b900d2 0x379c00689c302fe 0x46c01a80528083) (w 0x7946b582ad010a 0xb840d7800d0806 0x14dc05d85d5039e 0x11c4e1804111f6)) (q (w 0x640bf8005001a 0xd601c80251bce 0x379c01a804713dd 0x49c0604035804a) (w 0x10602380608073 0x424312404b9bce 0x39c33d80a3095a 0x3420181130f5e))) (q (q (w 0x246405c84e880a7 0x1754121406182fe 0x23ec29b80bb00d3 0x1a9403e806100a6) (w 0x38c402580471386 0x5fc0068de7006a 0xde201ac019004a 0x26da025c00d037a)) (q (w 0x35ac0ac4053816a 0x1d9c57080a680c3 0x27bc2528d3d103a 0x270c4e8814705aa) (w 0x274203ac00d00a2 0x1a9c487407f810e 0x3a4c024408388ce 0x343d78061034a))))))))) (q (q (q (q (q (q (q (w 0x694248819e8093 0x1241b088f100c3 0x25e00689b71ad6 0x25c48784510105) (w 0x194c4e5807d0546 0x15ac2e88a5e8107 0xa8462483fd0ace 0x178c52e873b02f2)) (q (w 0x1d843af8a190bca 0x60c22882270302 0x8b447b8049122a 0x2d44f589bd00fa) (w 0x1fc3298083028e 0x684023804b00ea 0x64002800d006a 0x16740b34019804a))) (q (q (w 0x17bc2af8182804b 0x23a201ac985120e 0x35ac024836100c2 0x262c463807d006a) (w 0x379c4a2804d00a2 0x261c02389910ca6 0x3c00680191306 0x6628289fa801f)) (q (w 0x9440ee81c10351 0xd60db859f0052 0x9601280c511a1 0x34466808f0315) (w 0x7140b181a3035e 0xacc1b94049801e 0x37c4fd82e101fa 0x3c0d181c5035e)))) (q (q (q (w 0x12e00780470436 0x6bc09c81d10181 0x17c028c00f038a 0x1d600781e700c3) (w 0x12c03a871f0049 0x18f40318060804b 0x68c0d786d30002 0x142000c03f001e)) (q (w 0x68c0d788db011e 0x940008d47001e 0x600781c50092 0xb8402380f31385) (w 0x12a012c00f001a 0xb840798047150a 0x154c0184049801e 0xb841fd819903c2))) (q (q (w 0x7140b181e70092 0xc6000817f001e 0x37c09581150181 0x14600781c502c6) (w 0x1ae41008c891231 0x78c01e8bc913fa 0x20444038771142a 0x14425285d5037e)) (q (w 0x27444f782e100c6 0x68c20881af001a 0x9c0e2816301d2 0xc4024804b001e) (w 0xd2c0008025008e 0x24a000c00f038a 0x64c6a34025801a 0xf600780250063))))) (q (q (q (q (w 0x1260238a850081 0x3c9429b806911f5 0x104013835d116e 0x12400188db007a) (w 0x12e000800f008e 0x37c07481eb0a6d 0x1c0c2b44051801e 0x1d9452e87db08fe)) (q (w 0x9c0258ca30ec2 0x14446d80010082 0x3c024800307f6 0xf4a020c03d008e) (w 0x2e84085829b176e 0x11243ca839d0e2a 0x328c02086490ec6 0xfec46d80510096))) (q (q (w 0x406f80490006 0x3c4f7803d004e 0xc4007403d808e 0xf6201ec03d0083) (w 0x1f7a025c03d0112 0x214045863d06ba 0x17402c83151c3e 0x39c06088fb01d6)) (q (w 0x44407480290536 0x22ac0af814b0386 0x2a446d8139031e 0xf401f800d004a) (w 0x36000804b001e 0x1fea014c00f0062 0x1bc4f7403f807a 0xa401e87fb008e)))) (q (q (q (w 0xfa014c0410002 0x328a01ec00f0062 0x23ec0df88110ece 0x246402480db0a6e) (w 0x340bf8025008e 0xa400780270002 0x60078031007a 0x302006c1330571)) (q (w 0x302007c16b0242 0x282012c0c701ae 0xe2014c0d70372 0xc141af4031822a) (w 0x12d43de83b48073 0xa8c2c7858d026a 0xfe02389e6807b 0x272020c1b7023d))) (q (q (w 0x27b2024c1ad17c2 0x4ec5a8404b92fe 0x484060855d02da 0x37c0e281e703be) (w 0x12c5d040518002 0x1f412688ad06ba 0x26f42ce84c90546 0x3b4c12f404b9386)) (q (w 0x175424b8c2c80b3 0x23ec0bf89c30a6e 0x175424b818680bb 0x23ec0bf89c30a6e) (w 0x29740978bb480c3 0xda442685d504ea 0x18e1048265154e 0x3a034c5a307c5)))))) (q (q (q (q (q (w 0x37c08e83cb001a 0x34c1a4400d8326 0x3e09b804902b6 0x12639e877b01b1) (w 0x1d60d581b711b5 0x1d201fc001007d 0x53c5294075808e 0x43c6578cf30022)) (q (w 0x20e023820480ff 0x12d453d40858e3e 0x6442b68593100e 0x288407c868901d2) (w 0x288c18580950d86 0x30c04984970baa 0x167c47d800f0c82 0x1b3c04281cd006a))) (q (q (w 0x11c4c888db13a2 0xfc04186f500ea 0xd638f81cc801f 0x274404281310399) (w 0x2343a34075808e 0x125c57087611086 0x264401f80a7027e 0x1d4049800f0106)) (q (w 0x22604281cd008e 0x224045c1231231 0x11c4e88085039a 0x5cc0a1877a8113) (w 0x9842ea80731856 0x23ec05d805d0a6e 0x1d404984970112 0x5fc02389910c82)))) (q (q (q (w 0x20c3038005001e 0x742fc400f807e 0x24641a6801480e7 0x24c132813502a2) (w 0x2140e6804104a2 0x236c4c8800f007e 0x6140394015808e 0x1c7c0e688db0b4a)) (q (w 0x122020c083008e 0x7e415380230ce2 0x211460484db166e 0x20345578ae90fda) (w 0x125c2ea8567100e 0x5447d80410126 0x20c30386410976 0x27cc007832f007e))) (q (q (w 0xe200ac0471322 0x109c53b847f0f5a 0x62445b8f2511f6 0x1f4c3af884115c2) (w 0x114438f817913ba 0x20c3038005044e 0x1e0c15381470b7e 0x190400780150976)) (q (w 0x8e0238991007e 0xe611e80790a35 0x22dc3d28f0d13b9 0x51c01189190072) (w 0x3c0238991002a 0x3040868b7a801f 0x37c231801a802b 0x9400a401b838a))))) (q (q (q (q (w 0x7241eb80ea802b 0xf3c1e580570662 0xa408c8015056e 0x5600d81c501be) (w 0xd2011c0fd00a1 0x8c4fd88db0006 0x96023800f0036 0x7240dc8bb705bd)) (q (w 0x3c405b4029838a 0x83c05540398062 0xb6c3368595055a 0x3040e1855d0c82) (w 0x5fc29b89e7176e 0xe447d8427004a 0x27ec0e281e70052 0x24c00d87fb0046))) (q (q (w 0x182c0078047002a 0x1b4397403f8002 0x1c9405984b9027a 0x1dec3be879d0f3e) (w 0x78c0b981b3036a 0x19bc3b8884504d2 0xb6c4088807101a 0xbfc32084971836)) (q (w 0x9c0bb81c30536 0x279c30389af13e6 0x5fc29b81291232 0x23ec2ea8427004a) (w 0x7140f380290072 0x6c3fd802313f6 0x3c02380150126 0x401f801f0c16)))) (q (q (q (w 0x78c3c581728083 0x20340368771108a 0x125c60d80611022 0x7c02081350c82) (w 0x14dc21385d5007e 0x5fc014803911f6 0x246401189fb004a 0x7143fd812903ce)) (q (w 0x6c30389af004e 0x182c00780150126 0x7e000804713ce 0x23ec2ea89731811) (w 0x70c14d81c902ba 0x279c0e288ab0296 0x5404981cb0036 0x3532011c0010c16))) (q (q (w 0x4d4403814b155e 0x23ec2ea82651622 0x236c01181d701e2 0x72c00d89e7038a) (w 0x11c00a8093003e 0x8e000860b001e 0x2bc48c814104c9 0x24c01189e7038a)) (q (w 0x182c0078047002a 0x322012c001003e 0x1fb432084bb092e 0x23ec0df8807101a) (w 0x9400581b90072 0x54049801f0046 0x26bc4f386070036 0x3c1d681c5008e))))))) (q (q (q (q (q (q (w 0x11c4f780010c16 0x296c489400b8056 0x3ec5e481350282 0x278447a89c90baa) (w 0x1da007c00101be 0x45a00ac00b06ba 0x6e000800b008a 0x7e122812d0179)) (q (w 0x37c08c84631b35 0xd40be40238326 0xa638f817c804b 0x5e01b81cd002e) (w 0xd1c038807f0051 0x22f430588d50546 0x5c46988d1118e 0xd200bc0010016))) (q (q (w 0x1034087817d006e 0x11c00b810f02fa 0xdc0818024802f 0xa2012c18f03aa) (w 0x9446888db00d6 0x45a00bc017008e 0x96000800b0f4a 0x2c0008107022d)) (q (w 0x261c14c80328053 0x2c03e80290057 0xd400d802a806b 0x6e005801700fa) (w 0xb4c4eb80b5138d 0x43c014898713ba 0x2c00b80470036 0x1c50789f08037)))) (q (q (q (w 0x400581170e3e 0xa603587a6800f 0x30cc4e381410a35 0x2774488819313ae) (w 0xa4013807d000e 0x8c00640078016 0x11940148025001b 0x2772011c00b000e)) (q (w 0x1c2328023001a 0x5c00d80470052 0x844fe40078016 0x1fbc576802d07ee) (w 0x82425d8853155e 0x23340cd8e3f0102 0x19044ca89bf0126 0x26f436782a31376))) (q (q (w 0x45a006c0010016 0x34000800b016a 0x15ec08b400d937a 0x344c180bf03e2) (w 0x400380931372 0x38ec07140078016 0x2332006c04700e2 0x184a00bc093032a)) (q (w 0x183c3e9826f04ea 0x114447d842708fe 0x944327835d02a2 0x27ec45b8919043a) (w 0x27cc4f389911bd2 0x1c341e3801d0bfe 0x6142d281950122 0x4005857b024a))))) (q (q (q (q (w 0x22645698a308037 0x2da445e8065049a 0x82425d88550f8a 0x231c46d88d50546) (w 0x34023801b11a6 0x40058007002e 0x63c07a83fa801b 0x6ec02f80df024a)) (q (w 0x36003800d002e 0xa8c03e822709d1 0x38423f40178016 0x2abc3ec89470037) (w 0xd745d0878f0f2a 0x19ac10e824d115e 0x5c48783c300ca 0x27241ac86410546))) (q (q (w 0x4c44e889851396 0x2a00bc0010016 0x18f402c401d810e 0x1e5446586b50b6e) (w 0x1d7c3b188430e76 0x89c2748e390ec2 0x168c36c891513c2 0x2d44f5807d003a)) (q (w 0xe4a010c0010016 0xd743ed847f0892 0x9340c688b50eca 0x1b640328c15043a) (w 0x8406589ef0b46 0x1f40a380b5019a 0x1a3a010c0010016 0x1c52011c8eb0d12)))) (q (q (q (w 0x13ac22484910aea 0x214c3ee87ef08fe 0xefc074802310aa 0x23aa011c00b06ba) (w 0x1d9455787db0036 0x229c1ae80230ebe 0x32c0328c11049a 0x3444c5851b0bde)) (q (w 0x26244c880690b46 0x11c09880170042 0x4005800500fa 0x345c34483ba802f) (w 0x12c01e890d1442 0xa8c2ce830b0892 0x260c02986410c0e 0x24c02389bd1376))) (q (q (w 0x2c003800d002e 0x4c15c40178002 0x11940a481c7143a 0x3c3417882f501b6) (w 0x4d40a083fb1232 0x27bc4c0851b0632 0x6ec0b280df00fa 0x4c44e880010016)) (q (w 0x1c00681bb008e 0x2eb2006c017004e 0x3404981f10326 0x1e0008007002e) (w 0x11c10c400d8ac6 0x7a425882ee8027 0x341ce87150a9a 0xa6c1b440178002)))))) (q (q (q (q (q (w 0x22ac135814b13de 0xfec17880a302ba 0x63c02389e70c9e 0x6e0058001000e) (w 0x1f5c3c986a5058d 0x279c327845108fe 0x8dc1ae807b1322 0x23ec2138c97116e)) (q (w 0x4c04180470706 0x5ea010c0010016 0x34c455b8b5b0a9a 0x288c010891902c2) (w 0x8600980470b3e 0x11c11386a509d1 0x23ec045800b00fa 0x8446d807d033e))) (q (q (w 0x11c4f384971322 0x2c00380130106 0x30d45d040218002 0x1d1c44880ef0f22) (w 0x1c0c20b8701185a 0x181c03e864f092e 0x76a011c0070016 0x11fc3ea8a5d1086)) (q (w 0x181c45b835d0046 0x26bc4f989ef1e4a 0x279c03e805d05fe 0x2c0038083008e) (w 0x5c2248001001a 0xfec46d807d00ba 0x20c01080270006 0x34023801313ce)))) (q (q (q (w 0x27ba001c00b0002 0x11c2288151106a 0x94402380430016 0x2a9c4f740178016) (w 0x11c4f3804d0baa 0x400580070ff6 0x5c00e88da8043 0x4c4c88021094a)) (q (w 0x3402380030ff6 0x6c01084a4802f 0x116200dc00d0ff6 0x29743f68bb51d9e) (w 0x2d943b08763129a 0x246400ec1410306 0x236c03e805d01b6 0x9c24b864f0036))) (q (q (w 0xc3fd804d002e 0x27cc4f389af0026 0x2c0068001008e 0x11a449f4003800e) (w 0x7c00880670d02 0x914096809f019e 0x5c401840118016 0x16c00881ed1ae6)) (q (w 0x100c0898245025a 0x1e4479c87468023 0xd7400a8ba11872 0x9d425c80111162) (w 0x24fc491803311e6 0x193c36782a3033e 0x275c4c38019092e 0x45c03e89d513b2))))) (q (q (q (q (w 0xbc00286d3009e 0x400580070af6 0x45c04c89d48023 0x3d40748027009e) (w 0x2c00380df0326 0xbc00883fb0002 0x15ec001860b00fe 0x46001830f0002)) (q (w 0x1c008882b0099 0x2b402640138002 0x2200ac0070022 0x4400a8013016a) (w 0x13441480070016 0x2a9a009c0070022 0x26244c38985041a 0x540bf85ad02d2))) (q (q (w 0xc008804d0dea 0x3400580070026 0x4402688290002 0x244e44013800e) (w 0xc00886d300e2 0x2600080070016 0x27840ca80b511a5 0x400480130006)) (q (w 0x65400140158016 0x1403140178026 0x1c32182a3075a 0x13400480150016) (w 0x15200cc0070022 0x1efc3c88ed304ee 0x1cc43958f390e8e 0x3bc07f84b7097a)))) (q (q (q (w 0x193c03e87a316be 0x440d0804d092e 0x27ac00a83ad000a 0x4c0ca88d5028e) (w 0x2c00480030032 0x1bc4894005800e 0x38bc469800f01b6 0x4402689890326)) (q (w 0x1400480130006 0x3e00380010016 0x22f40748ec90075 0x171406e8a5b02de) (w 0x99455380df026a 0x13407688c711ae 0x5c00980030022 0x1c004800f000a))) (q (q (w 0x2f0a006c00d0016 0x12ec24b807d0dfe 0x190c008804d154e 0x24006800f0c0e) (w 0x2452006c0070016 0x67c47b80db003a 0x1b6c31e849700fa 0x654013819311aa)) (q (w 0x26944f589e11316 0x1340048005001a 0x1c00980030022 0x10016) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h32 h36 h41 h44 h58 h64 h100 h110 h111 h115 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,Z737,(R u85 Z1475 85),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z173,Z3866,Z173,Z173⟩,Z920,Z1659,(R u120 Z2795 120)⟩,⟨⟨Z475,Z3962,Z475,Z475⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u64 Z3173 64)⟩,⟨⟨Z566,Z4052,Z566,Z566⟩,(R u121 Z1271 121),(R (R Z2192 u41 41) u44 44),Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3745,(R u1 Z37 1),(R u1 Z37 1)⟩,Z779,(R u32 Z1513 32),(R Z2589 u122 122)⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,Z944,Z1737,(R u120 Z2901 120)⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z606,Z4087,Z606,Z606⟩,Z1331,Z2259,Z3524⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,(R u32 Z797 32),(R Z1548 u96 96),(R u36 Z2650 36)⟩,⟨⟨(R Z349 u69 69),Z3921,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1010 u28 28),Z1782,(R u121 Z2943 121)⟩,⟨⟨Z519,(R Z4004 u115 115),Z519,Z519⟩,(R u85 Z1159 85),(R u36 Z2024 36),Z3340⟩,⟨⟨Z645,Z4119,Z645,Z645⟩,Z1370,(R (R Z2325 u110 110) u111 111),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z849 1) 21),Z1596,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3941,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1041,(R u37 Z1873 37),Z3105⟩,⟨⟨Z545,(R Z4027 u115 115),Z545,Z545⟩,Z1214,Z2112,Z3433⟩,⟨⟨Z692,(R Z4141 u115 115),Z692,Z692⟩,Z1434,Z2389,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z747,(R u85 Z1484 85),Z2511⟩,⟨⟨Z181,Z3872,Z181,Z181⟩,Z924,(R u101 (R u65 Z1692 65) 101),Z2806⟩,⟨⟨Z479,Z3967,Z479,Z479⟩,(R u21 Z1082 21),(R u37 Z1911 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4057,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1282,Z2200,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,Z784,Z1517,Z2607⟩,⟨⟨(R Z296 u69 69),Z3904,(R Z296 u69 69),(R Z296 u69 69)⟩,Z956,Z1758,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z503,Z3990,Z503,Z503⟩,Z1129,(R u37 Z1971 37),Z3319⟩,⟨⟨Z614,Z4091,Z614,Z614⟩,(R Z1339 u122 122),Z2268,Z3543⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,Z808,Z1553,(R u36 Z2657 36)⟩,⟨⟨Z378,Z3926,Z378,Z378⟩,(R Z1015 u28 28),(R (R Z1814 u100 100) u115 115),(R u57 Z3002 57)⟩,⟨⟨Z524,Z4011,Z524,Z524⟩,(R u85 Z1169 85),Z2046,Z3373⟩,⟨⟨Z656,Z4125,Z656,Z656⟩,Z1384,Z2339,Z3591⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3830,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 (R u65 Z875 65) 85),(R Z1600 u96 96),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z3945,Z459,Z459⟩,(R u21 Z1050 21),(R u37 Z1880 37),(R Z3129 u63 63)⟩,⟨⟨Z550,Z4034,Z550,Z550⟩,(R u120 Z1221 120),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3445⟩,⟨⟨Z698,Z4146,Z698,Z698⟩,(R Z1441 u96 96),Z2435,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,Z756,Z1500,(R Z2562 u58 58)⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,Z928,Z1712,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z488,Z3972,Z488,Z488⟩,Z1102,(R u101 Z1932 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z592,Z4062,Z592,Z592⟩,(R (R Z1311 u28 28) u58 58),(R Z2220 u123 123),Z3509⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,Z788,Z1532,Z2615⟩,⟨⟨Z309,Z3909,Z309,Z309⟩,Z962,(R Z1762 u100 100),(R u57 Z2923 57)⟩,⟨⟨Z507,Z3996,Z507,Z507⟩,(R u21 Z1140 21),(R u101 Z1987 101),Z3325⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,Z1355,(R Z2274 u100 100),Z3560⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3789,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,(R u32 Z1559 32),(R u36 Z2667 36)⟩,⟨⟨Z404,Z3931,Z404,Z404⟩,Z1025,(R u36 Z1828 36),(R u57 Z3015 57)⟩,⟨⟨Z531,Z4017,Z531,Z531⟩,Z1182,(R u120 Z2053 120),Z3395⟩,⟨⟨(R Z668 u69 69),Z4130,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1392 u123 123),Z2346,Z3613⟩⟩,⟨⟨⟨Z155,Z3841,Z155,Z155⟩,Z897,(R u32 Z1614 32),Z2771⟩,⟨⟨Z465,Z3951,Z465,Z465⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,(R u57 Z1239 57),(R (R Z2164 u110 110) u122 122),Z3458⟩,⟨⟨(R Z720 u110 110),(R Z4152 u115 115),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u21 Z1449 21),(R u64 Z2443 64),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z775 u111 111),Z1506,(R Z2567 u58 58)⟩,⟨⟨(R Z271 u5 5),Z3895,(R Z271 u5 5),(R Z271 u5 5)⟩,Z934,(R u36 Z1727 36),(R u120 Z2886 120)⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,(R u85 Z1106 85),(R Z1957 u110 110),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z600,Z4083,Z600,Z600⟩,Z1319,Z2252,Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,Z792,Z1544,Z2619⟩,⟨⟨Z331,Z3916,Z331,Z331⟩,(R Z985 u115 115),(R u36 Z1771 36),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4000,Z515,Z515⟩,(R u21 Z1144 21),(R Z2009 u111 111),Z3335⟩,⟨⟨(R Z640 u5 5),Z4115,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1364 u28 28),(R u37 Z2290 37),Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,Z830,(R Z1579 u63 63),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z417 1),Z3935,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1037,(R (R u36 Z1840 36) u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,Z1194,(R u121 Z2100 121),Z3413⟩,⟨⟨Z678,Z4135,Z678,Z678⟩,Z1424,Z2353,Z3617⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3860,(R u36 Z159 36),(R u36 Z159 36)⟩,Z903,(R u64 (R u32 Z1621 32) 64),(R u120 Z2791 120)⟩,⟨⟨Z471,Z3955,Z471,Z471⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u64 Z3161 64)⟩,⟨⟨Z560,Z4044,Z560,Z560⟩,(R u57 Z1251 57),(R (R Z2169 u110 110) u122 122),Z3467⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,(R u21 Z1462 21),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,Z743,(R u85 Z1478 85),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,Z921,(R u37 (R u1 Z1666 1) 37),Z2797⟩,⟨⟨Z476,Z3963,Z476,Z476⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u64 Z3174 64)⟩,⟨⟨Z567,Z4054,Z567,Z567⟩,(R u121 Z1274 121),(R (R Z2193 u41 41) u44 44),Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z780 32),(R u32 Z1514 32),(R Z2591 u122 122)⟩,⟨⟨Z289,Z3900,Z289,Z289⟩,Z945,Z1755,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z500,Z3984,Z500,Z500⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z607,Z4088,Z607,Z607⟩,(R Z1336 u122 122),Z2261,Z3525⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,Z804,(R Z1549 u96 96),Z2651⟩,⟨⟨(R Z352 u69 69),Z3922,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1011 u28 28),Z1785,(R u121 Z2944 121)⟩,⟨⟨Z520,Z4006,Z520,Z520⟩,(R u85 Z1166 85),(R u36 Z2029 36),Z3341⟩,⟨⟨Z647,Z4121,Z647,Z647⟩,Z1372,Z2330,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R u65 Z862 65) 85),(R u127 Z1597 127),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3942,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1044 21),(R u37 Z1874 37),(R u57 Z3111 57)⟩,⟨⟨Z546,Z4028,Z546,Z546⟩,(R u120 Z1215 120),Z2117,Z3436⟩,⟨⟨Z694,Z4142,Z694,Z694⟩,Z1435,Z2395,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,Z749,(R u85 Z1487 85),(R Z2537 u115 115)⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,Z925,(R u101 (R u65 Z1698 65) 101),Z2825⟩,⟨⟨Z480,Z3968,Z480,Z480⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4058 u115 115),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1288,Z2211,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3753,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z785 32),Z1518,Z2610⟩,⟨⟨Z300,Z3905,Z300,Z300⟩,Z957,(R Z1759 u100 100),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z504,Z3991,Z504,Z504⟩,(R u21 Z1130 21),(R u37 Z1972 37),Z3321⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,(R Z1340 u122 122),(R Z2270 u100 100),Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,Z810,(R u32 Z1554 32),(R u36 Z2661 36)⟩,⟨⟨Z400,Z3927,Z400,Z400⟩,Z1018,(R (R Z1815 u100 100) u115 115),(R u57 Z3003 57)⟩,⟨⟨Z525,Z4012,Z525,Z525⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3375⟩,⟨⟨Z657,(R Z4126 u115 115),Z657,Z657⟩,(R Z1389 u123 123),Z2340,Z3596⟩⟩,⟨⟨⟨Z149,Z3833,Z149,Z149⟩,Z883,(R u32 Z1608 32),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,(R u21 Z1052 21),(R u37 Z1885 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,(R u120 Z1224 120),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3449⟩,⟨⟨Z700,(R Z4148 u115 115),Z700,Z700⟩,(R Z1443 u96 96),Z2437,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z772 u111 111),(R u32 Z1501 32),(R Z2563 u58 58)⟩,⟨⟨Z261,Z3887,Z261,Z261⟩,Z929,(R u36 Z1723 36),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z489,Z3973,Z489,Z489⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z595,Z4063,Z595,Z595⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2221 u111 111) u123 123),Z3510⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z789 32),Z1533,Z2616⟩,⟨⟨Z320,Z3910,Z320,Z320⟩,Z967,Z1763,(R u57 Z2925 57)⟩,⟨⟨Z509,Z3997,Z509,Z509⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z3327⟩,⟨⟨Z619,Z4099,Z619,Z619⟩,Z1358,Z2276,Z3563⟩⟩,⟨⟨⟨Z113,Z3791,Z113,Z113⟩,Z818,(R u32 Z1561 32),(R u120 Z2684 120)⟩,⟨⟨Z405,Z3932,Z405,Z405⟩,Z1030,(R u36 Z1834 36),Z3052⟩,⟨⟨Z532,Z4018,Z532,Z532⟩,(R u32 Z1187 32),(R u120 Z2057 120),Z3399⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1393 u123 123),Z2347,Z3614⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3854,(R u36 Z156 36),(R u36 Z156 36)⟩,Z898,(R u64 (R u32 Z1615 32) 64),(R Z2776 u56 56)⟩,⟨⟨Z466,Z3952,Z466,Z466⟩,(R u85 Z1061 85),(R u101 Z1891 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z557,Z4041,Z557,Z557⟩,(R u57 Z1242 57),(R (R Z2166 u110 110) u122 122),Z3460⟩,⟨⟨(R Z721 u110 110),Z4156,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u21 Z1452 21),(R u64 Z2449 64),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z776 u111 111),Z1507,Z2580⟩,⟨⟨Z284,Z3896,Z284,Z284⟩,Z936,(R u36 Z1728 36),(R u120 Z2888 120)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,(R u85 Z1107 85),Z1958,(R u64 Z3276 64)⟩,⟨⟨Z601,Z4084,Z601,Z601⟩,Z1325,Z2253,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z793 32),Z1545,Z2620⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,(R Z988 u115 115),(R u36 Z1773 36),(R u121 Z2940 121)⟩,⟨⟨Z516,Z4001,Z516,Z516⟩,Z1154,Z2011,Z3337⟩,⟨⟨(R Z642 u5 5),Z4116,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1365 u28 28),(R u37 Z2296 37),Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z836 1) 21),Z1591,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u1 Z420 1),Z3937,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1038,(R (R u36 Z1842 36) u44 44),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z542,Z4024,Z542,Z542⟩,(R u32 Z1196 32),(R u121 Z2102 121),Z3424⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,Z1428,Z2354,Z3618⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3861,(R u36 Z160 36),(R u36 Z160 36)⟩,Z904,(R u64 (R u32 Z1622 32) 64),(R u120 Z2792 120)⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R u64 Z3162 64)⟩,⟨⟨Z561,Z4047,Z561,Z561⟩,Z1256,Z2170,Z3488⟩,⟨⟨Z731,Z4165,Z731,Z731⟩,(R u21 Z1464 21),(R (R Z2483 u110 110) u111 111),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,Z744,(R u85 Z1481 85),Z2488⟩,⟨⟨Z178,Z3870,Z178,Z178⟩,Z922,(R u37 (R u1 Z1672 1) 37),Z2798⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R Z3183 u58 58)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,(R u121 Z1277 121),(R (R Z2194 u41 41) u44 44),Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3747,(R u1 Z39 1),(R u1 Z39 1)⟩,Z781,(R u32 Z1515 32),(R Z2592 u122 122)⟩,⟨⟨Z291,Z3901,Z291,Z291⟩,Z946,Z1756,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z501,Z3985,Z501,Z501⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z3317⟩,⟨⟨Z612,(R Z4089 u115 115),Z612,Z612⟩,(R Z1337 u122 122),Z2262,Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,Z805,(R Z1550 u96 96),(R u36 Z2655 36)⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,(R Z1013 u28 28),Z1791,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z521,Z4007,Z521,Z521⟩,(R u85 Z1167 85),(R Z2035 u56 56),Z3345⟩,⟨⟨Z648,Z4122,Z648,Z648⟩,Z1373,Z2335,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z868 65) 85),(R u127 Z1598 127),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3943,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R u57 Z3112 57)⟩,⟨⟨Z547,Z4031,Z547,Z547⟩,(R u120 Z1218 120),Z2135,Z3437⟩,⟨⟨Z695,Z4143,Z695,Z695⟩,Z1436,Z2400,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z751,(R u85 Z1493 85),Z2541⟩,⟨⟨(R Z189 u100 100),Z3875,(R Z189 u100 100),(R Z189 u100 100)⟩,Z926,(R u101 (R u65 Z1703 65) 101),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,(R u21 Z1085 21),(R u37 Z1915 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4059,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1296,(R (R Z2217 u111 111) u123 123),Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,Z786,Z1519,Z2612⟩,⟨⟨Z305,Z3907,Z305,Z305⟩,Z959,(R Z1760 u100 100),(R u57 Z2919 57)⟩,⟨⟨Z505,Z3992,Z505,Z505⟩,(R u21 Z1131 21),(R u37 Z1973 37),Z3322⟩,⟨⟨Z616,Z4093,Z616,Z616⟩,Z1341,(R Z2271 u100 100),Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3786,(R u1 Z102 1),(R u1 Z102 1)⟩,Z812,(R u32 Z1556 32),Z2662⟩,⟨⟨Z401,Z3929,Z401,Z401⟩,Z1019,(R u36 Z1819 36),(R u57 Z3013 57)⟩,⟨⟨Z528,Z4013,Z528,Z528⟩,(R u85 Z1171 85),(R u120 Z2051 120),Z3385⟩,⟨⟨(R Z665 u69 69),Z4127,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1390 u123 123),Z2341,Z3601⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3835,(R u36 Z150 36),(R u36 Z150 36)⟩,Z894,(R u32 Z1609 32),Z2753⟩,⟨⟨Z462,Z3948,Z462,Z462⟩,(R u21 Z1057 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R u120 Z1227 120),(R (R Z2142 u41 41) u58 58),Z3452⟩,⟨⟨Z718,(R Z4149 u115 115),Z718,Z718⟩,(R Z1445 u96 96),(R u64 Z2438 64),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z773 u111 111),(R u32 Z1503 32),Z2564⟩,⟨⟨Z262,Z3889,Z262,Z262⟩,Z930,(R u36 Z1724 36),(R u120 Z2842 120)⟩,⟨⟨Z491,(R Z3974 u115 115),Z491,Z491⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z596,Z4081,Z596,Z596⟩,(R Z1313 u58 58),(R (R Z2222 u111 111) u123 123),Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,Z790,Z1536,Z2617⟩,⟨⟨(R Z323 u5 5),(R Z3911 u115 115),(R Z323 u5 5),(R Z323 u5 5)⟩,Z968,Z1765,(R u57 Z2927 57)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z3328⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,(R Z1362 u28 28),(R u37 Z2278 37),Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,Z1565,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z408 1),(R Z3933 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1031,(R u36 Z1837 36),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z533,Z4020,Z533,Z533⟩,(R u32 Z1190 32),(R u121 Z2093 121),Z3408⟩,⟨⟨(R Z670 u69 69),Z4133,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1422,Z2348,Z3615⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3858,(R u36 Z157 36),(R u36 Z157 36)⟩,Z899,(R u64 (R u32 Z1616 32) 64),(R Z2777 u56 56)⟩,⟨⟨Z469,Z3953,Z469,Z469⟩,(R u85 Z1062 85),(R u101 Z1894 101),Z3158⟩,⟨⟨Z558,Z4042,Z558,Z558⟩,(R u57 Z1245 57),(R Z2167 u122 122),Z3463⟩,⟨⟨(R Z722 u110 110),Z4157,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u21 Z1456 21),(R Z2457 u44 44),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z777,(R u32 Z1511 32),Z2586⟩,⟨⟨Z286,Z3897,Z286,Z286⟩,Z941,Z1729,(R u120 Z2891 120)⟩,⟨⟨Z497,Z3981,Z497,Z497⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z603,Z4085,Z603,Z603⟩,Z1326,Z2255,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z794 32),Z1546,Z2647⟩,⟨⟨Z335,Z3919,Z335,Z335⟩,Z989,(R u36 Z1774 36),(R u121 Z2941 121)⟩,⟨⟨Z517,Z4002,Z517,Z517⟩,(R u85 Z1156 85),(R u36 Z2016 36),Z3338⟩,⟨⟨(R Z643 u5 5),(R Z4117 u115 115),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1366 u28 28),(R u101 Z2320 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z842 1) 21),(R u127 Z1592 127),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z429 u41 41),Z3938,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1039,(R (R u36 Z1843 36) u44 44),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,(R u32 Z1199 32),(R u121 Z2106 121),Z3427⟩,⟨⟨Z684,Z4138,Z684,Z684⟩,Z1429,Z2383,Z3619⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3863,(R u36 Z161 36),(R u36 Z161 36)⟩,Z906,(R u64 (R u32 Z1626 32) 64),(R u120 Z2793 120)⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),Z3166⟩,⟨⟨Z563,Z4048,Z563,Z563⟩,(R u121 Z1265 121),Z2188,Z3491⟩,⟨Z734,(R u21 Z1467 21),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,Z745,(R u85 Z1482 85),(R u57 Z2490 57)⟩,⟨⟨Z179,Z3871,Z179,Z179⟩,Z923,(R u37 (R u1 Z1678 1) 37),Z2804⟩,⟨⟨Z478,Z3965,Z478,Z478⟩,(R u21 Z1081 21),(R u37 Z1910 37),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z587 u44 44),Z4056,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u121 Z1280 121),(R Z2196 u41 41),Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z783 32),(R u32 Z1516 32),(R Z2593 u122 122)⟩,⟨⟨Z293,Z3902,Z293,Z293⟩,Z954,Z1757,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z502,Z3986,Z502,Z502⟩,Z1128,(R u37 Z1970 37),Z3318⟩,⟨⟨Z613,(R Z4090 u115 115),Z613,Z613⟩,(R Z1338 u122 122),Z2265,Z3539⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,Z807,(R Z1552 u96 96),Z2656⟩,⟨⟨Z376,Z3924,Z376,Z376⟩,(R Z1014 u28 28),Z1809,(R u57 Z3001 57)⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,(R u85 Z1168 85),(R u120 Z2045 120),Z3372⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,Z1375,Z2336,Z3589⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u85 (R u65 Z873 65) 85),(R u127 Z1599 127),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,(R u21 Z1048 21),(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨⟨Z548,Z4032,Z548,Z548⟩,Z1220,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3439⟩,⟨⟨Z697,Z4145,Z697,Z697⟩,Z1440,(R Z2406 u63 63),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,Z753,Z1496,Z2551⟩,⟨⟨(R Z190 u100 100),Z3876,(R Z190 u100 100),(R Z190 u100 100)⟩,Z927,(R u101 (R u65 Z1704 65) 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z486,Z3971,Z486,Z486⟩,(R u21 Z1086 21),Z1931,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4060,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2219 u111 111) u123 123),Z3508⟩⟩,⟨⟨⟨Z61,Z3755,Z61,Z61⟩,(R u32 Z787 32),Z1525,Z2613⟩,⟨⟨Z308,Z3908,Z308,Z308⟩,Z960,(R Z1761 u100 100),(R u57 Z2922 57)⟩,⟨⟨Z506,Z3995,Z506,Z506⟩,(R u21 Z1133 21),(R u101 Z1985 101),Z3323⟩,⟨⟨Z617,Z4097,Z617,Z617⟩,Z1353,(R Z2273 u100 100),Z3559⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,Z814,(R u32 Z1558 32),(R u36 Z2663 36)⟩,⟨⟨Z403,Z3930,Z403,Z403⟩,Z1024,(R u36 Z1822 36),(R u57 Z3014 57)⟩,⟨⟨Z530,Z4014,Z530,Z530⟩,Z1180,Z2052,Z3388⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1391 u123 123),Z2342,Z3608⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3840,(R u36 Z151 36),(R u36 Z151 36)⟩,Z896,(R u64 (R u32 Z1610 32) 64),Z2770⟩,⟨⟨Z463,Z3950,Z463,Z463⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,Z1235,(R (R Z2143 u44 44) u58 58),Z3454⟩,⟨⟨(R Z719 u110 110),(R Z4151 u115 115),(R Z719 u110 110),(R Z719 u110 110)⟩,(R Z1446 u96 96),Z2439,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z774 u111 111),(R u32 Z1504 32),(R Z2565 u58 58)⟩,⟨⟨(R Z270 u5 5),Z3892,(R Z270 u5 5),(R Z270 u5 5)⟩,Z932,(R u36 Z1726 36),(R u127 Z2852 127)⟩,⟨⟨Z492,Z3975,Z492,Z492⟩,(R u85 Z1105 85),(R u101 Z1938 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z597,Z4082,Z597,Z597⟩,(R (R Z1314 u28 28) u58 58),Z2250,Z3514⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z791 32),Z1543,Z2618⟩,⟨⟨(R Z326 u5 5),Z3915,(R Z326 u5 5),(R Z326 u5 5)⟩,Z970,(R u36 Z1770 36),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩,⟨⟨Z513,Z3999,Z513,Z513⟩,(R u21 Z1143 21),(R u101 Z2000 101),Z3331⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,(R Z1363 u28 28),(R u37 Z2284 37),Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z824 u96 96),Z1570,Z2688⟩,⟨⟨(R u1 Z414 1),Z3934,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1036,(R (R u36 Z1839 36) u44 44),Z3098⟩,⟨⟨Z539,Z4021,Z539,Z539⟩,(R u32 Z1193 32),(R u121 Z2096 121),Z3412⟩,⟨⟨Z671,(R Z4134 u115 115),Z671,Z671⟩,Z1423,Z2349,Z3616⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,Z901,(R u32 Z1620 32),(R u120 Z2790 120)⟩,⟨⟨Z470,(R Z3954 u115 115),Z470,Z470⟩,(R u85 Z1065 85),(R u101 Z1895 101),(R u64 Z3160 64)⟩,⟨⟨Z559,(R Z4043 u115 115),Z559,Z559⟩,(R u57 Z1248 57),(R (R Z2168 u110 110) u122 122),Z3465⟩,⟨⟨(R Z723 u110 110),Z4158,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u21 Z1461 21),Z2479,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3742,Z35,Z35⟩,Z778,(R u32 Z1512 32),(R Z2588 u122 122)⟩,⟨⟨Z287,Z3898,Z287,Z287⟩,Z943,Z1732,(R u120 Z2897 120)⟩,⟨⟨Z498,Z3982,Z498,Z498⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z604,Z4086,Z604,Z604⟩,Z1328,Z2256,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z796 32),(R Z1547 u96 96),Z2649⟩,⟨⟨(R Z347 u69 69),Z3920,(R Z347 u69 69),(R Z347 u69 69)⟩,Z992,(R u36 Z1775 36),(R u121 Z2942 121)⟩,⟨⟨Z518,(R Z4003 u115 115),Z518,Z518⟩,(R u85 Z1157 85),(R u36 Z2022 36),Z3339⟩,⟨⟨(R Z644 u5 5),Z4118,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1367,(R u101 Z2322 101),Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z847 1) 21),(R u127 Z1595 127),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3940,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1040,(R (R u36 Z1844 36) u44 44),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z544,Z4026,Z544,Z544⟩,(R Z1205 u56 56),(R u121 Z2109 121),Z3432⟩,⟨⟨Z690,Z4139,Z690,Z690⟩,Z1430,Z2387,Z3620⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,Z908,(R u32 (R Z1627 u28 28) 32),(R u120 Z2794 120)⟩,⟨⟨Z474,Z3961,Z474,Z474⟩,Z1076,Z1905,(R u64 Z3172 64)⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,(R u121 Z1268 121),(R (R Z2191 u41 41) u44 44),Z3495⟩,⟨Z736,Z1470,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3672⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
