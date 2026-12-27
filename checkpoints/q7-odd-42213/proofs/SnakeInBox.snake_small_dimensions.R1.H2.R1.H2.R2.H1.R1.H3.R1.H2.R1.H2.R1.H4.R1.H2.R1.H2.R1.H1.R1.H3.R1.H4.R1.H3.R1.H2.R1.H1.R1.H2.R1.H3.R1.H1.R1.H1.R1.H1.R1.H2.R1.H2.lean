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
private def s2749859 : Store4 := (node (node (node (node (node (lf 57349) (lf 5704818693) (lf 3178861) (lf 57349)) (node (lf 30238650343447) (lf 118761685827734) (lf 16644333688) (lf 30238650343447)) (node (lf 55528088969221) (lf 893035) (lf 55528088969221) (lf 55528088969221)) (node (lf 3959857203) (lf 3260711) (lf 3959857203) (lf 3959857203))) (node (node (lf 4630814725) (lf 1477237857751449608) (lf 3441021) (lf 4630814725)) (node (lf 118209782145171) (lf 51133398294557) (lf 12214362166) (lf 118209782145171)) (node (lf 12282306727) (lf 203417570787378) (lf 12282306727) (lf 12282306727)) (node (lf 1396146124410372118) (lf 3522869) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 92919001325703) (lf 14027432133) (lf 116558433779736) (lf 92919001325703)) (node (lf 1286173) (lf 15101264080) (lf 136353804124246) (lf 1286173)) (node (lf 483375) (lf 3187075) (lf 483375) (lf 483375)) (node (lf 136901614280857) (lf 3244363) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 46730922074117) (lf 51132995510293) (lf 13087522846) (lf 46730922074117)) (node (lf 123705863954589) (lf 1900742) (lf 123705863954589) (lf 123705863954589)) (node (lf 15906349229) (lf 3195157) (lf 15906349229) (lf 15906349229)) (node (lf 1499311) (lf 3539287) (lf 1499311) (lf 1499311)))) (node (node (node (lf 1335429) (lf 1026937276495052932) (lf 3482023) (lf 1335429)) (node (lf 47830836371475) (lf 119311441764505) (lf 100066832859176) (lf 47830836371475)) (node (lf 125905692598437) (lf 15906676941) (lf 125905692598437) (lf 125905692598437)) (node (lf 92484965266054652776169490) (lf 3424553) (lf 92484965266054652776169490) (lf 92484965266054652776169490))) (node (node (lf 2617434119) (lf 876621) (lf 86871082516496) (lf 2617434119)) (node (lf 18143619768341) (lf 51132995575837) (lf 14227767363) (lf 18143619768341)) (node (lf 1384489) (lf 2039929) (lf 1384489) (lf 1384489)) (node (lf 1396180759362191382) (lf 3522871) (lf 1396180759362191382) (lf 1396180759362191382))) (node (node (lf 9961593105864873598982) (lf 6376005711) (lf 10201563160) (lf 9961593105864873598982)) (node (lf 85835946946058649289785356) (lf 123709555343520) (lf 15033401440) (lf 85835946946058649289785356)) (node (lf 1417379) (lf 3260675) (lf 1417379) (lf 1417379)) (node (lf 3959840795) (lf 3178833) (lf 3959840795) (lf 3959840795))) (node (node (lf 46732801122309) (lf 1531274456545656852) (lf 10604216350) (lf 46732801122309)) (node (lf 123705863905425) (lf 1908841) (lf 123705863905425) (lf 123705863905425)) (node (lf 1450159) (lf 3408153) (lf 1450159) (lf 1450159)) (node (lf 4094042145) (lf 3293533) (lf 4094042145) (lf 4094042145)))) (node (node (node (lf 1335443) (lf 14430101703) (lf 3375481) (lf 1335443)) (node (lf 47832446984199) (lf 136904298930389) (lf 11275165736) (lf 47832446984199)) (node (lf 125906229436549) (lf 130307430383788) (lf 125906229436549) (lf 125906229436549)) (node (lf 1387141674136125460) (lf 3244331) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 13356032135) (lf 876635) (lf 117657408552976) (lf 13356032135)) (node (lf 1261025489527685128) (lf 53332690034775) (lf 16643981379) (lf 1261025489527685128)) (node (lf 10920940892388331913224) (lf 16712007864) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 101717107974313) (lf 3440961) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 10109040946669330530323) (lf 14027448519) (lf 117658213859356) (lf 10109040946669330530323)) (node (lf 18144022470681) (lf 13134568226422340206660) (lf 16643981419) (lf 18144022470681)) (node (lf 3020201997) (lf 3416479) (lf 3020201997) (lf 3020201997)) (node (lf 8389107765) (lf 3424597) (lf 8389107765) (lf 8389107765))) (node (node (lf 99516339658901) (lf 118761551593620) (lf 1335363) (lf 99516339658901)) (node (lf 811043) (lf 8121032745) (lf 811043) (lf 811043)) (node (lf 3288719377) (lf 3244315) (lf 3288719377) (lf 3288719377)) (node (lf 565315) (lf 3318163) (lf 565315) (lf 565315)))) (node (node (node (lf 4630585349) (lf 4765294601) (lf 3539321) (lf 4630585349)) (node (lf 118208171548823) (lf 1008925627905638552) (lf 116560312827956) (lf 118208171548823)) (node (lf 10846928731713944436742) (lf 15839396016) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 101167217803412) (lf 3309875) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 22541666164741) (lf 5436448837) (lf 86871619387416) (lf 22541666164741)) (node (lf 6789122479188201341064) (lf 52232641437727) (lf 123159530176596) (lf 6789122479188201341064)) (node (lf 8560118009301034107016) (lf 1024121) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 136901614297257) (lf 3457353) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 46731190509587) (lf 15101206735) (lf 10940039198) (lf 46731190509587)) (node (lf 2214830105) (lf 129757943210148) (lf 2214830105) (lf 2214830105)) (node (lf 11879686285) (lf 3244303) (lf 11879686285) (lf 11879686285)) (node (lf 68723570810909) (lf 3359063) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 117110136348821) (lf 1540295950055694358) (lf 15033172003) (lf 117110136348821)) (node (lf 29140078370853) (lf 1908905) (lf 29140078370853) (lf 29140078370853)) (node (lf 11879702673) (lf 3309861) (lf 11879702673) (lf 11879702673)) (node (lf 1630403) (lf 3309923) (lf 1630403) (lf 1630403))))) (node (node (node (node (lf 155653) (lf 55531042086981) (lf 3309933) (lf 155653)) (node (lf 47830836387863) (lf 14430027926) (lf 1015843) (lf 47830836387863)) (node (lf 88255274378863047984037892) (lf 876643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3557187603) (lf 3309863) (lf 3557187603) (lf 3557187603))) (node (node (lf 13221666949) (lf 1477237857751433224) (lf 3506557) (lf 13221666949)) (node (lf 118209782145159) (lf 53332555767885) (lf 117659958689846) (lf 118209782145159)) (node (lf 12282355879) (lf 8121147479) (lf 12282355879) (lf 12282355879)) (node (lf 1396180759362289702) (lf 3359031) (lf 1396180759362289702) (lf 1396180759362289702))) (node (node (lf 92919001325701) (lf 15906513101) (lf 117657945423896) (lf 92919001325701)) (node (lf 51131384569883) (lf 123709555343520) (lf 14362312790) (lf 51131384569883)) (node (lf 876603) (lf 3195139) (lf 876603) (lf 876603)) (node (lf 1116994424628641944) (lf 3260747) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 46732801155093) (lf 186923151433796) (lf 116558836432926) (lf 46732801155093)) (node (lf 123705863954585) (lf 1900710) (lf 123705863954585) (lf 123705863954585)) (node (lf 3288719399) (lf 3211543) (lf 3288719399) (lf 3288719399)) (node (lf 1499295) (lf 3178845) (lf 1499295) (lf 1499295)))) (node (node (node (lf 1597573) (lf 1630279) (lf 3359091) (lf 1597573)) (node (lf 47832446984211) (lf 136904298930391) (lf 11274838056) (lf 47832446984211)) (node (lf 125906229469349) (lf 15906676909) (lf 125906229469349) (lf 125906229469349)) (node (lf 1482805) (lf 3457321) (lf 1482805) (lf 1482805))) (node (node (lf 4764917767) (lf 647235) (lf 98965710602256) (lf 4764917767)) (node (lf 13745439023113) (lf 68725718556701) (lf 14362001475) (lf 13745439023113)) (node (lf 10920940892388331929636) (lf 206716307161192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12416639143) (lf 3244349) (lf 12416639143) (lf 12416639143))) (node (node (lf 82209907429028706310520840) (lf 6375989319) (lf 10940022812) (lf 82209907429028706310520840)) (node (lf 1302559) (lf 13060772240729089523746) (lf 15301697636) (lf 1302559)) (node (lf 11678351522) (lf 3293443) (lf 11678351522) (lf 11678351522)) (node (lf 4094124085) (lf 3211601) (lf 4094124085) (lf 4094124085))) (node (node (lf 83417800140907063963435012) (lf 1531274456545656852) (lf 11274616867) (lf 83417800140907063963435012)) (node (lf 303139) (lf 8121032805) (lf 303139) (lf 303139)) (node (lf 1433767) (lf 3473689) (lf 1433767) (lf 1433767)) (node (lf 499761) (lf 3342685) (lf 499761) (lf 499761)))) (node (node (node (lf 1597587) (lf 13893165191) (lf 3408249) (lf 1597587)) (node (lf 84022336846697872777953286) (lf 123709622493337) (lf 136350717116456) (lf 84022336846697872777953286)) (node (lf 1368103) (lf 15906513073) (lf 1368103) (lf 1368103)) (node (lf 1387137825643986964) (lf 3309867) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1122313) (lf 12175328519692063703106) (lf 136349106503696) (lf 1122313)) (node (lf 1261025489527668744) (lf 53332690001999) (lf 16644595832) (lf 1261025489527668744)) (node (lf 101716168335525) (lf 16711876792) (lf 101716168335525) (lf 101716168335525)) (node (lf 101717107974297) (lf 3506497) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1220629) (lf 114363102445710) (lf 10469859356) (lf 1220629)) (node (lf 2214846493) (lf 13134568226422340206628) (lf 1015915) (lf 2214846493)) (node (lf 7315365933) (lf 3547567) (lf 7315365933) (lf 7315365933)) (node (lf 4094009373) (lf 3473749) (lf 4094009373) (lf 4094009373))) (node (node (lf 99516071190661) (lf 1761367) (lf 14227767331) (lf 99516071190661)) (node (lf 1351843) (lf 1908965) (lf 1351843) (lf 1351843)) (node (lf 3288703017) (lf 3522845) (lf 3288703017) (lf 3288703017)) (node (lf 581699) (lf 3342687) (lf 581699) (lf 581699)))) (node (node (node (lf 4630618117) (lf 1477237857751449668) (lf 3187075) (lf 4630618117)) (node (lf 100615582834823) (lf 1117012018962530456) (lf 123157382692916) (lf 100615582834823)) (node (lf 10846928735012479320070) (lf 15570960560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 103366241058964) (lf 3375413) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 1677860873) (lf 6241787981) (lf 10200834072) (lf 1677860873)) (node (lf 7969822190145161560200) (lf 12913153249393756454942) (lf 125358553464916) (lf 7969822190145161560200)) (node (lf 385069) (lf 1024097) (lf 385069) (lf 385069)) (node (lf 136901614297241) (lf 3490121) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 46732801122323) (lf 15101206733) (lf 92369580261406) (lf 46732801122323)) (node (lf 2214830097) (lf 127558718357668) (lf 2214830097) (lf 2214830097)) (node (lf 15906250925) (lf 3522833) (lf 15906250925) (lf 15906250925)) (node (lf 95509714816837451367415836) (lf 3408215) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 117110136283269) (lf 1540295949585793046) (lf 15301640227) (lf 117110136283269)) (node (lf 55528357437477) (lf 16712016041) (lf 55528357437477) (lf 55528357437477)) (node (lf 11879686313) (lf 3326245) (lf 11879686313) (lf 11879686313)) (node (lf 1613893) (lf 3342691) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 155655) (lf 55531042021381) (lf 3342701) (lf 155655)) (node (lf 47830433718279) (lf 123709622509781) (lf 1335420) (lf 47830433718279)) (node (lf 88255274414894044026257412) (lf 1941613) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 3959873587) (lf 3326247) (lf 3959873587) (lf 3959873587))) (node (node (lf 1543577607) (lf 647245) (lf 3383707) (lf 1543577607)) (node (lf 7895918115861830975622) (lf 68725987057749) (lf 136351656640566) (lf 7895918115861830975622)) (node (lf 12282290311) (lf 8121147447) (lf 12282290311) (lf 12282290311)) (node (lf 1396180759362289686) (lf 3408183) (lf 1396180759362289686) (lf 1396180759362289686))) (node (node (lf 9887797121270329483268) (lf 15906480325) (lf 123155503644696) (lf 9887797121270329483268)) (node (lf 51129505521685) (lf 15101264032) (lf 15033262176) (lf 51129505521685)) (node (lf 10994736881380318609442) (lf 3227907) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1116994424494424216) (lf 3293515) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 46731190509573) (lf 186923151433748) (lf 123155906297886) (lf 46731190509573)) (node (lf 123705863938201) (lf 15570878630) (lf 123705863938201) (lf 123705863938201)) (node (lf 11142328842871013425166) (lf 3277079) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1433759) (lf 3244381) (lf 1433759) (lf 1433759)))) (node (node (node (lf 1335431) (lf 5839118407) (lf 3391859) (lf 1335431)) (node (lf 47830836371463) (lf 123709622509721) (lf 116559507521576) (lf 47830836371463)) (node (lf 99517413499013) (lf 15906480301) (lf 99517413499013) (lf 99517413499013)) (node (lf 29140480991253) (lf 3522857) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 4765048839) (lf 745551) (lf 9664225296) (lf 4765048839)) (node (lf 1261025489527685140) (lf 105181121531399715726917660) (lf 15033172035) (lf 1261025489527685140)) (node (lf 10920940888539839889416) (lf 136904835801273) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12282290327) (lf 3350935) (lf 12282290327) (lf 12282290327))) (node (node (lf 1543675923) (lf 7449862223) (lf 13087506460) (lf 1543675923)) (node (lf 10671546511) (lf 1876069) (lf 136354743648356) (lf 10671546511)) (node (lf 3288703013) (lf 3326211) (lf 3288703013) (lf 3288703013)) (node (lf 4094074925) (lf 3342673) (lf 4094074925) (lf 4094074925))) (node (node (lf 99516071190675) (lf 14497259668) (lf 12080021539) (lf 99516071190675)) (node (lf 319523) (lf 66527500738601) (lf 319523) (lf 319523)) (node (lf 1450033) (lf 3490073) (lf 1450033) (lf 1450033)) (node (lf 401441) (lf 3211615) (lf 401441) (lf 401441)))) (node (node (node (lf 873787397950718084) (lf 963883583311200390) (lf 3449251) (lf 873787397950718084)) (node (lf 100615582834835) (lf 136903762026649) (lf 11275305000) (lf 100615582834835)) (node (lf 30239724216359) (lf 15839592656) (lf 30239724216359) (lf 30239724216359)) (node (lf 1387141674136010772) (lf 3522863) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 22541666164743) (lf 1695949) (lf 9664692240) (lf 22541666164743)) (node (lf 88520954929289) (lf 53332690001951) (lf 1015875) (lf 88520954929289)) (node (lf 101716705222823) (lf 8389369917) (lf 101716705222823) (lf 101716705222823)) (node (lf 136901614297269) (lf 3522881) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 15944596496403) (lf 1712209) (lf 136349911810076) (lf 15944596496403)) (node (lf 2214846489) (lf 13134550210374361710628) (lf 16644014200) (lf 2214846489)) (node (lf 11879686309) (lf 3383707) (lf 11879686309) (lf 11879686309)) (node (lf 8389107741) (lf 3490133) (lf 8389107741) (lf 8389107741))) (node (node (lf 117110136316053) (lf 52232641372183) (lf 14228414548) (lf 117110136316053)) (node (lf 1368227) (lf 16712016101) (lf 1368227) (lf 1368227)) (node (lf 3288670225) (lf 3178789) (lf 3288670225) (lf 3288670225)) (node (lf 811075) (lf 3514795) (lf 811075) (lf 811075)))) (node (node (node (lf 2483200005) (lf 1477224662940811272) (lf 3219847) (lf 2483200005)) (node (lf 118207768879239) (lf 6376104027) (lf 136351522422836) (lf 118207768879239)) (node (lf 11745435815) (lf 974899) (lf 11745435815) (lf 11745435815)) (node (lf 1499191) (lf 3391797) (lf 1499191) (lf 1499191))) (node (node (lf 2751602697) (lf 6241755205) (lf 92369177608216) (lf 2751602697)) (node (lf 17044376608787) (lf 1843297) (lf 136353669906516) (lf 17044376608787)) (node (lf 483373) (lf 991329) (lf 483373) (lf 483373)) (node (lf 101716973658265) (lf 3162443) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 29139004497941) (lf 15101206673) (lf 98966650126366) (lf 29139004497941)) (node (lf 2214797329) (lf 1062977070777794724) (lf 2214797329) (lf 2214797329)) (node (lf 12684992677) (lf 3490067) (lf 12684992677) (lf 12684992677)) (node (lf 103915996946589) (lf 3473751) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 1237015) (lf 14497276102) (lf 15302156388) (lf 1237015)) (node (lf 29139809902597) (lf 15638241449) (lf 29139809902597) (lf 29139809902597)) (node (lf 11879686289) (lf 3162407) (lf 11879686289) (lf 11879686289)) (node (lf 5704884293) (lf 3391845) (lf 5704884293) (lf 5704884293))))) (node (node (node (node (lf 9518817198302440767492) (lf 954875284410613892) (lf 3285391) (lf 9518817198302440767492)) (node (lf 47832447000599) (lf 136903762043093) (lf 98967321215016) (lf 47832447000599)) (node (lf 99517413531813) (lf 13429788191944845393964) (lf 99517413531813) (lf 99517413531813)) (node (lf 3691405331) (lf 3408169) (lf 3691405331) (lf 3691405331))) (node (node (lf 4764803079) (lf 745549) (lf 83572547584016) (lf 4764803079)) (node (lf 1253401) (lf 68725718556749) (lf 12214829110) (lf 1253401)) (node (lf 6715398561535624495238) (lf 7986667575) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11437512780695877238806) (lf 3506487) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 112711552966797) (lf 1062963875027648652) (lf 136349643374616) (lf 112711552966797)) (node (lf 51131384569877) (lf 15101198496) (lf 136354475212896) (lf 51131384569877)) (node (lf 1433773) (lf 3252619) (lf 1433773) (lf 1433773)) (node (lf 4094124083) (lf 3342667) (lf 4094124083) (lf 4094124083))) (node (node (lf 46732801187861) (lf 186922681532436) (lf 136350046027806) (lf 46732801187861)) (node (lf 123705863938193) (lf 1622182) (lf 123705863938193) (lf 123705863938193)) (node (lf 11879702695) (lf 3375385) (lf 11879702695) (lf 11879702695)) (node (lf 12215238814) (lf 3277149) (lf 12215238814) (lf 12215238814)))) (node (node (node (lf 1597575) (lf 5839052807) (lf 3252619) (lf 1597575)) (node (lf 47832447049751) (lf 136903762043033) (lf 125355600674856) (lf 47832447049751)) (node (lf 125906229502117) (lf 130307497500845) (lf 125906229502117) (lf 125906229502117)) (node (lf 1387141674136125476) (lf 3162411) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 13355901063) (lf 745539) (lf 116557896908816) (lf 13355901063)) (node (lf 1261021641035644936) (lf 105181121517887267174711324) (lf 15302418532) (lf 1261021641035644936)) (node (lf 10920940892388331929608) (lf 16712007896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 101167352037526) (lf 3375425) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3422740499) (lf 6375989263) (lf 116558702215196) (lf 3422740499)) (node (lf 1318945) (lf 55531981545509) (lf 15301836900) (lf 1318945)) (node (lf 4094009381) (lf 3350935) (lf 4094009381) (lf 4094009381)) (node (lf 4094074909) (lf 3391829) (lf 4094074909) (lf 4094074909))) (node (node (lf 117110136283283) (lf 14295793812) (lf 12214255651) (lf 117110136283283)) (node (lf 417827) (lf 7047258153) (lf 417827) (lf 417827)) (node (lf 3288719401) (lf 3522841) (lf 3288719401) (lf 3288719401)) (node (lf 175925887369248) (lf 3277151) (lf 175925887369248) (lf 175925887369248)))) (node (node (node (lf 1409359877) (lf 5436399685) (lf 3506553) (lf 1409359877)) (node (lf 118207768879251) (lf 136904298930329) (lf 12080144436) (lf 118207768879251)) (node (lf 30239321546759) (lf 15839592624) (lf 30239321546759) (lf 30239321546759)) (node (lf 103366442524820) (lf 3277107) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 2751537159) (lf 13826097346) (lf 85772107743256) (lf 2751537159)) (node (lf 101715631349911) (lf 52232909938719) (lf 1597564) (lf 101715631349911)) (node (lf 8560118009301034123400) (lf 1711436585126035516) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107875993) (lf 3547567) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 46730922074131) (lf 12396644407632502292496) (lf 10469998620) (lf 46730922074131)) (node (lf 6509830175) (lf 13134568226422339960868) (lf 6509830175) (lf 6509830175)) (node (lf 12685025453) (lf 3244301) (lf 12685025453) (lf 12685025453)) (node (lf 33538661785629) (lf 3539285) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 99516339626117) (lf 1540295950055694406) (lf 14362001443) (lf 99516339626117)) (node (lf 1351717) (lf 2040041) (lf 1351717) (lf 1351717)) (node (lf 11879702697) (lf 3195173) (lf 11879702697) (lf 11879702697)) (node (lf 1614019) (lf 3162467) (lf 1614019) (lf 1614019)))) (node (node (node (lf 4630683653) (lf 1477237857080344584) (lf 3416479) (lf 4630683653)) (node (lf 118209782161559) (lf 68725718605909) (lf 12080611380) (lf 118209782161559)) (node (lf 100616656707719) (lf 811059) (lf 100616656707719) (lf 100616656707719)) (node (lf 30239992635415) (lf 3506485) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 2751668233) (lf 7315628109) (lf 10201096216) (lf 2751668233)) (node (lf 10404369013426501148690) (lf 6510338141) (lf 14228095060) (lf 10404369013426501148690)) (node (lf 876589) (lf 3162371) (lf 876589) (lf 876589)) (node (lf 136901614280873) (lf 3195211) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 46731190542357) (lf 1744981) (lf 10603749406) (lf 46731190542357)) (node (lf 6509830169) (lf 15637995687) (lf 6509830169) (lf 6509830169)) (node (lf 15906218149) (lf 3178773) (lf 15906218149) (lf 15906218149)) (node (lf 12684984476) (lf 3490135) (lf 12684984476) (lf 12684984476))) (node (node (lf 47830433718291) (lf 14497276054) (lf 16643981347) (lf 47830433718291)) (node (lf 55528894308389) (lf 16712016041) (lf 55528894308389) (lf 55528894308389)) (node (lf 3691421747) (lf 3211559) (lf 3691421747) (lf 3691421747)) (node (lf 6778691653) (lf 3457381) (lf 6778691653) (lf 6778691653))))))
set_option maxRecDepth 65536 in
private def p2749859 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6421fec41f07f9 0x10941ec44d780c6 0xe8e21283a287b3 0x5fc0d2442586ce) (w 0x26413f44d9811e 0xc9c047827a8133 0xe06203838089b7 0xd561aa840b0641)) (q (w 0xe6a205c1e50295 0x107c1e744dd8746 0xf4620a83d089bf 0x52a1b1c3630125) (w 0x5fc0c94107820e 0x138e037801489c3 0x52a272c31f05a9 0x107c1ce415582aa))) (q (q (w 0x1204259801489cf 0xf541fa839e8967 0x13a61338193073f 0x99c1ff840907a5) (w 0xfd41ea43d385aa 0xffe07182c487ab 0x521c9c3930289 0x138a22cc45908c2)) (q (w 0xcec25f446180f6 0xe2420a83b089c7 0x35e06b84388713 0xd121d8c33b0891) (w 0x103e0038391081e 0xd32083c1070331 0xf3c131434d869e 0xfd41ef434f86a2)))) (q (q (q (w 0x9da20ac3a707bf 0xc3411b4439864e 0x7e418d831704a2 0xc6c0ad831489d7) (w 0x13b6143832e82b7 0xc4226cc32709b1 0x49a277c31502b6 0x69a278c167026a)) (q (w 0xfd41dd44f3882a 0xdbe1a9836e8777 0x108227ac1ff04c5 0xd1400343d187a2) (w 0x90c1884345868e 0x87a121c3170636 0xe32188c03f05de 0xd4c1d4431786a6))) (q (q (w 0xe3608e814a868f 0x5121a9c3530741 0xe440a243a1881e 0xea601f821e8723) (w 0x52a1e0c3c10465 0x13ac121440f83ba 0x5ac0d58127026a 0xb7c01880f50662)) (q (w 0x52c18782d8826b 0x6ac0938133046e 0x3d40fc833102d6 0x4ce10882df0062) (w 0x90e1ce841f06d1 0xe1a099c1330269 0x5740cb413587fa 0xe760318192861f))))) (q (q (q (q (w 0xda21dcc4090771 0xcfc003442189be 0xf3c132433f8682 0x6d4198434186a2) (w 0xe2e204838a86a3 0xb7c15e8299065d 0x9ea099c13304be 0xc9c043817f09e6)) (q (w 0x3ac077839c8533 0xf3e19381a8873b 0x682204c0f509e1 0x8520d0c1a9063a) (w 0x6a60fc831b04a2 0x118408e81bf020d 0x41e0fc80f50062 0x6a218ec2df09d9))) (q (q (w 0xc740b3803105be 0x6a41a881268353 0xb7c01880f5020e 0x138a083c13309c6) (w 0xa6425341338266 0x127c0d584c30226 0x82c108833b0662 0x41e08383b105be)) (q (w 0x41c0fc84ed0429 0x41e16f80310266 0x85420482510635 0xcbc198828f0376) (w 0x41c16f803103f2 0x4ce0ae81de820f 0xc407a816b024d 0x6a6275814a82bb)))) (q (q (q (w 0x13740c8429981ea 0xc42048298863b 0x6ac16f815d023a 0xb4a0aec2df0662) (w 0x4ba0d5c193063e 0x340524299807e 0xaac13240a58022 0xb7e148833285a7)) (q (w 0x99a1d8c2f70661 0x284259440983fe 0xbc01881ae8143 0xf461e88336805f) (w 0xb9a230c2590591 0xe7c13444dd8416 0x664099819684d3 0x13b61ec84108267))) (q (q (w 0x1a0aac16902a9 0xf41114169869a 0x13c609281ae869b 0x662279c1e10295) (w 0xedc1da430f861e 0x13de14b8332876b 0x133a169c06705a5 0x7e410a44f983fe)) (q (w 0x81e0fb8206842b 0x49a0fbc1f70411 0x3cc0aa412781ea 0x826180830682ab) (w 0x46a08cc0ed0231 0x3bc0c4411b81da 0xb2e18182ca8313 0x412081c0eb0205)))))) (q (q (q (q (q (w 0x23c1e7410581d6 0xd2e1a58006860f 0x1a1a1c343000d 0xd7402840078692) (w 0x5161c7814480a3 0x6220b2c39502c9 0xe640c44349872e 0xd761de82328313)) (q (w 0x8ca1c7c3bf0465 0xf1411943958786 0x8ce1e38232872f 0xb2a1ccc3fb0595) (w 0xfdc16543bd87f2 0x107c20683208597 0xdb61fa836c8643 0xdca028c3f500a1))) (q (q (w 0xedc1ad4373876e 0x5961db816486b7 0x5121bec41b06f9 0x106c1ae41458836) (w 0xb2e20d82ca86bb 0xdda1b0c41d06c1 0x10741a14377883a 0xe3e20e838e8687)) (q (w 0xe52003c407000d 0xfc41f44395880e 0xd2e1f8834a876f 0xdea1cbc3f1072d) (w 0xeb41c2437b875a 0x7e60fc8014870b 0x521d6c4af0029 0x113400a43bf896e)))) (q (q (q (w 0x4e0098236802b 0x8da005c00b046d 0x3c41cc400f801e 0xe6607883bc846f) (w 0xeb2165c0f10595 0x12141df43ad88fa 0x562258014877b 0xb5a0d5c0ff0355)) (q (w 0x13940c743bf81fe 0x74422b43c381fe 0x6041d043c5839e 0xff41e143a18306) (w 0x4c25943c389ce 0x6921e3c00b001e 0x96c18a43cf811e 0xc8c13c43098612))) (q (q (w 0xfc612c82c087d3 0x13621fac2eb099d 0x9ba18ec17f063a 0x1084135426f83f6) (w 0x137c133426b8166 0xfe60c381a487ef 0xfee01f81ff0445 0x98a050c0a30141)) (q (w 0x100410440a383e2 0xf22200c30106ba 0x7c418843c986ba 0x3ac096440783e6) (w 0x80c1a7440d81da 0xe403080b28837 0x107e1b78418883b 0xb5a225c32b0162))))) (q (q (q (q (w 0xaba226c23d047e 0xd141f3805700aa 0xb4202ac3c1072a 0xfc110423f847e) (w 0x12be01f80b2855f 0x2c009800f0759 0x8e611c834e875b 0xb46180830305a1)) (q (w 0x5be0b781730725 0xcf4180c33b09a9 0xdac1dc82228727 0x139617b8350896f) (w 0xb8227dc2f705c5 0x41e17b84fb020e 0x109605884250341 0x12d21c4c38903dd))) (q (q (w 0xb52051c0a3054a 0x3ac078840d026a 0xa960408424826b 0x52a212c1070725) (w 0xc6c0bcc17d02f2 0x13f607b819889f7 0x576170815d05c5 0x1252147c28f0665)) (q (w 0xa3404c44ff8672 0x140604783e88133 0x992281c3d904f5 0x3bc0d14505853a) (w 0x21c13d41a381da 0x87401d842c8a0f 0x7c40f9825504ba 0x142607282c4843b)))) (q (q (q (w 0x6fc058803f0915 0xc9c0f985068a17 0x143e12e82c68a1b 0x12d2288c3390961) (w 0x19c0c845138672 0x12d419d84ac8a2b 0x146614a83328a2f 0xcba13ec21104f9)) (q (w 0xea4245451b85ee 0x7c403182668753 0x10b410e84fa8917 0x11c4196850b01ba) (w 0xee41f0836f010e 0xc9c0f9850707ba 0xba417d83a8843b 0xee40f8821d0662))) (q (q (w 0xc9c0f9850707ba 0xcb617f8330843b 0x12c21d4c17f0321 0xc9419543dd867a) (w 0x144c28d84b087c3 0x122c10e8496885b 0x7cc28383db09be 0x128414584ab064e)) (q (w 0xa442548297087e 0x87628984b1085a 0x145a1edc1d1031d 0x13b413d421d843a) (w 0x10b619181f30656 0x11c619e83b10961 0x87423881bb07b9 0xf7427b84ac87bb))))))) (q (q (q (q (q (q (w 0x4c21eec21d0376 0xf74288447182ea 0x4840d743dd896a 0x12860ba81ee892f) (w 0x13ba254c1b1032d 0xcba11ac23504b2 0x37c06b42918522 0x16c034816881af)) (q (w 0xe861d0819081bf 0x27e04f828d0501 0xf640d3802d04f5 0x24420c8411068e) (w 0x3ac07783da8503 0xe9c1ef827881d7 0xe9e19384d9011e 0xf6e056841f0655))) (q (q (w 0x4d21efc33b08f1 0x11ac23d803f03fe 0x11cc17482fb05ea 0xf7c0da835105be) (w 0xa5c1ef41358906 0x10ec24181b50666 0x34c1ed4135826a 0xbee19c847e85eb)) (q (w 0x120a199c12305c5 0x4d609a847f0672 0xd46074825d0591 0x70a1efc087034d) (w 0x704147441f8252 0x11ee19d8482851f 0x11ec23c828b0a35 0xc9c23dc4770517)))) (q (q (q (w 0x81a255c13508de 0x3bc1904207848a 0x21c0d383a501e2 0xa2c23b81c10876) (w 0x4d423784ab0762 0x103209ac0ef01da 0x1462122c2e9007e 0x4d417d41c18382)) (q (w 0x139c07541358906 0xa42075c13508da 0x11ac19d8479048a 0x11cc19c847f0372) (w 0x11ba122c0eb070e 0x3bc076824507be 0x11ba076c0eb074a 0x3ae07583a50346))) (q (q (w 0x10ec07581bb05f5 0xce423f83b101da 0x11e414b832e81d7 0x3b617d82f70676) (w 0x68e17f81b90661 0x3bc1ce83550735 0x10ec09a846d01e2 0x3ae24180eb01da)) (q (w 0xffa076c1bb09ed 0xbdc0ae40ef8526 0x3ac191847f01e3 0x3ae24182fb08f6) (w 0xe6209ac3dd087d 0x7d411b415d83ea 0x6ee0fa82ca8373 0x4d20fac50d0269))))) (q (q (q (q (w 0x101c09a42378916 0xa2e191832a848b 0x141a148c327079d 0xbbc1fd42cb864e) (w 0xa06193828085f7 0x8e217fc2a70835 0x6e41aa42398476 0xcbe14d82c48643)) (q (w 0xd42198c087015d 0x78c234433b851a 0xaea1ccc4a7070f 0x98a1cdc38f07da) (w 0x61c0d3439d853e 0xd7c03541a78116 0x8821afc0eb067e 0xec610684390492))) (q (q (w 0xa2a0a6c14d0209 0xf761f483cf89da 0xf7e19183250945 0xf7c25283270981) (w 0x22c048835e87bf 0x96c16343e9810e 0xffe1fe81aa87f7 0x2c2203c18109ad)) (q (w 0x106e041840d81aa 0x1a19fc0eb067d 0x3ac1a1400781d6 0x5a607581688687) (w 0xd2a1a2c0eb0689 0x3ac1c8434b81d6 0x51607581448723 0x1520b7c0eb02dd)))) (q (q (q (w 0x3ac1d0405581d6 0x37e07580de8743 0x3ae22382890981 0x3ac14382950885) (w 0xa1e06f823281d7 0xe32144c1690465 0x37c0dc429581ea 0xd0c1b1438d841e)) (q (w 0x10e6026835e86c7 0x10ee15982b10781 0x137221fc1cf0a29 0x21c0d244438226) (w 0xb8a235c17f064e 0x7fc1fb446d85e6 0xe760ff839c87ef 0x5ce07d81730261))) (q (q (w 0xb521e4c3c904ad 0xd12102c101040a 0x5a216ac391022e 0x5a2237c07f010a) (w 0xf41104473805a 0xd404280ae88ef 0x11ee016812e88f3 0xf7413b802b0871)) (q (w 0xa2c20883d90646 0x20c1ed447f826a 0x98a241c32301aa 0xd5211fc203047e) (w 0xab20a1c1430692 0xab21a4c39507ce 0x9dc237850507d6 0x7c420883d904f6)))))) (q (q (q (q (q (w 0x137c1328267047a 0x8b4156448b8826 0xa2c1fb84128947 0x12ae19c82ac87ef) (w 0x5a413d803508f5 0x76c0f7447b88de 0x5cc097811b0282 0x117a0a0c0a90156)) (q (w 0x874216808303c6 0xa740a0827882e7 0x8cc1d5837f053e 0x83c10683450686) (w 0x13d411c82d10622 0x5cc23d82fb03fe 0xc5c1da818b0646 0x104c1fe84df0832))) (q (q (w 0x105c1dd841107b2 0x15c030805f0516 0x50e18181428283 0x8340b483cd04ad) (w 0x7fc11c8311041e 0x105c1dd841305f6 0x5d402b80610516 0x105c1dd82450282)) (q (w 0xa7402a41418516 0x13d4107823905a2 0xff426f82fb03fe 0x18420b83bb0826) (w 0x5041fb40558496 0xe741194141867a 0x50427f417382d2 0x8e416881728283)))) (q (q (q (w 0x137c17d81ff00aa 0x105c1dd841307fa 0x15602b80610496 0xfdc02a81170341) (w 0xb2c0fa8419068e 0x10441ec808704f2 0x125202ac3230516 0x13d414e823305fe)) (q (w 0xb2c12581f502d2 0x184191808704f2 0xf64248840900ae 0xa2c20984df0822) (w 0x68202ac14100aa 0x21c1658055005a 0x10441a383d90282 0x46a02ac28b0832))) (q (q (w 0x506096813102c6 0x122c1f1824b06b9 0x99c11e8505055a 0x58e20984df04ca) (w 0x11bc0b48035015d 0x76e016812c82e7 0xd6042803504f6 0x4f6082813d0311)) (q (w 0xdfc1bc814106aa 0xd0c1a581b9007e 0x21403f808708de 0x7d61ec827703e6) (w 0x1074122c1ed0261 0x46a13cc0190042 0x534082812f0276 0x53c0f7411b8282))))) (q (q (q (q (w 0xe6217dc14d020a 0x20c04382ff8672 0x92411943ab87ba 0x11bc0038143055e) (w 0x9d403f808703e2 0xc5c0108244879b 0x8f41e6841d0032 0xeec133850508f2)) (q (w 0xc8c0c58411082e 0x137c132841906de 0x9161d5828b0826 0x2ba20ec1ed0839) (w 0x10641b78245007e 0x10ec25542458516 0xcfc1f1834500be 0xc8c20880070286))) (q (q (w 0x21c042806100ae 0x117e145829d0316 0x117c11282a30575 0xfb404183ab053a) (w 0x91403080570686 0x5d412b42a3810a 0x8b415782fb0262 0xd1413a83cd0876)) (q (w 0xde400381430796 0x21c04283430696 0x20c15d422d8316 0xcf4042834307da) (w 0x98c1168225044e 0x104402a83230546 0x137c20c8317076a 0xa2c20b83bb0826)))) (q (q (q (w 0x2a402b80610756 0x46a054c2450156 0xfb41f783770702 0x8bc115818b0576) (w 0x20c05580a90146 0xc5c02a8087010a 0xa2c20984df0832 0x28e12280610756)) (q (w 0x11ec0b4814d0069 0xde408d403586f6 0x2a61a1834b06fe 0x10b413d803f041e) (w 0x10441ec806100ae 0xc8c1458419062e 0x5bc27e81308157 0x6e41a58355030a))) (q (q (w 0xaec118803f041e 0xca4055819d0386 0x9ec1258053014e 0x10b401a83f30756) (w 0x91403080570146 0x106418b841107b2 0xa2c191818b00aa 0xfc20d4035867a)) (q (w 0x10641b7803500ab 0xb0c26240358516 0x4b40a6812e8147 0x9ec10c80ae8157) (w 0xd427f40af84ce 0x44c0d784a6806b 0xd540c0816f0532 0xfac03e82ad0462)))))))) (q (q (q (q (q (q (q (w 0x5741b780c102e6 0x7cc042807f0696 0x21c11e83d904ee 0x137c133826503ea) (w 0x104420c83170826 0xce419183dd0516 0xa7c11940c187ee 0x83406c845308ae)) (q (w 0x5cc06082190166 0xf7403f841906de 0xf64191827703e6 0x994133823d0822) (w 0x9e4145841309be 0x106418b836f04ce 0x306145841309be 0x18c097c339093d))) (q (q (w 0xd40e280c102e7 0xab2060c329014e 0x28c119418b8462 0x2cc12a8249019e) (w 0x11bc01f82af0536 0x7c4053827304ea 0x14141ec825f015e 0xc8c1328267047a)) (q (w 0x104c26f841906de 0xa2c20b83bb0822 0x5ca051c0c10652 0x1072051c0a3006a) (w 0x99c010813106de 0xc5c20984df00c2 0x28c01c828b0832 0x28e10682328073)))) (q (q (q (w 0x122201cc33d0071 0x116c057808703c6 0x10641b783230906 0x121c031841107b2) (w 0xa2c20984df0072 0x67c0554035806a 0xe1408d40af86aa 0xd540dd81b906ea)) (q (w 0x2ba054c0a9009e 0x5a41a581b906f2 0x4d410c80a90116 0x6cc0d740a98056) (w 0xf7410080a88183 0xf6413b8419062e 0x2a6191828b0822 0x5ce100820d0511))) (q (q (w 0x104c26f80a904cd 0x2a601a83f70516 0xa220ddc33909a5 0x70e03282a10552) (w 0x71600b801d0261 0x7c622481b3094d 0x109c0f9c0e70a1d 0x129a0fac445086e)) (q (w 0x88a113c3390182 0x7d2115c20d0792 0x4b40ba8113044e 0x11fc00b801d038a) (w 0x106418b83dd00fa 0x8340e142278516 0x89c03280070286 0x9dc015804d026a))))) (q (q (q (q (w 0xc8c145841107b2 0x38c287414387ba 0x11a42648435044f 0x8be1818354845b) (w 0x8b4153829f0456 0x4b40ba819f03ea 0x11fc00b801d038a 0xc5c1ee8261026a)) (q (w 0x9dc20b83bb0832 0xf640a185010646 0x7ba00ec28b0822 0x1122062c0c7018a) (w 0xaac0628175045a 0xd40a18501003a 0xf6420c83b50152 0x652062c28b0822))) (q (q (w 0x822063c0f9039a 0x8640a040f982a6 0x54e17982e08287 0x3fc0b9829f099e) (w 0xdfc0a1820b047a 0x106418b81350686 0x104c26f826504ce 0x10441ec82770056)) (q (w 0x8ae1ee83230516 0x2240c883350731 0x7ac09842318306 0x8ac07e8019032a) (w 0x137c13282670462 0x106418b83530826 0x8ae0dd83dd0516 0xab41f1820d06b9)))) (q (q (q (w 0xe5c0ae4231847a 0x2a2122c355041a 0xd52115c0350456 0x9e61918257871a) (w 0xa2c20880ff031a 0xbcc1724289826a 0x5bc0958113099e 0xe341aa83390302)) (q (w 0x106418b84110646 0x1a41a5820b0516 0xf0a14cc13500b6 0xa6422682d701f2) (w 0xa2c20983fd0512 0x4d401580df080a 0x62a07cc33904c2 0x19c19c80f90452))) (q (q (w 0x4d401580df07d6 0xa2c13c841081f3 0xc5c0a18135031a 0xac1a1837f0832) (w 0x98c09a805b00d2 0xa2c20984df01f2 0x9dc07c826303fe 0xf74191841107b2)) (q (w 0xd4145841309be 0x31424f40f98456 0x5340e981ee818b 0xde40a180d3020a) (w 0xd8c1a1834b06fe 0x314131801f0872 0xce407c8035026a 0xc5c1da822b009a)))))) (q (q (q (q (q (w 0xac20984df0832 0xa2c20883d904ee 0x13d2015c3dd0646 0x137c19c80f9018a) (w 0xae015828b0826 0xd5207cc2250945 0x138407f814382ba 0xe420c5c32302fe)) (q (w 0x72c0c6c12b022a 0x5fc0c781eb039a 0x104412b818a83a7 0x10641a9834b0646) (w 0x74c07f817f0516 0x8bc20c8353062e 0xc8c145841102fe 0x22c01a8135068a))) (q (q (w 0x3f4270418b8122 0x5bc0c640fd80d2 0x5fc0c781cd0396 0xd4c07e818a831b) (w 0xa6a0c5c28b0832 0x132419482c5045a 0x85c02581ef019e 0x1240e182630432)) (q (w 0x4ec09f814f02a2 0x9cc12f8105029a 0x10641ad83b5011e 0xd64145841309be) (w 0xd2c1068379068a 0xd52024c0910116 0x98c10c812d033e 0x1241a5815d018a)))) (q (q (q (w 0x9dc0c580a908fe 0xc5c20984df07b2 0x104404580910832 0x4d401583dd0516) (w 0x2ba024c323006a 0x12415582630432 0x137c20c831702ba 0x62c054847f0826)) (q (w 0x4d4045834b06f2 0x9dc1ee8091006a 0xac145841107b2 0xb440e140498646) (w 0x83402481ff09ea 0x137c048808b026a 0xd423f841307fa 0xf6413b818b0152))) (q (q (w 0xf74191828b0822 0x89c22e40498056 0x5d400e842b0936 0x194131817503ea) (w 0x2a4024801f038a 0x137c1ec82770316 0x104c208808f062e 0xac14583dd0832)) (q (w 0x91200ec0350646 0x72015c1730306 0x95423b401d867a 0x12628782c7086a) (w 0x3a41e284a10869 0x112402480cf01ca 0xaa025c2750992 0x9ec269802b841e))))) (q (q (q (q (w 0xed409a83230096 0xeec20883d90832 0x99411e8505082e 0xa2c20984df04ce) (w 0x12c15a83988097 0x7f410781728097 0x9ec04680de8153 0x16c0fe80a90466)) (q (w 0xd32057c2b9056e 0x143c163843504aa 0x3940f18469015e 0x316033845709a6) (w 0x314074c33d0991 0x4d41918449094e 0x105c1dd841107b2 0xd400e804b0516))) (q (q (w 0xacc1db80f88097 0x82420081cf0806 0x14140638195089a 0x31e07f82650356) (w 0x4b2013c02703b5 0xb3427c4105804a 0x11340e68400825b 0x4b413183bf0786)) (q (w 0x31426482b30562 0xf641918449094e 0x3fc20b83bb0822 0x104c26f83fd018e) (w 0x74145841906a6 0x412062c035026a 0x9e013827b0052 0x882025c0c50095)))) (q (q (q (w 0x60c0b440c5806e 0x9ec045833e818f 0x8f4156823107c6 0x4b60458050820b) (w 0x30c096834b0285 0xc8c20880fd082e 0x9940bf81910502 0x10641a9841309be)) (q (w 0x22c13d413b8516 0x41421d83450056 0x99c282823d0276 0xf6420984df04ca) (w 0x8bc20c835301fa 0x5fc14083230822 0xc84208402b8516 0xa0401580df0646))) (q (q (w 0x74145813502fe 0x632015c0350096 0x138402d834b068a 0x8bc140802b01fe) (w 0xc8c025817f01fa 0xc5c2088035026a 0xce4145841906a6 0xae4049827a8057)) (q (w 0x1c11983650496 0x16c034813501be 0x83c01b821e800f 0x9ec10c811a8097) (w 0x32202dc169009e 0xe541f382ad03da 0x71c15f81350262 0x6400d81890392))))))) (q (q (q (q (q (q (w 0xe0c02d80030042 0xc8c1cb823306f2 0xdcc18b83d9026a 0x99c11e85050832) (w 0xa2c20984df04ca 0x641c081408007 0x24c1b183650042 0x92c15c827b009e)) (q (w 0xf6409a83230006 0x137c1338419062e 0x4f2001c28b0826 0x924062401b86f2) (w 0x9c00d83970496 0x8f400180050002 0xeec13282670a0a 0x104c20b831709be))) (q (q (w 0x4d4191828b0832 0xac00e803507b2 0xc208828a8007 0x224028400389a6) (w 0x640a04005817a 0xaec00281690042 0x8cc1a4838307da 0x1611e8397071e)) (q (w 0x4d400282b90731 0x106418b8417006a 0xc8c0018411045e 0x994133801d0a0a) (w 0x16145841309be 0x92413d80250441 0xa413d401b8496 0xde410780370156)))) (q (q (q (w 0x14000801b072e 0x9941338505047a 0x137c1ec822f0776 0x104c2088417062e) (w 0x4d4191828b0832 0xc015801d006a 0x137c15f82648007 0x74001828b0826)) (q (w 0xc3c07984f28007 0x129c0f880058332 0x96029801b893e 0x92013c0590385) (w 0xe001802b006a 0xa4413d818702e5 0x11b42654025811e 0xc1c0898117004a))) (q (q (w 0xf6420c83470646 0x99c11e85050822 0xa2c20984df04ca 0xa604583f8804b) (w 0xeec1cd824b0091 0x11a407184d3082e 0x9422480378992 0x9941338505047a)) (q (w 0xa2c20984df026a 0x126089846c804b 0x10641a384cf060e 0x124055404f8516) (w 0x83c10c833f06ea 0x133c1458419062e 0x14402481a680a3 0xa2c20c83470646))))) (q (q (q (q (w 0xbcc16d4049899e 0x67c0b7812b01ee 0x134c0dc8355030a 0x2440b4834b099e) (w 0xc8c024827b009a 0xf6420c8317026a 0x7c0fd828b0822 0x740158003004a)) (q (w 0xd34116401f806a 0x98c14e80370476 0x137c09a8449003e 0xa2c20b83bb0826) (w 0xd400e8003009e 0x3d4236847c8007 0xce419e8002803f 0x137c27a40038252))) (q (q (w 0x96001828b0826 0x3941a6850f0869 0x9c1a484570472 0xe409a82610096) (w 0xa2c20b83bb0826 0xcf419c84c9053a 0x9e094801d0572 0xe6401384f904cd)) (q (w 0x104c26f8003059a 0xce401284490516 0xef2013c1290072 0xfa40d240498026) (w 0x8fc0808267063e 0xc8c1a4844d0406 0xc01c81350056 0x137c20c83470672)))) (q (q (q (w 0xcf4145841307fa 0x4a400e829d004e 0x89415c80368057 0xc7c1028344809b) (w 0xc1c1488029022e 0xac15480370782 0x1124012829d009a 0xe409a801d0646)) (q (w 0x10641a383390006 0x4a4145841307fa 0xce42698027067a 0xc01a843c8007) (w 0x48417c82e4803b 0x9e0bf8280804b 0xbe4170402b81be 0x42c17e82da806b))) (q (q (w 0x42418582dc806f 0x6c400e403985fa 0x11cc13d401d8366 0x8cc04783070052) (w 0xcc1d8404d8736 0x3c02440338172 0xdc27c40498016 0x104c26f826303f6)) (q (w 0xc19c84950516 0x794242814a806f 0xa4423484f90072 0x1254253849f02fe) (w 0x137c13181fb0672 0xcac20c8413068e 0xe60018323006e 0x125a012c20b0049)))))) (q (q (q (q (q (w 0x11a2027c27b00fa 0x99413181e3015e 0x104c20884df07b2 0x12d401b832b093e) (w 0xde19180390672 0x9ea01cc02900d5 0xadc0264051841e 0xafc01b404d8572)) (q (w 0x16e1e782ca80b3 0x39c058803b0869 0x10641b78087019e 0x132422b832f0516) (w 0x97c19c84a70892 0xe6a034c32904e6 0x21c1ed824b01a2 0x129c224805f00b6))) (q (q (w 0xc8c03482ab0552 0x16410e8037053a 0x5e00b822280b7 0x137c1dd82670072) (w 0x10642098417068e 0x8f41f683610516 0xc8c1cd82bb0476 0x29c10e8037053a)) (q (w 0xe602d805905fe 0xb1c09c831305b9 0x80410d406985fa 0x9ec048808b067e) (w 0x104420b83d90776 0xce407c83e30516 0xc8c01c824b0492 0xbfc10e8059006e)))) (q (q (q (w 0x1ae07184688073 0x1f424a81bd0065 0xc191824b04f6 0x13e408580688067) (w 0x12540de83bd0082 0x7ec039806d0006 0xeec019805304ce 0x137c20883d9082e)) (q (w 0x1324035828b0826 0xe415582a90736 0x16401b829d05fe 0x1322019c05b043a) (w 0x2a413340398672 0x134014827b00ca 0x10441a384df07b2 0xaa414584190826))) (q (q (w 0x19619c84a6809b 0x9ec016801706bd 0xeec183802904ce 0x105c1a384df07b2) (w 0xa2c20c84130822 0xc8c1a4823b047a 0x13404780a7043a 0xae419c8065011e)) (q (w 0xc8c10e805b0066 0x5e02c8037053a 0xb625481dd09e5 0xce07a80a5035d) (w 0x13604d811f0181 0xb202dc0030929 0xe1c019848300a6 0xe1a016c27303c6))))) (q (q (q (q (w 0xb422b805f0906 0x7602d801d0892 0x6e053819d0035 0x1b4039804d0779) (w 0xce402d801d0036 0x52a00bc12f002e 0xd1200dc17702f6 0x64c13380210052)) (q (w 0xc8c013817f0056 0x137c20c8353068e 0x164264401d8826 0x37c13340298672) (w 0xe6c15d823d07e6 0x741f2402b853a 0x9c01580f907d6 0x59200ec41309be))) (q (q (w 0x7341be81450232 0x9341f1818103d2 0x2cc0c98195049e 0x840008349055a) (w 0x99c0b1823d0032 0xdbc1a984df046e 0x18c19584190826 0xc19183390892)) (q (w 0xaf400b8037053a 0xce422440018052 0x1140b881ee8033 0x2fc06481510742) (w 0x841a2835706e2 0x73c06c8407032a 0x92c13d808500fe 0xf6411b82670736)))) (q (q (q (w 0xed41a9837309be 0xcac20c84130822 0xaf414e83230892 0xaac00b80670052) (w 0xae01b80010552 0x1124191808305e9 0x403382ab0056 0x142000c017006e)) (q (w 0x804063402b811a 0xac00382670322 0x4d415c82330646 0x1254012821a800f) (w 0xae41a4823b047a 0xc0328339070e 0x29c09a82bd053a 0x414584170776))) (q (q (w 0x13a012c0370052 0x6dc003839b0496 0x137c1ec805b094e 0x1064209841106a6) (w 0xaac15481cf0516 0x40538135004a 0x5c01b829d0646 0x72000c029057a)) (q (w 0xaf401b833909b2 0xd1c0ce821d0052 0x5c00083e10832 0xd541678102800f) (w 0x75c096833f06ea 0x64413380210186 0x137c003806709c2 0x104c208841706a6))))))))) (q (q (q (q (q (q (q (w 0x9c0bf821d0832 0x5c000819d07c2 0x601b80030646 0x1122003c33d0071) (w 0x82c01a401780c6 0x9dc0018339092a 0xc8c145841107b2 0x1840b440018002)) (q (w 0x964163400380ae 0x60dd8000803b 0xb4c15581d907a1 0x115402f84468043) (w 0x9e0ad814a804b 0xb6c16c8023040d 0xae25b80b08053 0x7e2016c29505c5))) (q (q (w 0xe7c21f402f805e 0x9641e3403385a6 0xd607283fb058e 0xde26d84150521) (w 0x11607f81ff09d1 0x7fc022831f07a5 0x3fc266404581fe 0x13e1218194809b)) (q (w 0xb62022c2ef0089 0xfc198405185e6 0x37401d80b280af 0x16e0b5846c80b3) (w 0x18617882eb091d 0x6e00d84eb0059 0xb617684e707fd 0x10ca032c05304dd)))) (q (q (q (w 0x51c0f3403b8076 0x17402780b280d3 0x36407f804f839e 0x1f601e847080d7) (w 0xc410a407f81ee 0xb52042c2e105c6 0x3542144089822a 0x844170408b81ba)) (q (w 0x54c018846c811b 0xf41c481308063 0x138c25c403d82ea 0x5f418d409181da) (w 0xf421782f704ba 0x11d427981d101aa 0x3fc17780910882 0x24625f81e308c6))) (q (q (w 0x123404884e50931 0x1202048c4bb0346 0xce4242409381e2 0x108420440938126) (w 0xb82054c057014b 0x13a00dc2f90036 0xa5c28d404f81b2 0x8e01181f68157)) (q (w 0x232044c1850111 0x1bc01440af85e6 0x43c16c81610336 0xb8c00881230296) (w 0xb64185814a8053 0x3d409281f90222 0xa417182e10666 0x26e04d84f08053))))) (q (q (q (q (w 0xb9a014c2f30051 0x7a05cc1250426 0x7e40a9401f85d6 0x2f6009800f0016) (w 0x2fe0a5816705c5 0x96c05e82eb0759 0x524174815b04b2 0x18402d814a817b)) (q (w 0x94a00dc01f0036 0x2f400d401f84b2 0xc3412340018002 0x4261401b808e) (w 0x11e149828d097e 0x4ca02dc25b0091 0x11c03980bb01ca 0x3c400084d4808f))) (q (q (w 0x2ee26a80e900c3 0x132205ec33d09a9 0x18605d8061020e 0x2ee04e80970779) (w 0x1d413882410581 0xa4c1f840c18526 0x30626480c10092 0x30419e81c109a9)) (q (w 0x1cc036802e8183 0x30e14784d4805f 0x12fc030828f0985 0x16a05ec0bd0182) (w 0x130c14682c908c2 0x30425f80e900c2 0x12fc03084c30186 0x30c261405b8182)))) (q (q (q (w 0x30e06084bf00c2 0x130c05d80b5008d 0x16c06084bf00c2 0x9fc26140478186) (w 0x2d606084bf00c2 0x2d402d80b7008d 0x132403084c3051a 0x11e06084bf017a)) (q (w 0x2ca02dc0d904d5 0x29601f80d9014a 0x140a059c3390939 0x3c405940b5864e) (w 0xce426140b3893e 0x2ee0d98004816f 0x12fa044c1870111 0x113a05ec4c300c2))) (q (q (w 0x1122060c4510002 0x17c02d40c3808e 0xc051405b8556 0x652001c04b0622) (w 0x3fc0ec806704d2 0x83c143404b8556 0xdc18e82b70572 0x5fc0ce821d074e)) (q (w 0x69404481a0806f 0xd3a044c19d043a 0xdc1d282a703fa 0x17c052403789b2) (w 0x28e040840c80bf 0xea2044c3a30111 0x11aa052c0ad0486 0x6fc05940ad8746)))))) (q (q (q (q (q (w 0x1e603c80b2818b 0x31e07884ff0925 0x2ca038c0710165 0x43405940c983ba) (w 0x37e0cb80b281a3 0x2ca071c1b50165 0x66c059407580ea 0x1de03b80b281cf)) (q (w 0x2ca036c06d0165 0x1cc059406f80de 0x1ee03d80b280e7 0x2ca074c1b30165) (w 0xc3c05940ed881e 0x1600280b281e7 0x2ca014c0290165 0xbc0594047808e))) (q (q (w 0x30e06180b2805f 0x12f2059c0bb0165 0x3841fd40bb81e2 0x306060845481eb) (w 0x29207cc0f10981 0x34407340a5810e 0x18c02c40d18192 0x3f605b84c080b3)) (q (w 0x12ca081c32d018d 0x31a04bc097013a 0x38c16f40418082 0x78407680de813b) (w 0x37e074809300e2 0x111200cc019088d 0x35e06b846501aa 0x22a01cc039098d)))) (q (q (q (w 0x22e06781e30a1e 0x22e04580f10031 0x22e04581e301ad 0x1b400a80d308b1) (w 0x26c06f800500e6 0x1604581e301d2 0x10c42198001085d 0x354223400181b6)) (q (w 0x364223401588ce 0xce41de406d88aa 0x4600883bc8117 0x182017c0e9005d) (w 0x3cc0a54037806e 0x35e0bd80c68137 0x31a06cc2fd018d 0x5dc06340df85f2))) (q (q (w 0x10e02180c681c7 0x31a076c1b7018d 0x4840634105823a 0x31606280c6820f) (w 0x49a063c137018d 0x12ca084c16b0252 0xb8a045c08b01e2 0x13ca085c10701be)) (q (w 0x1dc068410d890a 0x35c071814a80ef 0x35e0e883a881a3 0x31a025c1ff0095) (w 0xe2063c10701be 0x34008403981e2 0x41417140098012 0x4c045400d81be))))) (q (q (q (q (w 0x2ca005c00b001e 0xc24024400f805e 0xb82008c2f3015e 0x37c00680d10352) (w 0x12407283fa801b 0x19c14683f108ae 0x11405e84bf002e 0x3d42344013897e)) (q (w 0x17c22584570102 0xfc0038339064a 0x91c01180e6802f 0xc640aa815902ae) (w 0x5c253810d061a 0x4c06182c7019e 0x133c00483f5001a 0xce425f80bd0022))) (q (q (w 0x79a006c00704b6 0xa0c0b581ad019a 0x12410882e7003e 0xce400380bd001a) (w 0x9440b58026801b 0x54c2368011042a 0x4600482f30062 0x112c04380830731)) (q (w 0x21419180df007e 0xa140678449016e 0x96c16082c70526 0x1c19c800d0092) (w 0x5e142827c8027 0xc141df80650059 0x1f421a81790632 0x964267800901fe)))) (q (q (q (w 0x104c1fe8419062e 0x8d406f83230656 0x4c00b80b70022 0x7e19c8007001a) (w 0x107c02b805301e5 0x11a40f1840b094e 0x30c023803f0836 0xcac20c836f003e)) (q (w 0x37c00b80b70646 0x340048013046a 0x1c19483390022 0xce4003801107ea) (w 0x261798308800f 0x3618d815b017d 0xc62008c2590015 0x142009c25b061a))) (q (q (w 0x10c04540178616 0xa34284401f8082 0x24c007809e8047 0x7c06880c6801f) (w 0x41c07681af012a 0x9e12d800a803f 0x13aa016c00d011a 0x37c20582e101a2)) (q (w 0x10613e800a805f 0xc623680310211 0xb2004c0090015 0xc02016c09301be) (w 0x96c020404381e2 0x11614280418582 0x10c07884c7097a 0x1260f98432808f))))))) (q (q (q (q (q (q (w 0x38400e80f50015 0x10c07884c7003b 0x13540e881ee80a3 0x1641b683b302ea) (w 0x111c01681f30866 0x131c0238051002a 0x131c01180f10086 0x1352023c0f10086)) (q (w 0x131c14284bd0556 0x3c402384550086 0x3c402184c70082 0x10c01684c68083) (w 0xb041f88026805b 0x131a021c28d004f 0xda425740478602 0x13ca028c4bd0682))) (q (q (w 0x24c0bc40578126 0x17e049809a80b3 0x3200fc093003d 0x24c017400d8126) (w 0x1960228046805f 0x1b402e804500a1 0xb4023804108aa 0x3740244067888e)) (q (w 0x19425e806300a2 0x11c020802d00ce 0x10c263402d888e 0xb6078802d0602) (w 0x17405281e30949 0xb403684c108aa 0x10626a81d1088e 0x294021c10b0949)))) (q (q (q (w 0x130422a806d00ba 0x13540e88447005a 0x14600e80468093 0x1364021405d8092) (w 0x111c20d83670746 0xea021c02d0982 0x174233804303e6 0xee02384470092)) (q (w 0x5a020c0510081 0x1ac02784cd01ee 0x2b42528057007e 0x119c01d805506ce) (w 0xb42608041088e 0x7cc2508432802f 0xdb41d9801708aa 0x104233801500aa))) (q (q (w 0x111c01684c10076 0x5e26a81d1008e 0x5c18080ef098d 0x131c149826c8077) (w 0x35c02980170602 0x135426c83a509ce 0x1304252803b08ce 0xbc233403b805a)) (q (w 0x1840e884d1006e 0x12f4252802d0982 0x7e00b801f0076 0xdc017c01d08cd) (w 0x184019845503a2 0x12940bf803b097a 0x131c01684c109a2 0x96c1e3402d8602))))) (q (q (q (q (w 0xc0426383f10582 0xde14983508067 0xc0426382930065 0x13401e4033802e) (w 0x96400682e905e6 0x119c06981cf003e 0xc04263802d03c6 0xcc25e402d88aa)) (q (w 0xb400484cd0096 0x115418084c7003e 0xbcc18a402d89aa 0x12c01084cd060a) (w 0x10cc12e8037097a 0x5c22a84d5005a 0xd418084c7003e 0x3c400b8301098e))) (q (q (w 0x96c0084017800e 0x2412c800c8023 0x7e00384d48013 0x8605a84430341) (w 0xe2016c09704fd 0x1c0234033884a 0xd406c8008806b 0x240ce80308013)) (q (w 0x2401484a48013 0x260788017000e 0x12f2014c0610985 0x5c0644031800e) (w 0xee00b80e68073 0x1ba020c01700f1 0x5c0394043802e 0x12600b807a808f)))) (q (q (q (w 0x3a2025c01701e5 0x5c038404d802e 0x14600b8074809f 0x17a02ec0170189) (w 0x5c002405f802e 0x18600b809c800b 0x3a031c01700ed 0x174081400f802e)) (q (w 0x17607884a4802f 0x22a032c0f109a9 0x9aa021c0430092 0x12f401282ab03fe) (w 0x32012c455014e 0xe4c26380df0022 0x111a006c017000e 0x1c05d401781e2))) (q (q (w 0x1c07580268093 0xc40558440804f 0x3ec080808880cf 0x7540f7803d075e) (w 0xbbc0ba808f08aa 0x10cc23380cf01ca 0x133425283df09aa 0x3bc00882c709a2)) (q (w 0x3413980ab006e 0x9c00380170012 0x15a00bc03300ce 0x144013c04d0096) (w 0x5c03380610032 0x11407c40178066 0xd9c1d180208033 0x29c00a80218162)))))) (q (q (q (q (w 0x560068087007e 0x1b4010403781e2 0x740788087014e 0x174006803f006e) (w 0x5c02480070032 0x1fc21940198066 0x10401c81f30076 0x2400684cd05de)) (q (w 0x2e4021803a803b 0xc64005815f02c2 0x7540f7816d0026 0x184002801d08aa) (w 0xecc02b801100ca 0x106c1b5836d0716 0x11426081e308ce 0x5c01f8061000e))) (q (q (w 0x4e00680190066 0x6400980910061 0x97c009c0090066 0x660278026802f) (w 0x11c03481df0075 0x32c01e80f7005a 0x36c14684cd05de 0x11540ea833b0866)) (q (w 0xd400f80070046 0x119a00ec009001a 0xd4003801d0132 0xee426e8310803b) (w 0xa94051811306d6 0x1c26681ff01aa 0x24009800d007e 0xfc02d8455005e)))) (q (q (q (w 0x7fc252801d088e 0xd400f8007099a 0x76004800d0026 0xa0c108801b0015) (w 0x4403181f70142 0x15c223803f004a 0x7c00e8005001e 0x5c0038035099a)) (q (w 0xb1a005c00d0012 0x7ba007c0e50022 0xc640b680590002 0x108c0088337060a) (w 0x98c1eb83d5076a 0x7fc01481d50556 0x4c00b8007099a 0x79402f40018012))) (q (q (w 0x107c054801500a6 0x4060800f088e 0x3f401a84cd094a 0x4c00680070016) (w 0x302007c009002e 0x600b80190002 0xee4204839d0005 0xda41b5823909be)) (q (w 0x119c04180550056 0x4223803f03c6 0x3c00281ff05de 0xd400580fd0052) (w 0x1c26884cd0962 0x3c4009800d0012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2749859 : (runProg 5 (evenMask 217) (s2749859,get4 s2749859 0) p2749859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u125 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u123 123) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3262 u111 111) u119 119) u123 123) 127) u128 128)
  have u93 := (R u125 (R u95 (R u85 Z1488 85) 95) 125)
  have u31 := (R u95 Z1553 95)
  have u117 := (R u125 (R u101 (R u85 Z2746 85) 101) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have good : Claims4 f s2749859 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u36 Z1727 36),Z3810,(R u1 Z3 1)⟩,⟨Z518,(R (R Z2221 u111 111) u123 123),Z4012,Z518⟩,⟨Z899,(R u37 (R u21 Z2710 21) 37),Z899,Z899⟩,⟨(R u57 Z1242 57),Z3503,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z45 1),(R (R u36 Z1843 36) u44 44),Z3876,(R u1 Z45 1)⟩,⟨Z554,Z2336,Z4051,Z554⟩,⟨(R u115 Z971 115),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1362 u28 28) u31 31),Z3570,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨Z175,(R u101 Z1932 101),Z3929,Z175⟩,⟨Z671,(R (R (R Z2482 u110 110) u111 111) u128 128),Z4130,Z671⟩,⟨(R u21 Z1050 21),Z3318,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1436,Z3665,Z1436,Z1436⟩⟩,⟨⟨Z474,Z2135,Z3968,Z474⟩,⟨Z807,(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123),Z807,Z807⟩,⟨(R u85 Z1111 85),Z3413,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3724,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1762 u100 100),Z3830,(R u65 Z22 65)⟩,⟨Z525,Z2253,Z4018,Z525⟩,⟨Z922,(R u120 Z2791 120),Z922,Z922⟩,⟨Z1256,Z3510,Z1256,Z1256⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1876 37),Z3897,(R u1 Z102 1)⟩,⟨Z566,Z2347,Z4081,Z566⟩,⟨Z989,Z3052,Z989,Z989⟩,⟨(R (R Z1366 u28 28) u31 31),Z3579,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z1960 37),(R Z3938 u126 126),(R Z326 u5 5)⟩,⟨Z692,(R (R Z2486 u111 111) u128 128),(R Z4139 u126 126),Z692⟩,⟨(R u85 Z1061 85),Z3323,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R u21 Z1464 21),Z3689,(R u21 Z1464 21),(R u21 Z1464 21)⟩⟩,⟨⟨Z479,(R (R Z2142 u41 41) u58 58),(R Z3979 u126 126),Z479⟩,⟨Z821,Z2647,Z821,Z821⟩,⟨(R u95 (R u85 Z1157 85) 95),Z3433,(R u95 (R u85 Z1157 85) 95),(R u95 (R u85 Z1157 85) 95)⟩,⟨(R u32 Z1620 32),Z3747,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u115 Z1808 115),Z3858,(R u65 Z31 65)⟩,⟨Z532,Z2261,Z4028,Z532⟩,⟨Z929,(R (R Z2804 u117 117) u126 126),Z929,Z929⟩,⟨(R (R Z1311 u28 28) u58 58),Z3521,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1885 37),Z3908,(R u65 Z130 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2383,Z4097,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1015 u28 28),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1422,Z3616,Z1422,Z1422⟩⟩,⟨⟨(R Z429 u41 41),(R u101 Z1985 101),Z3951,(R Z429 u41 41)⟩,⟨Z778,(R Z2562 u58 58),Z4156,Z778⟩,⟨(R u21 Z1082 21),Z3331,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u32 Z1513 32),Z3710,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z497,(R (R Z2169 u110 110) u122 122),Z3991,Z497⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2667 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1190 32),Z3445,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3756,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1822 36),Z3864,(R u1 Z39 1)⟩,⟨Z545,(R Z2271 u100 100),Z4039,Z545⟩,⟨(R Z960 u51 51),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z960 u51 51),(R Z960 u51 51)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3560,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z155,(R u37 Z1906 37),Z3919,Z155⟩,⟨Z612,Z2400,Z4115,Z612⟩,⟨Z1041,(R u64 (R u32 Z3277 32) 64),Z1041,Z1041⟩,⟨Z1429,Z3656,Z1429,Z1429⟩⟩,⟨⟨Z466,(R u120 Z2045 120),Z3962,Z466⟩,⟨(R u32 Z789 32),(R (R Z2589 u113 113) u122 122),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u85 Z1105 85),Z3385,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1519,Z3716,Z1519,Z1519⟩⟩,⟨⟨Z504,(R (R Z2193 u41 41) u44 44),Z3999,Z504⟩,⟨Z894,(R u120 (R u115 Z2680 115) 120),Z894,Z894⟩,⟨(R u120 Z1218 120),Z3495,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3773,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1729,Z3816,(R u1 Z5 1)⟩,⟨Z519,(R (R (R Z2222 u105 105) u111 111) u123 123),(R Z4013 u126 126),Z519⟩,⟨Z906,(R u37 (R u21 Z2719 21) 37),Z906,Z906⟩,⟨(R u57 Z1245 57),Z3505,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u36 Z1844 36) u44 44),Z3878,(R u65 Z70 65)⟩,⟨Z558,Z2340,Z4055,Z558⟩,⟨(R u115 Z980 115),(R u57 Z3002 57),(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1363 u28 28) u31 31),Z3572,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩⟩,⟨⟨Z181,(R u101 Z1934 101),Z3930,Z181⟩,⟨Z681,(R (R Z2483 u110 110) u111 111),(R Z4131 u126 126),Z681⟩,⟨(R u21 Z1057 21),Z3319,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1445 u96 96),Z3666,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨Z475,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3970,Z475⟩,⟨Z810,(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123),Z810,Z810⟩,⟨(R u21 Z1130 21),Z3424,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3742,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1765,Z3833,(R u65 Z23 65)⟩,⟨Z528,Z2255,Z4020,Z528⟩,⟨Z924,(R u120 Z2792 120),Z924,Z924⟩,⟨Z1288,Z3512,Z1288,Z1288⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1878 37),Z3901,(R u1 Z103 1)⟩,⟨Z567,Z2348,Z4083,Z567⟩,⟨(R Z1011 u28 28),(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u95 Z1372 95),Z3601,(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨Z376,(R u37 Z1969 37),Z3942,Z376⟩,⟨Z724,(R Z2511 u51 51),Z4142,Z724⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u93 93) u117 117),Z3325,(R (R (R u85 (R Z1075 u69 69) 85) u93 93) u117 117),(R (R (R u85 (R Z1075 u69 69) 85) u93 93) u117 117)⟩,⟨(R u32 Z1501 32),Z3690,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z480,(R (R Z2143 u44 44) u58 58),Z3981,Z480⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2661 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u95 (R u85 Z1166 85) 95),Z3436,(R u95 (R u85 Z1166 85) 95),(R u95 (R u85 Z1166 85) 95)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z3749,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u115 Z1810 115),Z3859,(R u65 Z32 65)⟩,⟨Z533,Z2262,Z4031,Z533⟩,⟨Z936,(R u120 Z2901 120),Z936,Z936⟩,⟨(R (R Z1312 u28 28) u58 58),Z3524,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z141,(R u37 (R Z1888 u5 5) 37),Z3915,Z141⟩,⟨(R (R Z591 u28 28) u44 44),Z2387,Z4098,(R (R Z591 u28 28) u44 44)⟩,⟨Z1017,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1017,Z1017⟩,⟨Z1423,Z3618,Z1423,Z1423⟩⟩,⟨⟨Z459,(R (R Z2009 u111 111) u119 119),Z3955,Z459⟩,⟨(R u32 Z780 32),(R Z2563 u58 58),(R Z4158 u126 126),(R u32 Z780 32)⟩,⟨(R u21 Z1085 21),Z3339,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u32 Z1514 32),Z3712,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z499,Z2170,Z3995,Z499⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 (R u115 Z2674 115) 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1193 32),Z3458,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3757,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u36 Z1839 36) u44 44),Z3866,(R u1 Z42 1)⟩,⟨Z546,(R Z2273 u100 100),Z4041,Z546⟩,⟨(R Z962 u51 51),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3563,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1907 37),Z3920,(R u36 Z159 36)⟩,⟨Z617,(R Z2406 u63 63),Z4116,Z617⟩,⟨(R u21 Z1044 21),(R u64 (R u32 Z3280 32) 64),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1430,Z3658,Z1430,Z1430⟩⟩,⟨⟨Z469,(R u120 Z2051 120),Z3963,Z469⟩,⟨(R u32 Z791 32),(R (R Z2591 u113 113) u122 122),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u85 Z1106 85),Z3399,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1525,Z3718,Z1525,Z1525⟩⟩,⟨⟨Z505,(R (R Z2194 u41 41) u44 44),Z4001,Z505⟩,⟨Z896,(R u115 Z2682 115),Z896,Z896⟩,⟨(R u120 Z1221 120),Z3496,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1712,Z3774,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1732,Z3817,(R u1 Z9 1)⟩,⟨Z521,Z2250,(R Z4014 u126 126),Z521⟩,⟨Z908,Z2753,Z908,Z908⟩,⟨(R u57 Z1248 57),Z3506,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1873 37),Z3881,(R u1 Z90 1)⟩,⟨Z560,Z2341,Z4062,Z560⟩,⟨(R u115 Z982 115),(R u57 Z3003 57),(R u115 Z982 115),(R u115 Z982 115)⟩,⟨(R (R Z1364 u28 28) u31 31),Z3574,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1937 101),Z3931,(R Z270 u5 5)⟩,⟨Z684,(R (R (R Z2484 u110 110) u111 111) u128 128),Z4135,Z684⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3321,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1446 u96 96),Z3668,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z477,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3972,Z477⟩,⟨Z816,(R (R (R u115 Z2645 115) u119 119) u123 123),Z816,Z816⟩,⟨(R Z1154 u31 31),Z3427,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3745,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1770 36),Z3835,(R u65 Z26 65)⟩,⟨Z530,Z2256,Z4023,Z530⟩,⟨Z926,(R u120 Z2795 120),Z926,Z926⟩,⟨Z1296,Z3515,Z1296,Z1296⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1879 37),Z3904,(R u1 Z104 1)⟩,⟨(R (R Z588 u28 28) u44 44),Z2353,Z4085,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),Z3098,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u95 Z1384 95),Z3613,(R u95 Z1384 95),(R u95 Z1384 95)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1972 37),Z3948,(R u1 Z408 1)⟩,⟨(R u95 Z767 95),Z2541,Z4145,(R u95 Z767 95)⟩,⟨(R u21 Z1077 21),Z3327,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 Z1511 32),Z3696,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z488,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3983,Z488⟩,⟨(R u21 (R u1 Z842 1) 21),Z2662,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,Z3437,Z1182,Z1182⟩,⟨(R u64 (R u32 Z1626 32) 64),Z3752,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1813 u100 100),Z3861,(R (R u65 Z34 65) u69 69)⟩,⟨Z541,Z2265,(R Z4032 u126 126),Z541⟩,⟨Z941,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z941,Z941⟩,⟨(R (R Z1314 u28 28) u58 58),Z3543,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z149,(R u101 Z1889 101),(R Z3916 u126 126),Z149⟩,⟨Z596,Z2389,(R Z4099 u126 126),Z596⟩,⟨Z1020,(R u64 Z3174 64),Z1020,Z1020⟩,⟨Z1424,Z3619,Z1424,Z1424⟩⟩,⟨⟨Z460,Z2011,Z3958,Z460⟩,⟨(R u32 Z783 32),(R Z2565 u58 58),(R Z4165 u126 126),(R u32 Z783 32)⟩,⟨(R u85 Z1103 85),Z3341,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u32 Z1516 32),Z3713,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z501,Z2188,Z3996,Z501⟩,⟨(R u85 (R u65 Z868 65) 85),(R u115 Z2675 115),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1199 32),Z3488,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3763,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u36 Z1840 36) u44 44),Z3868,(R u1 Z43 1)⟩,⟨Z547,(R u37 Z2278 37),Z4047,Z547⟩,⟨(R u115 Z969 115),(R u57 Z2922 57),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1341,Z3564,Z1341,Z1341⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1910 37),Z3922,(R u36 Z160 36)⟩,⟨Z619,Z2435,Z4121,Z619⟩,⟨(R u21 Z1046 21),(R u64 (R u32 Z3283 32) 64),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1434,Z3661,Z1434,Z1434⟩⟩,⟨⟨Z471,(R u120 Z2057 120),Z3964,Z471⟩,⟨(R u32 Z794 32),(R Z2593 u122 122),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u85 Z1107 85),Z3408,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1543,Z3721,Z1543,Z1543⟩⟩,⟨⟨Z512,(R (R (R Z2217 u105 105) u111 111) u123 123),Z4002,Z512⟩,⟨Z897,(R u120 Z2686 120),Z897,Z897⟩,⟨(R u120 Z1224 120),Z3498,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u36 Z1723 36),Z3776,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1760 u100 100),Z3823,(R (R u1 Z18 1) u5 5)⟩,⟨Z522,Z2252,Z4017,Z522⟩,⟨Z920,(R Z2777 u56 56),Z920,Z920⟩,⟨(R u57 Z1251 57),Z3509,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1875 37),Z3895,(R u1 Z92 1)⟩,⟨Z565,Z2346,(R Z4063 u126 126),Z565⟩,⟨Z983,(R u57 Z3015 57),Z983,Z983⟩,⟨(R Z1365 u28 28),Z3578,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨Z293,(R Z1957 u110 110),Z3937,Z293⟩,⟨Z690,(R (R (R Z2485 u110 110) u111 111) u128 128),Z4138,Z690⟩,⟨(R u85 Z1060 85),Z3322,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u21 Z1452 21),Z3670,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z478,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3978,Z478⟩,⟨Z818,(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123),Z818,Z818⟩,⟨(R u85 Z1156 85),Z3432,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R u95 (R Z1600 u93 93) 95) u96 96),Z3746,(R (R u95 (R Z1600 u93 93) 95) u96 96),(R (R u95 (R Z1600 u93 93) 95) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u36 Z1774 36),Z3854,(R u65 Z27 65)⟩,⟨Z531,Z2259,Z4026,Z531⟩,⟨Z927,Z2798,Z927,Z927⟩,⟨(R (R Z1310 u28 28) u58 58),Z3517,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1882 37),Z3907,(R u65 Z129 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2354,Z4088,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3614,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1973 37),Z3950,(R u1 Z420 1)⟩,⟨Z777,Z2551,(R Z4146 u126 126),Z777⟩,⟨(R u21 Z1081 21),Z3328,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u32 Z1512 32),Z3708,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z495,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3985,Z495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2663 36),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1187 32),Z3439,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z3754,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1819 36),Z3863,(R u1 Z37 1)⟩,⟨Z542,Z2268,Z4036,Z542⟩,⟨Z944,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z944,Z944⟩,⟨(R (R Z1337 u89 89) u122 122),Z3559,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3918,(R u36 Z151 36)⟩,⟨Z597,Z2395,(R Z4100 u126 126),Z597⟩,⟨Z1040,(R (R Z3183 u58 58) u61 61),Z1040,Z1040⟩,⟨Z1428,Z3620,Z1428,Z1428⟩⟩,⟨⟨Z463,(R Z2035 u56 56),(R Z3959 u126 126),Z463⟩,⟨(R u32 Z787 32),(R Z2567 u58 58),(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u85 Z1104 85),Z3375,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1517,Z3715,Z1517,Z1517⟩⟩,⟨⟨Z502,(R (R Z2191 u41 41) u44 44),Z3997,Z502⟩,⟨Z883,(R u120 (R u115 Z2678 115) 120),Z883,Z883⟩,⟨(R u120 Z1215 120),Z3489,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3765,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u36 Z1842 36) u44 44),Z3875,(R u1 Z44 1)⟩,⟨Z548,Z2335,(R Z4048 u126 126),Z548⟩,⟨Z970,(R u57 Z2927 57),Z970,Z970⟩,⟨Z1355,Z3569,Z1355,Z1355⟩⟩,⟨⟨(R u36 Z161 36),(R u37 Z1913 37),Z3926,(R u36 Z161 36)⟩,⟨(R Z644 u5 5),(R u64 Z2438 64),(R Z4122 u126 126),(R Z644 u5 5)⟩,⟨(R u21 Z1048 21),Z3317,(R u21 Z1048 21),(R u21 Z1048 21)⟩,⟨Z1435,Z3663,Z1435,Z1435⟩⟩,⟨⟨Z472,Z2117,Z3967,Z472⟩,⟨(R u32 Z796 32),(R u115 Z2630 115),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u85 Z1109 85),Z3412,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R (R Z1550 u93 93) u96 96) u126 126),Z3722,(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R (R Z1550 u93 93) u96 96) u126 126)⟩⟩,⟨⟨Z516,(R (R (R Z2219 u105 105) u111 111) u123 123),Z4011,Z516⟩,⟨Z898,(R u120 Z2691 120),Z898,Z898⟩,⟨(R u57 Z1239 57),Z3500,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z1726 36),Z3780,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2749859 ok2749859)
