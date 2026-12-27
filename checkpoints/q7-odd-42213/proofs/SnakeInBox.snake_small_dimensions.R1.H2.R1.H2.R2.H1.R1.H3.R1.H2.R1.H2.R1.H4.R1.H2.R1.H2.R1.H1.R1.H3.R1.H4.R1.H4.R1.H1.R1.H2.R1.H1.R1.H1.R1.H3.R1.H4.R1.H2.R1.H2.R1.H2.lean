import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885778496) (lf 57349) (lf 57349)) (lf 16040583343) (lf 15101206735) (lf 9224480056518695862450)) (node (lf 2951695233922430500872) (lf 105565532881064) (lf 12839366271999406669900) (lf 1157564759124213952)) (node (lf 53330676293657) (lf 17114325167) (lf 486445941139456068) (lf 3195205)) (node (lf 468396903785332744) (lf 1044953874094915720) (lf 16980484269) (lf 15771762704))) (node (node (node (lf 4630618117) (lf 1597547) (lf 4630618117) (lf 4630618117)) (lf 106114751783057) (lf 5704933395) (lf 114248139091603012690067514)) (node (lf 46730922074117) (lf 35738222026805) (lf 14832804045) (lf 3211535)) (node (lf 319523) (lf 7121298999747529801888) (lf 56631493189671) (lf 3342667)) (node (lf 8560118009301034107016) (lf 1794243) (lf 16040714415) (lf 16912449560))) (node (node (node (lf 2617368583) (lf 15435874390) (lf 2617368583) (lf 2617368583)) (lf 3959840787) (lf 9003002018649834406036) (lf 563017030879117372)) (node (lf 155037179535378) (lf 106115557138605) (lf 140202833862863) (lf 3227943)) (node (lf 95119098552453) (lf 55531042086981) (lf 57731273498665) (lf 3318163)) (node (lf 128655344124076) (lf 13758931085) (lf 15906513073) (lf 98967321215016))) (node (node (node (lf 1207006484530044932) (lf 15435915366) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 134702859493557) (lf 8255168603) (lf 9445881521099734106334)) (node (lf 990895282853200012) (lf 11732696719620923932718) (lf 9445746397716005191840) (lf 3277107)) (node (lf 56627600613383) (lf 56630687883271) (lf 909419) (lf 3252619)) (node (lf 8707709976289488437388) (lf 14966989007) (lf 67076786634802) (lf 116560312827956)))) (node (node (node (node (lf 155655) (lf 14227767363) (lf 155655) (lf 155655)) (lf 35737416622121) (lf 1712333) (lf 16443547861)) (node (lf 7674566190327676371080) (lf 4094124059) (lf 139103322218715) (lf 3227907)) (node (lf 1297089473536073744) (lf 35738356260913) (lf 486445941139210276) (lf 3342661)) (node (lf 92919941079177) (lf 745549) (lf 9298226494919463764140) (lf 11274616856))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (lf 11879686313) (lf 14698586323) (lf 17114816731)) (node (lf 10182981044251920580612) (lf 68723839311925) (lf 53332690034775) (lf 3326229)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 4058752127208773959718) (lf 3260753)) (node (lf 385059) (lf 5436448837) (lf 140203773255855) (lf 12885426211))) (node (node (node (lf 13745036271623) (lf 17046683734) (lf 13745036271623) (lf 13745036271623)) (lf 1532083) (lf 52232641470535) (lf 9445872513900345131196)) (node (lf 14698373275) (lf 139101174472877) (lf 17114587343) (lf 3162411)) (node (lf 125905424130181) (lf 14295867589) (lf 15638257893) (lf 3178857)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 1153052362330144976) (lf 116559507521576))) (node (node (node (lf 11611021453) (lf 16912449643) (lf 11611021453) (lf 11611021453)) (lf 9002857885867424759956) (lf 14967070931) (lf 9445881518900173848766)) (node (lf 14966595739) (lf 12953575611) (lf 1859683) (lf 3195197)) (node (lf 127005338443943) (lf 126457663250626) (lf 1958123) (lf 9663873040)) (node (lf 7449485359) (lf 13893165199) (lf 2007251) (lf 126455917625396)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055115281) (lf 14027432081) (lf 2089207)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 16980353243) (lf 3326211)) (node (lf 12953329809) (lf 35738289143856) (lf 9003074085041039229092) (lf 3260743)) (node (lf 128104984289447) (lf 876635) (lf 13503584176538450182222) (lf 1597464))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 106114751733905) (lf 50583239802948) (lf 2072701)) (node (lf 14295670933) (lf 11658900736126696767532) (lf 69825498701903) (lf 3326241)) (node (lf 55528088969221) (lf 581699) (lf 131407143526599) (lf 3277149)) (node (lf 876603) (lf 7315497029) (lf 17248936169) (lf 704547))) (node (node (node (lf 22541666230281) (lf 15772418144) (lf 22541666230281) (lf 22541666230281)) (lf 29140480991253) (lf 6308945990) (lf 9445872510601273245884)) (node (lf 14832607387) (lf 16980091061) (lf 53332689952801) (lf 3309867)) (node (lf 125906229436549) (lf 14295801989) (lf 15638257833) (lf 3309933)) (node (lf 11879686309) (lf 7449747535) (lf 1153052362061512880) (lf 126455112319016))) (node (node (node (lf 918828891648401540) (lf 139654889193596) (lf 918828891648401540) (lf 918828891648401540)) (lf 1564857) (lf 1810525) (lf 141304359002305)) (node (lf 1564827) (lf 17114341567) (lf 1053968771944571074) (lf 3162431)) (node (lf 1384489) (lf 14564335815) (lf 68726792429645) (lf 105562780467216)) (node (lf 7449468943) (lf 1712209) (lf 2023635) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681342992) (lf 15101206673) (lf 8389615707)) (node (lf 29138736029715) (lf 16845873339) (lf 139103322218701) (lf 3227913)) (node (lf 15100813457) (lf 35738154827808) (lf 9003074085041038983332) (lf 3195211)) (node (lf 8560118009301034123428) (lf 1925325) (lf 16040911055) (lf 15301640216))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 7084346957107568115856) (lf 121510599237843) (lf 68726792364093)) (node (lf 1677885448) (lf 139101174472891) (lf 12913288357932669026382) (lf 3260709)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 9076870068535266164902) (lf 3211615)) (node (lf 1925293) (lf 14832771277) (lf 15906709713) (lf 876579))) (node (node (node (lf 9731907717) (lf 15301697636) (lf 9731907717) (lf 9731907717)) (lf 29140413874196) (lf 6376104027) (lf 69827176546398)) (node (lf 12684796045) (lf 69823350956091) (lf 53332488618016) (lf 3309873)) (node (lf 1026919682362613892) (lf 8412670172895966150788) (lf 15638241449) (lf 3244399)) (node (lf 11611185293) (lf 7449862223) (lf 1007667) (lf 139649252048936))) (node (node (lf 13892968591) (lf 12953526453) (lf 53332555767885) (lf 17249050849)) (node (lf 999903581619568782) (lf 1564859) (lf 55531981545509) (lf 3309887)) (node (lf 26940786647049) (lf 14564335753) (lf 16980484325) (lf 123154966773776)) (node (lf 16040468655) (lf 1513254010252525584) (lf 2056371) (lf 12885606464))))) (node (node (node (node (node (lf 155653) (lf 15772155968) (lf 155653) (lf 155653)) (lf 16040452239) (lf 123709085573265) (lf 16980549861)) (node (lf 2951695242168969052168) (lf 1531963) (lf 12839492374438441861196) (lf 3162371)) (node (lf 53330676293649) (lf 2089151) (lf 486445941139456036) (lf 3227973)) (node (lf 468400752277372936) (lf 1044953874766020744) (lf 15906480301) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 1925315) (lf 2483200005) (lf 2483200005)) (lf 12953460911) (lf 6107619411) (lf 17114833147)) (node (lf 46732801155093) (lf 68723839311931) (lf 16980353237) (lf 3178773)) (node (lf 417827) (lf 9445602264933595545776) (lf 61029808136231) (lf 3178833)) (node (lf 368675) (lf 1925339) (lf 140203773452495) (lf 17046683672))) (node (node (node (lf 4764852231) (lf 876630) (lf 4764852231) (lf 4764852231)) (lf 11289668610479358230546) (lf 9002984002601856041108) (lf 68726725247036)) (node (lf 155037179789339) (lf 12953559221) (lf 15101321423) (lf 3260711)) (node (lf 125905692598437) (lf 55531042021381) (lf 7047274537) (lf 3342687)) (node (lf 1417261) (lf 15906611405) (lf 17248886961) (lf 105564391079976))) (node (node (node (lf 9731940485) (lf 15772467302) (lf 9731940485) (lf 9731940485)) (lf 103915996881045) (lf 4501428942933745877018) (lf 9445881521099734106302)) (node (lf 990895282450497676) (lf 1432213955031851054) (lf 9445746397716005126304) (lf 3309875)) (node (lf 10846892702916925472774) (lf 12027664488512300269574) (lf 876643) (lf 3187075)) (node (lf 1433647) (lf 16040730831) (lf 2023669) (lf 12080300084)))) (node (node (node (node (lf 286727) (lf 14228676692) (lf 286727) (lf 286727)) (lf 26941189333009) (lf 14027432081) (lf 16443547829)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 15101305051) (lf 3252619)) (node (lf 1319057) (lf 35738356260897) (lf 130307497681061) (lf 3162439)) (node (lf 128104447402149) (lf 876621) (lf 1957999) (lf 12080021528))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 119860996235458) (lf 17114816699)) (node (lf 10182981059645083369476) (lf 68723839311917) (lf 69825498701915) (lf 3195163)) (node (lf 55528357437477) (lf 9445602263833815416992) (lf 468430992672604198) (lf 3293521)) (node (lf 483375) (lf 6241787981) (lf 9372022478413690945710) (lf 548899))) (node (node (node (lf 22541129293831) (lf 125359358771296) (lf 22541129293831) (lf 22541129293831)) (lf 1482805) (lf 51682885648454) (lf 9445872513900345000124)) (node (lf 14698373275) (lf 16980123837) (lf 1843297) (lf 3195179)) (node (lf 99517413499013) (lf 15369609413) (lf 15638257893) (lf 3178861)) (node (lf 4094009381) (lf 1695823) (lf 1153052362330144944) (lf 11274993704))) (node (node (node (lf 13758505101) (lf 16913358972) (lf 13758505101) (lf 13758505101)) (lf 9002839869819446395028) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 1564833) (lf 140200686117051) (lf 6913040483) (lf 3244349)) (node (lf 15503532199) (lf 14027382981) (lf 1925347) (lf 9663963152)) (node (lf 4228243495) (lf 16040845519) (lf 2007219) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 35737416605713) (lf 1843409) (lf 2023655)) (node (lf 3422724115) (lf 12819341499) (lf 123709890928845) (lf 3350935)) (node (lf 15100813457) (lf 35738289143840) (lf 8707908163813707907236) (lf 3293511)) (node (lf 101716705222821) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 14227767320))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 12953460905) (lf 50583239802900) (lf 68727732019293)) (node (lf 117110136283269) (lf 11658900734477227950124) (lf 69825364451415) (lf 3178789)) (node (lf 29140078338053) (lf 680003) (lf 9076870068535266394310) (lf 3293533)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 17248936113) (lf 15033172003))) (node (node (node (lf 9739988966106397196292) (lf 138553498501216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 33538661720085) (lf 15101272277) (lf 2089087)) (node (lf 12684894357) (lf 16980091053) (lf 53332622934096) (lf 3326251)) (node (lf 810742502202318980) (lf 15369543813) (lf 15638257833) (lf 3342701)) (node (lf 12685025453) (lf 6375989319) (lf 1153051262549885104) (lf 11275165736))) (node (node (lf 1216014783430647814) (lf 1515687) (lf 53332555817045) (lf 17249067233)) (node (lf 1826971) (lf 12953575599) (lf 1876069) (lf 3211583)) (node (lf 26940786663461) (lf 14564253833) (lf 68726792429613) (lf 13087408144)) (node (lf 4058562945784431820814) (lf 53331750412305) (lf 2023603) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 106114751783081) (lf 1728595) (lf 8389615675)) (node (lf 46730922074131) (lf 12819325083) (lf 15101305037) (lf 3293449)) (node (lf 15101075617) (lf 106115557171377) (lf 1892455) (lf 3244363)) (node (lf 8560081976655523119240) (lf 1695939) (lf 16040911023) (lf 15435874328))) (node (node (node (lf 7231862348606289805445) (lf 139652204838996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 121510599237781) (lf 68727664902236)) (node (lf 2147688456) (lf 12685107381) (lf 12913288357382577635406) (lf 3309861)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 9076870067985174806694) (lf 3244383)) (node (lf 1532079) (lf 15906513101) (lf 15906709681) (lf 1925155))) (node (node (node (lf 11342520453) (lf 15772450916) (lf 11342520453) (lf 11342520453)) (lf 32988905898004) (lf 6241869907) (lf 69827176546366)) (node (lf 846764701211852940) (lf 69823350956079) (lf 141302345474265) (lf 3326257)) (node (lf 1026919682631049348) (lf 1630279) (lf 1908905) (lf 3285391)) (node (lf 15906218149) (lf 7449731087) (lf 811091) (lf 105565196386356))) (node (node (lf 113261375783055) (lf 12416622761) (lf 68725987057749) (lf 17249050817)) (node (lf 1318945) (lf 17114325179) (lf 59930430971973) (lf 3326271)) (node (lf 57727649128485) (lf 1044953874766020804) (lf 15906676941) (lf 125353990062096)) (node (lf 12819226791) (lf 15101206735) (lf 1859795) (lf 123158187999296))))) (node (node (node (node (node (lf 286725) (lf 138551351017536) (lf 286725) (lf 286725)) (lf 8781505959783715618958) (lf 14027448465) (lf 16980549845)) (node (lf 2951695242168969035784) (lf 4228358203) (lf 12839492372788973043788) (lf 3187075)) (node (lf 1297071879269580816) (lf 17114325167) (lf 468429893160960036) (lf 3260741)) (node (lf 468400752277356552) (lf 1044953874766004360) (lf 139104127590605) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (lf 11879702673) (lf 5839151123) (lf 16980599003)) (node (lf 46732801122309) (lf 68723570860085) (lf 16980353229) (lf 3227925)) (node (lf 811043) (lf 9445602264933595545760) (lf 495453140528414790) (lf 3211601)) (node (lf 483373) (lf 1053962173398220994) (lf 140203773452463) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 1925206) (lf 4765048839) (lf 4765048839)) (lf 1482931) (lf 9003002017000365523092) (lf 139104127525053)) (node (lf 1532059) (lf 139101174472885) (lf 17114603743) (lf 3309863)) (node (lf 99517145063557) (lf 11953868503918561476612) (lf 7047258153) (lf 3162467)) (node (lf 3288703013) (lf 14832738445) (lf 15638077617) (lf 11274838056))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 6936804533563976614036) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 990895282853150860) (lf 1432213954964701230) (lf 9445746397715736690848) (lf 3326259)) (node (lf 10847144907794593103878) (lf 12027736546106338197510) (lf 1007723) (lf 3219847)) (node (lf 3288719399) (lf 14966972615) (lf 2056437) (lf 123157382692916)))) (node (node (node (node (lf 548871) (lf 704579) (lf 548871) (lf 548871)) (lf 35737416622097) (lf 15101206733) (lf 16443416757)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 139103053766869) (lf 3260675)) (node (lf 1581217) (lf 35738356162593) (lf 130307497435301) (lf 3211591)) (node (lf 101716705222823) (lf 745551) (lf 69826438291535) (lf 12885426200))) (node (node (node (lf 13221568645) (lf 14227783764) (lf 13221568645) (lf 13221568645)) (lf 12953460909) (lf 1744981) (lf 16846119099)) (node (lf 12147925125) (lf 68723570810925) (lf 53332690001999) (lf 3326235)) (node (lf 29139809902597) (lf 1597507) (lf 495453140528185382) (lf 3277139)) (node (lf 876591) (lf 7315529805) (lf 17248936173) (lf 1597475))) (node (node (node (lf 22541666164743) (lf 126458870415456) (lf 22541666164743) (lf 22541666164743)) (lf 33538661834789) (lf 6308946002) (lf 9445872513899808129212)) (node (lf 12684845197) (lf 12685058221) (lf 53332690051153) (lf 3244331)) (node (lf 125906229502117) (lf 13758931077) (lf 128108608659625) (lf 3195245)) (node (lf 7315234853) (lf 5436465223) (lf 1071986469257216176) (lf 123156577386536))) (node (node (node (lf 11610988677) (lf 17046683755) (lf 11610988677) (lf 11610988677)) (lf 9002857884217955877012) (lf 14698569883) (lf 17249067261)) (node (lf 1826977) (lf 12953575599) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 15503581351) (lf 14564253893) (lf 2056427) (lf 92368640737296)) (node (lf 7449468967) (lf 16040714383) (lf 2056439) (lf 15772057652)))) (node (node (node (node (lf 1589380) (lf 15301640259) (lf 1589380) (lf 1589380)) (lf 35737416572945) (lf 15101206673) (lf 2056315)) (node (lf 369322658980069395) (lf 12685107379) (lf 139103322218709) (lf 3178761)) (node (lf 15101075617) (lf 292768064666468384) (lf 9003056068993060733092) (lf 3342663)) (node (lf 97318121808009) (lf 1695949) (lf 13503584176538449985582) (lf 704536))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 11879653521) (lf 46734747664404) (lf 68727732019261)) (node (lf 18143619751945) (lf 106115557187765) (lf 69825364418639) (lf 3195173)) (node (lf 55528894341157) (lf 811075) (lf 9076870068535266394278) (lf 3342685)) (node (lf 1433773) (lf 6241755149) (lf 16040730801) (lf 15301640227))) (node (node (node (lf 9740061023700435124228) (lf 139653010145376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 32988906012708) (lf 15034163412) (lf 69827243532351)) (node (lf 14832377997) (lf 9298023808194401697964) (lf 53332622934048) (lf 3178801)) (node (lf 1026919682631073957) (lf 117111747289221) (lf 1908965) (lf 3162479)) (node (lf 15906250925) (lf 7449731143) (lf 1007715) (lf 15771959336))) (node (node (lf 11745239183) (lf 2023609) (lf 68725987057755) (lf 17249067201)) (node (lf 1564815) (lf 140200686117039) (lf 59930162520133) (lf 3244351)) (node (lf 22542605918217) (lf 14027366537) (lf 13429720636300764741676) (lf 116557896908816)) (node (lf 11879702695) (lf 53331750395921) (lf 2056419) (lf 13087801408)))) (node (node (node (node (lf 4630585349) (lf 876611) (lf 4630585349) (lf 4630585349)) (lf 97318524493969) (lf 5839167571) (lf 8523833435)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 16980386013) (lf 3326217)) (node (lf 123708011454609) (lf 141300197728433) (lf 61029942616135) (lf 3260747)) (node (lf 8560118005452542083208) (lf 1794255) (lf 17114718415) (lf 876568))) (node (node (node (lf 2617319431) (lf 15033172054) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 9003002018649834406084) (lf 68727664902204)) (node (lf 17593863929864) (lf 139100906021045) (lf 140202833862875) (lf 3326245)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 1908841) (lf 3277151)) (node (lf 1925295) (lf 14832738501) (lf 17248919761) (lf 16912449571))) (node (node (node (lf 11342585993) (lf 138553766936676) (lf 11342585993) (lf 11342585993)) (lf 103916265447589) (lf 8255152219) (lf 69827176415294)) (node (lf 990879889287708812) (lf 1432179870104240174) (lf 9445746397716005191888) (lf 3162419)) (node (lf 1368103) (lf 56630687948871) (lf 1925227) (lf 3309935)) (node (lf 15906349229) (lf 4058707078566841466894) (lf 811059) (lf 12080144436))) (node (node (lf 1187857) (lf 12953526441) (lf 68725987057741) (lf 141304224555201)) (node (lf 35736342700049) (lf 17114325179) (lf 57731139018789) (lf 3350935)) (node (lf 216195324652584968) (lf 972891882010476680) (lf 15906676909) (lf 126453501706256)) (node (lf 11745419407) (lf 1712335) (lf 1859763) (lf 125357211287616))))) (node (node (node (node (node (lf 548869) (lf 139650862661696) (lf 548869) (lf 548869)) (lf 1450033) (lf 15101206733) (lf 16980549813)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 123709890978005) (lf 3195139)) (node (lf 1297089471455625232) (lf 1581121) (lf 486444291670442020) (lf 3293509)) (node (lf 97318121824421) (lf 647245) (lf 139104127590573) (lf 286744))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (lf 106114751766697) (lf 102157552558725185994768402) (lf 16980598971)) (node (lf 10182836929063844724740) (lf 35738221977645) (lf 1826911) (lf 3293461)) (node (lf 1351717) (lf 9445602264933595480224) (lf 495453140528414758) (lf 3244369)) (node (lf 876589) (lf 1679437) (lf 131407143362735) (lf 12080021539))) (node (node (node (lf 1122313) (lf 16912449622) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 9003002018649834291348) (lf 9445872513900345131228)) (node (lf 1794203) (lf 12953559213) (lf 17114587355) (lf 3326247)) (node (lf 125906229469349) (lf 11953940561512599404548) (lf 1621353597059760168) (lf 3228003)) (node (lf 4094042157) (lf 15906480269) (lf 17248690353) (lf 13087604776))) (node (node (node (lf 112709673787525) (lf 139653412798566) (lf 112709673787525) (lf 112709673787525)) (lf 9002857885867424759972) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 1319067) (lf 12953575611) (lf 9445746396616225063072) (lf 3178813)) (node (lf 11745435815) (lf 15503843527) (lf 1941739) (lf 3342715)) (node (lf 4228259887) (lf 16040714439) (lf 2007267) (lf 125356405981236)))) (node (node (node (node (lf 548883) (lf 1597526) (lf 548883) (lf 548883)) (lf 35737416605737) (lf 123709085556881) (lf 17114783975)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 14832853205) (lf 3293443)) (node (lf 1843361) (lf 35738221944865) (lf 9003074085041039229124) (lf 3227975)) (node (lf 97318121824393) (lf 745539) (lf 69826438291503) (lf 548888))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 11879686289) (lf 51132995510293) (lf 9372081034554964132026)) (node (lf 14295408773) (lf 11658630518499585720364) (lf 69825498701911) (lf 3293473)) (node (lf 55528894308389) (lf 565315) (lf 131407277777063) (lf 3178845)) (node (lf 483363) (lf 6241755205) (lf 16040960209) (lf 14227767331))) (node (node (node (lf 22541666164741) (lf 15033262176) (lf 22541666164741) (lf 22541666164741)) (lf 33538661834773) (lf 5839142982) (lf 9335178535360133824700)) (node (lf 14832328845) (lf 139100905971885) (lf 53332690051105) (lf 3260715)) (node (lf 125905692565637) (lf 15369674949) (lf 1908967) (lf 3244397)) (node (lf 7315365933) (lf 6376005711) (lf 1153052362329948336) (lf 125355600674856))) (node (node (node (lf 13758472325) (lf 17047576702) (lf 13758472325) (lf 13758472325)) (lf 9002857885867424645268) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 1269903) (lf 1581247) (lf 15504023779) (lf 3326269)) (node (lf 126455515512999) (lf 13356277897) (lf 1941613) (lf 98965710602256)) (node (lf 7449600047) (lf 8781650092566125265038) (lf 2023651) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 11215841098488869093392) (lf 1712273) (lf 8523849851)) (node (lf 1220629) (lf 12685107355) (lf 15101305045) (lf 3211529)) (node (lf 12953329809) (lf 35738289045536) (lf 9003074083391570215076) (lf 3162443)) (node (lf 128105521225897) (lf 1679555) (lf 17114718439) (lf 15033171992))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 12953460881) (lf 50583239688212) (lf 68727731888189)) (node (lf 2147688468) (lf 12953559227) (lf 12913153249393756520526) (lf 3227941)) (node (lf 55528894275589) (lf 1614019) (lf 9076843046387410583718) (lf 3162463)) (node (lf 1532077) (lf 14027432133) (lf 17248919785) (lf 15435874339))) (node (node (node (lf 9740061028098481635332) (lf 126459138850916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 32988906012692) (lf 1794139) (lf 69826438225983)) (node (lf 14832607393) (lf 1564735) (lf 53332622835744) (lf 3211569)) (node (lf 1026915284316102788) (lf 125908377182341) (lf 15638241449) (lf 3211631)) (node (lf 12684992677) (lf 5302181903) (lf 1007699) (lf 138549740404776))) (node (node (lf 13892722831) (lf 1107989974287270054) (lf 68725718605909) (lf 141304358772929)) (node (lf 1826959) (lf 17114341567) (lf 59930162520101) (lf 3277119)) (node (lf 26940786663433) (lf 14564237449) (lf 13429788191944845393964) (lf 9664380944)) (node (lf 12819243183) (lf 1513262256791076940) (lf 2056403) (lf 116561118134336)))) (node (node (node (node (lf 1409392645) (lf 1925187) (lf 1409392645) (lf 1409392645)) (lf 11879702697) (lf 6107603027) (lf 8523833403)) (node (lf 29138736029701) (lf 1548349) (lf 139103053717709) (lf 3326221)) (node (lf 303139) (lf 141300197695665) (lf 61029808365639) (lf 3293515)) (node (lf 8560118009301034123400) (lf 1925327) (lf 17114718383) (lf 1925144))) (node (node (node (lf 4764803079) (lf 15301640278) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 8117540287063797563540) (lf 68727664771132)) (node (lf 155035032051730) (lf 16980091067) (lf 15101321435) (lf 3211559)) (node (lf 99517413531813) (lf 1613893) (lf 7047274597) (lf 3293535)) (node (lf 1925307) (lf 15906480325) (lf 17248919729) (lf 17046683683))) (node (node (node (lf 92368641532036) (lf 139653278580836) (lf 92368641532036) (lf 92368641532036)) (lf 103916265447573) (lf 6376087635) (lf 69826371108926)) (node (lf 990895282853200020) (lf 1432213955031851066) (lf 8302034753247350751392) (lf 3227955)) (node (lf 56628003282983) (lf 56630151012359) (lf 893035) (lf 3342703)) (node (lf 15906218125) (lf 14027448519) (lf 679987) (lf 13087703092))) (node (node (lf 2951623176328392572936) (lf 106115288703145) (lf 68725718556749) (lf 17248821441)) (node (lf 53328528744465) (lf 1564847) (lf 59930162274341) (lf 3178821)) (node (lf 468400752277372964) (lf 1044949476048404616) (lf 16980484301) (lf 9664552976)) (node (lf 16040452263) (lf 14027448465) (lf 1728691) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a310c5650c41 0x2da439c35d095a 0x17ac13748758146 0x52c166826584ca) (w 0x5141324877815a 0x185c32e4879815a 0x21f620e844c90f7 0x21fe31d85d70861)) (q (w 0xbae17582f50381 0x1c2440c5d70cb9 0x179432648838782 0x28c12b464d8ca2) (w 0x144c2f385188ca3 0x1ee101807a8a27 0x80e26184bf0749 0x10fa28cc5df0899))) (q (q (w 0x110221fc4470bd2 0x188c32344478bee 0x107421948858c0a 0x222630b863e910f) (w 0x222e2f1827504d1 0x1f9a361c75b0d85 0x20c2446c7ef0af2 0x2012447c8390af2)) (q (w 0x702448c853022a 0x1492174c2e905e6 0x19c432542f389d6 0x107422548938c46) (w 0x225e3b28718912b 0x403983930d42 0x188c3254007800e 0xb14303889280e7)))) (q (q (q (w 0x226618281c08d43 0x226e3e185590ff9 0x22761a785790a1d 0x227e3c4827d0f19) (w 0x1962450c6170cb1 0x229622588a38bae 0x196a453c3490879 0x188c32448a98c2e)) (q (w 0x51c42d81c09157 0x19bc03948ad827e 0x22be29f884a80e7 0x702355c7650d55) (w 0x17cc13448b1827e 0x22d611381c09167 0xcaa45bc349087d 0x15e432648b98466))) (q (q (w 0x22f60ed81c09177 0x22fe30386050fc1 0xe4c36887410e3d 0x167c0e048c18366) (w 0x2292462c5691187 0xc8a1ebc3d707b6 0x4fc13243db8466 0x231e2cf85ca914b)) (q (w 0x192a464c6050c95 0x1b4a465c607058a 0x10d2369c1b30d26 0x177428248cd883a) (w 0xb44303864a919f 0x234e31381c091a3 0x235625186050881 0x70246bc4a709ad))))) (q (q (q (q (w 0x15fc32648d983a2 0x14e246ec4a511b7 0x23860b588df8c26 0x914471c2d104d1) (w 0x702472c6050162 0x13ac28242fb85f6 0x23a62b7864c91cf 0x23ae119867b0655)) (q (w 0x10d2476c61d0cb9 0x1b440d948ef8bbe 0x23c624e88d08da3 0x1722479c3e70b55) (w 0x17ac32348f5877e 0x23e6119832891ef 0x23ee2c082290ba5 0x113247ec5e50cc9))) (q (q (w 0x181c47148ff9102 0x8cc0cf48e3848a 0x128445b49018ab6 0xfc402383849207) (w 0x241e1a78514920b 0x1d5a484c5df04ad 0x164c485c393112e 0x5fa487c2db121b)) (q (w 0x188c3304911824e 0x24563b086889227 0x70248bc0110d9a 0x1c6a48cc2bd059e) (w 0x24561c98011122a 0x9aa48dc56f0c79 0x1d8438d48b19162 0x247e2ea8502923b)))) (q (q (q (w 0x112a490c29f0c79 0x40c26c4923895e 0x249e2c2850e924b 0x24a615f82d30381) (w 0x1402348c6930d21 0x1802349c4310bb6 0xcfc287492b8492 0x4bc0bf492d8862)) (q (w 0x24c605688e2925f 0xc92499c6170c75 0x160c1d2493585ce 0xce42e885cb07be) (w 0x17440ea85c887bf 0x24e62e48589126f 0xc6249dc62b0381 0xb1c174493d8552))) (q (q (w 0x43449fc32b0652 0x250e1f884d89283 0x10ca4a2c56f0c75 0x1a2400849478bae) (w 0x7d419146898d16 0x177c219468b83f6 0xeec2c4494984b2 0x18fa4a5c5cb0ba2)) (q (w 0x14405d494d853e 0x2546154863e929f 0x17324a9c6d30ebd 0xec431d49558ade) (w 0x2566122826692af 0x7024adc2450fd9 0x245c0d9495d82d2 0x257e2ec8256922f)))))) (q (q (q (q (q (w 0x25864a882a90146 0x258e4a882a912bd 0x18ea366c6cd0365 0x14024b2c4330bae) (w 0x1c6c1c949678baa 0xad615a81c08e37 0x25a616682bb0381 0xa64458496b9006)) (q (w 0x18fa458c56d0bf2 0x25be218896d8bae 0x131c4b8c0c708dd 0x42c04849738c52) (w 0x25de0eb826892eb 0x14424bcc0a304b1 0xcfc21a497b8b0e 0x25fe2ec865c92fb))) (q (q (w 0x424c0c4790861 0xc82341c6850d06 0xbc4331468585de 0x225625788949307) (w 0x25e249dc56d1275 0x10c24c2c11f0246 0x92414e4987867e 0x262e04b80b69313)) (q (w 0x254a4c6c6230cc5 0x19740f7859305b2 0xd5c28a49538cb2 0x26461618268931f) (w 0x2f24c9c3030cd5 0x176431f4995813e 0x25561038954932f 0x10fa4ccc22f0119)))) (q (q (q (w 0x12bc3ec499b86ae 0xbf4335499d8f96 0x26860b587c2933f 0x37a4d1c0fb09ad) (w 0x225c39c49a5818e 0xb5244bc4bb0726 0x18ac4cf42d5852e 0x269e10a8318933f)) (q (w 0x10fa15ac2c10569 0x177428149a9867e 0x172a4d6c2591357 0x99a1ddc5d10776) (w 0x75432485f903a2 0x256401a888a935f 0x23a4d8c5e3048a 0x1a407249b380ea))) (q (q (w 0xadc16381c0936b 0x26de2628664856f 0x1c024dcc4eb0a4d 0x26ee39287018eca) (w 0x6dc123815704cd 0x16342c788c0937b 0x27062778534937f 0x88c0e082b71269)) (q (w 0x139a49ac93f045a 0x270e24c893f880e 0x80e3ef87ed0405 0xc94195822d05d1) (w 0x162c1ad853a938b 0x198c2978276938f 0x7d4194452f85e2 0x272e03a82049393))))) (q (q (q (q (w 0x14924e6c16d04ed 0x162c32c49cf8b16 0x274e238888893a3 0x7024eac49d0c95) (w 0x31414e49d785ce 0x1844178827693b3 0x277619f850493b7 0x277e014802b04c9)) (q (w 0x37a4f0c58b0a65 0x15e432449e3818a 0x279e324886a93cb 0x91c46cc1f711b1) (w 0x9be195826904de 0x27a62f385fd04d5 0xad2348c6910021 0x272413b49eb8446))) (q (q (w 0xbb415a49c985da 0x5ba4f6c32b0652 0x198c13b859f0b2e 0xc0417d49ef8c22) (w 0x182c0a8826a85f7 0x27ce0ff827693e3 0x184431183010cc6 0x27de2b785ce93eb)) (q (w 0x9aa4fcc471110d 0x1064048497792ee 0x27f601880e493f7 0x24624ffc4eb0a55) (w 0x198a4fac24513ea 0xba41944a019276 0x12542204a03822a 0xb2415c81c0940b)))) (q (q (q (w 0x27861ad89e0940f 0x24ea504c5f90cc5 0x282e33486650b3e 0x24761c9891d0e05) (w 0x22645054a0d868e 0x22663078597133e 0x27ae4f689eb1389 0x27b6160822d0655)) (q (w 0x283e32385f50a2d 0x24ec0e082fd0cc9 0x17e42b386489423 0xb14192826904de) (w 0x199c2f6866884df 0xc40ec81568ccf 0x1ee1f6807a8cd3 0x18ba441c0331105))) (q (q (w 0x15a42d5462f8ada 0xda619c83688b57 0x10aa278c33d09e1 0xcdc1ac442b8676) (w 0x16262b3858886b3 0x15da479c56911e5 0x157c2ba45778abe 0x222e2f9888a8aeb)) (q (w 0x5920b1c12102c5 0x48c12141658242 0x109e19984268487 0xd8a1a3c32f068d) (w 0xcc41b243638662 0x4e608f813886cb 0xd122cac5610b29 0x15842c84345865e))))))) (q (q (q (q (q (q (w 0x164e2b085928b23 0x4ea276c56309d9 0x47c09e413b823e 0x241e3048906827b) (w 0x26c24bdc60312f5 0x18244c74a1384ea 0x283e3018a0e931f 0xf7a4d7c2cf135d)) (q (w 0x179445843df8372 0xf5e25a83d69163 0x26fa297c6110a5d 0x1a3c00849bf8ac2) (w 0x1a1e34380108d1f 0x6ca008c68d0021 0x1b2c0d9468d8d92 0x6ce36781b28d93))) (q (q (w 0x90a365c6df0485 0x1b8c12146cf8dc2 0x1b7636e82428dbf 0xe4a121c6e50485) (w 0x1c641c946e18e2e 0x1b9638e83928dc7 0xe4a38bc71f0725 0x1cb421343938e42)) (q (w 0x1c663a384ec884f 0x1882276c74509d9 0x1d8c37846218ece 0x1c2e3b1870a8de3) (w 0x1d5238ec7630e6d 0x1d8c346471f8ec6 0x1b763b186dc8d1b 0x13b2370c7630dc1)))) (q (q (q (w 0x1d9435a44ed8ec6 0x1ba63b286e88d6b 0x1a1a390c7650e99 0x1d9436446878eca) (w 0x1b8e3b286e28d93 0x1a9234cc7610d31 0x1d8435b46a58ec2 0x1b063b086c08d6f)) (q (w 0x1c3a381c7610e05 0x1d84365470f8ec2 0x1c663b087188d97 0x1c1235cc75b0d71) (w 0x1d6c38847058eb6 0x1ca63ad87288e23 0x6ca008c75b0021 0x1d6c37241b38eb6))) (q (q (w 0x1a6e3a0869a8dcb 0x1aba353c7410d4d 0x1d0438346af8e82 0x1c4e3a087128e0f) (w 0x1cca395c7410e55 0x1d0439f472d8e82 0x1a3e3a0868e8e67 0x1bea38bc7410e2d)) (q (w 0x1bf435e46fb8dfa 0x1ab637e86ac8d7b 0x1a72363c6fd0d8d 0x1bf4354469d8dfa) (w 0x1bbe37e86ee8d53 0x1ac234fc6fd0d3d 0x1bf436d46b18dfa 0x90e37e82428db7))))) (q (q (q (q (w 0x5237ec8230029 0xcec00a439b8736 0xcde19b80148677 0x5239bc7ad0029) (w 0xcb400a473f9042 0xce619c8014865b 0x5219ec33d0029 0xe8400a4397872e)) (q (w 0x1d063e380148743 0x523a2c8170029 0x1fd400a47479016 0x1d5641380148e9b) (w 0x523adc82b0029 0x206c00a4761901e 0x1d963c880148ec7 0x523b3c8130029))) (q (q (w 0x1dcc00a47918fbe 0x4e00983a4802b 0x1c621d2c12509d9 0x181c4d744ed824a) (w 0x1dce09789ac8e33 0x9523d6c12f0a11 0xcea3e3c12f119e 0x1254220843f06a2)) (q (w 0x8f448b47df8c0a 0x95c09687f5847e 0xd3c1c2480b84b6 0x55a407c4130aaa) (w 0x204e13589770056 0x5ac40bc6130a6d 0x15ec20685c89037 0x208e0ee864a9043)))) (q (q (q (w 0x209e209855b0705 0x157c0e483b11181 0x172a415c5030a0a 0x51413548cf8b2e) (w 0x26be3038245135b 0x14d250ac33f0a01 0x28662cb8a1782d6 0x95250dc0510309)) (q (w 0x8ac4eb4a1d825e 0x275e19583250442 0x88450fc2ed0651 0x11124ebc9d7140e) (w 0x162c32d4a21867e 0x288e2fa86150a76 0x91c512c03504cd 0x7dc0e089bd937a))) (q (q (w 0x9bc19583250e32 0x289e37f834484df 0x994514c66901c9 0x140c2ea863a9457) (w 0x108420f8914945b 0x28be4778256922b 0x193432581d511a5 0x234e4af863e83ab)) (q (w 0x245e0af8161122d 0x9ba4afc6230cc9 0x55a137c2c50c0e 0x99c134803503b6) (w 0x28c6326864b0bf2 0x28ce34686e70565 0x26f612389bd04d1 0x8ae11582210381)))))) (q (q (q (q (q (w 0x23b251ac0690381 0x187423148ed8956 0x28e612389d8946f 0x5fa51dc12b1465) (w 0x2da51ec121023e 0x13d42f04a3f8136 0x290e04b84349483 0x10c2522c0fb0d09)) (q (w 0x12ac26a4a4788e6 0x6ac1714a4988e6 0x49c13642df85be 0x292e122809705c7) (w 0xd12526c6270c95 0x293e28085030262 0x2946370872f0909 0x28ca529c10b0ee1))) (q (q (w 0x128c3274a55839e 0x229e24f88a694af 0x1d6a52cc0130e99 0x24252dc86f0026) (w 0x257a52ec06300b2 0x11c42194a5f8ce2 0x298e17b832694c3 0x242532c2790641)) (q (w 0x18c02c801307fe 0x291613c8a4494cf 0x1ed2534c2ef14c9 0x29ae08f81250a06) (w 0x1362529c10d14a5 0x18f44344a6d88f6 0xca2537c55f0aca 0x1b9c1574a7185de)))) (q (q (q (w 0x21c07780da94e7 0xb840d986f694eb 0x159431d42e1850a 0x18fc30c889694ef) (w 0x13c1a24a799112 0x29f60c2850914f7 0xe1253fc61b0c7d 0x196a540c04706a2)) (q (w 0x10c2541c1e703d2 0x196a542c333065e 0x2f2543c5650ac2 0x5e41368a89812e) (w 0x158c4158245024e 0x1c9437181b1035a 0xb8e12282e29517 0x2a2e545894f07f1))) (q (q (w 0x2ea546c24504d9 0x4345314a8f809a 0x1b5a549c6751523 0xeb410c85770e42) (w 0x1d2c2bb4a958392 0x7241d68a978dc2 0x157c54b4a998abe 0x19d45314a978392)) (q (w 0x86434686d494c7 0x2a6e01285088dab 0x2a761fc86e10e45 0x1c043718335149d) (w 0x15da54fc3f90e4a 0x1a443844aa18392 0x2a8e1978025068a 0x2a96122827904d1))))) (q (q (q (q (w 0x2a9e34186a30155 0x293a554c0971549 0x1c845508a9f0ac6 0x2a7e1fc87250e02) (w 0x5b44e5c2ff1395 0x2ab6181895e9557 0x1b32557c5630a05 0x2462558c28d0d96)) (q (w 0x196a559c56903fe 0xb045054ab58b26 0x19d413c82f10646 0x2ae60b68968956f) (w 0x15c410c86db0725 0x18ec54181c70abe 0x185c44484ab0962 0xbbc1618a648db7))) (q (q (w 0x2aee14385e094cb 0x1eac40e83350daa 0x1b6c54181c70666 0x29da36dc6171112) (w 0xf3c54e8a778abe 0x18ec2b884ab09b2 0x1b2c2f04abd8c2e 0x1eac00783350d9a)) (q (w 0x1b6c55e82a30666 0x71c30b8a8314ee 0x1b6e125894f1112 0x1cac31d857107f1) (w 0x86436a86d90c36 0x190a55ec3cf14ee 0x2b062b98abf838e 0xabc376872907f1)))) (q (q (q (w 0x13641e78a7714f2 0xd043494ac3950a 0x6ac5614ac58ae2 0x2b1426c8ac1157a) (w 0x2b0e39583f8957b 0x2af40d482190db2 0x2b1426c83cf1582 0x2b0e56186d0957b)) (q (w 0xf3c53b8a790546 0xa8c53f4ac7950a 0x2b1e56384d89593 0x1edc2cb854f0b99) (w 0x1c7c1b185950a52 0x15bc1fc87230e16 0x2c09287bf14d6 0x2af41048ac70242))) (q (q (w 0xf3c1f88ac1040e 0x14a64a78ac509b2 0x18ea55ec11114c5 0x259e2b883a912ce) (w 0x259c1e78a771585 0xfe2560cac909b2 0x7944dc49bb9376 0x28405e4ac383d2)) (q (w 0x13ac2814ac7809e 0x10dc1a089149597 0x149248aca850866 0x2b3e1e98acd87b2) (w 0x2a92568c7090689 0x55a569c607058a 0xea41a24ad5806a 0x2b662cb85d095af)))))))) (q (q (q (q (q (q (q (w 0x2a6a56dc4eb0a01 0xb144ac4a9b8262 0x86256ec2790c0e 0xe241fc4adf8dae) (w 0xc044c64ae1871a 0x2b96178832295c7 0x2b9e1d783b30a11 0x1a24398809b0909)) (q (w 0x1fca574c71b0dca 0x2a32575c8250cf6 0x2bbe3038aed85a2 0x293e527842f0a01) (w 0x2bc613685f90c95 0x2ad2579c3b3152d 0x230437182d90eae 0x140c56585d50ac6))) (q (q (w 0x1b4c3a94ab595ce 0x196257ac55f1542 0x2ea57bc5650ac2 0x23b257cc10102f2) (w 0x2bce57a8af305b2 0x140c56585d512a5 0x140a579caf715e6 0x196416c85d515ea)) (q (w 0xeac57983d10cbe 0x164c2758a4e95e7 0x1c0c16c861f0cb6 0x1b8c38d88c10eae) (w 0xb6430f865c949f 0x2004350886c95f7 0x19ec40346a190d2 0x10bc5514afd8cda)))) (q (q (q (w 0x201433a887095ff 0xb0c1324b0195fa 0x1402582c2791607 0x181c5784b078766) (w 0x2c262cb866695e3 0x1732585c60d1071 0xb445784b0d882e 0x2c465658164961f)) (q (w 0x1962589c41706fd 0x2c5625884d707a2 0x18f2557c55f155d 0xc4a58bc573038e) (w 0x13dc2f04b1985b2 0xe419b44f78c66 0x15cc48f8b169637 0x2c763348974962f))) (q (q (w 0x1d1258fc0230301 0x72455f4b218026 0x2c8e58a82e4957f 0x2c42592c5970cd5) (w 0x4ac0e7817f151e 0x1bcc37b86c90d86 0x28f451946c3947a 0x2c4618b8319050a)) (q (w 0x29f40b286c70e11 0x5fc5738a8f1596 0xc64588812b039e 0x4c402781848d8f) (w 0x1afc59186e294fb 0x140c2ea8a8f02ca 0x4ac0e7817f1596 0xa1451e86c31466))))) (q (q (q (q (w 0x1b0e239847908f6 0x158c280842f016d 0x1b0e12586c30abe 0x188c588c66d0c95) (w 0x2c2a593c6071647 0x292c0c24b0b8c0e 0xb9c51a4a4b817a 0x28d6190809105da)) (q (w 0x1112594c2230381 0x28a45464b2b8162 0x29664018a58965b 0xfe404d86890e4d) (w 0x2a140268051122a 0x292c14f8a78922b 0x2b1c5628a77122a 0x1a4a53cc3cf150a))) (q (q (w 0xaca349c3a9075a 0x200439283190dd2 0x24541fc81b1034e 0xb4440246e980a2) (w 0x1ba4525829f0632 0x29e43498ac70496 0x28f426c84d5079e 0x29dc48a80ba8dd3)) (q (w 0x28ea53cc3cf158e 0x6140c1828503d6 0x201448a8319062e 0x1a4c1e78a7910d2) (w 0x28f456384d909aa 0x8dc3c249158c0e 0x2b5c1d489ba9477 0x14240f58a549377)))) (q (q (q (w 0xa1451e817f155e 0xe2c16d8a3294ab 0x1ca457083f90976 0xacc37386ed0e3a) (w 0xf3c51e8a550256 0x292c02889bb050a 0x92c18c8317053e 0x136426a83cf14fa)) (q (w 0x158c28042b39616 0x187c32d44bb8abe 0x26ee2ce89128e53 0x1ba612589150dd1) (w 0x181c16785811155 0x1dc202808c922b 0xea41d6887e9497 0x282c116832694ab))) (q (q (w 0x2b5e33a82f7021a 0x2c2e38b87510ae9 0x782597c75f0b25 0x1c6a0f0c0690b02) (w 0x29743a24b318e1e 0x11ec26a4b33882e 0x2cce0858b32966b 0x111259bc6190c7d)) (q (w 0x28562fd84e9142a 0x1bfc31e82a30d19 0x142428183450baa 0x83c104804f02f2) (w 0x49c55c8a8c9673 0x14d40ae8b390302 0x165c2e6856f142a 0x210c3d888450a9e)))))) (q (q (q (q (q (w 0x81c058860d085a 0x1fe410a8777082e 0xd141ea891c9573 0x5dc28289ff1372) (w 0x13ac05d804f02f2 0x210c4068ab91082 0x14d20bbc42d0a8a 0x57448ec54f0b2e)) (q (w 0x49c565817f1082 0xa7c31c8a8d142a 0x11d405881770632 0x18342a287f908fa) (w 0xc4c16b898c82ef 0x19b448c829f0b3e 0x21140bb8847164e 0x167c48c41778ff2))) (q (q (w 0x2856593866d1226 0x854104820f1581 0x2a3255cc54509aa 0x2b0405881eb1222) (w 0x2ec14f82ab00a2 0x2ae655c8319062e 0x13542538a15108e 0x1ec4422861102ee)) (q (w 0x5de30685450ff2 0x1b42560c2a31631 0x230258cc209041e 0x2ce618b82ab05b6) (w 0x1c5c5608b190632 0x185c23e8475162a 0x135c57c8af29677 0x2bce10782090a8a)))) (q (q (q (w 0x2ad40bc8a4f0179 0x83c1048545152e 0x2ad60588aec949f 0x2be63068ae7024e) (w 0x2bcc22c84b1149d 0xb6c3634a4f9676 0x211c57c8a4f062e 0x20343d8824b1676)) (q (w 0x10b42a287f91086 0x2bce16d83168d8f 0x2b244b386db1671 0x210c40687b11112) (w 0x135425584d9079e 0x14d236dc83f0a8a 0x246457cc59b02da 0x25c309854f151a))) (q (q (w 0x13a427580bd1082 0x1424280812702f2 0x85454c8a9f0752 0x12ac36d88470566) (w 0x1b1c26a84d9079e 0x10b430681771092 0x15143fc880d108a 0xb445934177907e)) (q (w 0x1b1e23d88470567 0x129c2948a15108d 0x184436386e909aa 0x1514422824b0ca6) (w 0x1b1e0bb882d107e 0xc6418b82db0d85 0x20343d88479149e 0x2a72361c5451086))))) (q (q (q (q (w 0x13643498215079e 0x292436186e909aa 0x5dc41686c71092 0x15143fc8843101a) (w 0x1ec455c4177907e 0x18342a287f909aa 0x211417d895e8d87 0x19b448a86110cda)) (q (w 0x129c36186c7908e 0x20fc0bb847109aa 0x285633689148d87 0x20b437485290d8d) (w 0x129c12586530d86 0x15140bb847109aa 0x128c4234529907e 0x1a4c1688a8a8d87))) (q (q (w 0x181c361882d0dd2 0x212436d84ab108e 0x135426c83cf0a52 0x1ec43fc817708e2) (w 0x5de41f8545101a 0x2a4a294c2071525 0x8dc3bb46938586 0x1a4e05d869300a2)) (q (w 0xbc455b822d1415 0x20b2361c6750c22 0x4c3b046c794f2 0x2c455246db908a) (w 0x293e30682c30dd3 0x1ba253cc47b105a 0x259c363860d053e 0x29e426a84d91112)))) (q (q (q (w 0x5dc34988490f62 0xc8a349c83f0a8a 0x2b52363c27905de 0x2b4c56e86c70e32) (w 0x211c33d82c504f2 0x5de0b881770d26 0x1ddc11b82c31489 0x5dc08087f901fe)) (q (w 0x1a4e37b82e482ef 0x1992363c5f50cd5 0x188c336891505f6 0x1bde57d88c08dd3) (w 0x193a522c41f0861 0xbac5054a798c4e 0xbac5004a8b8cea 0x280633a822d0446))) (q (q (w 0xc9a54cc75d0b25 0xeea54fc2370222 0x165c500854f0b2e 0x7fc0e04ab78cea) (w 0x17d431385370a66 0x2ae6326864b0b02 0x26f256ac0630119 0x42c0444b278532)) (q (w 0x192259cc077080a 0x13ec31d4b3b8c4e 0x166c29c4b3d8862 0x19842fa8532967f) (w 0x12c4255871a9683 0x16641b385389687 0x291e20f8a46968b 0x13525a3c1730a09))))))) (q (q (q (q (q (q (w 0xfd426c4b4988e2 0x2ca61168b289697 0x18ea5a6c2250119 0xaac18c4b4f8c2a) (w 0x13c62b584f096a3 0xb61c1802d06f5 0x190a5a9c35906f5 0x28941344b55853e)) (q (w 0x70417e8662944b 0x2d5e11782251276 0x3925acc59d1271 0x127c4424b5b80d6) (w 0x1d40464b5d8afe 0xc14331408d844a 0xbfc4e64b5f8b3e 0x2c44b48268939b))) (q (q (w 0x2d5e5ab85d096c3 0x7025b1cac3062d 0x17344cf8229043e 0x2b3e56784d696cb) (w 0xd8a5b2c59716c9 0x1c1c3a84b67808a 0x945b4c575068e 0x21fa5b5c433039e)) (q (w 0x66a43fc5710682 0xf342924b6d808e 0x2b3e5678b6f87a2 0xc625b2c55116c9) (w 0x59c13b42138426 0x2dce0e6813896e3 0x2dd62cb854f0a65 0x10da50cc5511431)))) (q (q (q (w 0x149a5bbc3430142 0xaa431e4b798b16 0x1a343a5857496f7 0x2dfe1a7815696fb) (w 0x2e0626183fb09c9 0x26325c1c3e506d1 0x19e43234b858c22 0x2e26253844a970f)) (q (w 0x191a5c5c495087d 0x2ca450f4b8d8af2 0x27164e282b9140e 0x2e3e30785971401) (w 0x1d025c8c57b0ba5 0x19c44c64b938026 0x271633d89c4972b 0x2cf25bfc35116fd))) (q (q (w 0x27a428a4b3d8c2e 0x1a0c37f834693d3 0x2e660348090972f 0x14425cdc4290889) (w 0x14425cec57d029a 0x106c2264b9f89de 0x80610089f29743 0x224a4f9cb7f087d)) (q (w 0x10ca5bfc2cb0946 0xf5c1ee4ba38146 0x199c0fc82b687af 0x250408682f7064a) (w 0x1994100893a87bb 0x10f25d2c2fb0cce 0x27ca5d3c453069e 0x2ea613589f388a6))))) (q (q (q (q (w 0x19325d5c1f502dd 0x104c2e94bad892a 0x275e08e89d6975f 0x1d025d8c0ad13e1) (w 0x3cc06e4bb3815a 0x12a426a4bb581da 0x2afc18c4bb788ea 0x104c2724bb98556)) (q (w 0x116422f84329777 0xccc051843488bf 0xa6c46c4bbd865e 0x180246cc32b064a) (w 0x185c2f04bbf89de 0x10f401b84409783 0x2f0e23d8a84806f 0x199a5e2c101016d))) (q (q (w 0xd4421f4bc78b3e 0xb2c3254bc9815e 0x2f3620c84e29797 0x183c5924bcf8cf2) (w 0x2f461b38532964b 0x14122d1c60f0b46 0x165c3304bd38a8a 0xcc44914bd58c1e)) (q (w 0x51c0cc4bd78666 0xccc198844e97b3 0x2d963078b6497b7 0x2f762ce84c10ccd) (w 0xcd4197812f17a5 0x18241a7844297a7 0x2f7e0ed81528887 0x9925f0c2cb0c99)))) (q (q (q (w 0x9fc13248d991b2 0x13243334be3828e 0x181452b4be58b3a 0xb60168b5294af) (w 0x28125a9c34f0a25 0x40426a4be78c0a 0x2fae115832697d3 0x138a5f6c215062d)) (q (w 0x44c2724bef8236 0x2fce1a7850e97e3 0x229a5fac2350ba1 0x180c5c648a78c0a) (w 0x2f8e1618be2971b 0x174a5fbc41309c5 0x7e42e44bf98466 0x2ff602880bc97f7))) (q (q (w 0x2cea5ffc34f087d 0x130c26f4b3b8af2 0x279630189e49803 0x199a5bfc60516fd) (w 0x137a1f1c3e107c6 0x13145f84c03821e 0x3016154825497e3 0x301e208806b0121)) (q (w 0x2792604c2d11175 0x1742605c62305a2 0x241426c4c0d87fa 0x49c2894905817a) (w 0x30462d085ca981f 0x1402609c47b0861 0x305619a832f0a7e 0x143a60bc4090709)))))) (q (q (q (q (q (w 0x17a42fd851517be 0x3066209838497bf 0x22ea60dc16b0339 0x19b43234c1d8cf2) (w 0x307e30186230af2 0x264a610c1ed0b29 0x162c3118c238c22 0x14944128829094e)) (q (w 0xcc45e189230896 0xc42612c3350666 0x193a613c2d7040e 0x182c1354c2988e2) (w 0x13044dd4c2b848a 0x30b636081649377 0x2032617c1d902a5 0x9ec1344c3197b6))) (q (q (w 0x9ec0a38c2a9867 0x30de2a9881a986b 0xdf261cc2a90625 0x10045ac4c3b80b2) (w 0x1d1a5acc673072a 0x28e261ec8370026 0x24ec4b482fd85fa 0x28e611782250382)) (q (w 0x22d261fc35d1129 0x87c2e548b58436 0x310632689290b36 0x113a621c61304ed) (w 0xf9c1b44c45883a 0x183c2994c4786f6 0xecc22c83929893 0x24ae309892a9897)))) (q (q (q (w 0x14e62cb860f0a71 0x58a626c03902a5 0x313e292852b03da 0x1932628c4ef1035) (w 0x29e2629c2cb0cf6 0x1a4253cc1c11252 0x25ba62ac09d014a 0x4c3b2496f88f6)) (q (w 0xbec5c24c578f3e 0x77414981c0970b 0x95a62cc64b0c8e 0xab431f47f58fea) (w 0x31462a68c5098b7 0xecc27b81cd16f9 0x190a5bec63f0c7a 0x31761568255039a))) (q (q (w 0x301262fc3cd06c9 0x31863d3811f0246 0x14fc3d28c350f69 0x2b439b4c638a86) (w 0xbb61768b7098cb 0x1ec2633c9d30889 0x49409185e1083a 0x108c1b14c698c2e)) (q (w 0x149c295858d0dc2 0x1bfc2a7870b0f6e 0x29ac2828571068a 0x4842aa85e10f6a) (w 0x47c00580050246 0x14f43dc87ab024a 0x31a6634800b8c2e 0x26b630680b31359))))) (q (q (q (q (w 0xd7437f871f0b29 0x15c44ff89b9068a 0x1ed453587b70a0a 0x1409085550a9e) (w 0x14f40d48125023e 0x115238fcc690f62 0xd6c1be85cf0ce6 0x149c295833f0b16)) (q (w 0x29ac3db85050ade 0x15542a784170f6a 0x81c10a80470ed6 0x1ea4635ca3d0302) (w 0x48413d82790f4a 0x1efc29e8125023e 0x31b638f842d18d2 0x49408f812118d5))) (q (q (w 0x31a43df842d0a7a 0x156c3d2471f8e3e 0x1cda38fc71f18d7 0xb0c3d44c6f944a) (w 0x5ba639c71f18e3 0x19d44ed868b0a5e 0x31b46398c6f0bca 0x1efc38f87a9048a)) (q (w 0x19d4191452f98d2 0x59c0c882b50d17 0x1ea417889db0a5e 0x31a43df8c6d0e3e) (w 0x2392297c2450f76 0x2de43db471f84f6 0x19b42a78915170a 0x14f409287bb0242)))) (q (q (q (w 0xfe2472c52f0f7a 0x1d443db872b159e 0x40426b85770a9e 0x60402881a3024a) (w 0x245629e811f0242 0x1eec4e28a951345 0x9e43d487bd0352 0x1441d889150f52)) (q (w 0x6042828503095e 0x15543da8177147a 0x1e943c388e50f7e 0x49408f81210ab6) (w 0x173a472c52f0a7a 0x153c2b787b716f2 0x4842aa87b50a06 0x19e429e8125023e))) (q (q (w 0x14f451e82070826 0x23943d9852f0f7a 0x184c4e6452f98d6 0x24564b4826491cb) (w 0x2f024d1c0ff09ad 0x181c3d787bd083a 0x273609281230c1a 0x273413581450e6d)) (q (w 0x2a56632827b048a 0x59c39b81451229 0x1efc308830304ee 0x9ec12287bb152a) (w 0x264248ac7b118ca 0x1daa4c8c2450bc6 0x81c10a858b1396 0x26443d48a3d0a4e))))))))) (q (q (q (q (q (q (q (q (w 0x24543d281250242 0x264630987b718c6 0x17341bf850d0cd1 0xd6c3b584170116) (w 0x6042958215008e 0x49408f8121147a 0x14bc638808b8f4a 0x7f40fa8c63122a)) (q (w 0x178c135826903fe 0x264430987b7048a 0x2a56253844c9323 0x5b44e04b798cd6) (w 0x80404587a89383 0x264451e82070a5e 0x91413589150f4a 0x7f412282690586))) (q (q (w 0x1efc20e8b788117 0x179430689cd0f5e 0x91410081fb0116 0x272a045c7b11322) (w 0x22c3db41fb8402 0x1443b581fb02da 0x48451e8181040e 0x24543d28245023e)) (q (w 0x1ed2045c9910f0e 0x150c2a287b71382 0x9144c882010116 0x319448a87a50a5e) (w 0xd6c589876a8117 0x14ac10a8047067e 0x107451e8181086a 0x4842a180b10f5e)))) (q (q (q (w 0x1e942978125023e 0x25c13c87a9122a 0x15bc28141fb8116 0x27042e687b503fb) (w 0x8543b5859b082e 0x49408f8a3d040e 0x166c4e042018c26 0x184c10085450f6a)) (q (w 0x14bc0fd82018f6e 0x9e43d489150f4a 0x1efa0fdc7b10116 0x107433985e10c2e) (w 0xd3c3de87af08aa 0x15bc56587b50af2 0x17442e6837f0706 0xd6c2c5876b082e))) (q (q (w 0x149c1038215008e 0x48451e81810a56 0x2646092811f0246 0x24543d2852f18c6) (w 0x9e43d487b103f6 0x9e43d482010116 0x24543d2852f0116 0x143c23889448117)) (q (w 0x1ecc1a78ba703f7 0x106c20e84af0f5e 0x1efc30b85e10cb2 0x494091858b0b2e) (w 0x54439b420189de 0x178420e87af120e 0x13bc09281230c2a 0x1edc29785450f6a))))) (q (q (q (q (w 0x2de648a87a50a86 0x185c25389930f7d 0x180420d85e10896 0x804299835b16f2) (w 0x13bc30981250246 0x182c3d885430f6e 0x24543d285450f6a 0x10c25bcc2450a5e)) (q (w 0x189c20e8c639852 0xcfc1a781c10f5e 0x15e4288850f029a 0x1ec45bc87bd1232) (w 0x14bc305808b0f76 0x1edc2a287b509de 0x2de648a87a50a86 0x484293858b1619))) (q (q (w 0xbc43454b0d824a 0x1e945bc8a3d040e 0x1eec15a8279122a 0x2734637468b8116) (w 0x1eec15a8279048a 0x1a2e34587bf0116 0x24aa451c8a30899 0x1784298862d0836)) (q (w 0xdfc00981c1139a 0xcc03380650c2e 0x44c33c80910f7a 0x1cdc45184af0f66) (w 0x162c2cb85990f7e 0x1edc20b85cd0ba6 0x48c34587a91322 0x22c29781250f76)))) (q (q (q (w 0x1dac0238a3d040e 0x4840c0878700a2 0x24543d28b79023e 0xd3c28287b480cb) (w 0x1ebc2298385067e 0x19e092811f083a 0x164c1fc872b0eb9 0x13541d58659162a)) (q (w 0x14c6257810109ae 0x19c300893b0d01 0x267c3df40678836 0x17842258617094e) (w 0x1744299835b00ce 0x13bc0e087bd0402 0x29ac305857d0af2 0x26443db84170c26))) (q (q (w 0x1942b7868b0f52 0x91409287bb0246 0x28f4103808b0a5e 0x1e1c028876b008e) (w 0x2de408f81210302 0x1963d889150f4a 0x25ea033c0130e6d 0x183c4c6408b829a)) (q (w 0x1b9421342018b2e 0x185c2578658884f 0x1a2e23d88868a5f 0x199239bc5750c79) (w 0x5a459f49158c1e 0x140c2b883449323 0x49408f80050a0a 0x273617888f8800b)))))) (q (q (q (q (q (w 0x28f259fc06518c1 0x19d43d28323040e 0x2c3df82f10ab6 0xa7c59f87a90a7a) (w 0x47c03287a704aa 0x105c51a4b798246 0x11c028876b022e 0x48451e8181040e)) (q (w 0x14aa51ac11f0f76 0x13bc26987b70892 0x15bc2ba850f075a 0x114c23887b30c76) (w 0x18241a78443088a 0x1c0439080050f6a 0x106c3d781a30242 0x96404b81250bc2))) (q (q (w 0x1943d3811f0246 0x319607f84d498c3 0x14ac58684490ed6 0x15bc28784ef0f6e) (w 0x114c23887b30c76 0x18241a78443088a 0x2c3620d81250242 0x1eec250848f00cd)) (q (w 0x31a61e6845080cf 0x114c3d984ad09a6 0x1b841e58067087e 0x1431c833f0dfe) (w 0x1ed453585050ae2 0x28d43d28233161a 0x178421187b90f56 0x25c59f87a9024a)))) (q (q (q (w 0x48c12c8255053e 0x2de403287a7023e 0x2402002c7870f5e 0x1e940b5881b06e6) (w 0x1ed429f85450f6e 0x111421f85e70c12 0x206c2f38440946b 0x5ac480836f06ee)) (q (w 0x14fc2a287b70f4a 0xdbe51a834f0f6a 0x1edc3d2816b1689 0x1efa480c53f0a8a) (w 0x173433a858b0a5e 0x150c3d282330ba6 0xd3c28784ef0f6e 0x15bc48087b50c12))) (q (q (w 0x19c3d983fd0c76 0x141b78471092e 0x1ea409285e10836 0x48c12c8097167e) (w 0x2de403287a7023e 0xd3c22240678f5e 0xd3c0fd49018c12 0x1429f87b506de)) (q (w 0x17bc30987b716f2 0x96404b80670bc6 0x178420d87af023e 0x48c09280650f4e) (w 0x7ea002cb3f0f52 0x18241a7890109de 0x150c2a287b70f6a 0x318456f40678a7a))))) (q (q (q (q (w 0x14451e81a90346 0x96404b80670302 0x1943d385e10836 0x4843d78123024a) (w 0x1413e87a5023e 0xdbe3c38b3f0f52 0xdbc0058a630f7d 0x81c028876b022e)) (q (w 0xa7c0338a3d0302 0x96412a87a5012e 0x47c090800504fa 0x1e9c2f0841b0f5e) (w 0x1ea4091812500ca 0x3032002c787167e 0x19d4332400b8b3a 0xbc4308844d094e))) (q (q (w 0x185c3df85d70c2a 0x160028b3f0f52 0x9da033c1410341 0x26143c341218492) (w 0x1603287a7000a 0xdbe03289850f4d 0x23a23b5c471130d 0x15e432747a5853e)) (q (w 0xcc1e083590c06 0xcfc218847101ca 0x48c12c43c1885a 0x1ed603287a7023e) (w 0x192a1b7c36f0f0d 0x11123dbc29f0946 0x25c4d448e98bee 0x1ede30287b6930b)))) (q (q (q (w 0x26ca4c3c59f140d 0x18742f049a9843a 0x28d609281230846 0x2fa251ec3ab0909) (w 0x114c5024a6b895e 0xdbc3d786050836 0x1eda502c0050f7a 0x28142f086150cf2)) (q (w 0x1ef41b787af024a 0x47c12a8097000a 0x1943d387b50246 0x1e1c53581258f66) (w 0x11145f588828f6f 0x3142fb81df05de 0x39406f864b0c9a 0x1eec3da80970596))) (q (q (w 0x1ebc24a867d0c0a 0x45400287bd06de 0x104c22984e68f6b 0x1bc416e88808f77) (w 0x1bc615886e7089a 0x1ed43d984af04aa 0x47c09187b70f52 0x140d781a90346)) (q (w 0x1bc23d4c0650f4e 0x140d781a90346 0x175c49141a3895e 0x1b840d4cb15079a) (w 0x135c51e83ab0e5e 0x28d412a81a30202 0x1eac08f8123095e 0x1e9c1b780050f72))))))) (q (q (q (q (q (q (w 0x68e3d4878700ca 0x4920d7c6131381 0x9244ec41258346 0xa7c2518b108347) (w 0x4943df862304aa 0x1ebc302811f0246 0x1e9c00287bd06de 0x271c451400580ca)) (q (w 0x184c13b85fd08a2 0x40418c4065895e 0x48e29f89fe823f 0xcaa092c6150cc9) (w 0x1ec21b7c23304fa 0xcd42764005800a 0xe9619a83a489db 0x802378cbbd0f1d))) (q (q (w 0x114c40742018cda 0x1e9e13d89ae8f0f 0x2af23d4c53f1371 0x183c50c47ab846e) (w 0x1ec63048ba68f5f 0x302a3d9c6031675 0x157c62547b58cda 0x1ee62a889908f6f)) (q (w 0x2b2a3dec4530fbd 0x11fc43f47bf8a7e 0x203e1cf8b588fbf 0x1ba243fc27913d5) (w 0x183c55b46e98c22 0x26be3068b609323 0x275a4e0c6071461 0x17b451149c78cfa)))) (q (q (q (w 0x27ae0e28b1693af 0x2ea24ffc6111749 0x15446204a0592ee 0x26461cc89909433) (w 0x259a511c47f1589 0x11fc52a49678756 0x28163068a049463 0x28d62a1854510ad)) (q (w 0x29563bd853f0ef9 0xe4a55bc13f15b9 0x1412239c47308f2 0x302255ec4eb025e) (w 0x2c6c2224ac5893a 0xb444688af10bee 0x2b7e30284a30162 0x5fa578c53f1579))) (q (q (w 0x1340c04b0d9586 0x145cb4b1182c2 0x2cee3398bcc962f 0x2346312849111a1) (w 0x139a59fc3bf0c99 0x10942274b59882a 0x2ab63088aac96c3 0x245631186711229)) (q (w 0x1802590c85b1641 0x2e5e3118b798c22 0xb3e2c082cf0c99 0x2e9624484991641) (w 0x167c0ee8c591415 0x15fc59084bd1226 0x26ec5d280730c8e 0x13725d2c62310b6))))) (q (q (q (q (w 0x58a5d3c41308a6 0x46c2734ba9807a 0x19fc2098453092e 0x2fa62a287d8977b) (w 0x2fae37187390971 0xce2605c82910da 0xdb42204c0d8166 0x303660684451883)) (q (w 0x312e1c984770861 0x31860028691162e 0x31ae23f89570861 0x1434186a3014d) (w 0x31be0e2813c98db 0x31c63c080130029 0x138a639c49d0c9d 0x138a63ac40d0936))) (q (q (w 0x276a63bc3fb0982 0x1dca4edc27d02d6 0x9146194c798146 0x31ee155863e9867) (w 0x30ea109c0fd0425 0x12cc32c4c3b86a2 0x1c541b24c7d8c3a 0x12cc25a88c098ff)) (q (w 0x8f43284c81800a 0x103c20180128ca3 0x32163378aac9907 0x321e2f385fb0889) (w 0xeae26b83ab09a9 0x26fa4a9c00512a5 0x1440549bf800a 0x245e00289169017)))) (q (q (q (w 0x1a0a415c0051055 0x140084683800a 0x1a1e00286868023 0x1a22348c0050d21) (w 0x143474689800a 0x1b4600286d08d1f 0x1b32369c0050da5 0x1434646cd800a)) (q (w 0x1b2600286c88d1b 0x1bda0d9c0050365 0x1446046f7800a 0x2ac60028ab09183) (w 0x1b5258cc0051631 0x1451946d5800a 0x2bfe0028afe9467 0x2a9a574c00515d1))) (q (q (w 0x145514aa7800a 0x2bd60028af49547 0x1fd2170c00505c1 0x145be47f5800a) (w 0x160028c5496fb 0x28f651e86e50e61 0x1f2a62ac68f0da1 0x1732644c83f025e)) (q (w 0xec42bb4c8b8b56 0x4bc2758abd0a06 0x76c0e885cc957b 0x323e3418694991b) (w 0x1b040b14c9180aa 0x4c3b34c938d9a 0x10242e44c9590a2 0x1a441c94c978afe)))))) (q (q (q (q (q (w 0x12942488c569933 0x32762bc85d29937 0x3a607180e901c9 0x96259fc3bd167d) (w 0x261c5ca4c9f825e 0x67c0158198930f 0x23de2fc88f69943 0x328e0ef81dd01c9)) (q (w 0x3296370872f0901 0x1a4a653c14f0a25 0x9ec4ac46938366 0x12b4254871a92b3) (w 0x32ae0f485929953 0xdf2656c2fb0cd5 0x32be1a8843f0052 0x11124d6c27b1359))) (q (q (w 0x2522658c60d0166 0x8cc3ea4cb3825e 0x172265bc545196b 0x32e62b385690826) (w 0x159c2b686030c91 0x11ec326886a9977 0x2fca65ec56708e2 0x15ac2b386090a96)) (q (w 0x32fe11b878097e7 0x49c097851310b5 0x14cc0ae836d02fe 0x15ac2b385690a6a) (w 0x330e34686fe9983 0x331638d870f06c9 0x159c2b686070c91 0x33260978b20998f)))) (q (q (q (w 0x2c8265ac5431969 0x193465d84711966 0x159c1d1839f0732 0x32ee0288cbe9967) (w 0x159c1a786090a1d 0x3fc26c4cbf8ad6 0x20dc1618c57197a 0xfc465c8cbf192a)) (q (w 0x143c28885c9189a 0x15ac2b385690372 0xe8c1cf823718e2 0x10da665c5550732) (w 0xd3c41b847b1552 0x143c288833f189a 0x170c18e8c9510d6 0x6e4665867f0cf6))) (q (q (w 0xe8c1cf856b0ace 0x1554287431d8732 0x332e05180b89553 0x11ec26984af0db5) (w 0x172465c83f1192a 0xe7c1cc85690aaa 0x9da666c5670746 0x33344374ccf82ba)) (q (w 0x33362b4856d0cc6 0x94c289833f086d 0x2224667817f024e 0xc7c64a886f08f6) (w 0x333433f86750b86 0x180c3f6883710d6 0x178c2f5860b0c12 0xe641038cb5063a))))) (q (q (q (q (w 0xbbc2b383a3073e 0x139218ec85b0faa 0x5bc13b4cb588a6 0x333e04c8aa2999b) (w 0x32ca668ccbb0fa9 0x331c41b87ed0146 0x99a659c567175a 0x9146664cc78586)) (q (w 0x334e4d88156999b 0x331a66ac2c31361 0x33342f18cd502ae 0xbbc0de81b9048a) (w 0x331e18e84f30a36 0x81c0c28cd10f3d 0x1f5418e812f0a82 0x331e66387ed063b))) (q (q (w 0x331c18e82790fd9 0x256c621431d8466 0x60c0c2815d025e 0x331e307866292b7) (w 0x14cc668c35b08a1 0x331c43784af0c26 0x15ac422856d05de 0x325418e88630ad2)) (q (w 0xe641cf83a31972 0x33562128aa69973 0x335e18e854f10c5 0x5dc3f64cb99972) (w 0x31fe3488c7e99b3 0x336e3098cd10a75 0x218a66eca5710d5 0x20da66fc31d0c26)))) (q (q (q (w 0x21145f98ce1988a 0x15ac2b4853306b6 0x32dc65d895a99c7 0x1f5466f8ce31642) (w 0xbbc65c831f040e 0x315c18e886319ae 0xe661cc839f0746 0xe8e2b4856b142d)) (q (w 0x335c1cc895b8c26 0x143a18ec31d10c6 0x6e41ccc511189a 0x178250bc56b0ace) (w 0x183c5ca4c4d884a 0x18043068836972b 0x15ac2b6841b083a 0xd6c122844f196f))) (q (q (w 0x32ee25384509973 0xaa431f847109be 0x21140898cb90fda 0x200c33c886b0c2e) (w 0x10642e4867310de 0xc7411c85690ace 0x184c1ad81bd0372 0x335e30985329973)) (q (w 0x338266fc5690ad6 0x32e4422835b08a6 0x14c43cf4cb999be 0x248c2eb888105b6) (w 0x21bc1ad8845095e 0x214403e851b0a63 0x200c0dc82391972 0x264a670c1bd063a)))))))) (q (q (q (q (q (q (q (w 0x264e2b4856d094e 0x33043f68245196d 0x20dc5f9885b0a8a 0x264c422844b083a) (w 0xd6c3ea820719c2 0x2fcc307853097e7 0x6e411c807d0a36 0x214418e8803037a)) (q (w 0x2a0441b45319972 0xd6c62280bb0672 0x105c401879f0202 0x6f418e81b90472) (w 0x14c465c8851108a 0x1442298c54f19be 0x6fc0de885b115a 0x256a0dfc56b0ace))) (q (q (w 0x1e02298c5310a9e 0x256e08188ad846a 0x81c18b80fd0f3d 0x2a06456831d1006) (w 0x1e7c5f9c0fd1159 0x81c18c831d1006 0x29aa65cc31d1006 0x31cc327885108e2)) (q (w 0x159c2b682a910d6 0x262c1344c73853e 0xc2c63987ed04f6 0x2a043cf8cb9053e) (w 0x178c18e8803108a 0x2fcc4014a818be6 0x27742224bf3863a 0x2fce5f9831893bb)))) (q (q (q (w 0x15b414f82a919b9 0x11c42184c738ace 0x2a04308886e9973 0x127433c864c9503) (w 0x1e041f889249983 0x159c2b482350b92 0x1e7a492c31d1006 0x21d441b4cdd8202)) (q (w 0x1e7c5f98c730616 0x2fce18e8803040e 0xa7c1548cc110d5 0x159c5f983111983) (w 0x337e18e8803040e 0x200c103895b062d 0x2fcc66f8851063a 0xc74613880297e7))) (q (q (w 0x337e1228276984f 0x1fb45408c2704f6 0x182c0df4a8197e6 0x21e437e41bf90b6) (w 0x309e14f87ed04f6 0x2a02670c0230271 0x140a540cbf3184e 0x216a5f9c1cb039e)) (q (w 0x2302613c53f197e 0xa9c3694ce383de 0xbc06f4ce58542 0xb6c5584ce781c2) (w 0x10c404d86390622 0x107446681cd0bc2 0x1e7c27585010a0a 0xd4442d883715e2))))) (q (q (q (q (w 0xda41bf833f06a6 0x185c2ae839f00b2 0x200c29888630a86 0x1bf44228207063a) (w 0x10642e4867910d6 0x8e42b3856910a2 0x2a043ea81bd0372 0xd4437e4ce9863a)) (q (w 0xf0416887ec99d7 0x25c239810b000a 0x30fc466843106c2 0x33ac41b841d112a) (w 0x207c2ae856d067e 0x8e420b85c90d02 0x15a42b381bd0372 0x14c443186530996))) (q (q (w 0xf0618e8ce91502 0x105c1bf80590df9 0x2a040de81b90472 0xda442283c1063a) (w 0x17221e0c531073e 0x159c2b484190ce6 0x323e6478052987f 0x216a674c1cb0631)) (q (w 0x2a7465f8b6f09d6 0x13541d5883708ea 0x15740808b3509ae 0x200c2988863103e) (w 0x19ac253879f063a 0x19b443586110606 0x15b42a184170b92 0x14c443185670ad2)))) (q (q (q (w 0x30fc428807d0faa 0x2a0411c83c110de 0x1f60de81b9063a 0x198a1e0c101062d) (w 0x15a42b686110606 0x1b32540c07d0b86 0x33ae09c8c3f8d6e 0x33b630c84770c75)) (q (w 0x26de3088303136d 0x99e2f185f304cd 0x15b414f82a913cd 0x2ed45fb49e78ace) (w 0x21ac2e1888908e2 0x1e0416880ad00c6 0x3ec08080fd10a2 0x1bf44d8829f0632))) (q (q (w 0x200c03e82070f3e 0x26c6540886f063a 0x1054677c0630111 0xa7c428878113be) (w 0xc5c188810101fa 0x3ac07a879f0dfa 0x81c4d8827705ae 0x3262075c31d1006)) (q (w 0x10c421983410136 0x138c2298471106e 0x214442d811309ca 0x12bc25980170aaa) (w 0x1bf41b0835d094e 0x207c2ae844f089a 0x14c44318cb701eb 0x65c2e285c30472)))))) (q (q (q (q (q (w 0x3ac3cf81bd0372 0x21bc18e807d108a 0x3ae07582751502 0x125c222835710b5) (w 0x95c41b812f012e 0x1bf42ef841d04aa 0x1e0411a87d501ea 0xc6408080fd10a2)) (q (w 0x81c2f185f113ce 0x171429888630fda 0x200c4228a8110de 0x1f42e1879f063a) (w 0x65e0cb828081eb 0x4043ea8cb310a1 0xa7c15488ad10d6 0xb5c18b831101fa))) (q (q (w 0x1e7c07a819704ee 0x200c07587ed040e 0x3ae03e85c3063a 0x954097855510b5) (w 0x170c12287ed13ce 0xc74401807d0faa 0x156c07585eb0476 0x63c0b7407d80fa)) (q (w 0x6440c3851081d7 0x3d603e856b0ace 0x5bc03e418f8c12 0x1d7a0cbc1bd0a62) (w 0x256211cc5950da6 0xa7c63987ed0c1a 0x81c3cf81010632 0x65c18e8803030e)))) (q (q (q (w 0x114c41345c380fa 0x48c1ad85c310a2 0x5740cb818f10b6 0x218c0de807d01d6) (w 0x61c289418f8a62 0x330418c45c38322 0xc7440182070ace 0x1fb44c582648b8b)) (q (w 0x81c18c85c5053e 0x1e7c07e8187031a 0x200c03e82350f02 0x65e4288197063a) (w 0x2c5c295835f1419 0x2741d885d50c32 0x25bc31f8643004a 0x207c2ae82a911a6))) (q (q (w 0x14c4431807d02ba 0x11ec18e880309e6 0xd7e0cb818f106e 0x182c3ea89110a21) (w 0x81c2b58567037e 0x15ae279807d02ba 0x21ac30180f5142d 0x15542b587ed06be)) (q (w 0x21ac154896e86bf 0x170c3f68603067e 0x150c3ea81bf01ea 0x159c279855506be) (w 0x20dc298886300fa 0xc744018197031e 0x6fe466884481eb 0x63c41b850504a6))))) (q (q (q (q (w 0x3d442d853f09d6 0x24921afc53110c6 0x63c41b85c7197a 0x15ae19f837f032e) (w 0x6f4075829f06be 0x218c42d812306b6 0x3d403e815d0a62 0xd7c4ad831886bf)) (q (w 0xc744018197040e 0x81c49787d50322 0x216c29f807d02ba 0xd7e298886301ea) (w 0xc744018cdd032d 0x6f4075856a832f 0x3d442d812306b6 0x6440ae853110c6))) (q (q (w 0x63c41b81bf00fa 0xd7c3f68265012e 0x3ae03e818d030e 0x3ac14f81970631) (w 0x5bc18e8803040e 0x1f603e8531037a 0x18f2075c47b12c1 0x1a3c36240f58c2e)) (q (w 0x64623a89be831f 0x134a0cbc12704b5 0x28c66741bf895e 0x15b43088982863b) (w 0x156c2e5435f8ad2 0xd7e33a835e8a63 0x15ae02880ff0175 0x156c20b87d50f02)))) (q (q (q (w 0x159c2b485cf0b96 0x54a2b6c85100fa 0x104c2b645c5806a 0x1f42b385690b9e) (w 0x134a456c79f104f 0x15745a1871b08ea 0x12bc4224925903e 0x1e0407f895b89ae)) (q (w 0x1f42e683f1082e 0x33324c1c5670ad2 0x260c43749b184f2 0x200c33f885106be) (w 0x14145b985009307 0x285e11e825493cf 0x2a06258858d0cb1 0x25e412c809f0689))) (q (q (w 0x3fc54186d498e7 0x1a24027899514fa 0x1c0c639823d047e 0xd7c437881f0aba) (w 0x3192639c12f1006 0x2d0c38d83f908ea 0x15cc6398727124a 0x2bc43df8b110ae2)) (q (w 0x2a0440f855d025e 0x200c1af886f0c2e 0x333466982668e4f 0x12bc43d82d704f2) (w 0x1c9c3f682c302ee 0x153c42d87d510c6 0x260c29e85550ab6 0x19fc33d885110d6))))))) (q (q (q (q (q (q (w 0x200c1af886f115a 0x6e63cf81bd0372 0x29120dec23d0d25 0x1a343a5426788ee) (w 0x4ac107818486bf 0x140404c8b728e4f 0x1241a286910a0a 0x1c0c05d80b70032)) (q (w 0x1c5c1c9871b0d76 0x32fc42d84eb159e 0x11ec23e8837184e 0x207c2ae84d908ea) (w 0x183c1d147ed8202 0x1a043c087ed10c6 0xfc4209841710a2 0x15a40b8855b0b9a))) (q (q (w 0x18c4183807d0ace 0xa8c0af82e48747 0x14418c8183062e 0x1bf23f6c543042a) (w 0x22b6085880394ba 0x1be43f68781082e 0x11f442284ad0e2e 0x157426c84d708ea)) (q (w 0x194c080807d103e 0x249608080ba8fdb 0x18fc25482a919b1 0x2a7430c847509aa) (w 0x259c567892500a2 0x17342aa885b09d6 0x15a42a187ed07e2 0x1f440f85670aba)))) (q (q (q (w 0x264c26b47ed8202 0x183c2a785cd07e2 0x40434087ed10c6 0x1f42b385690996) (w 0xe8c3ea8631060e 0x260e051825a8fdb 0x1bf24c9c2a9025e 0x1b7a37ec4531876)) (q (w 0x12cc25a8717147e 0x10744c985e10a32 0xda437e88370fbe 0x2ec0288781108a) (w 0x207c2ae839f1582 0x218c27586170faa 0x116c226439f8f3e 0x20de04d80b88dfb))) (q (q (w 0x211609883430a09 0x584431c3610245 0x3f4401878082c3 0x214403e839f01f6) (w 0x15542a7885b0f3e 0x104c33985cd10de 0x15a41d187ed10a2 0x6e43cf807d0ace)) (q (w 0x1e021cfc79f104e 0x1f405d8051115a 0x21440dc87d50202 0x1e7c1cf886b0cf2) (w 0x7c1da8ae88747 0x2140c180bd0082 0x12c410a80510106 0x136426b878108b2))))) (q (q (q (q (w 0x15741d183f1082e 0x19b443787d5103e 0x19e442881b90202 0x7e3cf839f10d6) (w 0x1062e683f112b5 0x159c2b4801f0a7a 0x404336886f00fa 0x21ac33c88510372)) (q (w 0x173a00fc79f073e 0x159c2b4801f0826 0x1e7c00f856d00fa 0x15a42ad8040803f) (w 0x19b4437807d0ace 0x21ac33c88510202 0x6e41cf801f0a62 0x1e7c03e85670ad2))) (q (q (w 0x10616c8728803f 0x42203ec093016d 0x18ea041c3930d62 0x18f2042c61908b2) (w 0x2a9a084c61b054a 0xcfc46641b98032 0xe8e0808c38873f 0xed637287310905)) (q (w 0x114c26f4531896a 0x159e1d783b48abb 0xc4a2b4c27d14e1 0xb64368456d85ae) (w 0x1074635478185b6 0x19f424e8be08f3f 0x1fb6057899a8fab 0x2d2a401c5d50a4d)))) (q (q (q (w 0x12a41c9481f88fa 0x7ac0f78526904f 0x1a16086868490a3 0x2fb242dc3f106f9) (w 0x180c288486b8206 0x22b6052868890df 0x60a4adc04d0171 0xd9401f8993808a)) (q (w 0x1c3451fc44f1337 0x266c6224b4b8dc6 0x2dce3c7871b0e1e 0x113a5f0c4c51909) (w 0xf4c2274bed998a 0x2d4674813c984f 0x113a61cc18302fe 0x291261dc69106c2))) (q (q (w 0x1c241c9834708b2 0x31ce1b08c4498cb 0x1b7c14682870621 0x10c43db85009967) (w 0xf4c230871b0682 0x159420e887d089e 0x1a3c3448cb30bc2 0x26c050841d1876)) (q (w 0x32de5ed84eb18e6 0x275633c82d113a9 0x2c1e1a08b070861 0x32f642a86e910a5) (w 0x6c465fc6cf0bc1 0x18445d24cc18aca 0x212c42e885f0c0e 0x48c1ea8594974b)))))) (q (q (q (q (q (w 0x2a843df81731372 0x333656187530ebe 0x11c42b782d10c99 0x30565428c15104a) (w 0x1b441c984b315f5 0x5cc4dc85610b1a 0x1d4c6668aa10f7e 0x8241078c3b0d1e)) (q (w 0x19e460a4aa182c2 0x2845508811104a 0x10742758b070136 0x5cc1ec89b8982b) (w 0x11dc282871b10fa 0x83c3688ac9085e 0x1a2434784eb0412 0x44660809b0142))) (q (q (w 0x13ac04d80a1083a 0xcbc5a3812282e7 0x2c1c60a81730662 0x92c20e84eb02c2) (w 0x19e424e8b0e968f 0x1c241a38c4a961f 0x117622e85e0982b 0x158455781751371)) (q (w 0x21f41ae8acc9897 0x17842b28393159b 0x107461d868f1966 0x23042b987be999b) (w 0x26fa667c15f02ea 0x334e4dc817f0256 0x334c0ba8aaf199d 0x13ac30b85e10482)))) (q (q (q (w 0x1ce462586e2999f 0x113c1e98ccf0972 0x11dc666883710fa 0x33360b084eb083a) (w 0x112c667c3d51141 0x130c5c94cd9896a 0xb444688bf711ba 0x337600f810f0cf2)) (q (w 0x1efa674c0fd00a9 0x5e422f83d3152e 0x2a8441b887d089e 0xd0c21983af065e) (w 0x1c6a678c41d086a 0x443448cc1159a 0x9042f04acd883a 0xf4c3df882b0c66))) (q (q (w 0x20dc43e844f02f2 0x5846788477159a 0x10cc1d7832f09d6 0x82420e84350686) (w 0x23c1f4836899e3 0x104c22a4cf386fe 0x31121c0c38106fe 0x10b41c08cf586b6)) (q (w 0x153c20e8435067e 0x33e602380b899ef 0xd6c2274cf799ee 0xd6c67c838099f7) (w 0x33fe08984e699fb 0x6c4557817519a5 0x1c7437083650972 0x21820d8c3d30e16))))) (q (q (q (w 0x120c6668b4b19ee 0xebc19781b10e5e 0x107421a83430866 0x1341e9845f178a) (w 0xd945578b308363 0xcbc0d88cf102f2 0x107421a8433075e 0x2e402683d308be)) (q (w 0x92c43e81b1889e 0x1a7402a471d883a 0x31cc1e980fd0726 0x21f422780b9016e) (w 0x11c466e87d708ee 0x1f4c21983af065e 0x1c7420e84350686 0x1f42598c71d0f9a))) (q (q (w 0x131459d4b4b99ee 0x1c745988b4a999b 0x92c65b871d978a 0x264a598c71d168e) (w 0x264e348844f009a 0x2d1e22783d306c9 0x2d2e22783d31335 0x264c38a841d10fa)) (q (w 0x334e04d80a1083a 0x2c3c4324cf19862 0xc0c339866699ef 0x21c4680c597098a) (w 0x1a07 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,32039854985043496312889349),(5,1153061707910340784),(8,1805979735667294212),(9,1053962173398220933),(10,9664757776),(15,235),(22,70126110225840185393381574),(27,9003002018649834406021),(32,69826370871355),(50,69822476674246443893792855),(51,70124486732196270763475077),(57,9408979022453115945148),(61,16040198287),(62,28039694196755),(65,2150173129678328833665704248221712),(66,68726725271643),(69,9335097462319832539309),(70,936844940499099788),(116,1004423675800354956),(117,4612122914324849532953),(122,69827377856572),(132,68726724976693),(143,436884902009765913),(144,1107989974488645798),(145,56631627399206),(146,9445881518899099844731),(156,10773132750418941878276),(157,10773348923201055662084),(158,10773348927599370608644),(176,463926292795170823),(177,1324083581899038726),(178,1324114368627269638),(185,766325601881672121480363633358353358911280454340855373830),(187,8412530502476195242009),(199,1328598175166021636),(200,21104030009139818081447655068085469228),(203,90713736257556),(209,137451705696443),(212,4685909891720273322016),(215,1071984270167023791),(216,141574248069601524970102819300097097146388),(217,1806001728584532012),(220,25389877416323669033033734),(222,38085074311360362433593388),(223,572010485164728400),(234,633901773675270397285614624942),(240,9334899274795613192337),(253,604184865318429943426855182458),(254,1067410293070250020),(256,140204712976574),(257,1013432525396541492),(265,292766964148019217),(277,1053948428160475281),(284,38085258972469627871150124),(289,1842004136921817106),(306,846777897163456660),(307,68725584339012),(311,5192923326925279062998908862267552),(345,140204712886453),(346,1053948428361834670),(347,128655814009006),(359,1153060607593193645),(362,9298023808193998979227),(367,174830805057599),(368,38085074315869460290191404),(369,1098981675319328805),(372,128655814025388),(373,1148546560793501868),(374,9076667380160198467753),(377,495453140528439366),(381,140203437580460),(382,1148555356550946997),(398,2804215876716876439558),(406,1081411),(411,1613956),(412,1630340),(413,1728644),(414,1859716),(418,1459212463857246212),(419,1459221259950268420),(428,1026937276964839556),(431,1643872141999194156),(433,1468220762757849094),(434,1468229558850871302),(436,15436726471),(439,1153027620096778400),(448,1044951675071660168),(457,15053020595190753755202),(459,1679492),(460,604186074354943536044875022504),(461,1695876),(463,108307734503444),(464,1794180),(465,4612122903329531928601),(466,213861857525859),(469,53332622811168),(474,307041169819187842248950251586),(477,1153052362061488304),(480,436884902143983641),(491,38387453479846891496267846),(493,9445602264933595545769),(494,9445881512302030102712),(495,77380034150470326601253037),(497,1153061706366836926),(531,2150158273189152981948456065581074),(533,14631469267),(543,990910679573102740),(545,1031443076219551892),(547,9261364524272049627284),(558,441403896880578610),(559,52232909922324),(569,123314344747336099095494722),(605,58830852235332),(630,218259904036963),(632,15436906723),(635,37782953708079925550268453),(649,1062977070777794724),(652,6308945971),(660,140200686092337),(663,572025879535558743),(664,21104009714348698342952134173939826754),(668,1148545463832068262),(686,8302034753247149424800),(691,307041169819187842248950194242),(692,1153027619291472032),(693,53329065615377),(694,105007723020320),(698,1639370194458083372),(699,1639378441399271468),(708,1135037413527748780),(712,1648386740300070990),(713,1648378493358686254),(714,1648386740299874350),(721,1148545463832297679),(725,1144045712428351662),(737,8707894634869595381927),(738,810742502202318997),(784,15053110685878018850874),(791,1144052860663316666),(806,1153060608667254972),(808,382838957635182617),(819,1153061708313116862),(820,125355601207437),(833,1751936540138848260),(834,106115490054320),(835,1769950938648330244),(836,1787965337157812228),(837,563003285574426644),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,4649056922773817245740),(844,3252489),(845,3318025),(846,3350793),(847,3350797),(848,8117382613242311696448),(850,3252501),(851,3318037),(852,3350805),(853,3219739),(854,3350811),(855,3318049),(856,3350817),(858,3219749),(859,3252517),(860,3285285),(862,3350821),(864,3252519),(865,140202632290485),(867,9408947493957323702462),(868,1769972931565568044),(869,1787960941393371154),(870,1783483730447679532),(871,1801471740275482642),(872,1819512527466643500),(873,1842030525603495980),(874,32038895664264827462058000),(877,119860593524822),(878,1751932144374407186),(879,1819486138784964626),(880,14352044320389790793794),(881,14499618272979467206722),(882,14794766178158820032578),(884,1148557008905683125),(887,3350845),(888,5704802357),(891,21103644601263457654040081686669410348),(893,3350847),(894,51683288375383),(896,3219781),(897,3252549),(898,3285317),(899,3318085),(901,3187015),(903,3252551),(904,3285319),(905,3318087),(907,14942340130748496445506),(908,9445872477612233072813),(909,14610298737421724516418),(910,3671532117549950178649967647989780),(911,139102516584617),(912,3219821),(915,3837377666631099293704),(916,69826370846779),(917,3318097),(918,3318109),(921,3318111),(923,110016861820443817507520556),(927,1081451),(928,11275370536),(930,15301902436),(931,14228160596),(934,12885983296),(938,16912515196),(941,17046732926),(944,1081430),(945,15436120166),(946,1081368),(947,15033466976),(949,121509256011858),(953,3984965149811403989012),(960,14905541226988472623148),(963,125909182619784),(968,12080676916),(975,563017029469773901),(978,1153060607592603709),(979,1139510222869659781),(980,60480052568102),(981,140200686092433),(982,3984965149812410720297),(983,140203236540585),(984,1031448024491663570),(985,1153060608197230779),(986,140204712960181),(987,15053034108739421585474),(988,1108012515215138985),(989,1153045214430666912),(990,139103322153108),(991,59380540940324),(995,3837377668281373466665),(1002,139104060448961),(1007,68726255427661),(1014,1031445275444158597),(1018,2150098844208105591415719610859524),(1025,554003234286264358),(1029,2150098844208105591415721020260358),(1031,9408974512256620175567),(1033,604183654732200676539210301577),(1035,1044962122311188646),(1037,1044962122311188649),(1039,563003284902903825),(1040,9445804950009323200717),(1041,77380587633871627382128813),(1043,1010191112170186332089059213378),(1045,17282012711237326575327518455906025508),(1051,46730922057736),(1058,3837377684775725506565),(1064,468430992672546863),(1069,972886384317628497),(1073,463926292795146247),(1077,436884902143926289),(1079,9335115478367811158180),(1081,463924093772251215),(1082,46732801212441),(1083,101167217877125),(1084,846777897163497605),(1085,69827377741886),(1086,6308946005),(1087,1153050160420790432),(1088,69825297276990),(1089,108313439240333),(1090,9445881522748330311893),(1091,50583374045204),(1092,69827377725500),(1093,135802303979668),(1094,1067452076055625780),(1095,1067469668241670228),(1096,1134995625105686592),(1097,9408979022452780179644),(1098,572010484829167686),(1099,311992929939422362203222278210),(1100,9445881512302634320044),(1101,1049444273005002792),(1102,9335151507164830122197),(1103,101709120864280),(1104,69827377872990),(1105,69826371108951),(1106,6936804533563641110676),(1107,1139529467276443853),(1108,69827377872958),(1109,9445881522748867313852),(1110,119989023840511190087385094),(1111,1026943867390058592),(1112,75867068878839691840135316),(1113,9113790554088039424148),(1114,1053948428160475305),(1115,990910679573176468),(1116,9445602263833815359648),(1117,1153060608197492924),(1118,1067481767030931621),(1119,139104663273524),(1120,262470492037476332793191841836),(1121,1148549312323993772),(1122,140203773083820),(1123,9445881513402212679855),(1124,9445872513898734330044),(1125,9445872513898734166197),(1126,47834460618772),(1127,9445881513402213130416),(1128,140754468692149),(1129,563000534983155732),(1130,1139529467276443796),(1131,122602056712224),(1132,5192876272810820787438569567510676),(1133,1153060607593390268),(1134,140754468577468),(1135,1071984270166769830),(1136,1071984270166769833),(1137,139100570427540),(1138,127005942497455),(1139,468430992873914404),(1140,9261364524271848161428),(1141,9334921799391558049952),(1142,69825498669118),(1143,46733808001044),(1144,1153060609606820021),(1145,1144045712428294318),(1146,9445804950007913750725),(1147,1153060608667254963),(1148,9445602264933326987424),(1149,9445872504002324045993),(1150,9445881518900643610814),(1151,69825297309758),(1152,1031445275242807444),(1153,118761551667348),(1154,574469467454236214166309511188),(1155,1044961022799683748),(1156,45633759518740),(1157,13540387581146570522690),(1158,274854729019115366590001463342),(1159,21103746043025664075431042373938323519),(1160,743151116342337574),(1161,9445881522749001547998),(1162,9408979015306088816830),(1163,2150190453584585897409895756611588),(1164,1139539361270243502),(1165,130300517498940),(1166,1148553160413692070),(1167,554002134774620196),(1168,103912238432364),(1169,572010484829143110),(1170,53330676228104),(1171,76473561146694288360972484),(1172,139103925936302),(1173,9224471042172615540923),(1174,604186074354943536038968729682),(1175,3837377660034230853670),(1176,139100570427525),(1177,69827377856604),(1178,1153050160420815008),(1179,1153052362061512877),(1180,633901471222454571343560704204),(1181,140204578291884),(1182,562985691106377760),(1183,9445746396616225038496),(1184,1153050160420815024),(1185,114905475416096),(1186,130300517498972),(1187,67626139820052),(1188,414377898519330836),(1189,633901471222454571343560442028),(1190,103912238432348),(1191,22542136057873),(1192,563017029805154357),(1193,314473646127153998484904353836),(1194,1071984268622536753),(1195,563017029805252677),(1196,1098981675319500964),(1197,22541666254855),(1198,8634116660276118233255),(1199,9445881522749001416894),(1200,4612100396326712680473),(1201,563000535318700052),(1202,563009333223923732),(1203,563007134804615245),(1204,128655545508014),(1205,864795044452089920),(1206,68725651431484),(1207,563003285440069692),(1208,1126021967399051474),(1209,140202498285778),(1210,936845489248239752),(1211,9002839869819446468756),(1212,382835108740366361),(1213,9335097462319832473764),(1214,108307600261140),(1215,69825297104947),(1216,436895898602676292),(1217,382838957232390169),(1218,990910679572062229),(1219,77078356160948071067795645),(1220,1126004373065261210),(1221,9999482905),(1222,9445881522749001547966),(1223,8560320698775009263749),(1224,140203236368577),(1225,67958890870528956026075907254936289284),(1226,238708374114467845),(1227,68725651243059),(1228,7674624745369370738828),(1229,98531291680769657035685929),(1230,1144006670839177256),(1231,1148553160883421371),(1232,1040437078246555688),(1233,436900846270357521),(1234,990912327162527892),(1235,292766963879641105),(1236,7674633757517434462344),(1237,486445941139071012),(1238,959366238378991749),(1239,8634035594383917990062),(1240,74357424277872794473447592),(1241,7674638264415596716168),(1242,8117414164280642797713),(1243,140754603163873),(1244,495453140528439334),(1245,9445881522749001441487),(1246,73752887558569537844977832),(1247,314470321470415540720478142508),(1248,633901773084911518939671339176),(1249,9445872500154570481824),(1250,1139539361538703520),(1251,9335106467317849456785),(1252,77380329122716427379663008),(1253,1071953480082833553),(1254,9445881489759491399840),(1255,1076417492459208774),(1256,131400163344478),(1257,121504558719036),(1258,1139548161054613685),(1259,9261305965378909757502),(1260,1126004373065261234),(1261,1148544911525953705),(1262,4949452701291341344343972727504932),(1263,846777897163235461),(1264,9076843046387409870919),(1265,990895284665188500),(1266,1153060609606852796),(1267,722988418740655753939327975428),(1268,604184865318294815096062640276),(1269,563007134804353069),(1270,9445602261634590810272),(1271,77380661420818231849271464),(1272,8449437547608159715461),(1273,68010194880076613185478804),(1274,77380661434353220322787509),(1275,1153052360450637933),(1276,121501874036756),(1277,8301827554674377588872),(1278,8117414159882596286597),(1279,77380661348778229997387948),(1280,9408947493957793226929),(1281,77379886544978794631266476),(1282,557139516457641665558668968084),(1283,1139539361538744494),(1284,9445881518900173586611),(1285,9445881518899099844780),(1286,262473514794756239832709087236),(1287,77380587570812985120686244),(1288,77380661402828025145704620),(1289,135802303979653),(1290,140204712566957),(1291,32989308690468),(1292,77380587570815734638149801),(1293,3837138962656105013265),(1294,454896551270432809),(1295,9445602261634255282336),(1296,9003002017000365129797),(1297,563007134804648013),(1298,9002857885867424759941),(1299,1747442840008957956),(1300,68916889132195395157622932),(1301,564567155771016743521914978452),(1302,4612172464368527310884),(1303,382843355748802580),(1304,68725181653069),(1305,37480611392548597437677612),(1306,126459138875433),(1307,4685896383670841393178),(1308,1148546559988080785),(1309,1144020420103487504),(1310,2515281262251981731508037960171586),(1311,807168341448905568882312740905),(1312,4501496501875354673202),(1313,81919321194564),(1314,50583642480708),(1315,53332421550148),(1316,572010485097603104),(1317,932341890627543180),(1318,9445872510600199241915),(1319,14295769269),(1320,307041169708493863709275947074),(1321,10805051408),(1322,1035953268285317136),(1323,1139548160517644476),(1324,981897982156210240),(1325,1144034165945630846),(1326,936845490254913669),(1327,9408979023552426025150),(1328,121501739794452),(1329,1148524020469465248),(1330,106115020226720),(1331,70730204146703035830247557),(1332,869298094323663008),(1333,4685909894469454929945),(1334,563003285440167968),(1335,16912310332),(1336,1153027619828400288),(1337,14314961665113761153068),(1338,56826007496458830945026184),(1339,8389484636),(1340,76473561164711435246616748),(1341,97926090784100853938855945),(1342,3837377657284981891077),(1343,68725651243067),(1344,572024229798355023),(1345,69827176046639),(1346,6174711875),(1347,8523702334),(1348,81915763957768),(1349,9408947491757964665004),(1350,1098981675319459988),(1351,22542136057863),(1352,1153061705292939440),(1353,140200686092464),(1354,14965989458),(1355,37480722203628425615786033),(1356,1819515279198765102),(1357,3984965149810598518789),(1358,32039854998555396720312336),(1359,1153027620231151761),(1360,11327797468277939648128029476871084848251194720260),(1361,3099395315889445421062),(1362,1098984424568430740),(1363,25389877416323669033009156),(1364,1099008066820260036),(1365,1071983716719779985),(1366,140754603188446),(1367,58830852235300),(1368,32038858743756181790359570),(1369,1139542110049312935),(1370,1139544860438995108),(1371,1139516820744937641),(1372,42540427923887284243063860831551275196),(1373,549493036112388155),(1374,901257829137551587253078556713),(1375,68725651152941),(1376,572025876515348512),(1377,468430992873758767),(1378,1153060608197533877),(1379,382828510462550021),(1380,68725651284027),(1381,486445941273698340),(1382,1159778962943632410663611667451112498042814468),(1383,3837386691975785865248),(1384,1837514832556367876),(1385,139101174407316),(1386,7674638256168252850309),(1387,1148553159809441980),(1388,9445881511203122577584),(1389,486445941273698372),(1390,139101174407332),(1391,140754468642997),(1392,184724061036560),(1393,9445881522749001547951),(1394,9445881489759759958192),(1395,468429892825489444),(1396,168797668150216573936684183442075429158916),(1397,141295566217280),(1398,1139544858291372180),(1399,139100368961684),(1400,463926291520200745),(1401,571992890025566240),(1402,37480722140567033904218156),(1403,8523702366),(1404,1108013067185963183),(1405,69825297129531),(1406,141304223744064),(1407,3431436709216217350150),(1408,141295700901952),(1409,869295895300309140),(1410,106115020128404),(1411,3837377684775725842509),(1412,1153061707843354814),(1413,269902968788186869195566759980),(1414,31435871794148946349441060),(1415,1139534412930908308),(1416,3837386660635610390535),(1417,1044943978355630216),(1418,572024229395554336),(1419,30225949706249592599789572),(1420,14905446628855839596585),(1421,1613989),(1422,68916446356294430599815304),(1423,3837107435808439205893),(1424,1026940575633997924),(1425,1148557009576755388),(1426,1148555359436914878),(1427,75869098218849482701185192),(1428,128655813984433),(1429,9003002017000365523125),(1430,604183656060397776692957151380),(1431,1837529677708247086),(1432,246392349548296575737599820147449508732953),(1433,125356137914468),(1434,563003286044188704),(1435,68725651497020),(1436,113809185407112),(1437,9408852909568585629841),(1438,38388006931716396070641746),(1439,1153060606586691772),(1440,633902378211985201893505482950),(1441,119688342092277903713206338),(1442,1108013067185807526),(1443,12027736555453260906502),(1444,121502545199136),(1445,807168341448941600428379209769),(1446,7674633752568625479820),(1447,137997098778716),(1448,562985690770808864),(1449,1062977070777933988),(1450,103912238317660),(1451,633902378211985202993084104849),(1452,9445746396616224669841),(1453,8117490733720645304465),(1454,1153061709319676109),(1455,1153061709118619823),(1456,5839044627),(1457,31435871794158843363450912),(1458,77077728917604722093457577),(1459,1468220762757849127),(1460,4021840609817492029444),(1461,269901155104287026273338302525),(1462,8560081976655523119113),(1463,468430992672694351),(1464,9076653869361316356265),(1465,144297005607451747491633209168225611620376),(1466,1148553160413692102),(1467,454914145603756037),(1468,9408965511654300860594),(1469,563017030878896181),(1470,2535603289865604191844110128496677),(1471,140204712829121),(1472,1153045214162182304),(1473,15436865735),(1474,9445881522748464644268),(1475,9335178535360133865692),(1476,122601385640006),(1477,9335065929974743072916),(1478,1153060609606852828),(1479,1148546563343655089),(1480,9445777926760882086064),(1481,8634058124478226169896),(1482,9408979019154983493822),(1483,9408979022453182972082),(1484,7674638263316085088392),(1485,9003002020299101733012),(1486,9003056068993060610221),(1487,9003074085041173471396),(1488,14160740439),(1489,414377900465627161),(1490,77379664985854688845660256),(1491,1153045214564942037),(1492,1324083581899038729),(1493,126455716839591),(1494,9445872506202488479932),(1495,1153051262550024368),(1496,1031425481885761669),(1497,99517077823528),(1498,122610311659660),(1499,563003285842878496),(1500,563000535318634528),(1501,1153045214564909216),(1502,15101239489),(1503,75566940623003906559590578),(1504,572025878730129458),(1505,68725986992195),(1506,53330676228116),(1507,1153061707239112879),(1508,120960776315013),(1509,9445872513900345000129),(1510,9445746397716004733073),(1511,9335065933273747423377),(1512,9076870068535266394319),(1513,55529833930793),(1514,1153061709118496990),(1515,69825498636355),(1516,70126146975196100158628006),(1517,712771),(1518,1153061707440578750),(1519,70126147096801536703266948),(1520,17114833121),(1521,1031430429688012948),(1522,140754602811582),(1523,9335065929974743187604),(1524,1144006672785416293),(1525,311992929976338370547801489474),(1526,2150187984959132326650525449207814),(1527,9445746397716005126337),(1528,9445881507353825247377),(1529,468429893160902701),(1530,9445804950007913455761),(1531,1153045214564941984),(1532,9445795942808658911401),(1533,9445795942808658780335),(1534,184665178586120209),(1535,1031445275444158612),(1536,8302025743848535875744),(1537,1013431976714764496),(1538,562985691106394148),(1539,923334691372802184),(1540,1153060608197492917),(1541,76771438557433324471173196),(1542,9003002017000365547701),(1543,1062977070777794597),(1544,9445795942808591663279),(1545,563003285440184388),(1546,67793163348704680587203968074812768260),(1547,1044953874564677768),(1548,1044958823105200264),(1549,8560329682881567031432),(1550,1139536614907412668),(1551,140204712960220),(1552,1648386740299874343),(1553,140204511707358),(1554,3837386691425359011907),(1555,52232641462351),(1556,9335178535360133562461),(1557,1031425481885646996),(1558,1787985130246430726),(1559,810740302977540228),(1560,67),(1561,1098981675319500948),(1562,125906229469332),(1563,127008761233577),(1564,397467086556003237519650159892283439357956),(1565,123616465476733269268643844),(1566,981901280825409620),(1567,1319612968828518444),(1568,73752592523266994566897812),(1569,1040435979876712614),(1570,5839167558),(1571,8818588628805050040516),(1572,9408911461862038323398),(1573,3948071662766717739017),(1574,549493036447842323),(1575,88859885128367218314510342),(1576,127008962560169),(1577,139104060408001),(1578,262463237744553761983627837444),(1579,119860593524760),(1580,633901773896676369865131942062),(1581,563017029805056045),(1582,563000534513369133),(1583,1468229559052197894),(1584,170158797759864816824706172686144343425028),(1585,626473226745202394264494555204),(1586,8275485591804860788177345702281220),(1587,604179122219675351011686326332),(1588,51682885640271),(1589,563017029335531597),(1590,19949194593122984313012228),(1591,10773348927599706152964),(1592,981897982155816976),(1593,56630687997959),(1594,1153045214564819104),(1595,9445881507354093674656),(1596,32644834507272614469509145),(1597,563017029805154349),(1598,69826371084375),(1599,30830486412040401280090116),(1600,2576128491667288936085707345477676),(1601,8634089656273022886021),(1602,140204712927454),(1603,1022438075987951764),(1604,1026913079789002789),(1605,628944875140655635248625090734),(1606,1071984268623061157),(1607,19948161548430509430849540),(1608,19948751844240868136501252),(1609,32038674249289998237229062),(1610,1008926177124515936),(1611,1153060608801571021),(1612,262470492037476332790507159556),(1613,139103053660184),(1614,9445872504003733618864),(1615,454892702778335252),(1616,8560118009301034123397),(1617,1067474069577007252),(1618,262472305979671137239970709570),(1619,8707908163811694452869),(1620,119687567288493311217205314),(1621,1648378493358686257),(1622,77078245480485830585467052),(1623,8117540287063663362181),(1624,8117526774614708363397),(1625,14905261974123822055442),(1626,9445746397715535364256),(1627,17282053283483267678265847161626501141),(1628,121501739794500),(1629,14965989446),(1630,70730425588699460134731872),(1631,120897083408414749952999442),(1632,14757877198009343049746),(1633,1463728156904374316),(1634,262474119257666047147430658054),(1635,9445881521099197178046),(1636,68916815426303677304217637),(1637,46732801155080),(1638,1148541614802862225),(1639,572025878461669447),(1640,13355434071),(1641,2109623164845060762041275165909013),(1642,215426957340324857445020123140),(1643,1071984270166999238),(1644,572025877991931983),(1645,8781690634855623934039),(1646,9335065932171618615336),(1647,1107989974287294630),(1648,10773132750418941878293),(1649,2251609936497372893390938420232236),(1650,15089914069593136472110),(1651,990895282853200005),(1652,653651987263137681299793297412),(1653,262460819671553603842240454660),(1654,68726725238869),(1655,7674566190327676338309),(1656,257522358989875571407792054293),(1657,574473699137772625688639185032),(1658,13355376725),(1659,69521536477916049284497510),(1660,9194119188),(1661,13355376722),(1662,8560244121079138951188),(1663,9445746396616225063057),(1664,17114652897),(1665,1135034114790899836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340a682c3030401 0x1ca267bccf7161e 0x1e0425a8d039956 0x7c67b8cbc9a0f) (w 0x33062b18cc0997b 0x1a4438a8b4710f9 0x2d1e04d80a1083a 0x33de3ac8d030d99)) (q (w 0x32ac58385d50cb5 0x1b8a681c75f0726 0xa443ab85dd160e 0x304394861f0b26) (w 0x30668186ad0da6 0x49c65e84b3150e 0x114186830f0302 0x113c05d84a707a6))) (q (q (w 0x10745a3804d10fa 0x824107809b012e 0x11dc564429199e2 0x2cda356c71b0d9a) (w 0x3045f54a8788ee 0xc341878a8714de 0xf4c63f804d0176 0x18c4511887d089e)) (q (w 0x26c050841d0522 0x30c46788209041e 0x181c16882e28183 0x1c7459880c08523) (w 0x2c1c0b98aa08183 0x30942758161196e 0x5ce04d80a1083a 0x2ec256804d18fd)))) (q (q (q (w 0x40420e887d089e 0x1414148882485c7 0xb8c19783351786 0x25c12580c102e6) (w 0x30638e809b0142 0x6940d586ad0fad 0x17843ec86df190a 0x1a2434784610966)) (q (w 0x129c1ae83610726 0x30ec583887d089e 0x1f4c3e2841d09d6 0xb4424e8b2c82e7) (w 0x19cc5ab42918c0e 0x7c209854f0b2e 0xa46087829085c7 0x1e04356c5730c79))) (q (q (w 0x14cc2c588a90616 0x1c5c65985e109d2 0x153c3ec84b30c2e 0x1f343e987c505c6) (w 0x1d02171c76d0c26 0xb8c1038aa194ba 0x3ec07e876d082a 0x288c63f803f0176)) (q (w 0xd6c1e982910fae 0x5cc3e8887d089e 0x13cc125841d0f9a 0x1f1404d80a1012e) (w 0x10c20b9c0c10e3a 0x1a4423983930682 0x113c01f84ad0952 0x5cc08080bb10fa))))) (q (q (q (q (w 0x26c06087c50fa6 0x30620e871d0142 0x26c05083d318fd 0x1fec5f0880682e7) (w 0x1c7614686de85c7 0x2cc60b6859b11bd 0x6040c281e502c9 0x105433f84e2966f)) (q (w 0x133c6258082968f 0x113c05b805107a6 0x10cc22f8acd106e 0x58443e80c10496) (w 0x10742758b07108a 0xb4455282e28107 0x2a1c40242e38c0e 0x21c433b8324906f))) (q (q (w 0x222a448c2c31122 0x222e13c82770586 0x9e431f889110a5 0xa1c171883705de) (w 0x118425985e10dbe 0x2b3434784a908b2 0x2c1c04180970136 0x10742758161108a)) (q (w 0x20e43e80c10496 0x311439783d30dc1 0x10d41d7845f0906 0x2da171c41d0866) (w 0x10742198837899e 0x2b364ad86909123 0x1c34227800906c9 0x1c361c986e3159a)))) (q (q (q (w 0xebc22f8801184e 0x2d5e20e8433086a 0x1cfa612c41d184d 0x9e41618265015a) (w 0x1c32625caaf024e 0xd0c5ab8c4b184a 0x10cc21a845f075e 0x1140c0470d883a)) (q (w 0x3096026844f16af 0x10746128173089d 0xa1c36e8a729897 0x13fc27c86410bc2) (w 0x1b7622c84610862 0x10bc27f89330971 0xa1427b863c990b 0x1b442c987290e3a))) (q (q (w 0x32de09586171506 0x1d5c64284310972 0x1b8c38b89930e7a 0x200405083930dca) (w 0x312c09586dd1446 0x1074125870d0136 0x2c9236ec41d184e 0x10c418184ff169e)) (q (w 0x1b74257847b100e 0x10743ff8aef100a 0x312c0938097094e 0x21f404180c10e1a) (w 0x1d5c65b84828dbb 0x1b8c38b89930e5e 0x12cc25a83930dc2 0x28420e842f0976)))))) (q (q (q (q (q (w 0x24ca25dcc4b0136 0x107425d843109fe 0xaba25dca231896 0x2d3e321863b0c36) (w 0x312c0938b050db9 0x21f4041870d012e 0x49c58140838182 0x9e421a8505012e)) (q (w 0x1b7619783350fe6 0x20e060841d0106 0x28aa386c2c31549 0x13cc161811b1766) (w 0x11c406087c304f2 0x107444887cd0866 0x2362515c08310fa 0x19a408d80db0cfe))) (q (q (w 0x7c27982c304ca 0x1f34361899c91b3 0x129c515809711b2 0x3043e1827910fa) (w 0x12745fb40838106 0x2452060c11b0cfa 0x1cbc24148d985ee 0x4f40d286de922b)) (q (w 0x193c30a86589457 0x2b1633c8ac49607 0x1d2c582c61b0e6d 0x11dc37088c11897) (w 0x32de30d863c990b 0x2c5a65ec27904c9 0x321448a4cf1865e 0x15541bf49158dc2)))) (q (q (q (w 0x2164427877f082a 0x13c02884cf141a 0x2dc1ad83d3008e 0xcbc1d7844f0172) (w 0x10cc21a845f067e 0x321643e8083083a 0x1362582c2a31609 0x340e23984310752)) (q (w 0x264c3488c6f1849 0x5443a64d098d7a 0x11fc577c80515de 0x342e3fe88010726) (w 0x1ae4008813d1849 0x196a008c1a71982 0x6040d3c61f0a46 0x1aec6378b19061a))) (q (q (w 0x72c32a83109983 0x32cc290813d0bc2 0x1aec6608183030a 0x33061e9868f18fe) (w 0x31bc18686b719ed 0x30944cd81c50412 0xf4c05d8cc106c2 0x446848715089e)) (q (w 0xc4c28f8aba9983 0x2c643c0861f0e52 0x14842f04729841e 0xc5c61c8cb30caa) (w 0x1a3c63f86bb0e52 0x1956660804d016a 0x1d0c04b84b91a16 0x26c5ed8d090022))))) (q (q (q (q (w 0xf4c12580830142 0x21f422c841d089e 0xf4c0088473190a 0x2f6c684887d089e) (w 0x20c64280a10136 0x2bba394c41d0496 0x12cc1c983b11266 0xe246324abb9002)) (q (w 0x2aec61cc4b915df 0x21f422783d3012e 0x26c5ed8d090e86 0x10c41258c850142) (w 0x20c3fe841d0e52 0xf4c32a4abb9002 0x26c5ed8011089e 0x4461c841d0142))) (q (q (w 0x34243a1844f07a6 0x1074050809b17b6 0x20c642887d1576 0x7c37446558496) (w 0x72c0e381848dd3 0x190c0e5c61b055e 0x92c374880518d6 0x2aee21883b1094e)) (q (w 0x266a61cc0b509b1 0x1ae41b08c2518de 0x1c5437386ed0d06 0x30e455d86ed9a12) (w 0x200440383930752 0x2f6c684844f07a6 0x20c64280a10136 0x107439484310496)))) (q (q (q (w 0x195443e84a9095e 0x13641d483469577 0x1c2432a8abb0202 0x28404d8bdb1a12) (w 0x10c41258083190a 0x217232ac41d0e52 0x2a92394c84b0182 0xb0c3948abb8c16)) (q (w 0x441c9847f0e53 0x10741258d09094e 0x2f6c22783d308b2 0x28404d8097083a) (w 0x12e449987288023 0x129c1a383890762 0x1d0c384844f07a6 0x10c41258bdb1a12))) (q (q (w 0x26c04b8011083a 0x31bc0c140118142 0x11ec35047298302 0x2172350c47108e6) (w 0x2aee1618abb15a6 0x18ec32180b50395 0xea41d88abb09b2 0x113c04b83470dda)) (q (w 0x92c5ed8d090e12 0x12bc3508431060e 0x342432a83070022 0x26c5ed844f07a6) (w 0x107443e8c850142 0x2c5a008c0830496 0x7458b41cb875e 0xf4c00e8a0c8cab))))))) (q (q (q (q (q (q (w 0x117c350c44f0172 0x1f1404186ed90fa 0x10cc21a83af0fa6 0x1bb255dc011083a) (w 0x10742198435075e 0x11fc66e87d68ddb 0xa0c0b688bc9873 0x90c29b850f0a2a)) (q (w 0x178430984ef0a96 0xd8423083a50fa2 0x2c5c6328a0d0dfe 0x1f4c3e2841d068e) (w 0xcfc1e9835b0f9e 0x1f3c305824b003e 0x54457687d68507 0x182c25c87411266))) (q (q (w 0x1d0245ec3b10712 0x13bc2a5851502a2 0x22f43a18c3b0fa2 0x113c1e9860b0f8a) (w 0x21f43e78283067e 0x20c217841d089e 0x2aec04d80a1012e 0x69468342838022)) (q (w 0x185c2f086cb1966 0x30ec27684830972 0x1c6c397873d0eae 0x1b9437187170726) (w 0xf4c3e987c50dc2 0x30e422c87c3089e 0x1f34141843108e2 0x26c05080830496)))) (q (q (q (w 0x4420e887d1576 0x1cbe68183928507 0x12a405d803f0d22 0x1f143e182830202) (w 0x2aec04d80a10fa6 0x21f420e844f07a6 0x2aec04b870d0022 0x20c00887cf0c16)) (q (w 0x20e31c825a8023 0x1fc2141cc79025e 0x1c363f787e517c2 0xb8a1c8c3910905) (w 0x107421a832f0fd6 0x31e42af82e2917b 0x22f420e8435065e 0xcbc3f586a0917b))) (q (q (w 0x158c11f85e09577 0x2e437686550aca 0x256c45e8abb9576 0x10d41d7832f08be) (w 0x1f6a45ec41d0866 0x107421982830362 0x6c6008887d117a 0xcbc22f895b1575)) (q (w 0x10742198435075e 0x3ec5e6876e917b 0x19f405c80b700a2 0x11c425387e50fde) (w 0x15da55dc41d0866 0x8fc5f98acd0ea6 0x4bc27a897904b6 0xebc1978abb18f2))))) (q (q (q (q (w 0x22f420e8433086a 0x1445a3876e8aef 0xa0c3f2811b0172 0x11c445e81b10aee) (w 0x129c008841d0866 0x12cc38641b190fa 0x2c64683870c8507 0x30ec4c98757041e)) (q (w 0x1f741c986e30e2e 0x2f3a141c2830fd6 0x85405d876f01f6 0x13ac0b98cd3009a) (w 0x113c1e98283160e 0x129c20e87ef093a 0x28c3f287dd0136 0xa0e34786de82e7))) (q (q (w 0x13d427f85e1184a 0x118404284311592 0x12e22bbc41d08b2 0x1d5c1078b191a0e) (w 0x1c5c61d89930e7a 0x15dc1c986e50dc6 0x5cc511844f07a6 0x1fac3ee809b083a)) (q (w 0xb1c50541738146 0x19dc308857795ae 0x129c25982ef0fe2 0x1cf425d84b8917b) (w 0x22f41c986e51876 0x1fbc511844f07a6 0x10740b987db0182 0x1fac3ee809b094e)))) (q (q (q (w 0x1dba0b9c0a30fca 0x43c6608051179e 0x12743ee81730e1a 0x26c25387e50fde) (w 0xe4a25dc41d0146 0x12cc25a86170f3e 0x21463d85748e1b 0x1d4c1c4845908c2)) (q (w 0x107404d80a31a12 0x22f461384b8917b 0x1f6c25d870d0e86 0x107404d81731a12) (w 0x4443e87dd0fd6 0x1c225dc1b10146 0x18941fd84150026 0x138c07281df0b0a))) (q (q (w 0x1f5416586030c96 0x7c08d867d093a 0x1f741c68aee917b 0x309c1c94abb8fd6) (w 0x1fac3ee841d159b 0x2b5c1c384b895af 0x1fbc38687431576 0x1f9c68484bb117a)) (q (w 0x1f743f587e502e6 0x6c404b80a30136 0x21f42538011083a 0x1afc2928b3682e7) (w 0x79446086c907b2 0x2e20d8c181030a 0x5ce0b980a1009e 0x1fba25dc3411301)))))) (q (q (q (q (q (w 0x13fc1778a5f169e 0x133c08084310fb6 0x1fa40e280bb0c1e 0x30ec4c9804d184a) (w 0x1b841c986890dce 0x12b4253841d1952 0x28425787f10952 0x21f43f588910136)) (q (w 0x12ee20e84bb0fba 0x2ab2373c10109b1 0x1eac3b748bd8ce2 0x190c26c829f01fe) (w 0x1b9c3ed88bd0fde 0x11cc21883a90762 0x26c25d8d090726 0x1fac3f888910142))) (q (q (w 0x12b4253841d0fba 0x4443e84a9095e 0x28c44844bb82e6 0x5cc43e84bb0f57) (w 0xa9c09a825a82e7 0x2dc01f8ce88977 0x260634e844f0172 0x1f4c3e28343159a)) (q (w 0x10742198435075e 0x28c3e1887d08be 0x1bb40b980110f82 0x1f0405187d30f8a) (w 0xb8a4c9c01102e6 0xd9411f84eb1782 0x113c05c803f0d22 0x12d41c9871b0e1e)))) (q (q (q (w 0xd0c22f8433075e 0x297e20e80a3086a 0x31dc27184071725 0xbc433286290236) (w 0x297c3ec86770c22 0x10cc23887d30f8a 0x4420e87c10146 0x21f425381730f9a)) (q (w 0x1f14376801f1326 0x5cc3e080a30fa6 0x1bec16e44078022 0x101c448887c8df7) (w 0x440b987c10146 0x101e15586ac8023 0x1ab630785a515c5 0xdea4c9c67317ed))) (q (q (w 0x2b5e2a78abb8826 0x183c2cb84c51225 0x15e42aa85d295c7 0x2bbe3118b8c95db) (w 0x24525a3c13d02fd 0x245623b88c10546 0x1afc3908b050d91 0x83c48a835d166e)) (q (w 0x9c0c2818103ca 0xd1a390c3af003a 0x2d3e35d8b058e0e 0x2e4e1ae815f1181) (w 0x2c7a5e0cc2d0d99 0x8c0c24b1f8032 0x4646664bcf8032 0x15942b185e0984b))))) (q (q (q (q (w 0x30e62a78538985b 0x96a635c20b0d99 0xe4a63bc129054e 0x1b0459b4c798c3a) (w 0x32160c086cd1726 0x187e30f82850cb9 0x15242cb84ef1891 0x1cc438283469983)) (q (w 0xe92241c3af0906 0xd1c50686ff06ba 0xebc24186370bc2 0xe2e1c583908907) (w 0xbea1c8c01f1709 0x11dc38d42fb803e 0x844635470588fe 0x1cc624e884a8423))) (q (q (w 0x2e162bc85550a25 0x8440f28c8f0301 0x31ae3c786890d9a 0x86250bc2a5142d) (w 0x31ac0bf407f80fe 0x5fa10cc78f122e 0x18840e385e10a42 0x1bac10c82ad0562)) (q (w 0x10d2158c78f0d12 0xc920e5c4330396 0xec432146218596 0x1c1463084310dd7) (w 0x176431d49178d12 0x201457787fc98d7 0x1f9c60f87ee95df 0x30e43ff4c8f8fe2)))) (q (q (q (w 0x8f458c4ccd900e 0x33763368aac99a7 0x22ec14f8197141d 0x129c66e4a0f8af2) (w 0x244c14988c299d3 0x143c0eb85ef1416 0x15e43018555170a 0x19b400f862313ca)) (q (w 0x33de67487a09187 0x443d1801110fa 0x113c01f8b569a07 0x341e0878bf696af) (w 0x129c3cb8679093a 0x44681887d095e 0x1e8a681c0110f42 0x19ec3fd4cf799ee))) (q (q (w 0x2f843d14d098cf2 0x30be0188c2e9a17 0x1fea686c67d10a9 0x201a687c6710cde) (w 0x1a42686cd0f1a1a 0x9641a187b7047e 0x4bc21984350ee6 0x343e3c7841d184e)) (q (w 0x331a10cc23d0431 0x309c5064d118b2e 0x1e3c11f8b169a27 0x12e44df852c9a2b) (w 0x2304276873902be 0xd1a68bc71b0dc6 0x57c2964d198e12 0xd1c37f83a50a5b)))))))) (q (q (q (q (q (q (q (w 0x345c1ec8d190da6 0xa9431b84830bc2 0x30b412c82570252 0x10cc23f847b1a2a) (w 0x10743c7843508be 0x1c1c3a887368c6f 0x4a42ec824d068e 0x120c227424d96ae)) (q (w 0x18dc1268c2d04ae 0x117c219847f08f6 0x93620e878f086a 0x7943ce8c850361) (w 0x6142ee823d055a 0x7412c825b0302 0x11fc1268001025a 0x1e3c219843508be))) (q (q (w 0xec458b41b1883a 0x93c2ec842f0c82 0x29420e825116ae 0x1c12126c78f013a) (w 0x10745ab8689184e 0x120e3c7809d014a 0x93c126843114de 0x6c420e863104a2)) (q (w 0x190c1d88574849b 0x1d4c1548c5d0c6f 0x184417886648c83 0xa941588c7e962f) (w 0xe2448b844f04a6 0x1c343208347070e 0x2943c780050e12 0x10741268c2d013a)))) (q (q (q (w 0x190a158c1b1085e 0xd1c38387510aea 0x94c094842f014a 0x94c375841d16ae) (w 0x107421782b116ae 0x4443e8d030362 0x10740028acc8563 0x185c39b46418f1e)) (q (w 0x1b8c3a887390972 0x1074616878f0e2e 0x309c23f845908f6 0x10c4241812904a6) (w 0x6c41268c2d0562 0x1074681887d0022 0x17842b982188363 0x113c63f84eb0f7e))) (q (q (w 0x274320838d08c2 0x2abc5ab8d0f014a 0x10740d8812f1446 0x340c43e80110f1e) (w 0x12e40d3844e8363 0x8665fb8796834f 0x2cdc3718739034d 0x6043c787170d8a)) (q (w 0x1c189807e834f 0xa1c0d384cd099e 0x1c740c281a50356 0x9c00e80210dbe) (w 0x1b6437f83470006 0x117c3c787170dc2 0x10742198435075e 0x28aa003c41d184e))))) (q (q (q (q (w 0x45ab8b050d76 0x10d41d780070012 0x1f92003c41d0866 0x8642987fb15ba) (w 0x6c443e8011000d 0x1c008879c800f 0x1fe1d78bea800f 0x69e336867910a9)) (q (w 0x1fe3c78c2700fd 0x1fa126c6790fc9 0x30b4008878f0a62 0xebc43e845f000e) (w 0x1e20e8433086a 0x1e8a03fc0011a25 0x33da158c4a719ba 0x440038483895e))) (q (q (w 0x1e3c506400790fa 0x17d428744cd804a 0x15e45c685550a63 0x127419f86070f32) (w 0x19e43cb46d98f2e 0x1da236cc6d90dd7 0x44c14f8319042a 0x1e645fb8c1d01f6)) (q (w 0x1e5c20e843108e2 0x1e2c36c86eb094e 0x1e2c569878c8db3 0x443d086d9012e) (w 0x1e00381b110fa 0xac236cccdd0fe1 0x120c00342b1895e 0x143a003c87d0022)))) (q (q (q (w 0x161c0a944838a92 0x245e2a585368dd7 0xbaa241c4ef0905 0x7c0e042eb803e) (w 0xba600f82e88383 0x252a4a0c01f1281 0x7c494494b803e 0x25a600f89689253)) (q (w 0xada15ac01f0569 0x7c49c42b7803e 0x226600f88989273 0x280a43fc01f10fd) (w 0x7c5034a03803e 0x246600f8918940f 0x27d2508c01f1421 0x7c00949f5803e))) (q (q (w 0x9be00f826e8027 0x8aa0eac01f03a9 0x7c55c422b803e 0x280600f8a009457) (w 0x2a2a533c01f14cd 0x7c4d74a8b803e 0x2ae600f8b64935f 0x2e3a566c01f1651)) (q (w 0x7c4e24b05803e 0x24d600f8934938b 0xf724ffc01f13fd 0x7c4e343dd803e) (w 0x2ca600f8c58938f 0x286245ac01f1169 0x7c51c4a19803e 0x29e600f8a789473)))))) (q (q (q (q (q (w 0x32b25b2c01f1905 0x7c4ae4b8f803e 0x7e00f898692bb 0x1f6c3f888d90fd1) (w 0x5c4318800691b3 0x316653b8868930f 0x1b3a641c1cd0279 0x1ae41d285e1050e)) (q (w 0x2145438c830d66 0x5cc53b84cd08c2 0x24012842f000e 0x21f40d88c2716ae) (w 0x178235cc41d02e2 0xd1c04986ff074a 0x1074266846118c2 0x1c0b9878f10fa))) (q (q (w 0x309c35c802502e2 0x5c40b9879d10fa 0x31bc51f43a5883a 0xd9422746b996ae) (w 0x1cf435a87110d72 0xec449984b90e72 0x10741d283870712 0x5c400381b110fa)) (q (w 0x32f21d2c025085e 0x309c37046b9856a 0x29c3ce87118d46 0x1cf63c780090002) (w 0x1e3c22783d31989 0x31cc6364a3f8e7a 0x5c40b9878f0362 0x321608a879698c3)))) (q (q (q (w 0x1e32656c67f10fd 0x1e4265ec17102e6 0x2ec43b24d038026 0x1e2c13c8799048a) (w 0x5c465e81b102e6 0x266e0af899a997b 0x1a5c34a86c90e16 0x5fc0c28053089e)) (q (w 0x266c0c1469596ae 0x29c0048053089e 0x1c2c346869b0d4e 0x1a5409e86b30d76) (w 0x190c08182ab061e 0x13341d483b109b2 0x12a425681b102e6 0x2b244c38c5910fa))) (q (q (w 0x9465e817108f6 0x5fa34ac41d1826 0xaac364813d02be 0xec435a8b190c86) (w 0x12e45f587390e66 0x1e3c0d8887d074a 0x94564869502e6 0x10740b88cbd0862)) (q (w 0x320c104817e8d37 0x319429086bd0da6 0x24c63d844f0bc2 0x31841c48461010a) (w 0x6c443e83a50d36 0x2b2434a81730f1e 0x5c465e8431004a 0x21f420e8c27083a))))) (q (q (q (q (w 0x113c1e98bea874b 0x1e3c353c41d0d37 0x21f422c869502e6 0x1e741d2847f02e2) (w 0x5fa1d2c17102e6 0x1e0410a82ab16fa 0x22a402982db05b2 0x1784290851f0e52)) (q (w 0x1cf46308093089e 0x1e7c51f84b50e2e 0x10740d884b30c2e 0xe94386869d0d7a) (w 0x32f443e81730f1e 0x83c48a451f82e2 0x10c428f8bcf0412 0x5cc3c7841d099a))) (q (q (w 0x21f425a84b30d2a 0x32f41d286170f3e 0x5c40b9879d02e2 0x13363c7869a874b) (w 0x1a2c43e845f02e6 0x10741d2843308fe 0x1c84227451f82e2 0x11fc21a807f0d16)) (q (w 0x32f41d2845f0866 0x5c40b9878f10fa 0x12d4506407f883a 0x5cc3c7807f0a3e) (w 0x11fc43e845f086a 0x5c420e83a50866 0x1c0b881730f3a 0x90c520400782e2)))) (q (q (q (w 0x1b0c42a407f9266 0xaba1d2c7e50ff6 0x2c3446042af97e6 0x13fc2b9845f9726) (w 0x178430d82af0c86 0x24c2278cc509d6 0x1a9437780a70012 0xd0c1a08ca90726)) (q (w 0x107425684a91826 0x21f40b9878f0362 0x2c32157c00702e2 0x117c662451f9726) (w 0x15cc5ab844f07a6 0x18fc321861b09fe 0x5cc3c7887d150e 0x10742188a2302e2))) (q (q (w 0x1e3c5f5445f800e 0x17840498c6c8a43 0x21427f84f516ae 0x133434ac78f08c2) (w 0x5c443e81b102e6 0x10c41a18a23055e 0x1782157c007083a 0x13d4053869d8126)) (q (w 0x185c38689330d52 0x10742188343055e 0x5cc3c781b110fa 0xabe443800702e2) (w 0x107461384590a41 0x1aa638880a68a43 0x1bbe0f681eb1151 0x8c42284eb166d))))))) (q (q (q (q (q (q (w 0x1c4605380010032 0x1784120851f0da1 0x13ac28186330ae6 0x1c863198a408a3f) (w 0xc92394c68d14e5 0x19fc1778c850586 0x1e5c3c5878d04f2 0x5cc0d882af08f6)) (q (w 0x5c40b9879d02e2 0x7bc4358052855f 0x240af89b90306 0xaac0538b730da6) (w 0x117c34c86a51632 0xe4c38b8ac90686 0x11ec609868b1952 0x21f420e84ad0952))) (q (q (w 0x288c0b9878f0362 0x1aa2029c171000e 0x290449941838f1e 0x60c04984cd0c2e) (w 0x221c21883430d2a 0x6c443e8173083a 0x14c0b880071446 0x21f40b985208307)) (q (w 0x60c02981711446 0x1402029c007055e 0x117e275851f09ee 0x133635286c10e21) (w 0x2438b851f1989 0x26fc5f6451f889e 0x1e042f0865b0482 0x107428f812b09f2)))) (q (q (q (w 0x288c25a87170c2e 0x1e3c43e8459000e 0x147e004817102e6 0x24c227845f1989) (w 0x1074004851f086a 0x1c51184b50e2e 0x1e3c029818308b2 0x5c4157887d02e6)) (q (w 0x18f415186ca88bf 0x2d5c27c84ff0bc2 0x133421a83430d12 0x12d430b871b08be) (w 0x10740c1845900a6 0x5cc3c781b110fa 0x5c415780071446 0x14e0b881730f3a))) (q (q (w 0x33da0c1c5d90c79 0x21f4257805302e6 0x5cc3d042af82e2 0x1e5a22fc17100a6) (w 0x5c415781731a16 0x166c4e544cd88be 0x1e5a27cc16d044a 0x1e84279878b0522)) (q (w 0x1c20e8433012e 0x5cc0d88053055e 0xbec332451f82e2 0xd0452182908a43) (w 0x1e5c279878f076a 0x14c0038173083a 0x12d428f8459055e 0x117c266817110fa))))) (q (q (q (q (w 0x5c40b981b10f16 0x14e0098762800f 0x5c40b9879d000d 0x1c0088788800f) (w 0x1d940a286b88023 0x184413b809702ce 0x1e84177868b048a 0x44003889f0f1a)) (q (w 0xd0461d839282e7 0x10cc2188a850136 0x1ffa0d8c41d16ee 0x9144ed42918d86) (w 0xabc4d08ccc855f 0x6c4227835b0522 0x12b42538007083a 0x5ce00881730952))) (q (q (w 0x222c0b581b110cd 0x1a2c12282ef012e 0x5cc3d18871100e 0x5ce25484ad0022) (w 0x18444e482b50649 0x321433b82f7048a 0x227c3c687a30f2e 0xabe1778b088363)) (q (w 0x91422fc3031885 0x147e1a0869a899b 0x1a5620e86dd0862 0xa0c36281ab02c5) (w 0xbcc29383610d1e 0x218c14146a989d6 0x1aa42ca81ab03da 0x10cc0498c3b0ebe)))) (q (q (q (w 0x1c20e85e116ee 0x8cc2b441ab89d6 0x1aa612581aa8ad3 0x1332157c677055d) (w 0xa4415789a104f6 0x1184354824b074a 0x1c34a838d071e 0x4546564291894e)) (q (w 0xa4442a8807055f 0x5cc00880070362 0x6c633a88f882e7 0xa4604b896b04c9) (w 0xbbc086827d0361 0x1eac3c641b18022 0x6c60b981b10fb6 0x2c5c194862b1169))) (q (q (w 0x1e5c44f8c850cee 0x9f433b83dc874b 0xe9444380a30fca 0x129c008800705de) (w 0x1e320d8c1b102e6 0x1e8a1d2c7db1746 0x6c41eec7f11746 0x5ce20e8173074a)) (q (w 0x19fc11989ed1405 0xcac16082ea8363 0xbac19242c18652 0xb0410d8227056a) (w 0x133633a89cc8583 0x51c2ab860b13d1 0x19d408682c08d2b 0x1a52354c01104fe)))))) (q (q (q (q (q (w 0x304c345833f012e 0x1074354887110be 0x1aa6008827f02e6 0xb0235ccbe31095) (w 0x9fc08686b90cee 0x217a160c011012e 0x5cc160809717c6 0xb0644386a90022)) (q (w 0x199c549859f056d 0x4417b86750466 0xb0420e83dd094e 0x50c2be85128583) (w 0x2d5413646a98aae 0x145428985fd0ade 0x25c218833f1136 0x1c3e18147100a))) (q (q (w 0x1ff420e83a50c16 0x5ce44381730582 0x1844160c2fb1415 0xe1c1c484b88d73) (w 0x129c45e81728973 0x1c4606087e48dbb 0xba4399c8b50641 0x4fc123810d0e73)) (q (w 0x9fc04b826504d2 0xf7430382c5110e 0x440b9841d0dba 0x1cf600987408dbb) (w 0xae450388b5143d 0x25c47147ab9172 0x9ec20e83a510c7 0xe9400387c3110e)))) (q (q (q (w 0x5ce0b986dd083a 0x22ca1d2c305178d 0x31cc3cd46dd8bc6 0x226e05180051117) (w 0x16c633585b1188d 0x10b422a833f164a 0x1fa404d8c3a9167 0xe1245ac41d0f16)) (q (w 0x1da402e84170ab6 0xcfc37384d90206 0x62c1c248f98862 0x91417d82770312) (w 0x1b7409f88f907e2 0x10c419f809704ca 0x11540088887083a 0x22d20c4c4cb085a))) (q (q (w 0x22cc2fa87af1136 0x941f883a90726 0x129c18188f90c22 0x10c454284a9095a) (w 0x11540088887083a 0x16c20c5c4cb085a 0x9dc0b3816b1162 0x184412283f1067e)) (q (w 0x23e414f84d10ada 0x25c253818b0312 0x44443841d0862 0x626265842d08aa) (w 0x19020c5c27b0021 0x1ebc45a80a31116 0x9425388b30bea 0xfc41d483930c22))))) (q (q (q (q (w 0x10c454284a9095a 0x221c1818011083a 0x23e40c484cb0316 0x1074216801108aa) (w 0x18c01d41898996 0x15b627f813a89a3 0x32a412a8c5d0d6e 0x190c31f83b10bb2)) (q (w 0x16c63eb87c10552 0x5ca3d7c2a90c85 0xfc22741898312 0x40404d80bb0d22) (w 0x23f44bb488b883a 0x91430889ff0606 0x6244438097094e 0x22c62ec82549137))) (q (q (w 0x222c45a89510f41 0x1e7c37387a09167 0x5ac45983930752 0x19942fc861504ee) (w 0x10c40128a850606 0x16c43088887083a 0x12b425380071136 0x10c40128a850952)) (q (w 0x6240b98887083a 0x1e844a8878a8b63 0x222c1d483929137 0x10c40128a850dce) (w 0x1e8a373c887083a 0x12a4373818b0b62 0x4922d8c173095a 0x226c18181890c22)))) (q (q (q (w 0x12a437384a70f46 0x4962d88173095a 0x1b420c4c0130ea9 0x2eba2d8c2a1054e) (w 0x4fc114826503ba 0x1e8c2ad867313fe 0x1a6a373c2450f2e 0x1a6e20e8a85024a)) (q (w 0x99409f867313fd 0x217c4258643053e 0x30d434d83410762 0x25c09284a70022) (w 0x91420e8431110e 0xc3c0f948b38316 0xfc02180bb0616 0x1b342278591008a))) (q (q (w 0x178414186cb0eb2 0x2b2454281ab09ea 0x92c20e8431004a 0x221c04d8c7b0c7e) (w 0x4437381450e8a 0xa7c134860b04ca 0x221c04b818b0c7e 0xe342308085048a)) (q (w 0x5cc09284a71166 0x1e5c05187e48087 0x2a14092851e83e7 0x12e228fc41d0862) (w 0xd6c62888b50e86 0xec43d787e7089e 0x2a14092851f0d36 0x221c20e8431004a))))))))) (q (q (q (q (q (q (q (q (w 0x12e6008804302e6 0x6ac2098ab90fd1 0xf740088a85094e 0xe3409281f3083a) (w 0x226c05180850ade 0x5cc44384b908c2 0x22d460a40858086 0x1f9c20e835b18a2)) (q (w 0x226c0518085089e 0x12e41c6838908c2 0x10c40128a850022 0x10c0b98887083a) (w 0x216458863e8087 0x2d3c09d412589fe 0x1d544b4887882e7 0x1844181827702ce))) (q (q (w 0x1c3eb81ab848a 0x12e60c5804310e2 0x1fbc21980a30f41 0x10e20e80430972) (w 0x144a25cc67909c5 0x10ca28fc5570af2 0x10c20e818b10c6 0x1a6e08784e28b23)) (q (w 0x1f9c373c0a30f31 0x22ce2ad8bae8e87 0x10a47cc2a71181 0x10742c883dd19d2) (w 0xf76050888a8087 0x440d5c2b30355 0x62c021847b08e2 0x129c08789928567)))) (q (q (q (w 0x156c0cf459188e2 0xcb4353488b846a 0x9dc0b3896910f2 0x11fc30884590606) (w 0x9140c580430022 0x62c0d542b38566 0x10c23882b30022 0x11ec23f8bea8357)) (q (w 0x87404342b388b2 0x37407280ef1252 0xf74448421d80c6 0x11ec66e87ee87bb) (w 0x1a9e0d58043094e 0x1f9247ec0490175 0x6ac02186a70b22 0x1a9e07d80b68357))) (q (q (w 0xaca266c27d0999 0x11ec408841d184e 0x8a40e042b38086 0x156c0cd8915843e) (w 0x261e66e87a092a3 0x22444c349938146 0x261e0d584a71326 0x261c0f9881105c5)) (q (w 0x6ae15981ab0496 0x1a4159c0c50381 0x261e49480e501be 0x6ae02185910355) (w 0x16463eb88bd0f85 0x2566305814712b1 0xbe617f82f90381 0x116420e8c271815))))) (q (q (q (q (w 0x6ac021847b08fe 0xb14512875a9327 0x1fc413e8607048a 0x1eaa4cdc80710e2) (w 0x272e13e89c98236 0x224442a8d0d1391 0x201c13e899b0146 0x264c43880070fb2)) (q (w 0x11ca448c1ab0f46 0x10d21eec4ad07ba 0x309c04b83b5075e 0x10c22c841d11c6) (w 0x6ac4c988711052 0x1e8c44883dd0316 0x11ce02181ab1052 0x20a41ee899305c5))) (q (q (w 0x1fc405181ab0086 0x6ac3d1889108e6 0x6ae06287328087 0xb8e0c5827d0fb5) (w 0x216a021c04310f9 0xf7605e84d7008e 0x2962239c49114b1 0x173a399c4c70992)) (q (w 0x246448a885b8b3e 0x191c32483b9057a 0xee630386230afe 0xc52448c4170edd) (w 0x2b43b243159586 0x131c2648c949327 0x104c2ad85d09337 0x18f427f81ca9393)))) (q (q (q (w 0x10d42ec823f004e 0x72e20e825704b6 0x15442cb82290b95 0x276e03a8088939b) (w 0x21f24f4c9e30381 0x27fe02189ed895e 0x6c63cb8c850361 0x179c505cc370ec5)) (q (w 0x287e1618879154a 0x287a511c16b1885 0xcc41ad870d1876 0x28404d8097083a) (w 0x10c4ff80110362 0x1d320d8c41d089e 0x23944b58a1f90f2 0x2841228c3b0ffe))) (q (q (w 0x1fcc3c6870d0136 0x10c008841d0362 0x6ae0d580de8363 0x44161823314d1) (w 0x31439c4a3f821a 0x1ffc1208c3a8e73 0x239439085731902 0xa7c4b5863d03c6)) (q (w 0x30d43fe8343143e 0x9141978617083a 0x1c84056874c8e43 0x10cc197870d147e) (w 0x4420e81b1086a 0x6c602186170f3e 0x5ac40d85fd04ed 0x37a390c2ef0c26)))))) (q (q (q (q (q (w 0x154c3904a1f8e72 0x28445a844f06b6 0x1f6c3868011083a 0x6c4021878b0fba) (w 0x86c33f8a028e43 0x1e42501c2b7058e 0x89c39c80e1005e 0xbbc50183210356)) (q (w 0x454390843308e2 0x10740d887e50fb6 0x4417189ff0022 0xf141188070805f) (w 0xba450f80db0642 0x311c4e440718e72 0x1d9a0d5c2330ab6 0x4346568021028a))) (q (q (w 0x8600889ff005e 0xb441228a250e99 0xbc01088050c0e 0x1f6c38887ee8043) (w 0xbc25389ff0042 0x8643e801105c6 0x172a017c67d1395 0x6c63f3888d0aae)) (q (w 0x25a417c85e316e1 0x51443c887704d6 0xd0c4c04231848a 0xb8e003841d085e) (w 0xf1604d80a10d21 0x221c171c2e30d41 0x113c198870d0966 0x10c30b879f083a)))) (q (q (q (w 0x2834564807e8e23 0x1c4404d80a1085e 0xcc438684b50966 0x843cf841d089e) (w 0x1b7a03fc0430c2e 0x24cc27a85e10126 0x942178a0d1592 0x1d9227ac7170c2e)) (q (w 0xcf450547218462 0x28461d8231111b 0xcc420e87210136 0x1fc39049cb86b6) (w 0x1c3400889cb086a 0x10c20e844f0662 0x1e9c3b2407f8316 0x30ec44647218f42))) (q (q (w 0x1e9e118809b083a 0x22324e5c8e310b9 0x1e9c1c98b0709d6 0x1c8411889cb0142) (w 0x10c25a84b3083a 0x30d40c5835b0662 0xebc17183928f4f 0x12d42598435110e)) (q (w 0x1074021844f0662 0x22360e2831885c7 0x1c8417187a70021 0x8420e844f00fe) (w 0x1c4421a407f8022 0x25c4c98711883a 0x221c1d784af076a 0x10d419784b50966))))) (q (q (q (q (w 0x1fc021841d012e 0x107427a407f8042 0x27521dac6170f3e 0x1fc43e44f58c0e) (w 0x178438e88a880ff 0x206c46f84e90b16 0x113c0b5855306b6 0x1e7c3868717116a)) (q (w 0x12cc3ee841d0c2e 0x1e2c050809b096a 0x1f941268bf68e43 0x43c39087ef0f4f) (w 0x107421a843108e2 0x1f9425380070f82 0x1c8603f8043095e 0x1e2c3ee83b50e21))) (q (q (w 0x8425984b50e42 0x1e9a010c07f0086 0x1f94253849d021e 0x843f78043095e) (w 0x862010c87d00fe 0x92c05181f3021e 0x1e6c58d8c1a80ff 0xd6c1b0805b0702)) (q (w 0x8662ad844f0eca 0x8621dac1cd04a9 0x66a388c41d085a 0xe0446f8b1b0b66) (w 0xd6c1b0805b0f36 0x156c139844f0eca 0x16ce3c088a88703 0x1c8632d8cab0621)))) (q (q (q (w 0x10b403f83810e21 0x28c25784a7083a 0x28c32080430042 0x8420e847f086a) (w 0xe0623880430966 0x1e8403fc67900fd 0x8420e84350146 0x11c402184af094e)) (q (w 0x7cc21a43818702 0xe0421841f38496 0x12bc010841d03e6 0x100427141f38086) (w 0x7cc00843818cf2 0x190633f893483e7 0x159a388ca830621 0x12bc19784b50966))) (q (q (w 0x8cc4a047a78086 0x8640e548b58cfe 0x8421682e30552 0x297c01041cb883a) (w 0x1e3210cc043095e 0x1d9210cc219116a 0x8641a380170d42 0x1b8437f841d0396)) (q (w 0x12cc25a86170f3e 0x72e021842f065e 0x96c0e680270ad9 0x7ca10cc2a90c7a) (w 0x297c37641cb8396 0x10bc0e5879705c7 0xcbc0218021095e 0x43c32041cb83e6))))))) (q (q (q (q (q (q (w 0x226c3cb878d0adb 0x12bc12581cb1746 0x8402186170c62 0xb8c44f41cb883a) (w 0x12bc01080070432 0x10c30b870d0d7a 0x8660e581f3065e 0x28c217889b0f19)) (q (w 0x185c0e5827d0432 0x8412580430c62 0x1e9c0f941cb83e6 0x127403f41f38396) (w 0x2e8c3cb87a1110e 0x8420e81cb03e6 0x4402184af094e 0x180c298401190fa))) (q (q (w 0x865c685570af2 0x10e36486f305b9 0x8c203fcacd064d 0x1c3e9873f015a) (w 0x62e00887eb0316 0x5740b5852710c1 0x9da0e5c5630ac2 0x15b442741f38606)) (q (w 0x18ec154847b1002 0x8662b2855f0c7a 0x440c580a30f39 0x2ea400e818e85c7) (w 0x149429383610172 0x196c16b8c4310c2 0x15943ce8be110da 0x20742b18561035a)))) (q (q (q (w 0x7ca0c7c7d30396 0x6b6257886d0c22 0x10d40d6818f109d 0x864434823f05c6) (w 0x8ec00387d30396 0x62c2b185650bc2 0x63e43e8011083a 0x744c087350715)) (q (w 0x28c21a8ba30172 0x9f44008b7b0f3a 0x1c3e9841d031e 0x442af85650316) (w 0x1e740518ba3106e 0x21f4008818b083a 0x29c410d82b6800f 0x73c39440119172))) (q (q (w 0x25ea0c7c1ef0317 0x17444541438286 0x21e44528070835b 0x166c29a40718586) (w 0x70449d82fc8397 0x866261838083e7 0x191410f85a10b9d 0x19e45c642e39232)) (q (w 0x15e42ab851085fb 0xe2e2c381c08703 0x994123813f0381 0x19064b4856384d2) (w 0x19aa322c2cb0fb5 0x46c00845a98b52 0xb8e20082e28023 0x1a862bd834b0a25))))) (q (q (q (q (w 0x24a448a859f0361 0x1c420d8c631057e 0x162c46f470d85b6 0x1ca61a985128e23) (w 0x28ba3d3c5590292 0x17bc28a4027804e 0x40c1fc481d8bc6 0x221e01e852a906f)) (q (w 0x15d2170c1eb05c1 0x10242e9435f86be 0x4613e80109117 0x326244dc57d0ba5) (w 0x1c42452c36106ba 0x1dc047471186b6 0x964153813a916b 0x30fc09d497b84ae))) (q (q (w 0x10d42b384329303 0xf761ad83dc8acf 0x180c17e85f50701 0x24a448a8c1085fb) (w 0x17a423742bf857e 0xba419149cb8c96 0x275613e82330b02 0x28aa4ffc05d19e5)) (q (w 0x282e3dc8a039252 0x192a501c49d1405 0x13245084a1f9252 0x192c3248c9b0b02) (w 0x19263118b5f1252 0x11ca508c0a31789 0xba41924473894a 0x129608688b8864b)))) (q (q (q (w 0x140a45cc2070309 0xfac4af4a25825e 0x2ff2515c6230cc6 0xba41934a3f81fe) (w 0x290e14f825a9483 0x1e9612d87a50ee5 0xbaa52fc59911bd 0x1744d44a698b02)) (q (w 0x8042c082fa94e7 0x2a962cc85d0950b 0x145255cc1f511bd 0x1bae301850f0dd6) (w 0x165c1008a690b95 0x54428a4a69960a 0x2c6c2874b0786a6 0x13bc2bc8b098a22))) (q (q (w 0x15143cc8603161b 0x172a59bc53d0f12 0xba432f85810b16 0xb2c086832705ae) (w 0x281c1934b4f895e 0x272447d859b05d2 0x2d3c3cb8c850826 0x14f43cd8b370466)) (q (w 0x29a43d14b37800e 0x1c29e879b166e 0x151424e87cc966f 0x151442547318e62) (w 0x17d45844b4f8f9a 0x2c262bc860313ca 0x29a45aacbe910bd 0x2e525b8c53d1612)))))) (q (q (q (q (q (w 0x169429a4b738b4a 0x281c56688c696ef 0x28d42bc89e50572 0x1e6215cc6230a7a) (w 0x15143e048c78a8a 0xae43e84b7d8fce 0x19ec59b42b990ce 0x25f604b897c966f)) (q (w 0x1f3a5c9cb090f31 0x14f45c94b959612 0x1c29f867b000e 0x24b259bc2cb166e) (w 0x22ec4f284710bea 0x2622496c6030af2 0x23925c9c0c50c4e 0xbac5b94ba38476))) (q (q (w 0x2c225b9ca070592 0x2adc1744b098aaa 0x2bb62098aec956f 0xae25d4cb091095) (w 0x3045d442b996e2 0x12bc15c4b718a8a 0x1c2a1817116e2 0x29845fb42b9894e)) (q (w 0xae443e4b71822a 0x2f8e174807e8573 0x129215cc2cb0571 0x15fc39e4be984fa) (w 0x32c4fc864d0432 0x2b343138249053a 0x1f3408a82ef064e 0x2fae5f480a30572)))) (q (q (q (w 0x275611989d5175d 0x27b45f587c10fca 0x2fae15c80070a7a 0x1cc408d8a29161d) (w 0xc8a514c7cd012e 0x2c3e13f8233156e 0x129c20e8b710f99 0x27545d44b71895e)) (q (w 0x28a45b849d5972a 0x2fac58784af000e 0x1c29e89d509e6 0x275643e84af0572) (w 0xae431885910fb1 0x2cdc4ea887d094e 0x298401042b997d2 0x8620e88cd067e))) (q (q (w 0xae633d82cb0571 0x29622c8c7b31599 0x27942e586250b32 0x143c0eb81d1167e) (w 0x15e427785110732 0x150c3fe87ff0c06 0x275629e81710a8a 0x297a514c2b90f19)) (q (w 0x126452c4a5f86ce 0x18944e54a618912 0x2fdc2bf80e714b2 0x129c52f8a610c9a) (w 0x26844f687fb10fa 0x275429e853f0ffe 0x1ff24e5c2b9000e 0x27543e189cb0042))))) (q (q (q (q (w 0x1f6c51480a3000e 0x11bc52c49cb8572 0x70432382970afe 0x1ee42fa85e70bf6) (w 0x21f41ad84a71036 0x104c53088fb089e 0x184c52f89ed0ff6 0x107429f87ff1342)) (q (w 0x1c4ea87c30a7a 0x8247dc2b91396 0x23ec3fe8a290146 0x1c4ea87c30fb6) (w 0x325c39940218572 0x188c29e8bd50b2e 0xae40038021100e 0x279415f847291f7))) (q (q (w 0x14fc3fe8aef0af2 0x14f431888fb0ffe 0x201c31189d50f86 0x8615c80070042) (w 0x2dda15fc5811399 0x11ce30781c112ba 0xa4247dc34b124d 0x17440c68169030e)) (q (w 0x29641fe859914be 0x2a920b4c8d111ba 0x15fc2e9418d87fa 0x24540c68a590812) (w 0x192a0c6c6250c4e 0x634303816913f2 0x15143e1853f0ffe 0xae400380210a7a)))) (q (q (q (w 0x17220b4c02105a2 0x70452c859b07fa 0x15e44f287b30c4a 0x172c1b58ab8831b) (w 0x63448c859b0b92 0x13bc045850f0696 0x181c29e85430ffe 0xdd44a8418d8af2)) (q (w 0x87c2e585d31566 0x17d44f28919057a 0x1f0c0a3851f0a22 0x5a43fe8579031a) (w 0x181c15c80070a7a 0x27b468440218042 0x8601086311602 0x5a62cb859914b5))) (q (q (w 0x19340c6c5810381 0x192c2fa862715f2 0xae611289b28523 0x193c53c85f515f1) (w 0x16645e8436b8c26 0x249e0fa85ca86eb 0xe424aec1a30381 0x26ce49482d30b3e)) (q (w 0x249a4e5c5411595 0x2d7c49441ff83fe 0x15e430186231156 0xe640e88510924f) (w 0x1894248864e939b 0x196416c89be8923 0x2be40e049f98cba 0x2e7a514c5f50c4e)))))))) (q (q (q (q (q (q (w 0x130c26e4a618a92 0xfcc26b4a7987f6 0x14407e80bc954b 0xe2e313838a9567) (w 0x193c2c382f912b9 0x2ae6263873c92bb 0x2b2e32385f50731 0x24a4325838b0c99)) (q (w 0x2bbe2388b288717 0xe2a587c1d70a2d 0x16940d74b37893a 0x16960948254835f) (w 0x24ac14e846d0855 0x9144d6442b8492 0x1a862aa86a088db 0x2bfa4d6c54f14bd))) (q (q (w 0x19bc4dd4a5f875e 0xe0630183809377 0x2bb257fc60b160d 0x184c57c4aed8cf2) (w 0xdd62a7837495f3 0x2e3a57ac1c915e9 0xcc463f4b078c22 0x19561988654967f)) (q (w 0xee20f9c96903e5 0x9f43d543b98cda 0x29a633a8a688f57 0xe2a4d9c66d1365) (w 0x180c59b438b8c06 0x2dc63068c0c966f 0x3312506c32f1419 0x9ec1184b778662)))) (q (q (q (w 0x1c613f80708463 0x249a452c3311149 0x150455e49278cda 0x15de17b8576957b) (w 0x6c239cc10d0e71 0x19e417141b18cda 0x1926336864885c7 0x254a4aec60312b9)) (q (w 0x1544505495395ee 0x280e33c8a029417 0x1c232ac03f0ca9 0x19d42bb4071821a) (w 0x6c616881b08aef 0x8724aec92912b9 0x12744e0421d8216 0x122426e49c185a2))) (q (q (w 0x189c0c64b8f897e 0x2e56494864b0c9a 0x2e7e1fe85a10ba1 0x17d431381430381) (w 0x311c2e4414392ba 0xcfc298864e9753 0x17d4045453188e2 0x24643d989e50382)) (q (w 0xa723d9c5c903f2 0x4b412c40cb8196 0xa763d98aec825b 0x2ea019c03306b1) (w 0xdfa1acc05101fa 0x2f4605d87b3808e 0xaf630382bd1379 0x16a626483050b51))))) (q (q (q (q (w 0x158a4dec41714e5 0x2c3442f45639232 0x1f642a1854510ce 0xa0430380070a7a) (w 0x392539c021060e 0x38e33480e301ce 0x1cc4073c4af0899 0xb44003841d01c6)) (q (w 0x38e30382d1151a 0x534287876b06d5 0x1074071857909de 0xb4454680070a7a) (w 0x14fc3e840e38c0e 0x10ca1b5ca350f9e 0x14f420e88cd0a62 0x150c4264531800e))) (q (q (w 0x150c3cd476b8f9a 0x27b43b54b0d8f12 0xf72071c00701c6 0xf7625789230202) (w 0x8418380e30501 0x8043da836a81c7 0x1e225f5ca1505f6 0x2d3c1ee88c7918e)) (q (w 0xf742bc853087bb 0x25c12f88cd067e 0x10745f58a7301c6 0xc1c1408607000e) (w 0x38e21684550042 0x5b42cd8cf511bd 0x1cc212fc0070a7a 0x97c48c43dd8996)))) (q (q (q (w 0xdac30983dd0522 0x19e400386070a7a 0x1f642a1886687bb 0x15e4209829c8a63) (w 0x1c29e867907ba 0x38c01083070502 0x23ec2488a5a81c7 0x14f41cc81d706ea)) (q (w 0x15e453084ef000e 0xf544a9429d8c06 0x107425789231606 0xf7632786150042) (w 0x180c1ba88fb1929 0xdd452d473189de 0x318a539c5ed0c4a 0x27925f5c5790c06))) (q (q (w 0x2fb6311866d1366 0x21f21fdc3fb1801 0x188c3368bd5094e 0x2d3a600c00706d6) (w 0x3036003841d01ce 0x1d0c42c86ed0f31 0x2df437885450e87 0x33f46224c11800e)) (q (w 0x305605188cd067e 0x14f42168c110f12 0x174a5bec00716fa 0x97c0e085810e32) (w 0x38c29e8b7d057a 0x3034209867906d6 0xaf60038c0116aa 0x14f44e688cf0539)))))) (q (q (q (q (q (w 0x13bc2bc8603000e 0xa7614e866d057a 0xa740eb85ed17d5 0xcfc530841d0732) (w 0x15e430184ef0a1e 0xa76003853d057a 0x7fc5c685ed0395 0x24b4218891908e2)) (q (w 0x180c277850f067e 0x23ec53941ff8af2 0x7fc33682d117d6 0x13bc287833f053a) (w 0x180c003853d083a 0x230a0ffc2bd0af2 0x11c4218833f152a 0x10740ff8531183e))) (q (q (w 0x1cc20ffc2bd000e 0x2fac1ee85ed0c4a 0x298428d81c303ae 0x143c19f843108e2) (w 0xaf42bc860309de 0x7fc20e80070a7a 0x124436e8730853b 0x25c07189ed05a2)) (q (w 0x7fc287833f119a 0x180c277829d0732 0x1c29e82bd0af2 0xa74073876a853b) (w 0xa7620e81ff000e 0xf7619f82d117d5 0x13bc53081d70731 0x3ec14b80f88733)))) (q (q (q (w 0xc640e083eb05ae 0x7e42d583ed0622 0x2bb42e4820703a6 0x180c29e83990826) (w 0xa7c32986790af2 0x104c5fd8aec852f 0x7fc49682971232 0xaf42bc829d0cf2)) (q (w 0x1c010853d083a 0xa5e67a881a83ff 0x1e8a14ec0070a7a 0x341401087f11422) (w 0xbea15ecd0510aa 0xafe3368201057e 0xfb648a83df08e5 0x1c663f880a30f45))) (q (q (w 0xa7414f85e70521 0x13f4238825b0c26 0x1fc438c88cd0866 0x1c29e841d10be) (w 0x2b8c15e867903fe 0x219a15ec2bd0cf2 0x2ab238cc85f0a7e 0x1cc620e866d152a)) (q (w 0x230e3f3853f0fd1 0x1c15e87310e31 0x1cc6457884c857b 0x1c29e842d1829) (w 0x233e4f68797115f 0x23ee20e80e70fc9 0x280a15ec2bd119e 0x179c622825f06b6))))) (q (q (w 0x184c003853d053a 0x1e6a12fc2bd03fe 0x97c461853f115e 0x230c3788743000e) (w 0xa7212fc00704be 0x307c3d1429d89de 0x233421880a308e2 0x14f420e850f067e)) (w 0xaf62bc8603000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6980034645),(5,1153061707910340784),(8,140752589430953),(9,119860593524869),(10,9664757776),(15,9408979023550479843517),(16,139094060081216),(19,3136216737647807332357),(22,70126110225840185393381574),(23,139103321989289),(25,1026937276964839565),(27,9003002018649834406021),(32,69826370871355),(33,3910998008641085620268),(41,1035947774888738918),(50,69822476674246443893792855),(51,70124486732196270763475077),(56,106115020169364),(57,9408979022453115945148),(61,16040198287),(62,28039694196755),(63,9445602264933595562144),(65,4612176961917619044372),(66,563000534983155748),(69,9335097462319832539309),(70,936844940499099788),(96,139103322226881),(101,9224358429639392583858),(113,1139512421825306709),(115,69825498636370),(116,1004423675800354956),(117,4612122914324849532953),(122,69827377856572),(132,68726724976693),(143,436884902009765913),(144,1107989974488645798),(145,56631627399206),(146,37782953708079374922121269),(150,238718270792957957),(156,10773132750418941878276),(157,10773348923201055662084),(158,10773348927599370608644),(161,9335097462319429828777),(176,463926292795170823),(177,1324083581899038726),(178,1324114368627269638),(180,1076487319165960318),(185,30225949706237499448532996),(187,8412530502476195242009),(193,68726724984883),(196,1135026966690889852),(197,32947139582506186584784942),(198,139104127238318),(199,274855635860936928313903366196),(200,21104030009139818081447655068085469228),(203,90713736257556),(209,137451705696443),(211,141304223744096),(212,4685909891720273322016),(213,633894821650750266977071669417),(214,101166412513425),(215,1148545463832322223),(216,9408978992212787101748),(217,1806001728584532012),(220,25389877416323669033033734),(222,38085074311360362433593388),(223,572010485164728400),(224,12483674284),(229,9076843046387410395302),(234,77380587606836832189685934),(240,9334899274795613192337),(249,140199880671404),(253,604184865318429943426855182458),(254,1067410293070250020),(255,139099495915605),(256,140204712976574),(257,1013432525396541492),(264,14610298719827592028177),(265,292766964148019217),(268,1139534415548506272),(270,76472675419207438120845445),(277,106115355779217),(280,99517144924293),(284,38085258972469627871150124),(289,1842004136921817106),(294,1157564204535513140),(303,1139536062130610261),(306,846777897163456660),(307,68725584339012),(311,633901773084789919550507647136),(321,19949416080169151068422148),(328,633901773749102416176682336444),(331,8560329705971310583893),(334,1040457419346075733),(343,15101075637),(344,1139464038414737432),(345,11678351515),(346,106115557138606),(347,12953559214),(348,936844940499099784),(350,76473007717293845132255285),(351,140204712976553),(352,1153061708849987756),(359,1153060607593193645),(362,9298023808193998979227),(367,174830805057599),(368,38085074315869460290175015),(369,76472860120867794385805481),(372,12953575596),(373,140200686117036),(374,9076667380160198467753),(377,495453140528439366),(380,1564844),(381,17114325164),(382,9335083949321524420772),(394,257522661737749244834262409248),(398,2804215876716876439558),(402,9445602263833815384224),(406,1081411),(411,1613956),(412,1630340),(413,1728644),(414,1859716),(418,1459212463857246212),(419,1459221259950268420),(428,35736879570961),(431,32947139744644019507281964),(433,1468220762757849094),(434,1468229558850871302),(436,15436726471),(437,126459139391593),(439,1153027620096778400),(442,135255434215631),(448,1139536614974103716),(453,1153060608197492910),(456,1153061709319880876),(457,15053020595190753755202),(459,1679492),(460,604186074354952544894001250472),(461,1695876),(463,108307734503444),(464,1794180),(465,4612122903329531928601),(466,140754602934447),(469,53332622811168),(474,490925348289396781),(476,1148557006959190185),(477,1153052362061488304),(480,436884902143983641),(482,15089819494548301324294),(491,38387453479846891496267846),(493,9445602264933595545769),(494,76473782494094778786553938),(495,77380034150470326601253037),(497,1153061706366836926),(502,42540468468895824029672287251887243433),(509,1013430876934627488),(515,563017030409134125),(531,2150158273189152981948456065581074),(533,619043772641100321959802536123),(543,990910679573102740),(545,1031443076219551892),(547,9261364524272049627284),(558,441403896880578610),(559,1148544910921973926),(566,117110136447109),(569,77077581330138582339649705),(577,1099008066954502340),(584,1139544861982810300),(594,1153027620096901289),(604,9335065933273747816608),(605,454899300049461268),(614,140200685936800),(616,7231862348606625349765),(630,218259904036963),(632,15436906723),(634,139104999973045),(635,37782953708079925550268453),(636,15503581329),(649,1062977070777794724),(652,6308945971),(655,1139536612960837796),(656,9445881521099733975212),(660,140200686092337),(662,4058752127206894723113),(663,572025879535558743),(664,1144040760464621673),(668,1148545463832068262),(686,8302034753247149424800),(689,76473560930495114478166164),(691,2515281263158676100723159224303636),(692,140750441750688),(693,53329065615377),(694,15101075640),(698,1639370194458083372),(699,140204243140801),(708,1135037413527748780),(712,9445872502352050094257),(713,1648378493358686254),(714,1648386740299874350),(721,1148545463832297679),(722,270245118056177705),(724,1148555360443424943),(725,1144045712428351662),(728,14905446628856040955950),(729,122106193817082702546346028),(737,8707894634869595381927),(738,810742502202318997),(783,69825297096763),(784,9445872482560639434912),(791,1144052860663316666),(795,110016861721360227189096492),(800,9002839869819178000532),(802,1139514621653680180),(804,1148557009711169560),(806,1153060608667254972),(808,382838957635182617),(810,3689691127350883926025),(819,1153061708313116862),(820,125355601207437),(833,1751936540138848260),(834,106115490054320),(835,1769950938648330244),(836,1787965337157812228),(837,563003285574426644),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,4649056922773817245740),(842,8449491592453157101716),(844,3252489),(845,1153045214564942032),(846,549493036112060435),(847,3350797),(848,15369609380),(850,3252501),(851,10804731924),(852,125907236135081),(853,3219739),(854,1153061709319823535),(855,3318049),(856,3350817),(858,3219749),(859,3252517),(860,140754602934444),(862,3350821),(864,3252519),(865,140202632290485),(867,9408947493957323702462),(868,1769972931565568044),(869,1787960941393371154),(870,1783483730447679532),(871,1801471740275482642),(872,1819512527466643500),(873,1842030525603495980),(874,32038895664264827462058000),(876,1139532763596046388),(877,119860593524822),(878,1112492474403037332),(879,1819486138784964626),(880,14352044320389790793794),(881,14499618272979467206722),(882,14794766178158820032578),(883,1026875696326549525),(884,140204712902837),(885,626467786025566774630070681732),(886,32040223960462316294840340),(887,69827377356839),(888,5704802357),(891,21103644601263457654040081686669410348),(893,1842007436194955310),(894,51683288375383),(896,3219781),(897,3252549),(898,119688268305299409180672066),(899,3318085),(901,3187015),(902,572024227247915055),(903,3252551),(904,1044962118283944007),(905,3318087),(907,14942340130748496445506),(908,1144040764491153513),(909,14610298737421724516418),(910,1819488887564034066),(911,139102516584617),(912,906210496653136089734894305340),(915,3837377666631099293704),(916,1062977070777532549),(917,3318097),(918,3318109),(919,8275485590897981956027835883208736),(920,1035953273654026336),(921,1148540514217754688),(923,110016861820443817507520556),(924,7121289990348446441627),(926,981897982156013608),(927,1081451),(928,11275370536),(930,15301902436),(931,14228160596),(934,12885983296),(938,16912515196),(941,17046732926),(944,1081430),(945,15436120166),(946,1081368),(947,15033466976),(949,1035951070872674400),(953,3984965149811403989012),(960,14905541226988472623148),(963,125909182619784),(968,12080676916),(975,563017029469773901),(978,5192923322689463487414233655967764),(979,129757741392005),(980,60480052568102),(981,1153060605781156000),(982,3984965149812410720297),(983,563009333223759925),(984,1031448024491663570),(985,1044949476048404489),(986,140204712960181),(987,15053034108739421585474),(988,1108012515215138985),(989,1153045214430666912),(990,139103322153108),(991,59380540940324),(995,3837377668281373466665),(1002,139104060448961),(1007,68726255427661),(1014,1031445275444158597),(1018,2150098844208105591415719610859524),(1025,554003234286264358),(1029,2150098844208105591415721020260358),(1031,9408974512256620175567),(1033,604183654732200676539210301577),(1035,1044962122311188646),(1037,1044962122311188649),(1038,1112516666678870180),(1039,563003284902903825),(1040,9445804950009323200717),(1041,77380587633871627382128813),(1043,1010191112170186332089059213378),(1045,17282012711237326575327518455906025508),(1051,101553347880813606199631905),(1058,3837377684775725506565),(1064,468430992672546863),(1069,9445881513400602067119),(1073,139100570427413),(1077,436884902143926289),(1079,9335115478367811158180),(1081,463924093772251215),(1082,46732801212441),(1083,101167217877125),(1084,846777897163497605),(1085,69827377741886),(1086,6308946005),(1087,140750441848992),(1088,69825297276990),(1089,108313439240333),(1090,9445881522748330311893),(1091,3837386691973973352455),(1092,69827377725500),(1093,1153051262549860528),(1094,292766964148117536),(1095,1067469668241670228),(1096,114911045124112),(1097,9408979022452780179644),(1098,572010484829167686),(1099,311992929939422362203222278210),(1100,1153061707843354796),(1101,9445777926760881848493),(1102,9335151507164830122197),(1103,101709120864280),(1104,69827377872990),(1105,69826371108951),(1106,262474421489161483201370275844),(1107,1139529467276443853),(1108,69827377872958),(1109,9445881522748867313852),(1110,119989023840511190087385094),(1112,67623992074276),(1113,1153051262079860905),(1114,7674777876553801015432),(1115,990910679573176468),(1116,797194311400980488),(1117,1153060608197492924),(1118,140204712902849),(1119,139104663273524),(1120,262470492037476332793191841836),(1121,1035953270701236276),(1122,140203773083820),(1123,125355600715800),(1124,9445872513898734330044),(1125,9445872513898734166197),(1126,47834460618772),(1128,140754468692149),(1129,563000534983155732),(1130,1139529467276443796),(1131,122602056712224),(1132,76472749255711231345950772),(1133,1153060607593390268),(1134,140754468577468),(1135,1071984270166769830),(1136,1071984270166769833),(1137,139100570427540),(1138,127005942497455),(1139,468430992873914404),(1140,9261364524271848161428),(1141,9334921799391558049952),(1142,69825498669118),(1143,46733808001044),(1144,1153060609606820021),(1145,1144045712428294318),(1146,9445804950007913750725),(1147,1153060608667254963),(1148,17614096554156082120668584884350394414),(1149,8264952062779633344564),(1150,17593863905287),(1151,69825297309758),(1152,1031445275242807444),(1153,118761551667348),(1154,574469467454236214166309511188),(1155,1044961022799683748),(1156,45633759518740),(1157,13540387581146570522690),(1158,274854729019115366590001463342),(1159,21103746043025664075431042373938323519),(1160,743151116342337574),(1161,9445881522749001547998),(1162,12483698857),(1163,9076838541688271585446),(1164,139100905971886),(1165,130300517498940),(1166,1148553160413692070),(1167,554002134774620196),(1168,103912238432364),(1169,572010484829143110),(1170,53330676228104),(1171,140204713099493),(1172,16980091054),(1173,9224471042172615540923),(1175,3837377660034230853670),(1176,139100570427525),(1177,69827377856604),(1178,140750441873568),(1179,1153052362061512877),(1180,77380550686333686760734924),(1181,140204578291884),(1182,562985691106377760),(1183,9445746396616225038496),(1184,140750441873584),(1185,114905475416096),(1186,130300517498972),(1187,67626139820052),(1188,414377898519330836),(1189,77380550686333686760472748),(1190,103912238432348),(1191,22542136057873),(1192,837762450564874376),(1193,38387896237737305700835372),(1194,1071984268622536753),(1195,563017029805252677),(1196,125906699329705),(1197,22541666254855),(1198,1139548160047939758),(1199,9445881522749001416894),(1200,4612100396326712680473),(1201,563000535318700052),(1202,563009333223923732),(1203,563007134804615245),(1204,12685058222),(1205,864795044452089920),(1206,68725651431484),(1207,563003285440069692),(1208,1126021967399051474),(1209,140202498285778),(1210,936845489248239752),(1211,9002839869819446468756),(1212,382835108740366361),(1213,722987208486467894123423760388),(1214,108311895253074),(1215,69825297104947),(1216,262473513614020486333089488900),(1217,382838957232390169),(1218,990910679572062229),(1219,9335043388883304874129),(1220,1126004373065261210),(1221,9999482905),(1222,9445881522749001547966),(1223,8560320698775009263749),(1224,140203236368577),(1225,12147925016),(1226,238708374114467845),(1227,68725651243059),(1228,7674624745369370738828),(1229,1148541065248735328),(1230,1144006670839177256),(1231,1148553160883421371),(1232,1040437078246555688),(1233,436900846270357521),(1234,990912327162527892),(1235,292766963879641105),(1236,7674633757517434462344),(1237,486445941139071012),(1238,15503843494),(1239,959367887847833774),(1240,74357424277872794473447592),(1241,17114833085),(1242,8117414164280642797713),(1243,140754603163873),(1244,495453140528439334),(1245,1148557009711014095),(1246,96218610139281),(1247,314470321470415540720478142508),(1248,77380587534781986662424744),(1249,9445872500154570481824),(1250,139101174431904),(1251,1139534413736378513),(1252,1153052361591488681),(1253,486445391383175204),(1255,1076417492459208774),(1256,131400163344478),(1257,121504558719036),(1258,77380587372627655762903081),(1259,9261305965378909757502),(1260,1126004373065261234),(1261,7674633752568625463432),(1262,4949452701291341344343972727504932),(1263,846777897163235461),(1264,9076843046387409870919),(1265,990895284665188500),(1266,1153060609606852796),(1267,722988418740655753939327975428),(1268,8117414164831204016276),(1269,563007134804353069),(1270,69825498636373),(1271,77380661420818231849271464),(1272,8449437547608159715461),(1273,68010194880076613185478804),(1274,9445881522745175900341),(1275,1153052360450637933),(1276,2576168108166656024956687278940204),(1277,8301827554674377588872),(1278,8117414159882596286597),(1279,574473699137772625689243287697),(1280,1148553160883183793),(1282,557139516457641665558668968084),(1283,139101174472878),(1284,9445881518900173586611),(1285,633901773749102415626188144809),(1286,32040223973969267557703684),(1287,77380587539282838314983444),(1288,436895897461628953),(1289,135802303979653),(1290,140204712566957),(1291,68723436593188),(1292,9445872506202891190441),(1293,3837138962656105013265),(1294,454896551270432809),(1295,9445872513900345000110),(1296,9003002017000365129797),(1297,1040435979876712617),(1298,3984965149814423986217),(1299,1747442840008957956),(1300,9335183040059004477612),(1301,9445881522749001294014),(1302,4612172464368527310884),(1303,382843355748802580),(1304,68725181653069),(1305,37480611392548597437677612),(1306,126459138875433),(1307,4685896383670841393178),(1308,140199880695953),(1309,1144020420103487504),(1310,2515281262251981731508037960171586),(1311,436871705521192977),(1312,9445602263833278513312),(1313,103907405889556),(1314,50583642480708),(1315,53332421550148),(1316,572010485097603104),(1317,932341890627543180),(1318,9445872510600199241915),(1319,14295769269),(1320,307041169708493863709275947074),(1321,10805051408),(1322,1035953268285317136),(1323,1139548160517644476),(1324,981897982156210240),(1325,1144034165945630846),(1326,936845490254913669),(1327,418872699906048006),(1329,1148524020469465248),(1330,106115020226720),(1331,8043699247229109936261),(1332,1148557008771539137),(1333,4685909894469454929945),(1334,563003285440167968),(1335,16912310332),(1336,1153027619828400288),(1338,56826007496458830945026184),(1339,8389484636),(1340,1153045214430691535),(1341,97926090784100853938855945),(1342,3837377657284981891077),(1343,68725651243067),(1344,572024229798355023),(1345,69827176046639),(1346,140204713025767),(1347,68725584339004),(1348,81915763957768),(1349,1148553159809441964),(1350,1098981675319459988),(1351,22542136057863),(1352,1153061705292939440),(1353,140200686092464),(1355,37480722203628425615786033),(1356,1819515279198765102),(1357,3984965149810598518789),(1358,32039854998555396720312336),(1359,1153027620231151761),(1360,7674638260567306018856),(1361,3099395315889445421062),(1362,436900846203306001),(1363,25389877416323669033009156),(1364,1099008066820260036),(1365,1071983716719779985),(1366,140754603188446),(1367,58830852235300),(1368,32038858743756181790359570),(1369,292756517445337105),(1370,1139544860438995108),(1371,1139516821416091817),(1372,9408843893572164190248),(1373,1044958823105216708),(1374,110016824841387825380556841),(1375,68725651152941),(1376,572025876515348512),(1377,468430992873758767),(1378,139103590686901),(1379,382828510462550021),(1380,68725651284027),(1381,42540427918933106160482617329886527656),(1382,12953534641),(1383,3837386691975785865248),(1384,1837514832556367876),(1385,139101174407316),(1386,7674638256168252850309),(1387,1040455223477846212),(1388,9445881511203122577584),(1389,486445941273698372),(1390,139101174407332),(1391,140754468642997),(1392,184724061036560),(1394,9445881489759759958192),(1395,468429892825489444),(1396,168797668150216573936684183442075429158916),(1397,141295566217280),(1398,139103590686896),(1399,77380587633871624294744157),(1400,463926291520200745),(1401,571992890025566240),(1402,4575283464424686755886),(1403,8523702366),(1404,127558852821167),(1405,69825297129531),(1406,141304223744064),(1407,1044961022799421573),(1408,141295700901952),(1409,626471413061253009550160543838),(1410,140203236270257),(1411,1148555359906676908),(1412,140754468774076),(1413,269902968788186869195566759980),(1414,126455112343576),(1415,73753182891143743202107565),(1416,3837386660635610390535),(1417,1044943978355630216),(1418,572024229395554336),(1419,1153061709118423233),(1420,14905446628855839596585),(1421,1613989),(1422,68916446356294430599815304),(1423,468396903785209861),(1424,1026940575633997924),(1425,1148557009576755388),(1426,1148555359436914878),(1427,75869098218849482701185192),(1428,77380587633871626241040558),(1429,9003002017000365523125),(1430,604183656060397776692957151380),(1431,1837529677708247086),(1432,127558852591791),(1433,125356137914468),(1434,563003286044188704),(1435,1153060608197533870),(1436,113809185407112),(1437,9408852909568585629841),(1438,38388006931716396070641746),(1439,3763487110841554223108),(1440,633902378211985201893505482950),(1441,119688342092277903713206338),(1442,1108013067185807526),(1443,5922721126019523290836145675747332),(1444,121502545199136),(1445,807168341448941600428379209769),(1446,7674633752568625479820),(1447,1026943871617933408),(1448,562985690770808864),(1449,1062977070777933988),(1450,1144039660952993897),(1451,3837314625581896466439),(1452,9445746396616224669841),(1453,8117490733720645304465),(1454,1153061709319676109),(1455,1153061709118619823),(1456,5839044627),(1457,31435871794158843363450912),(1458,1013429776952729733),(1459,1468220762757849127),(1460,4021840609817492029444),(1461,269901155104287026273338302525),(1462,8560081976655523119113),(1463,468430992672694351),(1464,990909030104359093),(1465,1148557008704118973),(1466,1148553160413692102),(1467,32040297760945562395926534),(1468,9408965511654300860594),(1469,563017030878896181),(1471,140204712829121),(1472,1153045214162182304),(1473,15436865735),(1474,139103590449316),(1475,9335178535360133865692),(1476,122601385640006),(1477,9335065929974743072916),(1478,1153060609606852828),(1479,9445872500154771898576),(1480,9445777926760882086064),(1481,139100973138107),(1482,1153060609204125870),(1483,9408979022453182972082),(1484,7674638263316085088392),(1485,9003002020299101733012),(1486,9003056068993060610221),(1487,1153049061848645807),(1488,14160740439),(1489,127005942472755),(1490,77379664985854688845660256),(1491,1153045214564942037),(1492,77379960363500629973926084),(1493,126455716839591),(1494,9445872506202488479932),(1495,1153051262550024368),(1496,1031425481885761669),(1497,99517077823528),(1498,122610311659660),(1499,563003285842878496),(1500,563000535318634528),(1501,1153045214564909216),(1502,15101239489),(1503,75566940623003906559590578),(1504,32040297616812779986280454),(1505,68725986992195),(1506,53330676228116),(1507,1153061707239112879),(1508,120960776315013),(1509,9445872513900345000129),(1510,9445746397716004733073),(1511,468400752277233669),(1512,8560226107788529762329),(1513,55529833930793),(1514,1153061709118496990),(1515,69825498636355),(1516,70126146975196100158628006),(1517,712771),(1518,1153061707440578750),(1519,70126147096801536703266948),(1520,17114833121),(1521,9445602263833949601952),(1522,140754602811582),(1523,9335065929974743187604),(1524,140750441906345),(1526,17114833125),(1527,9445746397716005126337),(1528,9445881507353825247377),(1529,468429893160902701),(1530,9445804950007913455761),(1531,1153045214564941984),(1532,9445795942808658911401),(1534,184665178586120209),(1535,1031445275444158612),(1537,1013431976714764496),(1538,562985691106394148),(1539,923334691372802184),(1540,1153060608197492917),(1541,76771438557433324471173196),(1543,1062977070777794597),(1545,563003285440184388),(1547,1044953874564677768),(1548,1044958823105200264),(1549,8560329682881567031432),(1550,1139536614907412668),(1551,140204712960220),(1552,1648386740299874343),(1553,140204511707358),(1554,140202833838225),(1556,9335178535360133562461),(1557,1031425481885646996),(1558,7181320242),(1559,98967322140813),(1560,67),(1561,1098981675319500948),(1562,125906229469332),(1564,140203236311206),(1565,123616465476733269268643844),(1566,981901280825409620),(1568,73752592523266994566897812),(1569,1040435979876712614),(1570,5839167558),(1571,8818588628805050040516),(1572,9408911461862038323398),(1573,117270416639039205540323372),(1574,549493036447842323),(1575,88859885128367218314510342),(1576,127008962560169),(1577,139104060408001),(1578,262463237744553761983627837444),(1579,119860593524760),(1580,16912310364),(1581,563017029805056045),(1582,563000534513369133),(1583,1468229559052197894),(1587,604179122219675351011686326332),(1588,51682885640271),(1589,68726725247027),(1591,10773348927599706152964),(1592,981897982155816976),(1593,56630687997959),(1594,1153045214564819104),(1595,292763115857453076),(1596,123315119627687931564097602),(1598,69826371084375),(1600,2576128491667288936085707345477676),(1603,1022438075987951764),(1604,1026913079789002789),(1605,628944875140655635248625090734),(1606,1071984268623061157),(1607,8117378109642684268596),(1608,19948751844240868136501252),(1609,32038674249289998237229062),(1610,1008926177124515936),(1611,1153060608801571021),(1612,262470492037476332790507159556),(1614,9445872504003733618864),(1615,454892702778335252),(1616,8560118009301034123397),(1617,1067474069577007252),(1618,262472305979671137239970709570),(1619,8707908163811694452869),(1620,119687567288493311217205314),(1621,1648378493358686257),(1623,8117540287063663362181),(1624,8117526774614708363397),(1625,14905261974123822055442),(1626,9445746397715535364256),(1627,68726724984891),(1628,121501739794500),(1629,14965989446),(1631,120897083408414749952999442),(1632,140203236565190),(1633,1463728156904374316),(1635,9445881521099197178046),(1636,68916815426303677304217637),(1637,46732801155080),(1639,572025878461669447),(1640,13355434071),(1641,122105418783584289330438185),(1642,215426957340324857445020123140),(1643,1071984270166999238),(1644,572025877991931983),(1645,8781690634855623934039),(1646,17114833118),(1647,1107989974287294630),(1648,10773132750418941878293),(1649,2251609936497372893390938420232236),(1650,15089914069593136472110),(1651,990895282853200005),(1652,17114832991),(1653,262460819671553603842240454660),(1654,68726725238869),(1655,7674566190327676338309),(1656,3689691126247949647876),(1657,574473699137772625688639185032),(1658,13355376725),(1660,9194119188),(1661,13355376722),(1663,9445746396616225063057),(1664,17114652897),(1665,981897982156111924),(1666,17114833127),(1667,140752589668572),(1668,141304223498304),(1672,1153061709118496958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8a3a1ca110041 0xaf42f78743124e 0x19b44d988aa857b 0x15e430182bd10aa) (w 0x6c445542bd84be 0x13cc15e87f10cda 0x7fc12f85790c06 0x13cc05186ec8363)) (q (w 0x147422542bd8de2 0x213c15e87968ddb 0xaf60d8825f13da 0x6c615e88fb0361) (w 0x19e4576821f166d 0x6c60ff825f0362 0x40c3d18863016d 0xafc42a81ad0f0a))) (q (q (w 0x14a12fc27b02d6 0xee41c883eb08d2 0xaf650a866d0dd2 0xe441f584691641) (w 0xaf429f86e90772 0x1c645cb866d142a 0x181c122825f09e2 0xee6303856284bf)) (q (w 0xfae3cc853f0f35 0x7fc010825f000d 0x3f405b425f8362 0x6b43bc879708d3) (w 0x9ec010825f13da 0x97e0d881ff02d6 0x25c1dc8cf50f71 0x7fc13d861304be)))) (q (q (q (w 0x2f141f5425f8362 0x218c00387310042 0x97c0d881ff04f6 0x147c2fa83dc84bf) (w 0x107412f81470702 0x1e1212fc1b103fe 0x5ac3d181ad08d2 0x7fc13d8021057e)) (q (w 0xaf45cb40218362 0x91430384f10e32 0x9ec4318020835b 0x18c45d2853f035a) (w 0x6c412f84cb0cf2 0x10ca010c1ff000e 0xd6c3dc89d715de 0x19e4303841d188a))) (q (q (w 0x310c16b861304be 0x6c413d816b048a 0x1ee41dc41ad83fe 0x31140d6835b012e) (w 0x7fc0d8827b0c26 0x29340e040218042 0x67a0d6c6071232 0x6b40b3821f19f2)) (q (w 0x19e4167827b0a7a 0xfac431843308e2 0x97c003841d0042 0x860ff81b104f6) (w 0xb8c0d6c0130679 0x122424c85f513ca 0x840a382fd0702 0x7fc0d8825f0cf2))))) (q (q (q (q (w 0x17d42f3864a8043 0x7fe25a8b3e8363 0x243a12fc2a115e9 0xaf64408659162a) (w 0x1de425184f91729 0xb8e09787a4859f 0x1fd217ec23f04b1 0xe0625d825b026e)) (q (w 0x1c5c62f845b0895 0x1bf438b43b98e26 0x11a63c0831287bb 0x2e2a0b2c03d02c9) (w 0x241c22986eb006a 0x13e6277854b069e 0x15242bc83991839 0x147e2ff88e48733))) (q (q (w 0x158e246849f0e79 0x23622ffc2f11455 0x1e8a375c4a7095e 0x1bf625384af117a) (w 0x188607d82ef0c41 0x224a08bc11714e1 0x8840ea474396e6 0x341441d41d5864e)) (q (w 0x184c2a782908443 0x188c41188848f4b 0x19440348238c0a 0xe2c0b686ad05fe) (w 0x275425182e30ffa 0x843fb87db0502 0x2e4c11540658202 0xbbc3ba82cb064e)))) (q (q (q (w 0x218e01084a30717 0xc9a449c2cb03a9 0x22be1658b950446 0x841c5860505de) (w 0x3fc07d806510c6 0xbbc251889280cb 0x1f243e1876d0c0a 0x40407d802100ca)) (q (w 0x2c62032c0b701fe 0x147c22248638542 0x2bc07283511252 0x18143a6851f80c6) (w 0xa043b887f70946 0x3fc08080fb0042 0x22f61ea8b3e9127 0x19405b867b1125))) (q (q (w 0x224e33d87c280cb 0xbec2538b491045 0x1e4c311820117aa 0x338a467c66d0042) (w 0x228c211888107aa 0x2bec1d5844d08a2 0x233c3d148d9895e 0x233e3ce878f11b2)) (q (w 0xa7c4948ba304ad 0x128c03180af01ca 0x3ec08187690eca 0x1e341408c77119e) (w 0x843c4878b0f26 0x236625187a4919f 0x228c440861f19c5 0x11c41e687430f46)))))) (q (q (q (q (q (w 0x1e3c26a83ab09ae 0x843c986050f3a 0x245a3a1c44d0846 0x13bc309862104e6) (w 0x162c2a5853284e7 0x9cc33887a31146 0x4bc3cc84ef0e86 0xd6c12c82570252)) (q (w 0x233c37e84510a32 0x1943c587890c26 0x9ce1048af280cb 0x1254229841519fd) (w 0x1dca310c8550f0a 0x19e441746fd8a8a 0x18c07b80888e87 0x105424e8747179a))) (q (q (w 0x3ec032882f0eea 0x2e40288047016e 0x114c5ac40f78042 0x23ee4728928919f) (w 0x1de43b384a30a3d 0x23940c6451f8c0a 0x2eb432585f90c4e 0x113a0c6c4950c0a)) (q (w 0x177c11f851903fe 0x18840c6829f04ae 0x3dc28f851b17c2 0x2dc07d828100ca) (w 0x2e4027805112b6 0x636010874281ef 0x38412c806b1991 0x129c25f80f30a32)))) (q (q (q (w 0x3ce1fd841509be 0x3cc00a80af0f79 0x3ce24a845309f2 0x7fe03180af01c9) (w 0x2cfa079c05101e5 0x8fc28c844f07a6 0xa7c07946218bbe 0x63428f862104ae)) (q (w 0x3ec140806501ee 0x13c028895b016e 0x229a079c51b0172 0x129c101844d0836) (w 0x1254229841509be 0x3cc3f087e50ede 0x8403280b900a2 0x222079c0b701f6))) (q (q (w 0x22606380ef16ca 0x2bc02380f781ba 0x1db43a080b900c6 0x1f0c3e680fd092a) (w 0x8403280f30f92 0x30f2079c0b701f6 0xe620c6c4890932 0x15bc37e88310c06)) (q (w 0x1f243f0849d0faa 0xe66010882f0042 0x1d0e277854b120d 0x964093812f1096) (w 0x146c05c804f0c42 0xe643e687e512b6 0x1dea487c06501e6 0x96409788cf09f2))))) (q (q (q (q (w 0x2e4028804f0c42 0x256c33e84950a36 0x144467876e8c43 0x19f424a86210172) (w 0x17dc22980368c43 0x19f424a86050c96 0x45431087410596 0x3cc0328399121e)) (q (w 0x3ce27c8798806f 0x1e4c24a86050f49 0x4bc07943998042 0x1e5c010879304b6) (w 0xdc3c4878b00ca 0xa7c33c839881e7 0xdc032879701e6 0x1960fb81c0806f))) (q (q (w 0x3ce3dd80ed174d 0x95c58a82db11f1 0x177c2eb84231102 0x12bc0738afb0756) (w 0x20bc5e287f68733 0x2364310c02109f3 0x2f41038b6c8f4b 0x3f416748f98632)) (q (w 0x96c09388f90202 0x2f143f2490f82d6 0x2424073490f921e 0x243c3ed87fb100e) (w 0x188415f87a5053e 0x1e962638d028c43 0x20bc11081010731 0xe660108809106a)))) (q (q (q (w 0x23e2484caf50a05 0x8743bc4197832e 0x2e405780fd008e 0xe642518767016e) (w 0x108c15e421d978a 0x12bc1d580e70bae 0x1f743f287f10202 0x146c336821d0fd6)) (q (w 0x237a10ec0370c42 0x175c32c858b19a2 0x2bf415ec4af01ce 0x188410e87fb02d6) (w 0x181427c421d806e 0x30f210ec021043a 0x237432582190c4a 0xe6646c849d021e))) (q (q (w 0x840cb829f0cf2 0x841cc419782d6 0x30f425f8bf68733 0x138c2da88de89f3) (w 0x11c253835b0336 0x177c05c8519089e 0x95c12d81270b6b 0x5ac24e8399053e)) (q (w 0xcf419c881a8733 0xbe40a08c1a8c43 0xe6247cc62104e2 0x65e0cb80fb0cf2) (w 0xe6624a867901e5 0x65e01081970fc2 0x49c05b80fb0b69 0xa4414f825704b6))))))) (q (q (q (q (q (q (w 0xa460b586130cf2 0xa422dac03f167d 0x1f6c01087f7092a 0x65e10e8037032e) (w 0x19e450c857f09f1 0xf9c0c6c10f031a 0x179c30285351036 0x184c010821d032e)) (q (w 0x2220cbc03702d6 0xe02044c063021e 0x28da10ec2db0616 0x65a148c4b30846) (w 0x1eaa0cbc0370aa6 0xdc0cb867b0d4e 0x1a9e00e8504832f 0x15fc45385f7170d))) (q (q (w 0x30e35580c2914f 0x65c01083990f25 0x5ac2a982bc8733 0x245e11e8256921f) (w 0x1e5c48782bf0f45 0xde0cb80370732 0xb5c29d85fd1885 0x228c440835b0b16)) (q (w 0x65e309844d08a2 0x96a1ccc4031879 0x1e62201c2a7111a 0x17445a453b8e86) (w 0x18142518a1e9103 0x249e2298bfe911b 0x24b620d8cfb1035 0x27362fd8c41190d)))) (q (q (q (w 0x15445058b9515f2 0x275625186130c0a 0x17d430a89d119b5 0x3ce24a80f293a3) (w 0x275e01b809713a9 0x2e521abc357066d 0xd641674a0382da 0x275c07987cd0ff6)) (q (w 0x8640c642cf8c0a 0x23ea0c6c021021e 0x13e42bf88dd11ee 0x43c0c682810432) (w 0x84167882f093a 0xb3e0b582bc831b 0xc4a27cc90f0319 0x280c0cb48f78202))) (q (q (w 0x18142518197895e 0x13e60c684f90502 0x16040e082f913b1 0x17ac47289290c9a) (w 0x243c14081970bca 0x1fdc08084d508e2 0x840c684af09f2 0xcc4199844a831b)) (q (w 0x1114643892c832f 0x18142a8876706a2 0x13e6010882f0946 0xd643bc810b0a3d) (w 0x20bc27c82810f9a 0x25c0108d090cf2 0x193a27cc18d006e 0x72c29a89290b5a))))) (q (q (q (q (w 0x16d20e5c5f70bf6 0x27c22888a307aa 0x147e49284af0132 0x7fc3a645eb8a36) (w 0x128c3b88a5303ff 0x17ac3e1856b1252 0x243c2a782bd02da 0x17ac28f87f68bd7)) (q (w 0xdc28d802109f2 0x181416588d889f3 0xdd461e451f89f2 0x37c072846b078e) (w 0x46c3ea80c10362 0x22f2060c2cb093a 0x176c32c892316ae 0x4bc2a285030baa))) (q (q (w 0x84318856f111e 0x3fc1c541b1895e 0x314c23884d501f6 0x12bc5f487c90362) (w 0x184c16580c1105e 0x25c28d80210a3e 0x13e401b8099013e 0x220c17481d48183)) (q (w 0x6c616580e51946 0x30627c867b0181 0x228c1ea84231539 0x12bc228856b089a) (w 0x243c3e084d70756 0x63412684af0202 0x3043ee87eb0fb6 0x192c0d888e8831b)))) (q (q (q (w 0xb2c33e811b0faa 0x1f840d8c0970946 0x2742126c021117e 0xb2c251864b1406) (w 0x19ec12687e50dd6 0x1f8445f818d060e 0xdc28d80210182 0x189421489708183)) (q (w 0xb6458c418d8946 0x2232126c3190626 0x3cc42a86230d5a 0x2372079c0c1034e) (w 0x12f461e838b9366 0x188c3078bd51376 0x69c079883b105e 0x16d2079c0c10042))) (q (q (w 0xf56226844f095a 0x296c49485ad0921 0xd244d687b911be 0x72c46a844506da) (w 0x18142a8816b13aa 0x72e2518d050c26 0x11144c3836d1661 0x1e1420d810b11aa)) (q (w 0x146c05d856b07aa 0x34142a784a30c0a 0x26404f88070202 0x25c07981cb0fb2) (w 0x3ce0608d05006e 0x19ec177810d115d 0x88430284a301e6 0x340a079c0c10042)))))) (q (q (q (q (q (w 0x2ca426384c9093e 0x19b41008bd516be 0x22fc3f0860f0c46 0x3cc06087f10042) (w 0x3ce211844c8183 0x25c3de41cb8966 0x3043c98797006e 0x1a8c05442218042)) (q (w 0x14ea1b6c78f0d06 0x261a248c127025e 0x12c1dc449f8216 0xc640be83f30b62) (w 0x13541d584d705b6 0x1da4081886b042a 0x280c33d878d093e 0x1e743c7851b0946))) (q (q (w 0x1e2424884af0c0a 0x5740108793121e 0x25c2a782bd02da 0x884060878b006e) (w 0x113201bc0c10f46 0xdb61b68221884a 0x3043c986050c91 0x30601b860f0042)) (q (w 0x4bc1dcc9ab1439 0x2e34323884b0ade 0x1f1c04b8a208923 0x212a24fc60505c6) (w 0x13e62b78579144a 0x4bc3e3898504b5 0x14ee3698b2e8a3f 0x2f8a2dac215179d)))) (q (q (q (w 0x192c32686270b02 0x192635881068bd7 0x2a8a2ffc6110bfd 0x2162356c25b047e) (w 0xe9444646eb8a7e 0x2dfc3118b5d0e66 0x128c08685ea8e67 0x27722f5c2cb0c0a)) (q (w 0xc8a3dec41b0bb6 0x1fc2441c23304fe 0xbac00f488d95be 0x74c2e7401f8592) (w 0x1b52175c3e10b02 0x128c5e543e183ca 0x17dc24845818c0a 0x1eb2248c605093e))) (q (q (w 0x15bc22288a3867e 0x192c32688af8bee 0xb8c04b8491053e 0x7f45c344918c0a) (w 0x127c50e85f70bba 0x7f609784950c0a 0xa7c5d688af0c95 0x1814171809703fa)) (q (w 0x25c50741fd892a 0x111224fc605088a 0x244a2e2c5170b8a 0x1674308839105d6) (w 0x22be25e8bd485d7 0x1eec5f380fb1315 0x2f9245ec49508a6 0x12fc4b848bf85ee))))) (q (q (q (q (w 0x12542298a7891ab 0x237e0b38a0691b3 0x1f92474c27d15c9 0x2d5c34748fb95be) (w 0x8f411f80251632 0x28743e3825b0bbe 0x243e2a2812f155e 0x1ff2489c5eb0f85)) (q (w 0x128c24849258bd6 0x201a496c7cd169e 0xee2399c7330bd6 0x192c442829f0ade) (w 0xee6311812f0c0a 0xb8c04b87bd0899 0x181426a8471110b 0x22124c2c12f0a8a))) (q (q (w 0x128c09785450c0a 0x2b7c3ed4885895e 0x1ccc48988850bd6 0x24b44254885924a) (w 0x221644288fb110a 0xc0c5568be51571 0x1c6a489c7d916ba 0x1a2457889cb0762)) (q (w 0x27c04c886716ae 0x25c3d180370f7a 0x12a425183b905c6 0x2f4c1258605095a) (w 0x1ef62a2812f155e 0x40425183b90f45 0x244c2a287bd130a 0x1e9455643b9910a)))) (q (q (q (w 0x18143258adf05d6 0x22342518b5d0c46 0x3cc51e42eb8772 0x18c42758acf0773) (w 0x135c57b8bd70042 0x1e9625783ab09aa 0x1ef62a78a030579 0x1ef41b587a50fa1)) (q (w 0x4043c447a58c0a 0x1e9625187a50f7b 0xdb2446c30f121d 0x8744bf490f979e) (w 0x61401e890f193e 0x2614080888d125e 0x843d28545025e 0x8762578af717ae))) (q (q (w 0xee2393c04f0e4d 0x22361d587a58352 0x18c4487c4d709aa 0x2bdc5eb89138042) (w 0x2b7c3c54925895e 0xbac10e89250202 0x26cc325421d910a 0xbae31186050946)) (q (w 0x135a492c1010f31 0x2164489488d911a 0x217c2578925102a 0x876442821d05d6) (w 0x23ea175c3511961 0x212c5a787cd0922 0x127a10ec4a3043a 0x12465c685f7069e)))))))) (q (q (q (q (q (q (q (w 0xb1416485551595 0xb2645d85790c0a 0x124416482d10fb5 0xb2610e84a31176) (w 0xc641f882070b9d 0x30243f8449f89ae 0x4043c54885983e 0x15e432c858b093e)) (q (w 0x22ec14f8b8d0c2a 0x2b7c2488885095e 0xb2610e82c90946 0x87224fc2250381) (w 0x128c16488fb0922 0x6140b2817e843b 0x124628c8a1c8593 0x872322c2d10c89))) (q (q (w 0x29aa442c4cb1126 0x26743c48101111a 0x84318866d0fb2 0x1f4c3e284cb043a) (w 0x42c5504885910a 0x224e5738a50911b 0x20042578021121d 0x19ec3188aeb1602)) (q (w 0x2cb245dc4cb043a 0x181432287db0162 0xa7c0ff46458946 0x3fc3b886450922) (w 0x1e3425188bb01f6 0x19ec58087fd095e 0x2214265821d0c62 0x287435687c683ff)))) (q (q (q (w 0x1345744491825e 0x2652322c0b70176 0xd7417946ad809e 0x6a60d484d691f7) (w 0x135426981031539 0x7fc010863114a2 0x244e57b886c921f 0x4ac2ea84eb12a5)) (q (w 0xecc57383af0a02 0x24b604b87728a03 0x1c8c26c856b07f1 0x134a322c6e10c8a) (w 0x243a391c4d5106e 0x8743368913032e 0x85450d48378996 0x26161ee8a98921f))) (q (q (w 0x135a41bc0f3106d 0x26ae41b898b98d2 0x181405882d11659 0x163447d49bb8946) (w 0x1e8c4dd80370f36 0x20dc4d580fb0202 0x19b4442854503fe 0x1eb201bc4cb043a)) (q (w 0x134c3c583ad0752 0x4043d185011376 0xdc1c383ab01f6 0x19b4442854503fe) (w 0x2a6a01bc4cb043a 0x13c53e80bd152e 0x1fc21c3c5450c8a 0x1814093812f156a))))) (q (q (q (q (w 0xeb41d485088a03 0xe1c280889309b2 0x1e8c414886d0202 0xdc25784ad0952) (w 0x87401086310cda 0x22142a281ff0996 0xe1e25781a8806f 0x135452884af01e5)) (q (w 0xe1c25780210c62 0x19b442f87990202 0x216440a84cb043a 0xeaa280c03703fe) (w 0x217c2578501124a 0x7fc265821d0cda 0x19ec10e4037806e 0x7bc2c941ff8996))) (q (q (w 0x1a0c37f45018cb2 0x102c1ff873c8c8b 0x193c06c808c87ff 0x143c2fa8c8712ba) (w 0x18142bc8555082e 0x1dc425180d9869e 0xdc0ff878d01fe 0x9520ffc8bb01f6)) (q (w 0xd6c5e847ad99a6 0x18c46348a50906f 0x65c1d584d70042 0x96c3c548859226) (w 0x25c14f8263017a 0x17d464380470c9e 0x2e14287837f024e 0x112c1ad834f0aaa)))) (q (q (q (w 0x19b42bc88850846 0xfc426a84710c0a 0xdc265821d09ae 0xa7c12d8c8e84c7) (w 0x321c52b80970162 0x2e1428781270bea 0x15e4251834f0aaa 0x12bc27986050c62)) (q (w 0x362131c03704c6 0x128c081876901f6 0x7fc13180370202 0x36633d8bf8806f) (w 0x1cca0ffc4a3183d 0x1a42131c6530cda 0x17aa399c09f0132 0x17aa442c78d0cf6))) (q (q (w 0x224e31888071602 0x201c3f880b100e1 0x22ee4d98b2280e3 0xd3c1bf48fb8c0a) (w 0x11c447d49258ab2 0x1e3c1dc49ab89aa 0x6a41d584d509ae 0x8431889ab0f46)) (q (w 0x112429243b98f3a 0xac41dc49ab8bb6 0x954011836c8563 0x128c47d436d84ae) (w 0xd84185836c8773 0x1e8c28c845111fe 0x3043c5879b0772 0xac644282b10042)))))) (q (q (q (q (q (w 0xac425788fb0f45 0xac601b84a30e3e 0x2ec212809f1921 0xd840cb844d016e) (w 0x27c574436d88a2 0x65c22680b70846 0x224a442c3ab09aa 0x135c26a83ab0f4a)) (q (w 0x18c401081971226 0x4c19d426384c6 0xa5426386010f4b 0x198c515859f0382) (w 0x13c447b82d712be 0x2c8c60f8823053e 0x304302866d16ba 0xa5630886230562))) (q (q (w 0x11441f9803f1109 0xdb626b836d0176 0x98c26a84710529 0x6401f8cd4852b) (w 0x2ec05b844d08a2 0x4dc35344f1832e 0x265434746a7932a 0xdc0b8836c9047)) (q (w 0xdb631882b11226 0xa541b6802109e1 0xb6c2c9436d8562 0x1d7451e88ed18fa) (w 0xa54433838707ba 0x13541d5836d10c2 0x18c4131819709ae 0x30ea131c0c10042)))) (q (q (q (w 0xa5605b809f0132 0x14aa1b6cce904c5 0x176c22489ab1842 0x1b8c1c98757052a) (w 0x168403c8204852b 0x50c0b3821f05fe 0x296c2ad8adb10be 0x11c41d783b3031a)) (q (w 0x12bc253803709b2 0x33ca0a1c3a704c6 0x174085885f069e 0x1e1456d855b046a) (w 0xfc41fa83ad0752 0x21b441482950286 0x12bc060803706da 0xac413184a9095a))) (q (q (w 0x98c25784a70db2 0x50c66e88668287 0x30413184a7095e 0x2adc33d88828287) (w 0x1c7c0a1418d858a 0x15644834143806e 0x9f416588ea84c7 0x3ec4de429581f6)) (q (w 0x261c057874c86db 0xa543b884a306da 0x3fc08080fb006e 0x31f20a1c2b10286) (w 0xfc452885d10b16 0x244c26b84d50756 0x143a14ac4af0352 0x147449142b1990e))))) (q (q (q (q (w 0x1ff21b6c42318fa 0xa521d4c7ff0a7e 0x1c6407d84af032e 0x8cc33d8b7f138a) (w 0x8431883a904fa 0x65e0a1853d006e 0xba413b88df1611 0x31f214ac27d0cf6)) (q (w 0x29421eec4230dda 0x6a41fac4d50756 0x26f44ae41a9895e 0x3ec07f87710946) (w 0x201c25783dd0352 0x20043ff878d03fe 0x17d42fe82950fe6 0xd3c354850f0bde))) (q (q (w 0x8431881970af2 0x50c29e80370c0a 0x6341678806832f 0xafc0a1853d0182) (w 0x26120c6c037032e 0x23b463e83dd05b6 0x2f5c53583ab0352 0x1c64257838715ee)) (q (w 0x40401086310772 0x6360c6814307d6 0x321c32780971485 0x128c0cbc5f50c0a) (w 0xa5619e850e8353 0x14f4302834f0f4e 0xdc0c685790286 0x11b431041438182)))) (q (q (q (w 0xdc38f8142831b 0x50e09381a8806f 0x1e620cbc127032d 0x6a633c878903fa) (w 0x22f20fec67915bd 0x12545d384a71742 0x6a60d4878a857f 0x1a3416d858f0cb5)) (q (w 0x2af452b874b0c2a 0x124414f82a1054e 0x58427c89cb0762 0x18c4275812f15e2) (w 0xee601b884f0042 0x15545c281430a1d 0xee44258579069e 0x69c3e686050fca))) (q (q (w 0x50e01b821d1a12 0x15e41a785550561 0x3ec05d41a78c0a 0x1e5c05881a71376) (w 0x69c4dd421d806e 0x1443bc80b10216 0xdc3cb87cd043a 0x21343b581430946)) (q (w 0x2c3c2e24143806e 0x87608a87c2834f 0x15e41a785551751 0x19e415f81a88563) (w 0x125430288a68353 0x2e3c62b43b988a6 0xdac56f81a889e3 0x19e422984130562))))))) (q (q (q (q (q (q (w 0x181455a41438286 0xac62ee88508353 0x2ff227cc42912e5 0x4543dd459381f6) (w 0x34242f587fa8b8b 0xdc3cb45eb806e 0x104c53c84f08db3 0x19e424a83b908a6)) (q (w 0x102400943b98db2 0x33ec1bf44f187fa 0x106c21484f10db3 0xd44057844506a2) (w 0x18143b3855b00b6 0xafa3aec4a3006e 0xee40a1875d0cf2 0xafe1b084508287))) (q (q (w 0xee61f283e901f1 0x1de2173c2e71311 0x6a40858127121e 0x1f343cb80c11376) (w 0x6a62f580370286 0x1c7c1f4c0c10285 0x63406041a98352 0xdc0d4853d169e)) (q (w 0x3ec26f40378286 0xfa40fe8036831b 0x9ec3098cde806f 0x132433541a982d6) (w 0x152c302889c83fb 0xde01b814309de 0x2be429983df0381 0x331c2fa86290c56)))) (q (q (q (w 0xbc433a8597160a 0xfa613d81988287 0x20022f5c47b0c7d 0x269a38fc7eb16f6) (w 0x19fc5f7475d8206 0x220e2b78b7a8f4f 0x221625f848709bd 0x2dbc1e785db0895)) (q (w 0x227611781c09127 0x27622b4c67f0ad1 0x1fe2453c5ed0be6 0x341a45ec7f7006e) (w 0x44c5e648df8912 0x1f8401087e291d7 0x23fe25e8b1691f7 0x1eac05186fd0f95))) (q (q (w 0x15bc010883f0f2a 0x192c30188cb11f6 0x18942c084890596 0x243e33e87d50236) (w 0x37c1b5892d0f91 0x20c423580c10f56 0x180c48788df105a 0x1604325856f11f6)) (q (w 0x232c16587d50236 0x11ae33e86250912 0x4bc3df856f0fa9 0x9e413744899066) (w 0xdc3f045818f56 0x232e2bc87d48c97 0x1eac3e484891061 0x232c2c0864b0182))))) (q (q (q (q (w 0x122608a80370cfa 0x53417485910645 0x9e456e82c50cfa 0x19f413c89c1058b) (w 0xb8c30281b08b03 0x1f8c3e5883f0a8a 0x1604416867d092a 0x122441641b18912)) (q (w 0x164633e88d885c7 0x2eb42fa85f7034d 0xd5c36d85850c8e 0x180c17184950b22) (w 0x11ac33e85810362 0x196a0d3c02f0912 0x2b4c3f141b19006 0xb8e01080970146))) (q (q (w 0x271c13785930eed 0x1f2c33e8279058a 0x843ca82e3005e 0xb8c05b426f834e) (w 0xb160d380210f2a 0x7543bb80510171 0x161c174849d0596 0x1f2c37e883f0c06)) (q (w 0x15bc16280fb0fc6 0x1e54171826f0faa 0x19f40d3802f0042 0x1b6c0108c3c805f) (w 0x75624784f8834f 0x6605d8019016d 0x9be15582a31901 0xb165dc8ac90d99)))) (q (q (q (w 0xb8e1a78555106d 0x11ae20b822f0121 0x190a244c2ad0b49 0x160614f84f98ade) (w 0xeac2c2c4750725 0x185c58a84af14d6 0x1b4c36486f305ca 0xfc29545878202)) (q (w 0x1fe22c8c0bb007a 0x4542b44593800e 0x176444185128ad3 0xaa412d8257024e) (w 0xe541db8c8a8b4b 0x8401b882e876f 0x1f8c01b88fa8c8f 0x272c0e4817e8c97))) (q (q (w 0xecc652412b8256 0x188c33689e48cfb 0x1f561e988c08f57 0x10ca441c09d1159) (w 0x124c49f48ad8842 0x149c5b385249197 0x237e23d896491b3 0x24ca47dc48709c1)) (q (w 0x72c240490f8ade 0x24b639680a31227 0x256249fc03d0171 0x284347495d853e) (w 0x11c4595495f8136 0x9145bc49658c1a 0x18ac1f68c48930b 0x165c2a885f50c52)))))) (q (q (q (q (q (w 0x2e6a1f6c67317aa 0x26434349878c1a 0x13ac42883148d0f 0x5e40e28cea862b) (w 0xc64189828f1056 0x13ac001800f062a 0x5d42ca89b8801f 0x185c3af86b30272)) (q (w 0xc51986d30d1a 0x21445b141758516 0x18d4281417989d6 0x2fcc0bc8a3302ea) (w 0x30b4230800f0516 0x2dc04c80930bc2 0x2872007c4eb0176 0x4040384175932e))) (q (q (w 0x3941ab866880e3 0x3ec24b80b1087e 0xd3c5ef87b08517 0xd5e08a8b80851f) (w 0x4a230c48f14b5 0x239a31ac4a1091e 0x19a642f88670e32 0x14ac17981ed0471)) (q (w 0x72418c41ed89d6 0x293c41d4239839e 0x205e27788168f63 0x296c124862d0195) (w 0x2be41ba857b0382 0xba427786130906 0xe40a4814f0a62 0x32e29e86090eb6)))) (q (q (q (w 0x5ac1198ca10eb5 0x32c5aa871904fa 0x294c53a40cb8a7a 0x262605d80510f0a) (w 0x2154043856b0f09 0x39406d849701de 0x5540e8898901f6 0x8ac10241558fb2)) (q (w 0x15ac0b685a70f0a 0x3bc42a8a5b0382 0x125c250848f018a 0xba408680e501b6) (w 0x53c0a0815482db 0x3140f181c1029f 0xd434780db0da2 0x20a443680170062))) (q (q (w 0x8f411f80b701f6 0xfc023825b055a 0x21c412c85df089e 0x1fc405c8127006e) (w 0x556183875b1092 0x53e018802b029d 0x5b60b68b1110cd 0x5b43ec827d0e71)) (q (w 0x7040f186cd0d12 0x21415682a5029e 0x39406d8471018a 0x27c3ad8031021a) (w 0x32c0aa80970132 0x21c4093882910da 0x1fc41838849006e 0x2141b08a5e8197))))) (q (q (q (q (w 0x9f451188670cd2 0x8fc11d825b0292 0x18f20a7c12704aa 0x1a440aac0850f6e) (w 0xf4c0a787d916ae 0x177c11f8519089e 0x49c41482550bb2 0x1fc4424803710e2)) (q (w 0x32c0eb82e9053e 0x53e00b883b0f62 0x2be411f8c3b10cd 0xadc22783d302aa) (w 0x17642ef8519190e 0x14f4042825508e2 0x5c01c8035029e 0xdc43881271052))) (q (q (w 0x32c14f87f11092 0x32e3ad883b0f62 0xa2a0a7c82709a9 0x125c22989f303ae) (w 0x5b60a2875a82ab 0x23f410b42058fe2 0x1b44364868f0dae 0x8ae18c831303ce)) (q (w 0x113c1e984591815 0x8ac11dc1010a32 0x8f412d8085013e 0x1f6410282a9047e) (w 0x21c4093882910da 0x177c4038849006e 0x15141548490840b 0x7ac1468cc28b4f)))) (q (q (q (w 0x5fc1888a7d068a 0x1a3412086828cd3 0xa2a120c3450dfe 0x23dc42a828b88a6) (w 0x55c55880bd03ae 0x5c001804f004a 0x5c4414886d0482 0x49c424883b16ae)) (q (w 0x1fc42ef80cb100e 0x13cc43686690412 0x2d5c2d385dd0a0a 0x32c40385df0a8a) (w 0x212441d803710e2 0x1c1c53d4157824e 0x19a61878b190176 0x57c110870b1695))) (q (q (w 0xd1412082830dfe 0xa8c334817f14fa 0x14145ab85a702ae 0x15cc2b882050a8a) (w 0x21c4093882910da 0x201c424883b006e 0x55e2ef85dd0196 0xaa442a828b0fe1)) (q (w 0xc441e08317053e 0x9060f58692840b 0x21b40bf8205051a 0x120a141c171024e) (w 0x5c43048531069e 0x1fc40a8875a8517 0x15d43a5868d047a 0xa360ab885f10da))))))))) (q (q (q (q (q (q (q (q (w 0x105c2aa8837089d 0xecc31f830f069e 0x8541048785051a 0x212401b88710506) (w 0x177c2ec80cb100e 0x15bc0ab885f0516 0x1e1c42a428d9076 0x8e40c28101008e)) (q (w 0x49c145828d041e 0x15bc06588071076 0x8ea146c15710be 0x79c349423b8bbe) (w 0x8ec11c83190626 0xaa411e80850766 0xa343ec81470fe2 0x49c436815710be))) (q (q (w 0x212441d803710e2 0x1b2a0abc0cb100e 0x82418786cd00fa 0x15ec4c38a5a80fb) (w 0xa2c1a7823b86ea 0x14c45aa861309de 0x30cc3ec807d0506 0xa8c3f8860d0162)) (q (w 0x2dec238829f0556 0x17640ab8c6b0c7a 0x20ec01b887110da 0x1f606588071092) (w 0x184c277850d0475 0x55e3ec85310516 0x27cc0f5858710a9 0x5340ab817f040a)))) (q (q (q (w 0xa8c155882910da 0xa7c0588c330fb2 0x49c60287f10c1a 0x1a3211dc03710e2) (w 0xd1410286ff03d6 0x29f4573817f0a12 0x11c411d885f16aa 0xa8c155886d0c76)) (q (w 0xa7c0588c330fb2 0x1f460287f10c1a 0x201c01b8871024e 0x8ee41d88490196) (w 0xa0e42f8b550a05 0x21b40bf82410409 0x1182120c7d9024e 0x184c27783750af6))) (q (q (w 0x904298828b02ae 0x1f6411d85d50506 0xaac15180b11866 0x30143f8860d053e) (w 0xdc438812700fa 0x20ec42480cb100e 0x49c493828282af 0x40442a80b102da)) (q (w 0x190c18c85d508e2 0x30143f881570c7a 0xdc438812700fa 0x212406588071076) (w 0x4040aa885482af 0x1e14085846a82ab 0x2d540c2804700a2 0x49c3ec814d03b2))))) (q (q (q (q (w 0x8ee24b89f283b3 0x9063ec828b16a9 0xc6442a82a30b0d 0x21b40aa823b0472) (w 0x9040bf81eb1052 0x49c3ec82050ade 0x76401b887102da 0x55c058884902da)) (q (w 0x49c03e8c050fe2 0x201c41d803710e2 0xfe20abc8490196 0x76626c84d5079e) (w 0x109422782e31639 0x13402780b7154e 0x1e1420b80bb008e 0x30144148171042a))) (q (q (w 0x55c103812700fa 0x212441d803710e2 0x1f620abc0cb100e 0x30143f8815702da) (w 0xdc438812700fa 0x212406588071076 0x1744d489ae82af 0x9140aa841504f6)) (q (w 0x40442a80fb0162 0x1fc40ab80fd0f0a 0x21c4093807d180a 0x21240658807006e) (w 0xd74225407d9076 0x37416a80e48197 0x1f603e87a281bb 0x96c2d284fd10bd)))) (q (q (q (w 0x1c466853d067e 0x11020aac2a90146 0x125c2ae4157891e 0x71c0e2825a82db) (w 0x8163398ad8838f 0x8ee23d8a3109b1 0x340a120c5831115 0x24e2141c401081a)) (q (w 0x2eea145c58b0826 0x192c3f788a1094e 0x1c3f088cb0516 0x1fa432587c10a86) (w 0x150c00387e108a6 0x32d2145c7e90f82 0x192c3f788a1094e 0x17242c580070fc2))) (q (q (w 0x138a146c7c10a86 0x15ec49984710406 0xa2c209828d0ade 0x192c3f787e9022a) (w 0xb5c49083268517 0x15bc2c586171152 0x192c3f785d30ba2 0x454209828b0466)) (q (w 0x166c4a5428b8cfe 0x112a146c2b7058e 0x2e42163c8a113c2 0x15ec24142d58812) (w 0x110607f80bc881b 0x11863f180070fc1 0x250a131c14904c5 0x224227ec7e508e2)))))) (q (q (q (q (q (w 0x1f9427e878b01fe 0x13f4245828289fb 0x14163088a8a89fb 0x120a286c67517a9) (w 0x94506455d8afa 0x169e2188433004b 0x2fc2334c10d0fb5 0x1bc1e44683882a)) (q (w 0x2fd239cc34d0e17 0x19723c3c4170ab6 0x63c45045018a02 0x21ec44482850c76) (w 0x13f4270418f8c2e 0x19d42d544e189ca 0x63a27ec5cd0ba6 0x12a42d347b18202))) (q (q (w 0x187c39b45a7883a 0x1e4239bc617034a 0x124c6814827815e 0x1ec63d884d49053) (w 0x187c46082ab05b9 0x185c32e88a103de 0x232a445c7170df2 0x123c4b848918cfe)) (q (w 0x2b54046889c9197 0xadc190489d80c6 0x250e04682b69243 0x444413806b01d2) (w 0x2dc0dc80ba92e3 0x23164628b068373 0x3152414c4871051 0x26262758ac30b22)))) (q (q (q (w 0x2452343c09f0d0d 0x265e2e886610c56 0x1921e6c3cd1125 0x2472032c29303a6) (w 0xd12149c5e70bc6 0xdc4044893803a 0x2bfc3aa491d904a 0x26a62a584ef134f)) (q (w 0x9ec3a380e30ec1 0x26ae297876681c7 0x13bc57f87610eb6 0x704514842a9377) (w 0x91430988e51232 0x13bc04582f90c16 0x22c57f80e28117 0x26ec4d3808b89de))) (q (q (w 0x2bfc19c40e389de 0x10ae27786130a66 0x129c47549198b2e 0x24cc32c805f08e2) (w 0x16b42d780e306fe 0x1d5428786170ade 0x188419c83370eb6 0x10ac2c5860b09de)) (q (w 0x13bc57f89190116 0x38e3058b9c8117 0x26a41bd84531355 0x1d8428785790b5e) (w 0xd3c3a1807d0672 0x10ac2c5859715fe 0x182c277808b085a 0x10ae056803a8117))))) (q (q (q (q (w 0x1a4a045c54b0115 0x843ca46598412 0x843e548eb8f26 0x30bc1e449198f92) (w 0xe4c32482388793 0xc42324c78f1182 0xf6432e49a78392 0x15d43a586e10cb6)) (q (w 0x1bc41548617134e 0x3d423f84770f3a 0x116448649a78552 0x197432d81e907b2) (w 0xecc3188a6f0622 0xaa4444861716f6 0x121c249873c8cbb 0x18241a7855c9353))) (q (q (w 0x26ae1a48c168abb 0x190c0f383ad1181 0x2ee456483190626 0x62e142818a9377) (w 0x242a4e0ca8f0d11 0x222431e87210766 0x185c31f84590c2e 0x242e454887b07b2)) (q (w 0x11ce2fa862b08e5 0x21be2bc855510dd 0x24ea4e2c1191675 0x7de1028bd503ee) (w 0xbb24e3c609177d 0x273c33542ed84fa 0x18f24e7c6150baa 0x274615583110392)))) (q (q (q (w 0x275643d81ef1141 0x17fa4ebc0c501f1 0x19d445f45ff8ce2 0x266e262899a917f) (w 0x23fa058c0b1104d 0x155416a48278c52 0x23fe2f28b2685ab 0x50a465c4291195)) (q (w 0x157c0c541438c22 0x14ee2b0853a8317 0x4aa1dbc3bf076d 0x26417e412b8a82) (w 0xb1653b82c485fb 0x222a1dfc53f0b21 0x29dc4dd454195ee 0x222e29f89888b23))) (q (q (w 0x2626432853f10b9 0x31124ddc4130409 0x10cc1d780b90caa 0x283232ac8cd083a) (w 0x195443e800307a6 0x28c3f74655988a 0xe7c2d249dd8f42 0x1c29e80a3073f)) (q (w 0x1c29e839e93c3 0x2142b78c0e873f 0xaa419f842f0f5e 0x14f467a8816885f) (w 0xf243504817800e 0x8b444d43c98af6 0x17a446a818893cb 0x11c428783c90bca))))))) (q (q (q (q (q (q (w 0x27744668433067e 0x104c003853d083a 0xa74277861306ea 0x19522f4c0210116) (w 0x27744668433075e 0x84434841d0f42 0xadc06482e691ab 0x13cc46a40c98c5a)) (q (w 0x15ec0c484570116 0x17a430983750042 0x29dc01242e789de 0x3112012c4310866) (w 0x1e7c506800116ee 0x157c38f45e98c2e 0x5f402586488e3f 0x269c07a8b1905b6))) (q (q (w 0x1412782510f1a 0xe4c26580a3047a 0x32ac020424f8e2e 0x93c3ed86cf1966) (w 0x23342a385e10126 0x17a43a484ed0eae 0x1b9438d86e30e2e 0x1e9c618871f0dc2)) (q (w 0x12cc25a802508e2 0x185c3cf82c7094e 0x184c40b815d05ce 0x1c29e841d0116) (w 0x13bc28d84f30826 0x9423887a6849f 0x94620e84a70966 0xb1e2cc836719ad)))) (q (q (q (w 0x1a6a173c34b0819 0x2332206c48b097e 0xe0018093141a 0xa1e38e82870e41) (w 0x1d5c2f080030d9e 0x1b94371871709da 0x2dac52245478e36 0xe2423b8a8719da)) (q (w 0xce46604389883a 0x14f41638a5b0026 0xb1e12784ef000e 0xb9c305849b0791) (w 0xa7420982c70696 0x19cc31488ae853b 0x201c0aa87a2858f 0x1fc401088710cfe))) (q (q (w 0x22c127829d058e 0x704566889a8bd3 0x1e8c0aa88070192 0x8443884130bd2) (w 0x1c29e84ef15f2 0x93c14e82c70fe2 0x32e427140c98116 0x1f0a127c31701f6)) (q (w 0x93c14ec7ff0a86 0x8a40e88513067e 0xbec2be8baf040e 0x18a425e866505ae) (w 0x93e3398611104e 0x31122f4c4130a7a 0x1e2c052809d114a 0x23343cf8097186a))))) (q (q (q (q (w 0x115c3d1879d0c2e 0x3242f487a1067e 0x2760038021083a 0xd6c1bf805b0741) (w 0x104c29e809d188a 0x1c2a18789000e 0x90a04ec0c90f36 0x17844f08003050e)) (q (w 0x94427687570ffe 0xe4c38d86e30e2e 0x185c3cf8cd9089a 0x1074430881910ce) (w 0x115c06484f30826 0x9bc6254243813a 0x163c2b086e1137e 0x1fac4ae8a6e850f))) (q (q (w 0xa1c2d945e98fa6 0x25f428942878e2e 0x322a2d9c147186a 0x16cc3b78235137a) (w 0x1d040a887288c93 0x8e407d86490f82 0xaac10980f50ade 0x844f085e9050e)) (q (w 0x1c2a184f30a7a 0x107466c86170f3e 0xa7c2b780f48bd3 0x10d22d9c9590b66) (w 0x16cc3ed80a30caa 0x30c42f488010f86 0x324209853d04a2 0x1c1218543073a)))) (q (q (q (w 0x185c3cf8cd9013a 0x192620e84f308ae 0x192434dc6ed1141 0x90e121841d000e) (w 0x10cc21a847f0ca9 0x5543f88c35012e 0x21f425387a7100e 0x13cc209841d0916)) (q (w 0x1c298809d08ae 0x276121886d0192 0x1d5402d835306fd 0x21942a187d706d2) (w 0x1c29e8021013a 0x93c1ce80c90826 0x104c003853d083a 0x1aa4160409d8192))) (q (q (w 0x265c2ce81890696 0xbec09042438c22 0x24540c981870243 0xd2c35082d50d52) (w 0x184412184c10312 0xf720c3c4130ce6 0x30d44ee42438966 0x12d4065424f812e)) (q (w 0x21c4121824f0ace 0x14f420e84cb030e 0x1f5c4128869013a 0x1c06488650a86) (w 0x8d444040cb8042 0x90e1558212830f 0x93e35c89e50ffd 0x5342ce86a100a5)))))) (q (q (q (q (q (w 0x27843f486b9126e 0x219c33984c5049e 0x104c003853d0f36 0x14e065809d0192) (w 0x8a40e886a10e79 0x15f449b8baf0b3a 0x150c29e86b90826 0xc644ae87f083a3)) (q (w 0x1e1440380fd02aa 0x27243c382070466 0x25a44ac424f8196 0x201a160c1550fe2) (w 0x4606582c10022 0x87c2d082d514b5 0x15f41148bae873b 0x441ce824e87bb))) (q (q (w 0x150c04e87d90f46 0x742008c00700a6 0x14c04e8011098a 0x9ec5ec4011800e) (w 0xb043f8821f02ce 0x1f643d1880702aa 0x150c00886730cfe 0x32c003853d00a6)) (q (w 0xaac109876e8023 0x43c2f48287030e 0x32420989e10fba 0x185c3cf8cd90ca6) (w 0x14f42d984f30712 0x107406580110d36 0x19544664053800e 0x1e7c02987db0146)))) (q (q (q (w 0x16cc38f84f30712 0x107406586170a7a 0x12029c011000e 0x1e343c5839f18e6) (w 0x3364618839300a6 0x1c7c27983890f3e 0x1074003853d0b66 0x1606580110c2e)) (q (w 0x1e6c3ff89e10fd1 0x14f420e85b3000a 0x32c00880c9000e 0x20644f08546800b) (w 0x13cc1c488610f36 0x107466c86170f3e 0x544031842a80a7 0x1db43a0835300b2))) (q (q (w 0xa1c3e082ab0426 0x1e243e987c513c2 0xa7402985430d36 0x33640648007000a) (w 0x441c486170f3e 0x16065841d09e6 0x336400282510899 0x107400886170f3e)) (q (w 0x1606584f30826 0x14003856906d5 0x2e419f87b28023 0xd6c003853d119a) (w 0x17452a4053988a 0x14f441b837f01fa 0x2ea04ec35b06d6 0x3260238377031a))))) (q (q (q (q (w 0x26f404883b70065 0x138c52a8673046a 0x104c29e80fb01fa 0x1bac1c9403386d6) (w 0x2ec01f83c5167e 0x11dc23f80c90066 0x27419f843108e2 0x129c02980a10136)) (q (w 0x311443e833107a6 0xea4209841d085a 0x8400289890022 0x13ec5224011800e) (w 0x1c23b8ced0712 0x1400883ea8067 0x15cc3c04011800e 0x29c048c65d16f6))) (q (q (w 0x1a9400480010c2e 0x1c5c5bb87a30f1a 0xf4c1f687a70e0a 0x104c622887d094e) (w 0x1e743c780110a36 0x143cc87df0066 0x2623880210f42 0xfb2048c6170121)) (q (w 0xfc622409d898a 0x7c4083808100ae 0x1e0454188a9062e 0x1e34155826f00c2) (w 0xd0c27d87a701ea 0x2438288cd0d32 0x185c0b8841308e2 0xe4c358869f0e2e)))) (q (q (q (w 0x1c941fb844d094e 0xcc3c7879d0dc6 0x336400287990fbe 0x1e84008809d0f46) (w 0x1c265841d0042 0x1e6404e87a3167a 0x1c20e80210f42 0x92004c011000a)) (q (w 0x15143eb4057967a 0x24463406190ba 0x24e2004c005000e 0x2c14102408191ea) (w 0x29e2068168813b 0xa34070829b064d 0xf1c1e181c10236 0x27242cd80a70b06))) (q (q (w 0x14f401082330ba6 0x440028413000e 0x46c1468a40814f 0xdba064c5d30b06) (w 0x3242c440cb83ba 0x174c00280210196 0x4420980070a7a 0x32633f8233021a)) (q (w 0x9443d384711679 0x33643cf844d094e 0x1c06480610c2e 0x14209841d0042) (w 0x2dec15186de8197 0x32ca070c61701ea 0x15d40e481cd1306 0x178400180e10c72)))))))) (q (q (q (q (q (q (w 0x1b8438b84ed0e96 0x15c3fe88590e0a 0xcc66c86170f3e 0x14a001c007083a) (w 0xce2070ccb30126 0x13a4072853300c6 0x1db407085e11766 0x32ac14f831701fa)) (q (w 0x1e0445487210b16 0x2443e08613080e 0x1b8c38b810f0eae 0xc2a287d30f86) (w 0x1e7c02b84711862 0x184019861719b2 0x1c29e841d0042 0x4428d80050826))) (q (q (w 0xa5a030c0cb0012 0x14f420e85e109d2 0x22a2083c617000e 0x2443c080e11956) (w 0xcc37187170eae 0x101c3ef841d19b2 0xb5c0d440918c2e 0x2442b0871f1152)) (q (w 0x24628d8617020e 0x1ee42f3827b0c81 0x1f6c070c6131036 0x14c1ad80970146) (w 0x14f46188091188a 0x240088413000e 0x1882048c0610196 0x14c04b89dd0462)))) (q (q (q (w 0x1c29e80210122 0x18400480110826 0x217440a800280a7 0x1401080cb00a6) (w 0xe00480110a36 0x17d449d81f50a69 0x13145ea40538c1e 0x165c339820500a6)) (q (w 0x4420980070a7a 0x201c33f80a680c3 0xbe40d487f102aa 0x1c0308b5510e2) (w 0x2400880050042 0x4fc1f440618006 0x32440381550fe2 0x2d54438822902d6))) (q (q (w 0x14003853d0042 0x18400180090022 0x165c33989368007 0x104c00880610006) (w 0xfba001c0070a7a 0x12cc28040058802 0x4663c875f0726 0x18630c84590c7d)) (q (w 0x20fc048c0211061 0x1fdc00187f8814f 0x41e20c8b4c8193 0x210401080371065) (w 0x5a61e98cce82ab 0x61e1e883cf1141 0x6363eb80370f91 0xb20e8c4bf11f5))))) (q (q (q (q (w 0x2f22016c37b077a 0x122c23741dd892e 0x16b433540c7818e 0x8c607f878283e3) (w 0x11aa033c05b00cd 0x27b4429424f80d2 0xf5405d42518006 0x12a4397841d1876)) (q (w 0x28404d887d095a 0x10744128869016e 0x622143c00310a6 0x167c1d283bb098e) (w 0x2a7c11b88bf056e 0x3fc3c1853d05ee 0x214c1438101100a 0x201433a80070006))) (q (q (w 0xc42982870202 0xa1c1288870850f 0x5240d042518f42 0x18a42638664850f) (w 0xa6e33a8ad8852f 0x211a14ec48f1201 0xcc641c82c184a2 0x9243168429138d)) (q (w 0x2be41ba81c10312 0xb9c2ae84ef0c26 0x2b6a1a1c3310c12 0x83c5a843538a7e) (w 0x77c1e3858886df 0x1384448820283bf 0x19fc230811508a6 0x2fcc07a42038a7a)))) (q (q (q (w 0x11d40c743778ae6 0x12bc4ea418f895e 0xa0c49b81f68713 0x19cc2cb82c70cce) (w 0x125c5e4828e83ef 0x1b84513428f88a6 0xe7e0808a6c873b 0x241a117c22f093d)) (q (w 0xede2fd8bdf0056 0x1d4c1c9857519d9 0xf1611c80f4877b 0xeac2c384750a82) (w 0xe2458a887b09aa 0x12bc30b81011582 0x24cc0c5863e878f 0x5a4228418b8c2e))) (q (q (w 0x1fbc1eac4af07a3 0x11d423e890d0182 0x14bc1c4887b0316 0x1f743f584af078e) (w 0x1fc406087ef0a36 0xfa633f85c48317 0x12d406083d10fdd 0xd4420d843c87a3)) (q (w 0xd6c3c8844f08a6 0x154400187e11036 0x4e41d7850687db 0x1adc2b880170c76) (w 0xb6c3668c810f22 0x101c3ee87eb05b2 0xa0c0b641398c2e 0x17d42fd810f018e)))))) (q (q (q (q (w 0x101c4a984a707da 0xc3f083d10fce 0x1fbc30b851b0fb6 0x176c22742838182) (w 0xd6c2c5865b0272 0xa0c2f3881b0a6a 0x146c3f3840712a6 0x5c41e886170c26)) (q (w 0x3043f7816b0aa2 0x13bc1f641398fb6 0xc3f081390c12 0xfa43f041398ad2) (w 0x2662141c7e50006 0x101c4a943ed80d2 0xa3c26f87e7094e 0x104c2298617021e))) (q (q (w 0x4e414187db0a9e 0x1f8406087ef0a36 0x125c3f283d10006 0x62c3f280030fc2) (w 0x4e63c587e30fe2 0x1e440a0805b12a1 0x1f8a0c5c16b036e 0x2384253835b08a2)) (q (w 0x62c2a98473160e 0x62e09c85970272 0x8840808a8f0371 0x19ac33984a70fca) (w 0x31242fa85fd13de 0xa042cb80070fba 0x15143c5854f060e 0x1f0430981390fc6)))) (q (q (q (w 0x7dc3f241b78316 0x2a3c2288101094e 0x128423580dc8373 0x1e44681806300b2) (w 0x2acc3b781d50216 0x11843ee8aa70162 0x1f8c2a28307000e 0x4e40c587c10c96)) (q (w 0x7de00b879081bb 0xd9c5b081b901ba 0x1e2c2a781b706b6 0x62c3f187c10272) (w 0x106c5c4866a81bb 0x153c0a1418b8bee 0x4e406e87db036f 0x19cc4108d0281bb))) (w 0xdcc597058e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15100207189),(2,8781663611061588770958),(3,6980034645),(4,123700897292312),(5,1153061707910340784),(7,17282053283485685419283165918626258963),(8,1010197459362812227416389943362),(9,119860593524869),(10,9664757776),(12,2147688453),(15,1148557009710751933),(16,16979255381),(18,309515236361441714717917298764),(19,3136216737647807332357),(22,70126110248360382821957830),(23,16980385985),(25,68725584355413),(27,16980287575),(32,69826370871355),(33,3910998008641085620268),(41,77078282337941882249027756),(43,2576175536411280860074305299005516),(48,68725852823612),(50,12819341489),(51,8560118009301302583429),(56,628937921492434662448989216793),(57,9408979022453115945148),(61,16040198287),(62,139649050722388),(63,9445602264933595562144),(64,77380550686333686760734917),(65,4612176961917619044372),(66,563000534983155748),(68,1013395138041413765),(69,15504023733),(70,936844940499099788),(72,1139536064278200407),(78,9408884439714115485889),(83,139103523471460),(88,14295408692),(96,139103724535895),(97,216060075130907),(99,1126023616800710866),(100,123709286776896),(101,1013416027553980501),(108,9335115478366401601705),(110,1040435979607646260),(112,8560329690578953773204),(113,1044961022799421613),(115,69825498636370),(116,1004423675800354956),(117,4612122914324849532953),(121,6308978775),(122,69827377856572),(123,557139514502124644365111459973),(131,8301823051074750234764),(132,68726724976693),(139,1153027619828400273),(143,436884902009765913),(144,9408947465916891103398),(145,56631627399206),(146,37782953708079374922121269),(149,463926289976598566),(150,238718270792957957),(156,139653480349748),(157,10773348923201055662084),(158,10773348927599370608644),(161,140203303690433),(167,8275485590898055752009130818682912),(170,16980426854),(171,9002997515050207035540),(176,463926292795170823),(177,1324083581899038726),(178,1324114368627269641),(180,69827377619015),(182,1013431976244936864),(185,30225949706237499448532996),(186,4612140932571314167849),(187,8412530502476195242009),(188,3837386693622905561120),(193,68726724984883),(195,69827377635407),(196,1135026966690889852),(197,77078097870489597529219142),(198,756672912958324776),(199,314474552821496189809985060916),(200,21104030009139818081447655068085469228),(203,626468994877572400713565511733),(209,137451705696443),(211,1139530566720929996),(212,127006345175209),(213,633894821650750266977071669417),(214,124809201172684),(215,1148545463832322223),(216,4685968447862754230310),(217,1806001728584532012),(219,17114652865),(220,631419546256508798768051028020),(222,38085074311360362433593388),(223,572010485164728400),(224,12483674284),(227,29140346839060),(229,8523571287),(232,9445746396066469290144),(234,17114554581),(236,12396648917279309037584),(238,123709555384453),(239,138554371768461),(240,9334899274795613192337),(246,2555846084784310768201623002365996),(248,77682892875752679025655998),(249,140199880671404),(251,12080021509),(253,604184865318429943426855182458),(254,9408965512754617770174),(255,140204712960213),(256,140204712976574),(257,1049462421188935732),(258,9408884439714115485872),(264,14610298719827592028177),(265,292766964148019217),(268,1139534415548506272),(270,1013402285940146216),(272,6308945939),(277,144290691023948328637542991201064695513092),(279,12483698833),(280,9297807599672186118169),(284,59927746158624),(285,563003285440143392),(288,1153049061714428077),(289,562985690569318417),(294,122106193731489567527477280),(295,95118494408840),(296,138546787311701),(303,307042075775556673538286297134),(305,1031448573777354885),(306,846777897163456660),(307,68725584339012),(311,21104029996757999467943174895263260718),(313,571992889958408224),(323,70126146975193350909526149),(325,574473699764948415592690016308),(326,633901471001080129458791751856),(328,572007736318550042),(329,140204176105638),(330,9003074085041038983300),(331,1153061708849963198),(333,9408884439712974512304),(334,1031444725486993556),(343,15101075637),(344,468430990323638319),(345,11678351515),(346,106115557138606),(347,12953559214),(348,936844940499099784),(350,8560329672983143260247),(351,56631157776391),(352,16912449621),(354,14610384306913283522592),(355,140203236532443),(356,88859885123836129285840932),(359,8560329674632410701911),(362,140752857964720),(367,174830805057599),(368,38085074315869460290175015),(369,8449568166833578835993),(371,134155922612429),(372,12953575596),(373,990909030104211589),(374,1107991623152033961),(377,495453140528439366),(380,1564844),(381,17114325164),(382,29139474259987),(394,31435871794158843229233184),(398,2804215876716876439558),(402,9445602263833815384224),(406,1081411),(408,16913170556),(411,1613956),(412,1630340),(413,1728644),(414,1859716),(417,1135034664950210684),(418,1459212463857246212),(419,1459221259950268420),(425,59380540940356),(427,1153045214162182337),(428,35736879570961),(431,32947139744644019507281964),(433,1468220762757849094),(434,1468229558850871302),(436,15436726471),(437,126459139391593),(438,4685945929314459148375),(439,562985690569449504),(442,135255434215631),(443,4686036001857030864941),(448,2150185501824687082370019671310342),(451,572010484829118496),(452,572025878663061551),(453,140754603188429),(456,1153061709319880876),(457,15053020595190753755202),(459,1679492),(460,68010121088617062100770900),(461,1695876),(462,262470492258846274375257702404),(463,4612122914325856264217),(464,1794180),(465,4612122903329531928601),(466,140754602934447),(468,1035953271506542656),(469,53332622811168),(474,490925348289396781),(475,574473397090852727759310225545),(476,932354537024651418),(477,1153052362061488304),(478,8275532635339926829490472726577196),(479,3800484196624749502471),(480,436884902143983641),(482,4686035980413802225696),(483,314474552821496187609552527385),(484,69219120677191388044361896),(486,468430991934496847),(490,572025878663061583),(491,38387453479846891496267846),(493,9445602264933595545769),(494,9445777926762022674601),(495,77380034150470326601253037),(496,32038895664264827327799312),(497,1153061706366836926),(500,123709823819969),(501,126459138875416),(502,936843840987472014),(506,2515281263461055152098503842873376),(509,1013430876934627488),(511,981899629007347752),(513,292763115857379348),(515,563017030409134125),(518,140752589643984),(531,2150158273189152981948456065581074),(535,574473393843658247406673633301),(543,990910679573102740),(544,436862909092601864),(545,1031443076219551892),(547,9261364524272049627284),(558,441403896880578610),(559,1148544910921973926),(560,116560312991796),(564,122106193731489567527501856),(566,117110136447109),(577,1099008066954502340),(580,562979093835259945),(584,257522056647699677509469937670),(594,1153027620096901289),(604,9335065933273747816608),(605,454899300049461268),(614,140200685936800),(616,7231862348606625349765),(632,14631444613),(634,139104999973045),(635,37782953708079925550268453),(636,130300517253180),(638,584377824726676274136057512110),(640,13503588686185123004494),(642,140202632290476),(646,1148555359436914881),(649,1062977070777794724),(652,6308945971),(655,544758907138607916221928480809),(656,9445881521099733975212),(660,140200686092337),(662,4058752127206894723113),(663,572025879535558743),(668,1148545463832068262),(669,4095636594410358423596),(672,314474552378742799696000467005),(686,127008962683053),(689,9335047913926496157736),(692,15101075625),(693,53329065615377),(694,15101075640),(698,1639370194458083372),(699,140204243140801),(704,130304812490844),(706,1010196854899879905402200621122),(708,1135037413527748780),(712,2535529008627506978150144409042976),(713,105560096284736),(714,1648386740299874350),(721,1148545463832297679),(722,70126147029208501911461908),(723,2150183035314890562401150941380684),(724,1148555360443424943),(725,1144045712428351662),(728,14905446628856040955950),(730,3837215523848763613189),(737,8707894634869595381927),(757,563017030140862524),(767,140204712779969),(783,69825297096763),(784,127558852354180),(791,1144052860663316666),(794,121510330744965),(795,110016861721360227189096492),(802,1463706163987136516),(803,139103254085719),(805,16980017204),(806,1153060608667254972),(808,382838957635182617),(812,311992928832496105195600969769),(814,38388006918186353922916405),(820,98966851551284),(830,269902968640626434002379194434),(833,1153061707440652433),(834,106115490054320),(835,14499438108649850052614),(836,1787965337157812228),(837,563003285574426644),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,4649056922773817245740),(842,8449491592453157101716),(845,38388006931717495716503634),(846,549493036112060435),(848,15369609380),(850,3252501),(851,31435797993665150559920133),(852,125907236135081),(853,3219739),(854,238713322386694149),(855,3318049),(858,3219749),(859,3252517),(860,140754602934444),(862,3350821),(864,3252519),(865,140202632290485),(867,9408947493957323702462),(868,1769972931565568044),(869,1787960941393371154),(870,1783483730447679532),(872,1819512527466643500),(873,1842030525603495980),(874,32038895664264827462058000),(876,8560226106684992053330),(877,119860593524822),(878,1112492474403037332),(880,14352044320389790793794),(881,14499618272979467206722),(883,1026875696326549525),(884,140204712902837),(887,69827377356839),(888,5704802357),(891,21103644601263457654040081686669410348),(893,1842007436194955310),(894,486444288650321940),(896,3219781),(897,3252549),(899,3318085),(901,8707854109071898083461),(902,572024227247915055),(903,3252551),(904,1044962118283944007),(905,3318087),(907,14942340130748496445506),(908,1144040764491153513),(909,14610298737421724516418),(911,864790092891242603),(913,101553347939368098071150657),(915,31435797845041965414162437),(917,3318097),(918,3318109),(920,1035953273654026336),(921,15089733919008555704326),(923,110016935620930912435929147),(924,1062970472298815621),(926,981897982156013608),(927,1081451),(928,11275370536),(929,127008962683044),(930,15301902436),(931,14228160596),(934,12885983296),(938,16912515196),(941,17046732926),(942,436884902009708561),(944,1081430),(945,15436120166),(946,1081368),(947,15033466976),(949,1035951070872674400),(953,3984965149811403989012),(960,14905541226988472623148),(963,140753461649553),(968,12080676916),(975,563017029469773901),(978,119860929085644),(979,1013431976714698945),(980,60480052568102),(981,140204712960188),(982,1000287590675154024491852832804),(983,563009333223759925),(984,314474552821496191459587948569),(986,140204712960181),(987,15053034108739421585474),(989,1153045214430666912),(990,756658068074594337),(991,59380540940324),(995,3837377668281373466665),(1002,2150170653798176453410861072367660),(1007,68726255427661),(1014,1031445275444158597),(1018,2150098844208105591415719610859524),(1025,554003234286264358),(1029,2150098844208105591415721020260358),(1031,9408974512256620175567),(1033,604183654732200676539210301577),(1038,1112516666678870180),(1039,563003284902903825),(1040,9445804950009323200717),(1041,1002751381052680664796064972806),(1043,1153061707440677057),(1044,8302030245798761365556),(1045,17282012711237326575327518455906025508),(1058,3837377684775725506565),(1064,468430992672546863),(1069,9445881513400602067119),(1073,122105418783588687511167017),(1077,436884902143926289),(1079,139103590695076),(1081,463924093772251215),(1082,46732801212441),(1083,101167217877125),(1084,846777897163497605),(1085,69827377741886),(1086,6308946005),(1087,140750441848992),(1089,14647097636781151133702),(1090,8302021240249244057760),(1091,3837386691973973352455),(1092,69827377725500),(1093,144296839433610434885571216589253932892164),(1094,936845490791784488),(1095,1067469668241670228),(1096,8302007727800557510816),(1097,1459212463857246217),(1098,572010484829167686),(1099,311992929939422362203222278210),(1100,1153061707843354796),(1102,7674683292164526555269),(1103,101709120864280),(1104,69827377872990),(1105,7268503610982702424105),(1106,262474421489161483201370275844),(1107,135802438254779),(1108,69827377872958),(1109,9445881522748867313852),(1110,50583239294995),(1112,67623992074276),(1113,1153051262079860905),(1114,7674777876553801015432),(1115,990910679573176468),(1116,797194311400980488),(1117,140204713083100),(1118,139101106503744),(1119,17114456257),(1120,262470492037476332793191841836),(1121,1035953270701236276),(1122,1148555358832640172),(1123,125355600715800),(1124,9445872513898734330044),(1125,137453853434069),(1126,47834460618772),(1127,9445746396616023343249),(1128,140754468692149),(1129,563000534983155732),(1131,122602056712224),(1132,98531513050719486512644174),(1133,1153060607593390268),(1134,140754468577468),(1135,563009333559468052),(1137,139100570427540),(1138,127005942497455),(1139,468430992873914404),(1140,9445881489759759892649),(1141,16980279320),(1142,69825498669118),(1143,46733808001044),(1144,1153060609606820021),(1145,1144045712428294318),(1147,436884902144081945),(1148,1044962119962140808),(1150,17593863905287),(1151,9261292448533922095272),(1152,1031445275242807444),(1153,118761551667348),(1154,574469467454236214166309511188),(1155,1044961022799683748),(1156,2515276312909971341079932716826660),(1157,314474552821518694062750154812),(1158,274854729019115366590001463342),(1159,130300651741276),(1160,743151116342337574),(1161,105181232211864157782966348),(1162,12483698857),(1163,32989308690452),(1164,139102449369128),(1165,130300517498940),(1166,68175560081475),(1167,554002134774620196),(1168,7121298997547969659040),(1169,572010484829143110),(1170,8449568166842102784136),(1171,1031448024491663508),(1172,16980091054),(1173,9224471042172615540923),(1174,8214690355266556165292223898001429),(1175,3837377660034230853670),(1176,139100570427525),(1177,69827377856604),(1178,140750441873568),(1179,1153052362061512877),(1180,77380550686333686760734924),(1181,140204578291884),(1182,562985691106377760),(1183,21442154627079),(1184,140750441873584),(1185,7674714833305843409036),(1186,130300517498972),(1187,67626139820052),(1188,414377898519330836),(1189,77380550686333686760472748),(1190,103912238432348),(1191,22542136057873),(1193,38387896237737305700835372),(1194,1071984268622536753),(1195,563017029805252677),(1196,125906699329705),(1197,22541666254855),(1199,14942245541958624911366),(1200,4612100396326712680473),(1201,563000535318700052),(1202,959382182505652317),(1203,563007134804615245),(1204,12685058222),(1205,864795044452089920),(1206,68725651431484),(1207,563003285440069692),(1208,4523522099614582735218897941831732),(1209,140202498285778),(1210,936845489248239752),(1211,9002839869819446468756),(1212,382835108740366361),(1213,722987208486467894123423760388),(1215,69825297104947),(1216,262473513614020486333089488900),(1218,9408965511654300860597),(1219,8117553797861740028052),(1220,1135033565236396137),(1221,436900846740561952),(1222,9445881522749001547966),(1223,8560320698775009263749),(1224,140203236368577),(1225,12147925016),(1226,238708374114467845),(1229,140202699489376),(1230,1144006670839177256),(1231,1148553160883421371),(1232,1040437078246555688),(1233,436900846270357521),(1234,990912327162527892),(1236,8302030245798761267240),(1237,1044953875101622408),(1238,15503843494),(1239,959367887847833774),(1240,74357424277872794473447592),(1241,17114833085),(1242,8117414164280642797713),(1243,140754603163873),(1244,495453140528439334),(1245,1148545463832289456),(1246,96218610139281),(1247,314470321470415540720478142508),(1248,119988322751634853836505092),(1249,9445872500154570481824),(1250,1148541614937571473),(1253,486445391383175204),(1254,9003033546046249164948),(1255,631423777164660360175984369734),(1256,563017027993190445),(1257,121504558719036),(1258,69827377741871),(1259,999903583431557262),(1260,1126004373065261234),(1261,7674633752568625463432),(1263,846777897163235461),(1265,990895284665188500),(1267,722988418740655753939327975428),(1268,8117414164831204016276),(1269,563007134804353069),(1270,69825498636373),(1272,8449437547608159715461),(1274,9445881522745175900341),(1275,1153052360450637933),(1276,2576168108166656024956687278940204),(1277,8301827554674377588872),(1278,8117414159882596286597),(1279,574473699137772625689243287697),(1280,1148553160883183793),(1282,557139516457641665558668968084),(1284,9445881518900173586611),(1286,32040223973969267557703684),(1288,436895897461628953),(1289,135802303979653),(1290,140204712566957),(1291,68723436593188),(1293,3837138962656105013265),(1294,454896551270432809),(1301,9445881522749001294014),(1302,4612172464368527310884),(1303,382843355748802580),(1304,68725181653069),(1306,126459138875433),(1308,140199880695953),(1309,1144020420103487504),(1311,436871705521192977),(1315,53332421550148),(1316,572010485097603104),(1317,932341890627543180),(1319,14295769269),(1321,10805051408),(1324,981897982156210240),(1325,1144034165945630846),(1326,936845490254913669),(1329,1148524020469465248),(1330,106115020226720),(1331,8043699247229109936261),(1332,1148557008771539137),(1333,4685909894469454929945),(1334,563003285440167968),(1335,16912310332),(1339,8389484636),(1342,3837377657284981891077),(1343,68725651243067),(1344,572024229798355023),(1345,69827176046639),(1346,140204713025767),(1348,81915763957768),(1349,1148553159809441964),(1350,1098981675319459988),(1351,22542136057863),(1352,1153061705292939440),(1353,140200686092464),(1358,32039854998555396720312336),(1359,1153027620231151761),(1361,3099395315889445421062),(1362,436900846203306001),(1363,25389877416323669033009156),(1364,1099008066820260036),(1365,1071983716719779985),(1368,32038858743756181790359570),(1369,292756517445337105),(1372,9408843893572164190248),(1373,1044958823105216708),(1375,68725651152941),(1376,572025876515348512),(1378,139103590686901),(1379,382828510462550021),(1380,68725651284027),(1382,12953534641),(1383,3837386691975785865248),(1384,1837514832556367876),(1386,7674638256168252850309),(1387,1040455223477846212),(1389,486445941273698372),(1391,140754468642997),(1392,184724061036560),(1395,468429892825489444),(1398,139103590686896),(1400,463926291520200745),(1401,571992890025566240),(1404,127558852821167),(1405,69825297129531),(1407,1044961022799421573),(1409,626471413061253009550160543838),(1410,140203236270257),(1411,1148555359906676908),(1413,269902968788186869195566759980),(1414,126455112343576),(1416,3837386660635610390535),(1417,1044943978355630216),(1418,572024229395554336),(1419,1153061709118423233),(1420,14905446628855839596585),(1421,1613989),(1423,468396903785209861),(1425,1148557009576755388),(1426,1148555359436914878),(1433,125356137914468),(1434,563003286044188704),(1435,1153060608197533870),(1436,113809185407112),(1440,633902378211985201893505482950),(1441,119688342092277903713206338),(1442,1108013067185807526),(1443,5922721126019523290836145675747332),(1447,1026943871617933408),(1449,1062977070777933988),(1451,3837314625581896466439),(1453,8117490733720645304465),(1456,5839044627),(1460,4021840609817492029444),(1463,468430992672694351),(1464,990909030104359093),(1466,1148553160413692102),(1467,32040297760945562395926534),(1469,563017030878896181),(1472,1153045214162182304),(1473,15436865735),(1474,139103590449316),(1478,1153060609606852828),(1481,139100973138107),(1484,7674638263316085088392),(1487,1153049061848645807),(1493,126455716839591),(1495,1153051262550024368),(1496,1031425481885761669),(1498,122610311659660),(1499,563003285842878496),(1500,563000535318634528),(1502,15101239489),(1504,32040297616812779986280454),(1505,68725986992195),(1506,53330676228116),(1507,1153061707239112879),(1513,55529833930793),(1515,69825498636355),(1517,712771),(1518,1153061707440578750),(1520,17114833121),(1522,140754602811582),(1526,17114833125),(1528,9445881507353825247377),(1531,1153045214564941984),(1537,1013431976714764496),(1538,562985691106394148),(1539,923334691372802184),(1543,1062977070777794597),(1545,563003285440184388),(1548,1044958823105200264),(1553,140204511707358),(1554,140202833838225),(1556,9335178535360133562461),(1557,1031425481885646996),(1558,7181320242),(1559,98967322140813),(1560,67),(1561,1098981675319500948),(1562,125906229469332),(1564,140203236311206),(1565,123616465476733269268643844),(1566,981901280825409620),(1569,1040435979876712614),(1570,5839167558),(1571,8818588628805050040516),(1574,549493036447842323),(1575,88859885128367218314510342),(1576,127008962560169),(1579,119860593524760),(1580,16912310364),(1581,563017029805056045),(1582,563000534513369133),(1587,604179122219675351011686326332),(1591,10773348927599706152964),(1592,981897982155816976),(1594,1153045214564819104),(1595,292763115857453076),(1598,69826371084375),(1600,2576128491667288936085707345477676),(1603,1022438075987951764),(1604,1026913079789002789),(1606,1071984268623061157),(1608,19948751844240868136501252),(1609,32038674249289998237229062),(1610,1008926177124515936),(1611,1153060608801571021),(1612,262470492037476332790507159556),(1614,9445872504003733618864),(1615,454892702778335252),(1618,262472305979671137239970709570),(1619,8707908163811694452869),(1620,119687567288493311217205314),(1623,8117540287063663362181),(1627,68726724984891),(1629,14965989446),(1631,120897083408414749952999442),(1632,140203236565190),(1635,9445881521099197178046),(1637,46732801155080),(1644,572025877991931983),(1646,17114833118),(1648,10773132750418941878293),(1650,15089914069593136472110),(1651,990895282853200005),(1654,68726725238869),(1655,7674566190327676338309),(1656,3689691126247949647876),(1664,17114652897),(1665,981897982156111924),(1666,17114833127),(1672,1153061709118496958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0e0e0893b1255 0x6bc277855d0c12 0x18543cf41af8a96 0x129c256866b0b4e) (w 0x1f8420e847b0896 0xd6c3f2818b035e 0x168c2cb8cc10372 0x4e430987eb0a96)) (q (w 0x13bc32587ef0fc6 0x4e418180dd0fce 0xc1e387e481bb 0x1e2c3f187dd0fd6) (w 0x1ae209cc64b0fde 0x6be33984c507ba 0x225c6768b69148d 0xf3c05b85a70142))) (q (q (w 0xe7c23d823b1772 0x6bc3f28101166a 0x1f043f781390fe2 0x150c461853f0c96) (w 0x1fa43ee87eb0a7a 0x10b4230878b01ba 0x6be087816c8273 0x1e440dcc45303b9)) (q (w 0x1e2a147c1390fc2 0x1fbc14787e5078e 0x1f743f587e30c96 0x1f9c461800e878f) (w 0x10945b084f105c6 0x643f080ab03aa 0x1362007c7e9016e 0x42c67740ab8b22)))) (q (q (q (w 0x207c681876f00ee 0x1a8c27886e1074e 0x1fac256800f03aa 0x11c5db87e10fba) (w 0x192c3f781010176 0x88415f8aa6801f 0x6405b8791001e 0x3743f487dd0fc6)) (q (w 0x4041e387f10272 0x3e14787e50f16 0x11f426983ad0c75 0x105c02e89248273) (w 0xb8e0078668851f 0x1dba03fc67b00fd 0x340c51f840912e2 0x15dc26681d50f82))) (q (q (w 0x175c54087f10c22 0x2a9c1c9844b0796 0x8840fb8691114a 0x1fa43ee87eb057e) (w 0xb8c00787db01ba 0x1f8423a847d08e2 0x192c3f7847b0f16 0xf1e308857683ef)) (q (w 0x7dc25384af0fe2 0x298a0fbc00f0fb6 0x2c5c1168615129a 0x1fc430886751516) (w 0x3c3ed84a7095e 0x7dc32587ef05c6 0x3c1e387da87a3 0x18fc0c78540878f))))) (q (q (q (q (w 0x1fac0c386170272 0x192c3f7800f0fba 0x12844b843dd89a6 0x11843c580ff0ede) (w 0xa5c3e08d030a86 0x19d445f84cd078e 0xfc41ee87f10c22 0x7dc1e884d509a6)) (q (w 0x1f6c17780dd0fd2 0x7de3f182e3001e 0x1f6a143c05b050d 0x150c3e0800f0ad2) (w 0x138a171c0dd0fd2 0x19fc26288bf1052 0xb8c08a841308c2 0x7dc3f2800f0fb6))) (q (q (w 0x1fc4101828a85c7 0x3c3ed80dd05c6 0x3e3f181f70fca 0x6ba06ec4ad09a5) (w 0x80442041f7898a 0x104c2a7809c8403 0x6ae20981aa813b 0x1b6a101c3af12ad)) (q (w 0x2a72145c4bd0982 0x2c7c55342e3879a 0xf1e33b8682875f 0x42c07c80cd0119) (w 0xdc04840cd80ea 0xf4614c81c08123 0x1ff21eec48f1349 0x1a2a1fbc00f0116)))) (q (q (q (w 0x71c36a44018146 0xa3618d828c838f 0x29fa063c4bf018d 0x11c40ba442b854a) (w 0x11ae1d88b6888c3 0x11c431c88a3087d 0x11ce24988b688df 0x127e1c98ca91549)) (q (w 0xa32266c23f1899 0x25c41980e50a9e 0x20c409786fd0f7e 0x1bf441f428d8f92) (w 0xa3400180a30f96 0xf242b7811b0cfe 0x9f424d806f0e72 0x92c017834d0826))) (q (q (w 0x243ca406f8ada 0x3a08dc7930013 0x1be08d806f055e 0x1be037849307d1) (w 0xbc44138bdd0025 0x153c60c428d8cfe 0x32bc21f83690052 0x114c2098013090e)) (q (w 0x19fc229835706a2 0xd360518948855f 0x20ea1abc82d1912 0x162226fc8490006) (w 0x156c4598067050e 0x19fc017827d0466 0x107c1018a0c80cf 0xd5c219843709e6)))))) (q (q (q (q (q (w 0xf2c26187a708e2 0x20b4051840d0026 0x107e00b867f1086 0x2a7c566807b13ad) (w 0x15bc14f8baf0b92 0x1e9c23889330c7e 0x19fc20680130986 0x1ee08a86170826)) (q (w 0x80c1a284cd0c89 0x20cc57884eb02c2 0x1ec2aa854f1062 0x3c20f80030f92) (w 0x19c177811510fe 0x46c26f86171862 0x1bc14682af0662 0x104c33f802f002e))) (q (q (w 0x1be19f8c0e80cf 0x25242aa807b8ade 0x11c41ab8933086e 0x28c36d84c30f4e) (w 0x21fc00787470006 0xcc426f81150ad2 0x104c33f840d005e 0xc61e411b8236)) (q (w 0x209c5ee828d8db6 0x46e33f811b05e2 0x6ac1be83c700bd 0x19fc04e83370672) (w 0x253454f409d8826 0x474467847105de 0x2b5c1be81ab00be 0x296c30b83370672)))) (q (q (q (w 0x104c33f802f0312 0x3a04ec453013a 0x19fc5c0411d90fe 0x46c04e811508a6) (w 0x27424383e8813b 0x11ca04ec0670236 0xc419411b88a6 0x1b0c00741ab9082)) (q (w 0x19c1cb809c855f 0x2760e6825a80cf 0x278a1a2c2ad01ea 0x4341118acd056e) (w 0x2b3445389b086af 0x43453243c78446 0x11ce0078233083f 0xbbc16183c7083d))) (q (q (w 0xf1e007808b0587 0x2762161c2c3001d 0x9e420f8acd11fe 0x239415a82ef048a) (w 0x9e423983c70586 0xb7213cc00f048a 0x11c448042b58e6e 0xf1e323883c8587)) (q (w 0x272c51f83b10639 0x1e543bb8af11622 0xc763e5883f1912 0xbbc0868b9300fd) (w 0x246048883e80ff 0x224a03fc2cb00fd 0xb2e3df88e70762 0x64220fc3b11545))))) (q (q (q (q (w 0x10c43d419188fa 0x33c2239c4af0712 0xa8432844e18136 0x9cc2d8824c89c7) (w 0x13b62ec8b7a849b 0x662283c0211079 0x11ba0e9c1d303ae 0x4bc5168773012e)) (q (w 0x11be15586d283af 0x147a276c4ed04ad 0x5dc007446188c2 0x126c245801282ef) (w 0x14c607581768a3f 0x9422a3c0ad0e8d 0x1d6a2a5c0210d16 0x12a4079455380b2))) (q (q (w 0x141e283882e81e7 0x2dea0abc42902ad 0xc1407c4567923e 0x1a40f9430580ea) (w 0x1fe2034c30501b6 0x20b22b4c7f70042 0xed431e458381d6 0x26f42d543b5855a)) (q (w 0x3ec07f87710f0e 0x162620e8c128b0f 0x18ba2b1c5631191 0x2e0439e42998532) (w 0xc1c10e81d11122 0x173c30a89448b23 0x259400745a18cc2 0x18ec27d80248b47)))) (q (q (q (w 0x18f22d3c41d0f3e 0x173c331856f0c2a 0x2a7c14f82b70b3e 0x24622d5c2370cea) (w 0x188c338801f0ac6 0x326200fc6110bfe 0x13ac07f86a7159e 0x1db43e7836b057e)) (q (w 0x16ac1e487d10442 0x10244c88349113e 0x4340ea873d126a 0xc1c3e987c5117e) (w 0x11f423a82f10c22 0x11ec3e48a4f001e 0x11c400f87d70cea 0xd2425385768693))) (q (q (w 0x2ae21a4c7cb0c22 0x10043c445638992 0x7c3eb87cb04f2 0x16ae5668a92803f) (w 0x1db454f806b1285 0x135426980ff07e2 0x15dc45f84a70e7a 0x1e240ea810d0cea)) (q (w 0xbc41a4801f0f92 0x26a200fc7d90c22 0x114c27284e70982 0x1f2400187ca8693) (w 0xd2620983490983 0xd22273c57d09f9 0x7c3e68677043a 0x164200fc3070fb2))))))) (q (q (q (q (q (q (w 0x1f2c06587c908a6 0xad2065c67f003e 0x1b8429f86f30e96 0xeac23a890d0dc6) (w 0x21ec1c4852f09aa 0x1db411b888c843b 0x63410e834981fe 0x1e243e5899d10fa)) (q (w 0x194c18387d30f8a 0xf2c00f80cb0f9a 0xcc02b421d87fa 0x15e23d86170f3e) (w 0x9e439b8137142d 0x1d2c15f82dd0d22 0x1b841c9890d0de6 0xc1c3e987c50dc6))) (q (q (w 0x185c09c887b0442 0x6341c4852f095e 0x11ca2c8c01f000e 0xa4462d88890512) (w 0x185c2c8818f08ea 0xc1c3e98007031a 0xf2c3e5818f803e 0x87606587cd043a)) (q (w 0x10743eb816900ad 0x1f2c48c8007112a 0x7c06587cd085a 0x4e430f88c080af) (w 0x1f143e5899d0712 0x18fc0e786530fa6 0x1f3400f86170c76 0x3fc3c442898196)))) (q (q (q (w 0x1b243928ae10523 0x1354269861f03de 0x1f4c25588ed1142 0x1f3431d863f039e) (w 0x73e00f86170196 0xa240c384b109a5 0x7c06587cd039e 0x10241a48788839f)) (q (w 0x1d020f7c0cb0f9a 0x7bc39e83dd015e 0x43402b87c9043a 0x105c148876c83df) (w 0x18f4111856f0b9a 0x153c0f7829f056e 0x2c5445087d10b16 0x7c30b84b11502))) (q (q (w 0xad20f7c0cb0f9a 0xe240c785010a7e 0xc1c3e5899d10f6 0x1d2c00f86170ca6) (w 0x1b8c37086f30eae 0x73c23a847d03de 0x32c3e687d30f8a 0x32c0c687ca8197)) (q (w 0x1c3e5405780ae 0xf143c040cb8f92 0xaa44588b7a831f 0x15c3de87c2839f) (w 0x8762a789ba83df 0xa5a144c47509a9 0xdc41a42918606 0x30c34b42b590d2))))) (q (q (q (q (w 0x2dec0e288b08187 0x71615382390632 0x24a211ccc751879 0x30f446e806b011a) (w 0x106433c8219081a 0xe62089c49d0226 0xb340074349881e 0x52e0a5800e859b)) (q (w 0x3a09fc13f001d 0x21dc007426b84d6 0x9a6134800e8733 0x3a136c26d001d) (w 0x21e4007426584ca 0x2b6056800e878b 0x3a059c0b3001d 0x1834007440f8c0e))) (q (q (w 0x12c6305800e88e7 0x3a130c261001d 0x514007427f84fe 0x9ee13d800e828b) (w 0x3a122c245001d 0xaec0074247848e 0x51e0a3800e8577 0x3a0a6c14d001d)) (q (w 0x92c140415182a2 0x54e12581528503 0x56a0acc24b02b1 0x974007415b8496) (w 0xb46168800e84bb 0x3a2c8c8e3001d 0x24c400745ad92d6 0x17164b4800e8b67)))) (q (q (q (w 0x3a2e7ca13001d 0x25dc00745d793be 0x17fe4fa800e8bd3 0x3a303c9f1001d) (w 0x1ba4007460b9026 0x187e50a800e8c1b 0x3a316ca8d001d 0x23c4007462f935e)) (q (w 0x1916502800e8c83 0x3a324cbb1001d 0x30d4007464b8f6a 0x1986615800e8cab) (w 0x3a332ca39001d 0x30cc007466796e2 0x19c6562800e8cd3 0x3a33bc8d1001d))) (q (q (w 0x11b4007467b95be 0x13d627a800e88db 0x3a345c993001d 0x7cc00746958d2a) (w 0x1a664ac800e83e7 0x3a34fc6dd001d 0x6a400746a395fe 0x30612580c08353)) (q (w 0x30ba353c985001d 0x261c00746b18496 0x1b3e125871e8d87 0x3a1e4c24b0791) (w 0x38c00740e181c2 0x22e045800e81c7 0x3a125c24b076d 0x151c00742eb85d6)))))) (q (q (q (q (q (w 0x3e034800e876f 0x1a621a85df12f1 0x9e052802704b5 0x151e15b831b10b5) (w 0xa7c18d89f701e9 0x4b604f812c8637 0x7ca36ac9671181 0x9b236ec5c5136a)) (q (w 0x11ba123c2470576 0xc142e242bb8546 0x122c4e2400f801e 0x22243d04305897a) (w 0x12f63398bf088df 0x222407a80610cf9 0x1b8e0878c748dbf 0x23e431081d30bad))) (q (q (w 0x5ac13d81a905f2 0x21ec4e88c8083a7 0x131411c46218c2e 0x2c2a11cc673081a) (w 0x18f4540847d08ea 0x22f2372c6170c7e 0x1bae32386e9805e 0x1ba642386e91079)) (q (w 0x1bac402806710a5 0x8412846e98dd2 0x1ba403f82c084a3 0x1ba421682c10ad2) (w 0x22c0bb46e985b6 0x124c2438a588dd7 0x178c2f9826a890f 0xd2c2bd8aa88927)))) (q (q (q (w 0x8cc33a88e88be7 0x1a1614f86848ddb 0x15d2382c1db02a5 0x18fc5bd85758766) (w 0x2c54460471d8552 0x1c8602681848e3f 0x15662ac81470a25 0x1ca633a82230645)) (q (w 0xe162aa84f10709 0x1cbe4c680650b95 0x258c154842f12dd 0x4bc2ba442f88f6) (w 0x15d60d28a170212 0xbdc08682b7064d 0xfc44d147378cea 0x156c3c385d10eee))) (q (q (w 0xf8c26386da8e73 0xadc4ec473d8822 0x1cdc56682490c56 0xb0c416473785e2) (w 0x2cd426a8097063a 0x150c3bb80ff147e 0x151a18ec7950f96 0x1cf408b829f1236)) (q (w 0x45e1788675153e 0x20f408b831d04f1 0x17dc5e384a70446 0x1cdc2cf86630c2a) (w 0x1844178867500ce 0x45c0db8840822f 0x6d42cf8391108e 0x45e3fc86750e6e))))) (q (q (q (q (w 0xadc2cf8a0905d9 0xbc430881170dda 0xf1a08bc7f90cea 0x92c2214223892a) (w 0xa61a7805b0052 0xc761ca82e706d1 0x182421e87ed0675 0x3fc4824391869e)) (q (w 0x1d9c1bd8417002a 0x110c04b83390eca 0xe4424b84710676 0xe121bdc34f0aaa) (w 0xe44247837b0052 0xe6a014c555069e 0x55c2fd87a50d46 0x182405889030886))) (q (q (w 0x1e12014c0290aaa 0x1ddc63881d5037e 0x6fc3d1415781fe 0x55c3ca8c5703aa) (w 0x10a4058829c82af 0x55c26c437b98ae 0xe1605886c282af 0xd3c1bd80ff18e2)) (q (w 0xd142a0880a86f7 0x25c30b8a810712 0x11f40ea89010f0a 0x1e0c15f84570852) (w 0x1dfc3bb877d18e2 0xdec61884cf01fe 0x1504372439188e2 0x1e8c30b8a81068a)))) (q (q (q (w 0x10a4480809703aa 0x315c3cd847d08ea 0xdec1c887a10f3a 0x13cc0f784cf1862) (w 0x10241fe815708e2 0x1e8a0f7c3f1082e 0x315c26b84af03aa 0x12bc3c243918f2a)) (q (w 0x7544ce8a3f0eee 0x10a4480809709ae 0x55c0f7839108e2 0xfc420483fd082e) (w 0x241c382850e83df 0x18240f784f1035a 0xff42048555069e 0x13c419d85a283df))) (q (q (w 0x55c23881ef070a 0x102420b83f1069e 0x2a24480415787fa 0x17ec028848d01fe) (w 0x1e543e586db0eee 0x55c2bc80370a1e 0x105c2aa834f0c12 0x2c20abc3fd0812)) (q (w 0x11c4480803502a6 0xd40a941ef89b2 0x24cc238890106f6 0xd0c29985f103de) (w 0x1f42b785790b5e 0x1d0c66084830aba 0x1824216815709de 0x105c1f88555069e)))))))) (q (q (q (q (q (q (q (w 0xa41b883fd0812 0xa41b88c5082af 0x12943fc41ef82ae 0x161c3c64343895e) (w 0xd0c26b80fb0656 0x170432983fd07e2 0xa7c30b8b7b0b7a 0x1502195c56f01ea)) (q (w 0x1fe21a1c73919b2 0x177c1a184af04fa 0x25c195889f04b2 0x11c423e84751202) (w 0x5c449980f516f6 0x51c0938c3103de 0x17042b7861702ae 0x642195c5bd0b5e))) (q (q (w 0x3fc04b877d068a 0x14bc23884d7190e 0x232a1a1c1bf095e 0xd0c3bb80ff11ae) (w 0xd121a1c5f5142e 0x123c0c88c87012e 0x1e543cd81bf0a5e 0x143c0d68a170686)) (q (w 0xfc42aa86090656 0xd3c1fe8409082e 0x51c0938c3103de 0x75452c41bf82ae) (w 0x25c161432b84fa 0xaa42d282c3810a 0x10242aa832b0687 0x51c093834f07fa)))) (q (q (q (w 0x10b40df807d02ae 0xd0e1a783428657 0x2962161c2c304b5 0xbdc1ed437192e6) (w 0x123c1b8437b8cea 0xb0c14f837b14b2 0xff420485550686 0x1f40ab8147024e)) (q (w 0x6fe195842d037e 0x2402195c2fb0cc5 0x1c43d143438162 0xd0c238893309b2) (w 0xd0e25388ca80e3 0x135c13e8587113d 0x240404b83430b4a 0x6841958071091e))) (q (q (w 0x15bc2e085af0b7a 0x241c28985f5035a 0xfc42aa81bf103a 0x5c41bc83fd0812) (w 0x7bc1a781570d52 0x8c43d040718052 0x1e5407f8776837f 0x143a0f7c1bf006e)) (q (w 0x15e45c28559032e 0x65e2aa834f0c12 0x62425781d510e1 0x135c2388197108e) (w 0xff420483f109b2 0x105c03881ef02ae 0x55e21487a480e3 0x1fec11982870ecd))))) (q (q (q (q (w 0xa720cbc5550b4a 0x9f43fd4231812e 0xd3c11885a5032e 0xf1c4298c950aaa) (w 0x10241fe815700e2 0x6820cbc02908a6 0x51c2ac85c104f6 0xde42aa834f032e)) (q (w 0x8c405c41978052 0x32543cb87cd00a2 0x55c03884170ef2 0xa4229840907fa) (w 0x2bc3b34071832e 0x8c624781979202 0x1a0214ec02908a6 0x24540e08b9f0b52))) (q (q (w 0x2c434a824704fe 0xa422983c70c12 0x17d41a7881d0d52 0x32542aa8147120e) (w 0xa422981470d42 0x2bc1cd4247853a 0x8cc33a85d084ff 0x21542ce87af0ff6)) (q (w 0x9fc48084711266 0x1a842898c950ade 0x214c0388555069e 0x114c123829d078e) (w 0xb5c4ec427f8052 0x5241cd43438382 0x19d416a437184fe 0xaa4161437b8466)))) (q (q (q (w 0x8cc17684fc8587 0x17bc2fe82c30ff6 0x32542f982e70af6 0x91c13f812706e2) (w 0x1c42aa8609053a 0xa422983c710a6 0x17ec131833a848f 0x92c36c4247848e)) (q (w 0x1c42aa834f0836 0xa42298247107a 0x24cc28288548497 0x24041bf847107ca) (w 0x15f40a980350056 0x1c42aa834f0ade 0x91c09382c30ff6 0x114c1e388530496))) (q (q (w 0xc7c13b42638052 0x17342e4815d04ff 0xdfc1ad83e70a56 0x17bc653802b05d2) (w 0xd3c28784e90bfa 0x22a214ec6090aaa 0x149c42a815f0086 0x70c646858b0b3a)) (q (w 0x1dac50b829d02a6 0x143c24184e9109a 0x15541a7860904c6 0x1fec3e6884f00e2) (w 0x92c12381270586 0xa422983c710a6 0xd3c25083c884c7 0x139a173c24700e2)))))) (q (q (q (q (q (w 0x2bc0a981b5045a 0x1c42aa848f1202 0x92c12382c30ff6 0xb9c64a83c710a6) (w 0x98c0148453024e 0x24cc2868854836b 0x2404238846508ce 0x15742b78153006a)) (q (w 0xb9c64a81b50906 0x49c16187fb04c6 0xf1c429834f0c12 0x92c0148453048e) (w 0x114c1258230836b 0x11c40cb42318052 0x144c2b7824b1266 0xf1c4298555069e))) (q (q (w 0x65e0da802908a6 0x21542ce82fb03f9 0x15f41188c95032e 0x1a8448385130bea) (w 0x15541a781b5103a 0x7020cbc02908a6 0x13241f7899f00f2 0x17cc64a40798b3a)) (q (w 0x17320dac5f50c52 0x1a842bd81271172 0x7f62aa866b1336 0x6d40fe859f03e5) (w 0x1824023837300f2 0xbec01484530f9a 0x199c2fa81fa836b 0x16744e7818b0cd6)))) (q (q (q (w 0xdfc1ad83691706 0xbec426876b036a 0x15541a786090116 0xf1c429883d00e2) (w 0x65c0148453048e 0x15f40a685128317 0x534308818a829b 0x62e1a78555032e)) (q (w 0x18b448081510675 0x18f4238829f0162 0x185c304856f1266 0x62c42a83c710a6) (w 0x62e0cb802908a6 0x62c28981510ecd 0x114c1a78555032e 0x7c4290418b8052))) (q (q (w 0x65e3ec856305f6 0x144a0dac5ef0d8d 0xb0c154812709f2 0x10e42388555069e) (w 0xa43ca80370f42 0x18fc13e868483e3 0x6fa0fdc2330c2e 0xb3c26a80fb13fe)) (q (w 0x8cc0fd8847095e 0x9f4143875a83f7 0x62c038855503f6 0x2a420fdc233069e) (w 0x19d41198643053e 0x7f4247818883fb 0xdec2e9800b0ade 0x1c42aa81fb0cea))))) (q (q (q (q (w 0x362005c23308e2 0x1c42aa800b0af2 0x87c479837e8017 0x1a042e985c9032a) (w 0x170c0c9827681b3 0x167425081ac8327 0xbec24781930b9a 0x144c2f785fd01b2)) (q (w 0x1554304850f0906 0xd3c354807108a6 0x366014800b0946 0x64e30a863b0ea9) (w 0x123c0c482c314b1 0x52421c81270736 0x128c00580d90af6 0x29ac402400b8052))) (q (q (w 0x3541dc4189908e 0x16c01d837f019e 0x123c0d6403b867a 0x241c21d82f90076) (w 0x1aa406c857b0016 0x1c40148555069e 0x16742648b068017 0x17d401dc48f035a)) (q (w 0x28ec2a988b4819f 0x15ac0d68a530f0a 0x33c3ec8807091e 0x33e23889330f5e) (w 0x8dc2478a670679 0x135440280fb037e 0x35623884af14d6 0x211c06a803b10e1)))) (q (q (q (w 0x315a01dc5f5019e 0x19d424786630b3a 0x24cc3c687a305ee 0x15f401d81f10f42) (w 0x241c28985f50ade 0xd3c40e86a1170a 0x11c40c580710aaa 0x14bc3d1403b8016)) (q (w 0x1e8a067c58b0b3a 0x1e6c282829d121e 0xdfc1b383e5161a 0x33c64681530056) (w 0x1e34250848f18ae 0xd3c3ca81f10f42 0x11c40c580710aaa 0x9fa067c03b0016))) (q (q (w 0x17f45d5868105d2 0x143c2e685c90bde 0x2ce40f784d481ab 0x15bc4998847095e) (w 0x18241b383e701aa 0x54c015837f0d62 0x2c0388555069e 0x10b401d807d08e2)) (q (w 0x18d401484530316 0x356005803b02a6 0x18ec3eb856b0f05 0x143c2b785bf12ea) (w 0x1ae433581b50c2a 0x123c00983e707ca 0xc7406a82fb0c22 0x18240a9802b06fe))))))) (q (q (q (q (q (q (w 0x62c0388555069e 0x2c01d86b108e2 0x329c14a400b819e 0xd3c304800b0afa) (w 0x196a005c4a30aaa 0x17d40fc858b0686 0xa7c28785d30b92 0x185c499863f0ade)) (q (w 0x6243d0403b88e2 0x18b201dc4710076 0x1f443885130b02 0x1a040a684710076) (w 0xdc0a887608077 0x9e4122803b170a 0x1c42298609085a 0x2c014843b0316))) (q (q (w 0x64a01dc34f0aaa 0x11c430486a70d46 0x2c2aa80290872 0x33e2b7803b03fe) (w 0x135425380d7001d 0x1d743d087830202 0x18b414f80d10c86 0x33c2fa850b032e)) (q (w 0x19540a686110ca6 0x2c01d81ff0876 0x1554014818b08e2 0x15ec2b78609069e) (w 0xa7c285826c81a3 0x3444028643019e 0x10ec13c82450ade 0x11c4005803b03fe)))) (q (q (q (w 0x6b2014c6090052 0x7cc250848f0b52 0x1824014850f0bea 0x18441a78555029a) (w 0x7ca005c03b0016 0x110400a4029874a 0xa3c023803b8eca 0x25c038833906fe)) (q (w 0x143c2be81530316 0x241c01a8609069e 0x2bc19e40358aaa 0x14b43694035806a) (w 0x11f415683930322 0x24cc07a854308ea 0x211c42087cb0212 0x1f461889231086))) (q (q (w 0xd6c5c183e7160e 0xf2c1ba802b06fe 0x5242b785790afa 0x17dc20d81570676) (w 0x241c28785f30be2 0x10b401a8c871202 0x1c42aa834f0c12 0xcea01ac00b0316)) (q (w 0x2c64389010d46 0x2c401a834f0aaa 0x207c6544035806a 0x2a3c399407189ae) (w 0x81c44640cf816e 0x3463eb87c3127a 0x47c3e680031949 0x1f143e989f90392))))) (q (q (q (q (w 0x185c31f80f50766 0x63206ac8a10b1a 0x6bc06540d784a2 0x12bc28e87cd0826) (w 0x35c43d88a9094e 0x1a3c00b874081b3 0xd43e784070f02 0x195c28e82210196)) (q (w 0x35c30b87c50fa6 0x5b206cc0d906c2 0x626087816d8826 0xc3e488a1094e) (w 0x63606b852f0f9a 0x324c295803506d5 0x108c3e480d50556 0xafc22585db083a))) (q (q (w 0xb640c6865701b2 0x35c28d87d305b6 0xc0c487c881ab 0x21ec25384af0f9a) (w 0xc4a06ac0d701aa 0xc6c19340d9831e 0x19cc5ee41898652 0x114c0ee8740831b)) (q (w 0x4637d8010831f 0x29ac06a84751219 0x1f4c0b480570f86 0x4e41c4852f0f8a) (w 0x185c0c787cd095e 0xe1c486419381ae 0x1f143e9810101aa 0x12bc09c83890a5e)))) (q (q (q (w 0x1f0a06ac0d70c2e 0x248c21180d500ae 0x3560c787cd0326 0x1f0c08084ad1315) (w 0x63c3e680d5003e 0x2ec01f86908327 0x11d41c984510032 0x1f4c11084d50756)) (q (w 0x1f0c08080d70f8a 0x63c3e680d5003e 0x199444641958326 0x1243b683ff01a2) (w 0x7c0ea87c30202 0x1f6401b818f0f9a 0xfc403c404981aa 0x11142d1863509b2))) (q (q (w 0x40458d88c50bee 0x11cc30884a70f86 0x7c3ec81f30376 0x63c3e6819501aa) (w 0x18fc23882ea80f3 0x2314068c5f70c2a 0x6ec03c826d053e 0x65425380d703e6)) (q (w 0x91423980d50fb2 0x52e0a5826c80f3 0x11cc03c8197859a 0x2d841ad8741048a) (w 0x6421687c5154e 0x2ec02480b7012e 0x35400f87c30202 0x32da03cc18f0f9a)))))) (q (q (q (q (q (w 0x1a4434982c50f6e 0x24f404c81e70d12 0x1e41d182a9038a 0x64c06b87c50fa6) (w 0x12400c80b7032a 0x7c3e181010176 0x1260c787cd01aa 0x1e633280631495)) (q (w 0x1c7a024c0490f11 0x11f423a81c91582 0x2dec080870d0632 0x35630b82a91112) (w 0x2d6a06bc4ab0511 0x1243e5418f8942 0x1160228c928093 0x64e23d87bd09a9))) (q (q (w 0x65603180ad01c9 0x1243e4887d0f95 0x28c041834c835f 0xcfc09380688107) (w 0x1a6051850f0a22 0x6ee54181e51005 0x94518839f0f11 0x1f3423d841d09e6)) (q (w 0x1243e482510006 0x12a400f87c30f96 0xc3e684af095a 0x1243e487cb035e) (w 0x962ec8c5c803f 0xaa43d7812512dd 0x165446c412588f6 0x19e4168864c835f)))) (q (q (q (w 0x72602484c0837f 0x185461184a70325 0x13ec3ec863b0b2e 0x15c3e1843101ce) (w 0x1f3423d80cb06d6 0x1f2c128841d0392 0x1243e4801f0f9e 0x12624c88da803f)) (q (w 0x1dd202bc03711d5 0x1a4456840cb8226 0x1ab4347824c81cf 0xc2444981848227) (w 0x18e457385090c42 0xaec38482a3000e 0x188418482c88327 0x1b040c989330ae2))) (q (q (w 0x19a43668127003e 0x91414f82a304da 0x64e30b840708e6 0x1204491841b05d5) (w 0x254c3b2838d02d2 0xb643c08c810e5a 0x3d448584710ae2 0x1e3c05881931112)) (q (w 0x1c3c9851b0f3a 0x185c0458799080e 0x221462b41698f1a 0x5b20c9c4530236) (w 0x1e5c253831701f6 0xb6c1c489d51506 0x1e34003879302d2 0x74c46341698c2e))))) (q (q (q (q (w 0x5a604581690a7a 0xa8c10483090c41 0x57c15d870882db 0x5b40c2817f1126) (w 0x49c00f88e70406 0xa7c058826d0cd2 0x185c122879d0f1e 0x64a0b6c473085a)) (q (w 0x114c20980b107f6 0x320445081910f2e 0xc6418880fb05b2 0x1e34386879d0f1e) (w 0x1d920c9c4710c2e 0x72620b810b14ba 0x85400f846d0ec9 0x64c10381c90ed2))) (q (q (w 0x5b423780f50ae2 0x1e641f584eb06ee 0x1e6c3d0878d006a 0x163425a83d682db) (w 0x5a40b64187830e 0xa7c2f5416d8f42 0x2c341f587970d32 0x5b43c980070006)) (q (w 0x1e8c3d0861702d2 0xd41f5405780ae 0x26004879682d3 0x21ec00484af0f29) (w 0x15c3ca400985ae 0x18fc0c9c2a902db 0x185c32982ef0f1a 0x5a628d81688393)))) (q (q (q (w 0x64e32981930f19 0x3d41d984cf1949 0x72422c81930626 0x1e3c43d88a90b1a) (w 0xbbc3c682d70f3a 0x19740b640098012 0x24329878d0f1e 0x1202004c2ef05ae)) (q (w 0x1a6400f41938e6a 0x2418187a28393 0x153c20b8c8c8013 0x20ec010884883a7) (w 0x1dd4010877683bb 0x7be588811283cb 0x189410c85f30db5 0x180c24e8b8d0bea))) (q (q (w 0x2bca0f8c10f0cf2 0xe4c06c82bb1506 0x40c40f80d70e2e 0x45c42440d98c2e) (w 0x6860d0801e83f3 0x9420a3c147003d 0x2e640f941fb8b12 0x1a0fec2b90cca)) (q (w 0x7fe3a287470a8a 0x8c62f285f904d1 0x7a123c543000d 0xf8c64a419d833a) (w 0x18a458283bb0536 0x165c30782f70cc6 0x159a125c54f0cea 0xf6429d4263825e))))))))) (q (q (q (q (q (q (q (q (w 0x4044db883c84ff 0x11941e186da850f 0x9dc0b385c4851f 0x182a14ac27b048a) (w 0x1c043879308e6 0xfac03a816703ea 0xe64324806303e6 0x9dc3ca868b0eca)) (q (w 0xa761818611048a 0x1d40318059010d 0x132431a8bb48577 0x16412e84d08587) (w 0x18d462b80e506aa 0x75403c825d80c6 0x1a2c3b280070f26 0xa7413d8b0d0f2a))) (q (q (w 0xa7607d81030ed2 0x1e4a164c1b90ec9 0x1e54173c2c90006 0xa7614e82eb8f2e) (w 0x52a15dc6650575 0x11cc15d81f30b8a 0x9143b58007105e 0x52e41e8767015a)) (q (w 0x52c13d82950789 0x18443bc87670606 0x125c00182388297 0x1d840c68c250832) (w 0x4a11cc303002a 0x19cc0c686e3052e 0x18441818239098a 0xa7407e81010296)))) (q (q (q (w 0x8e6680814b81f6 0x1e444e84111929 0x2c94007862b01de 0x1c41781d50586) (w 0x1d9c0318b4f015a 0x3f40808779107a 0xc0c0d4808b01f6 0x9a2007c14b0472)) (q (w 0x34414f807904ba 0x75416187a1164a 0x1e4c0318473006e 0x231c08180070ed2) (w 0x1e543b2868b0f2e 0x91418181a9001e 0x8e40a5808b01f6 0x1ddc0018774801f))) (q (q (w 0x111458d849280f3 0x17c42f184970162 0x18c01589da81a3 0x3f43a387750692) (w 0x3ec18380570006 0x3dc03c4057801e 0x1d8407e802b0062 0x274c07d80570f2a)) (q (w 0x124c198829f0b8a 0x17b406385910d3e 0x3c06884df0be2 0x1d8400183b68057) (w 0x34401580ad0063 0x175c04480da8057 0x2342e2405780c6 0x1d1c02bc06300ae))))) (q (q (q (q (w 0x2b402b4089876e 0x105404480030ec2 0x5b407e80fb00f2 0x191202bc307001e) (w 0x18bc13482ff052a 0x15c24b84730162 0x1de2015c02b048a 0x1e5a02bc7690202)) (q (w 0x382044c0fd0206 0x14f43988b4f06b6 0x21a046c007188a 0x11b403a81f50c16) (w 0x23441784730c5e 0xe6403182f904ee 0x9143b380ad0c0e 0xe4633882e810f))) (q (q (w 0x173c249808d053e 0x9143b380ad0c0e 0x214c04385f10bc6 0x40442a883d078e) (w 0xac044805702da 0xae00780fb060e 0xe603a841515a9 0x21e2b8820306a5)) (q (w 0x163c2c6826f0dbd 0x23630b865b10f6 0x1b3453e82210d11 0xb6c18682d91902) (w 0x5842038087011a 0x5b2046c5430c2e 0x69a068c00f060e 0x864312857f0cf6)))) (q (q (q (w 0x3ec27a81bf0cf2 0x2c401840db893a 0x1d1c23984448063 0x1d8419b833b0006) (w 0x1802018c1950062 0x6b414c833b04ea 0xe426184bf00d6 0x8940668075020e)) (q (w 0x98416685c505f2 0x3e201cc419048a 0x227419c406b84e2 0x1dc002806b018a) (w 0x21ec2c584a7051a 0x185c31f830b1152 0x126c24b833109be 0xe401884710916))) (q (q (w 0x3ec01580db0832 0x6e400a4005801e 0x34407e800500f2 0xc6003883c800b) (w 0xe60688101000a 0xe3429d808d1079 0x222407a83b30902 0x1e0416d830b0e5a)) (q (w 0x185c20388a110f6 0x213c408827b003e 0xac007885515f6 0x34408080050072) (w 0x1d61e388528073 0x34408080050072 0x62c018882e8073 0x40400280391096)))))) (q (q (q (q (q (w 0xae4159403981a2 0x1dc02383ed00d6 0x49c64a8185080a 0xc3c316818f07ba) (w 0x1b7c23980b1053e 0x20f400384b5105e 0xe425383c710a6 0x15c13d801f01f6)) (q (w 0x2154427881101fa 0x4040158005001e 0x22c3b5400f81a2 0x404002800f169e) (w 0x16015827b01a2 0x18344558a2b051d 0x184417d8b230cda 0xae30f800f881e))) (q (q (w 0xa2201cc6790091 0x35c37b404980c2 0xb3c00f406b962a 0x33601b8754811b) (w 0x181404b84a30889 0x336066876081a3 0x69a06bc55b003d 0xe6c1cb87550742)) (q (w 0x94448e40cd819a 0x38612882b481b7 0xa42058c0b1076d 0x22402b40ef8c22) (w 0x2262b286ce80af 0x1ca207bc40104a1 0x1e7c12840f985ea 0x41e16981e08207)))) (q (q (q (w 0x9420b6c55f06bd 0x158448640338066 0x63e2af8b0a8317 0x6ea0cac32f0739) (w 0xaa427641a783d2 0x6b630b870c8353 0x1cba0ddc10b0db9 0xd740c341bf8cda)) (q (w 0x78627583be830f 0x8c20ebc1d708c1 0x17e42f285e907a2 0x7d6113801e83d3) (w 0x7a113c229003d 0x4fc00f41418282 0x86e10d801e827f 0x7a114c233003d))) (q (q (w 0x153400f42338aae 0x9762a8801e8473 0x7a130c27d003d 0x87c00f4235846a) (w 0x17602e801e843f 0x7a0a2c145003d 0x59c00f426984f6 0x5ae0b5801e82cf)) (q (w 0x7a0a4c149003d 0x66400f405b80b6 0x67e0cf801e8333 0x5ba00fc19b003d) (w 0x5c40a9416f82e2 0x5660b8815882a7 0xa0202fc17100bd 0x169c128417182e2))))) (q (q (q (q (w 0x9be499875a8337 0x9c625881470a29 0x54a13ac0350e8d 0x76e28a850f03b6) (w 0x2c4a13dc16b0a6d 0x145213ec0d700ba 0x2dd2140c2330c12 0x5e436a42898c1e)) (q (w 0x1d1414487630a7e 0x12a405884450016 0x2ee426a84d9095a 0x1cfc19681011592) (w 0x11cc2168339067a 0xcdc066833b0b46 0x8340de400b8ece 0x54602811f11ee))) (q (q (w 0x56c0ac81c304fa 0xcdc39f8c57006a 0xe841cb8339024e 0xaa432987670736) (w 0x282413b4159819a 0xd43a241bd8c22 0x9c2106c5450387 0x330413742718466)) (q (w 0x9ee309827a84df 0x9f609780830df9 0xcf42cb83390a65 0x18e428142898eb6) (w 0xa3e12c825b0bba 0x6140c089eb07c1 0xa2612e82888523 0x5b41c082bf12a5)))) (q (q (q (w 0x1d6c0d68cd91902 0x8f408787bb0ce6 0x73431983b30bbe 0x258c0d4825704b6) (w 0xaa424b843f012e 0x1cfc1968bbd0e9a 0xa563b080cd066e 0xa6611482610651)) (q (w 0xad612d812f05de 0x76c0a985bb0a2d 0x11a20a9c229045a 0xa52121c0fd0486) (w 0x14401d429588a6 0xc9c54f8229002a 0xbbc08688d3053e 0x286a01dc0cd0eca))) (q (q (w 0x81c1148015041a 0xa7c1298327153e 0xec3b282ef021a 0x145a00ac2950ece) (w 0x5d414c403b8c12 0x49c2b7803b0e8a 0xbbc00a80850c86 0x33419e8337021a)) (q (w 0x4340978298802b 0x70e0e1867505de 0xa7c2a282291525 0x19d406682b5051e) (w 0x19d414c42b5821a 0x177c5ab4299821a 0x2a8a12ac2550922 0x2a4c28482070e42))))))) (q (q (q (q (q (q (w 0x83412a829f0c72 0x1d1415a80990532 0x11f417781c3006a 0x1d942168675002a) (w 0xa543b38761019a 0x1b2428c83b4802b 0xe2430b82dd0de6 0x10a0e1c4af10f6)) (q (w 0x285c0e142b5868a 0x1d9c3a680150eb6 0x1cfc0668761052a 0xaee28c82568387) (w 0x35c2e683790341 0x15bc15d8097087e 0xa7c44480f508e2 0xcdc11482610642))) (q (q (w 0x21ec16b852f0b16 0x543ad84af021a 0xa543b380cd0ec2 0x16dc0c442bb824e) (w 0x76c01d81530b72 0xaec09787450c12 0xb5c08681c3024e 0x12bc297887b0b16)) (q (w 0xcf419b80150eb6 0x1d8414a8767019a 0x2a3c08940158e9a 0x2c642ba82c48077) (w 0x202c04c868f0d12 0x33c54786ad0ea6 0x11f424f40cf8552 0x1a4436b82c5042e)))) (q (q (q (w 0x27c04c86870d12 0x40415480490702 0xa22089c3a303ce 0x7843b181538c1e) (w 0x33c14087450226 0x5641d181c503ce 0x40406a893d0eb6 0x33439f832d002a)) (q (w 0xa543b3833d066e 0x1d9a00ac7610eca 0x1d843b2800301ee 0x2aa00ac0150e8e) (w 0x18626c83cf00c2 0x7840bc86890589 0x1d8c19c826e8157 0x9c428785430ade))) (q (q (w 0x5419e83370962 0x1d9c23d80070a7a 0x56606687610006 0x27b40a9c1530eb5) (w 0x1d140ff853f0ec6 0x1c001876702b2 0x9ea0acc761085a 0x14fc3b181898672)) (q (w 0x1d1c19e853d041a 0xcf40c441c382b2 0x6544f3418984ba 0x9e4002874c832b) (w 0x338400d80bd03b7 0x2ea0ffc765002a 0x6540ff82cb03b6 0x1c5c37086bb0dfe))))) (q (q (q (q (w 0x56400a873f065a 0x185c04384eb06ee 0x70c0c48763030e 0x6563b28761019a) (w 0x163c43d82211561 0x108c63e84b30bc2 0x1cfc30b8377032a 0x6243b184eb002a)) (q (w 0x6263b080cd0386 0xce400584531575 0x6243ad82790e9a 0x543b2833701ae) (w 0x6260ac87470ec2 0x5643a380150015 0x2e3a687610eca 0xce41be868300bd))) (q (q (w 0x2c22984130ce6 0x5419b875b04f2 0x1d140c481590e8e 0x108c1108cbe8017) (w 0x61c04387171902 0x6cc368861709d6 0x114c19c8ad680bf 0x6560ac8747066e)) (q (w 0x1d9c25783870a01 0x1d7c02f8763032a 0x9cc56084070da6 0xcb413c874d000a) (w 0x6243b080150e7e 0x1d1400580cd0c2e 0x2c0ac82748017 0x8d408c89fa8017)))) (q (q (q (w 0x1ea442e401580c6 0x2e400d825880bf 0x504174401b813e 0x18e130819d1886) (w 0x65a01ec03d1995 0x3362fc85e5015a 0x5064af88ad0d1d 0x566113821f0381)) (q (w 0xe2a0c4c47b0f5d 0x3d442441958cda 0xdc3c94197908e 0x3040aa41b38f42) (w 0x95c011813a8387 0x1b24152823d142e 0x2bc00541db8d6a 0x151453e80e6815f))) (q (q (w 0xfe01f80b881cf 0x7fe2a282a908c1 0x8e42778149131d 0x70412480628293) (w 0x6740fa821b02b6 0x18e12e816b033e 0x6620adc64710a5 0x51c330420d844e)) (q (w 0x2a626680a88473 0x9be0b5825d033d 0x245a138c545125d 0xf4c2264275854a) (w 0x1844090427b889e 0x212c045884c8243 0x5b2140c5450a86 0x1940cc42898766)))))) (q (q (q (q (q (w 0x163c454406584ee 0x21443ea419985b6 0x26fc32d82f31142 0x140a14ac61709d6) (w 0xafa09ac573026a 0xd439842bb895e 0x8b40b781208587 0xc8c07c8229159a)) (q (w 0x217207cc26105e2 0x59c0de4121806a 0xd44c4416f8b3e 0x8b601787f6837b) (w 0x8cc2be82270ba5 0xb2e2a48820858b 0x814029c93700a5 0x4c00542058b2e))) (q (q (w 0xb36130856c8027 0x13940e884c30025 0x164c3fb41d19122 0x3e2ff800e859f) (w 0x4ee09d86b70e9d 0x187c3368269001d 0x284055846a801f 0x26e1338ced0136)) (q (w 0x72403281670b89 0x28622d845c80cb 0xd3446f807b086d 0x219203dc47b0146) (w 0x188c320426782aa 0x4ee09d871c85a7 0x63414bc2970025 0x1dc009418d8ce6)))) (q (q (q (w 0xb762ce85a080ef 0x3e607c816f056d 0x5ca0b7c2270481 0x28bc23f81cd09fe) (w 0x25840d4802704b6 0x6a20b9c0a30552 0x285a0e6c27502da 0x27c349861b0276)) (q (w 0x1b5c10b881f039a 0x47c18981e703b6 0x4ee1548101038a 0x3394389875f035d) (w 0x13ac0bc8acf0b62 0x76e5088794835f 0xcc210bc007107a 0x89e41f842f17da))) (q (q (w 0x22443983b11419 0x107401981fb0312 0x1eac41f424184a2 0xa7c15482510662) (w 0x35c120822685d3 0x1e5a113c2e9004e 0x9061e3885302e6 0x215a113c53f044d)) (q (w 0x5544328125085e 0x35c10b8241044e 0x89e5f08330842f 0x85c001879502e6) (w 0xcc403d878c82e7 0x15a43fd853d0752 0x1ee0b980c9059e 0x19b40ca8be5052d))))) (q (q (q (q (w 0x44a0b9c6110606 0x24f40e2813b03c2 0x1e4c0b988390202 0x202441a8653105e) (w 0x1ec3fb882d1066 0x95c158869280f7 0x5bc35c417384ea 0xc0c06b8673031a)) (q (w 0x1ee03d8611098a 0x225a0b7c40d0025 0x28c45dc80b70136 0x239a04dcb35079e) (w 0x3c198401d803a 0x26c1cf400f800e 0x1e54080800f08f6 0x2104421880d107a))) (q (q (w 0x1c03d8653059e 0x8cc0a38064801f 0x24da032c269048a 0x10340f980130b3a) (w 0x35c26283a50dc6 0x1ec00786730826 0x81c02381a0801f 0xa7c04b8319017a)) (q (w 0x9a40a381c90472 0x72630880648137 0x554325853f107d 0x276446240218042) (w 0x8c4132813f05f6 0x18414f80b7012e 0xfac5e18b35094e 0x14032873108f6)))) (q (q (q (w 0xcc4308824504d2 0x86007807b0042 0x1ec01081c90751 0xa2c0144021801e) (w 0x19cc0a382c50d42 0x6ac29f883f0826 0x1ec00780210006 0x1b8c407828c801f)) (q (w 0x1314339840d05a6 0x1406b809a8043 0xe0c2e386628053 0x5141ad858b0342) (w 0x14ac4dc81e9008e 0x5740b380bb0016 0x184422a830304ee 0x25c2758269048a))) (q (q (w 0x14418853f016e 0x1863c9802901ae 0xa403084130041 0x1fdc41980d70f26) (w 0x3e2007c07b001e 0x3c33a82f104c2 0x862638012801f 0x19b454281bf1155)) (q (w 0x10ba014c5970c1e 0xa4c014406184ba 0x3c198825d02d6 0x258c09286e680cb) (w 0x194120847b00c2 0x3dc3c64061801e 0x18603087fb0ff2 0x104c10289370655)))))))) (q (q (q (q (q (q (w 0x18433985970c1e 0x1432030c00f04ba 0x18ec2698615094e 0xfc42b7833108f6) (w 0x92c14d85cb14d2 0x8a433a859704ba 0x1840338061001e 0x19602d815280c3)) (q (w 0x117a03dc60f1681 0x26e122826902d6 0x6d2030c061001e 0xaa418982d71976) (w 0x3041ad81011072 0x1fdc29c85350f26 0x20bc307814302d6 0x20b4007825d0b2e))) (q (q (w 0x5641ef406180c2 0x13144cf889900f6 0xb1c12e85970c1e 0x3c030807b8ce6) (w 0xc4a007c00f0136 0x10da030c31710c6 0x9b2037c25900de 0x139204dc0ad13fa)) (q (w 0x19bc4e184130516 0x51e002831681f3 0xcc20a9c3470869 0x76c03a41558402) (w 0x9443ca415984a2 0xa7c3d583308343 0x3c1288177023e 0x9440ac81a1107a)))) (q (q (q (w 0x11aa0acc251022e 0x21409281890252 0x234c052896d0862 0x56400782a908f6) (w 0x212c19f85a4810b 0x28c29e8545119a 0x21441e8797000e 0x2d1a042c00f02b2)) (q (w 0x1a4c1de81eb0d7a 0x13cc155823b079e 0x4045638a6d166a 0x2f0c4218531023e) (w 0x1c3ca847b1592 0x1e62094c00f0ca6 0x5320c4c79b0116 0x78c0f981fb067e))) (q (q (w 0x28d442088610d26 0x3c2a1853d0ca6 0x152c11d84e0829b 0x1bac5638a8f03f6) (w 0x150c2a28189029a 0xc6415582a30252 0x2140078159000a 0x4a414080308253)) (q (w 0x592042c00f010a 0x4bc497818503d6 0x9e41fb87fe8253 0x94c170817c829b) (w 0x41432184890096 0x40c11d83b10bb2 0x31640528883068e 0x1bc407b854b03f6))))) (q (q (q (q (w 0x1c2a2847b0c62 0x1bd438086af029a 0x151416f86f30df2 0x194c08b80070a86) (w 0x12e0428159001e 0x92c42685430061 0x3c042804b0ff6 0x11ec31b896e8063)) (q (w 0x216371818c8097 0xc433982d7098a 0x153c02940318c22 0x19cc2cb8d11043a) (w 0x3c2a181ab0826 0x1d41e0879480a7 0x296154800480eb 0x294188407580ea))) (q (q (w 0x1d418840a5862e 0x1c0188117062e 0x416003811680eb 0x188c3ca8287062d) (w 0x19cc00380310662 0x41401880a500ea 0xc4174831080eb 0x51c00780750a8a)) (q (w 0x3dc3cd40318062 0x150c42687ff04f2 0x66a052c117001e 0x129c2568b250c2a) (w 0x7ec660835b0896 0x50c3fd87fd08f6 0xc0c20e82510a7a 0x45c00785450066)))) (q (q (q (w 0x1d40188033814a 0x1d418180528063 0x8ec0ec40318062 0x1cac3a5804b061e) (w 0x11ec56486d10d1a 0x8f41a089088097 0x4bc50e87c70bba 0x1cac00281d880a7)) (q (w 0x2b2409287df1632 0x1c421847b0096 0x1d61078209042a 0x824029830f035d) (w 0x26cc3d580a70056 0x45c01886530662 0x762015c00f000e 0x2c64298829d0e56))) (q (q (w 0x2b2427981250fbe 0x83c015847b0096 0x210441e82150412 0x3c0038843022e) (w 0x19b464e402b8062 0x14c025886480a7 0x824107877d082e 0x2944268861042a)) (q (w 0x14f42a18545146a 0xc4103800f0056 0x854104804a8057 0xa2025c47b157e) (w 0x74c08340298c06 0x554198877705f6 0xc4103800f042a 0x1c01585970a36)))))) (q (q (q (q (w 0x1d408b4053820a 0x1c007803100a6 0x20fa029c007107a 0x151429e83310052) (w 0x14c0158251001e 0xac217808a8053 0x1d601480530a7a 0x151403a88590095)) (q (w 0xa4007803100a6 0x73a014c0530066 0x1e5c14082510106 0xa412587fb107a) (w 0x3c015805302f6 0xae11380298062 0x31d423882dd0025 0xac339820717ee))) (q (q (w 0x1e418281190832 0xa4018800f042a 0xae3088029098a 0xa40158003022d) (w 0xdbc10480ce8053 0x1e4c015c101023e 0x202441a80318552 0x3c4178cdd1072)) (q (w 0x155407140338052 0x5e40f984e91062 0x2a025c1e310a2 0x1d620b805394ba) (w 0x20e10380798216 0xa8c3ae83190eea 0x52c1b7804b0d26 0x20cc41a86530066)))) (q (q (q (w 0x3c4178cdd1072 0x20c18b404b8052 0x21ac3ba80330296 0xa4007882f0096) (w 0x28ac0ca80208067 0xa441c866d0c22 0x12417140218606 0x1e4a025c2a909ae)) (q (w 0xe9c02580838202 0x1d7426384c90026 0x20cc40488350552 0x20b40198021094e) (w 0x12e014800f105e 0x2dc34885b51539 0xf341c98a8f0442 0x135c1d584750f26))) (q (q (w 0x84025814b09aa 0x202441a8033094e 0xa44168833105e 0xa44164021801e) (w 0x12e09782548067 0x24f410480cf0f25 0x20e44048835038a 0xa400780211a0a)) (w 0x20e014882f0106 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15100207189),(2,4362502177),(3,6980034645),(4,12818817048),(5,132),(7,17114497064),(8,172881056735802094290874000286575810265134),(9,14631420108),(10,1013389639879270440),(12,2147688453),(13,29140413784069),(14,3837386693620959092741),(15,8560081975006121230376),(16,9408875428665696780353),(18,563017579560869933),(19,46733271146501),(20,17114497109),(21,2535563673063673692251136857546777),(22,70126110248360382821957830),(23,16980385985),(24,4300180353024088741422171781767209),(25,17114497110),(26,1876181),(27,16980287575),(28,139103322087612),(29,2576128482901764983543865538715666),(30,382835108002078727),(31,39034340671495),(32,69826370871355),(33,3910998008641085620268),(34,32039153918680209994088487),(36,563003285842657312),(37,257522056758416179545309093929),(41,114361021759633),(43,123154966519841),(45,9195003944),(46,9731907624),(47,9298185902041758228518),(48,122105418783589237266915360),(49,69823878667338338674319400),(50,127002787954728),(51,1843393),(52,604186074354943536038498705433),(53,1416267481563032150045984118791972550156320800),(55,584377824689260301902013677588),(56,8032143720095996112946961548836881),(57,9408979022453115945148),(58,11812470929),(59,119860458823823),(60,1441937),(61,140203236532264),(62,139649050722388),(63,2072769),(64,77380550686333686760734917),(65,9408848400463614713909),(66,9445881518899301433534),(67,563017030543646797),(68,105561505751093),(69,15504023604),(70,8560329651540653170728),(72,16980410468),(77,73752592410659409078820916),(78,490925348289355796),(80,53882311630898),(83,139103523471460),(84,5598247137599339362155264351576068),(85,170158465513752716509821867795534577811460),(86,10000310324),(87,1745045),(88,9999908916),(89,117107988668468),(96,139103723774005),(97,145691330953243),(99,137454054760658),(100,123709286776896),(101,1139534415010627600),(102,138000320208948),(104,1139527817807560725),(106,314474552821496176064613228569),(107,1908776),(108,314474552821496182661750202385),(109,8322211907),(110,436899747228942415),(112,8322375767),(115,16783207357379012012678742896518774790),(116,1004423675800354956),(117,4612122914324849532953),(119,17181958363),(121,6510305367),(122,69827377856572),(123,436896998315434009),(124,9408979012007151009878),(129,67076048461901),(132,68726724976693),(137,11419163618633396061733883742707852907070575812614),(141,123709353992340),(142,140750441676852),(143,436884902009765913),(144,138552760303716),(145,56631627399206),(148,727940178934704271236513792041),(149,463926289976598566),(150,238718270792998917),(154,4612154448320548741165),(156,563017030140936269),(157,2555893127110155823973395023069209),(158,10773348927599370608644),(159,95118829191208),(160,122407133819733020384477188),(162,90718635196456),(164,1040457422299242536),(167,8275485590898055752009130818682912),(168,125905155432500),(169,97926681120450758465191940),(171,117112150016204),(173,123153624596567),(176,463926292795170823),(177,1324083581899038726),(179,11745419304),(180,117105035632664),(181,15503515688),(182,4021840609816753848364),(183,1153045213625303244),(184,105565531840553),(185,20937876497287605657161592192580812820),(186,4612140932571314167849),(187,8412152194057900466201),(188,3837386693622905561120),(193,68726724984883),(195,572025879065714767),(197,33551455035463848864268334),(199,32946918338680239438708780),(200,2576175538225075449395465035399212),(201,15052975560844552863820),(203,1144052851065667644),(204,572025879065534511),(206,8560118003803140194344),(207,8560118009300832550952),(209,137451705696443),(211,572014334193311791),(212,563009331411722260),(213,126458938425446),(214,572025876515356719),(216,4685968447862754230310),(217,68175560081432),(218,1148548762098712766),(219,17114652865),(220,15101239429),(221,9408830365177337749556),(222,1135033564229763177),(224,12483674284),(225,139095066730549),(226,562985691106353184),(227,262462633281675482617090310160),(229,8523571287),(230,309515235771033296773925142548),(232,77379554463064067940032672),(234,17114554581),(235,534854476883351222128501760041),(238,139654957006974),(239,138554371768461),(240,463926289104052231),(242,139102449172496),(246,2555846084784310768201623002365996),(247,1416241617112322244216841236728353577943375890),(248,139103590686806),(250,106114751766568),(251,140202833780944),(252,8456421440),(254,9408776314285026508852),(255,65289853135170858824146985),(257,68727664648261),(262,8560118007651565338664),(264,14610298719827592028177),(265,292766964148019217),(268,1139534415548506272),(269,106114751782952),(271,11879702568),(272,6308945939),(273,139103053717600),(276,12953460776),(277,144290691023948328637542991201064695513092),(278,1139534415010627648),(279,12483698833),(281,15638241320),(282,11879456808),(289,1000293939749523462320833110033),(290,1466420),(291,56630687997993),(294,122106193731489567057715232),(295,95118494408840),(296,8322211925),(302,15638257704),(303,307042075775556673538286297134),(304,12953526312),(305,37782916828106973918961705),(307,15436054630),(308,12415565864),(309,9002839868169239298100),(310,9002857882567748780084),(311,1040432680804614184),(312,454892702644117542),(313,571992889958408224),(314,68723436593172),(316,1581108),(317,5839142991),(318,37782658488095159175290900),(319,4095636603756207259692),(320,1008864047334326313),(321,77078024051996352979517612),(324,4021840619162602684460),(325,1148541615004549206),(327,37782769240639186508480532),(328,20771337627079353500935763046810386440),(329,140204176105638),(330,172884213733463819398723349341585698930732),(332,140200686108712),(343,140202632290356),(345,11678351515),(346,2576175536712479175697799565393940),(347,12953559214),(348,936844940499099784),(349,572013784035155975),(350,8560329672983143260247),(351,56631157776391),(352,16912449621),(353,1035951073892573280),(355,140203236532443),(356,15101239320),(357,9445804949459567386829),(358,15101075496),(359,116561118298176),(360,16980090932),(362,140752857964720),(371,15100207128),(373,786456),(380,1564844),(382,29139474259987),(394,31435871794158843229233184),(402,9445602263833815384224),(408,16913170556),(418,572025875709927444),(427,120959232516244),(428,35736879570961),(433,1468220762757849094),(434,1468229558850871302),(438,4685945929314459148375),(439,562985690569449504),(443,4686036001857030864941),(451,572010484829118496),(452,572025878663061551),(457,15053020595190753755202),(465,4612122903329531928601),(468,1035953271506542656),(469,53332622811168),(471,2109578592655568337670221215186950),(480,436884902143983641),(483,16980377696),(486,468430991934496847),(490,572025878663061583),(500,123709823819969),(506,2515281263461055152098503842873376),(509,1013430876934627488),(513,292763115857379348),(515,563017030409134125),(518,140752589643984),(527,4021768548371941965830),(531,2150158273189152981948456065581074),(533,68725651234869),(547,9261364524272049627284),(565,490947339595644932),(569,16443416628),(579,8302030245798761463872),(580,562979093835259945),(584,257522056647699677509469937670),(600,16443547700),(604,9335065933273747816608),(605,454899300049461268),(606,1148541614534819985),(623,139653077958782),(625,382841706414252057),(632,14631444613),(635,37782953708079925550268453),(640,13503588686185123004494),(643,139103255036000),(655,123709890871429),(660,140200686092337),(663,572025879535558743),(669,4095636594410358423596),(693,53329065615377),(698,13429792686745225437225),(699,140204243140801),(705,64077680562490220864774169),(706,1010196854899879905402200621122),(714,1648386740299874350),(725,140200686092474),(726,864795043981426740),(728,14905446628856040955950),(729,139100570034228),(738,12685000756),(756,9002839868169843277876),(791,959367887646474292),(804,1031425481684066356),(808,382838957635182617),(812,311992928832496105195600969769),(814,38388006918186353922916405),(818,140199611998260),(824,139103590686772),(827,140754468692020),(830,269902968640626434002379194434),(835,14499438108649850052614),(836,1787965337157812228),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,4649056922773817245740),(845,38388006931717495716503634),(846,549493036112060435),(850,3252501),(853,3219739),(854,238713322386694149),(859,3252517),(868,1769972931565568044),(869,1787960941393371154),(870,1783483730447679532),(872,1819512527466643500),(873,1842030525603495980),(884,572025328839942191),(887,69827377356839),(888,5704802357),(891,21103644601263457654040081686669410348),(897,3252549),(899,3318085),(901,8707854109071898083461),(903,3252551),(904,1044962118283944007),(905,3318087),(908,1144040764491153513),(909,14610298737421724516418),(913,101553347939368098071150657),(915,31435797845041965414162437),(917,3318097),(920,1035953273654026336),(921,15089733919008555704326),(938,16912515196),(942,436884902009708561),(944,1081430),(947,15033466976),(953,3984965149811403989012),(960,14905541226988472623148),(982,1000287590675154024491852832804),(984,314474552821496191459587948569),(1007,68726255427661),(1018,2150098844208105591415719610859524),(1029,2150098844208105591415721020260358),(1039,563003284902903825),(1041,1002751381052680664796064972806),(1045,17282012711237326575327518455906025508),(1058,3837377684775725506565),(1077,436884902143926289),(1079,139103590695076),(1082,46732801212441),(1085,69827377741886),(1090,8302021240249244057760),(1091,3837386691973973352455),(1092,69827377725500),(1093,144296839433610434885571216589253932892164),(1095,1067469668241670228),(1104,69827377872990),(1106,262474421489161483201370275844),(1108,69827377872958),(1117,140204713083100),(1119,17114456257),(1120,262470492037476332793191841836),(1126,47834460618772),(1132,98531513050719486512644174),(1134,140754468577468),(1138,127005942497455),(1142,69825498669118),(1143,46733808001044),(1150,17593863905287),(1160,743151116342337574),(1161,105181232211864157782966348),(1163,32989308690452),(1168,7121298997547969659040),(1169,572010484829143110),(1171,1031448024491663508),(1172,16980091054),(1174,8214690355266556165292223898001429),(1177,69827377856604),(1180,77380550686333686760734924),(1183,21442154627079),(1184,140750441873584),(1187,67626139820052),(1189,77380550686333686760472748),(1191,22542136057873),(1193,38387896237737305700835372),(1194,1071984268622536753),(1197,22541666254855),(1199,14942245541958624911366),(1201,563000535318700052),(1203,563007134804615245),(1213,722987208486467894123423760388),(1215,69825297104947),(1216,262473513614020486333089488900),(1224,140203236368577),(1226,238708374114467845),(1232,1040437078246555688),(1237,1044953875101622408),(1238,15503843494),(1248,119988322751634853836505092),(1253,486445391383175204),(1254,9003033546046249164948),(1258,69827377741871),(1268,8117414164831204016276),(1270,69825498636373),(1280,1148553160883183793),(1286,32040223973969267557703684),(1288,436895897461628953),(1291,68723436593188),(1294,454896551270432809),(1302,4612172464368527310884),(1303,382843355748802580),(1311,436871705521192977),(1316,572010485097603104),(1329,1148524020469465248),(1333,4685909894469454929945),(1334,563003285440167968),(1335,16912310332),(1339,8389484636),(1342,3837377657284981891077),(1344,572024229798355023),(1345,69827176046639),(1351,22542136057863),(1358,32039854998555396720312336),(1363,25389877416323669033009156),(1365,1071983716719779985),(1368,32038858743756181790359570),(1369,292756517445337105),(1376,572025876515348512),(1379,382828510462550021),(1383,3837386691975785865248),(1389,486445941273698372),(1395,468429892825489444),(1398,139103590686896),(1400,463926291520200745),(1404,127558852821167),(1405,69825297129531),(1409,626471413061253009550160543838),(1416,3837386660635610390535),(1418,572024229395554336),(1433,125356137914468),(1435,1153060608197533870),(1441,119688342092277903713206338),(1442,1108013067185807526),(1449,1062977070777933988),(1456,5839044627),(1463,468430992672694351),(1467,32040297760945562395926534),(1469,563017030878896181),(1474,139103590449316),(1499,563003285842878496),(1502,15101239489),(1504,32040297616812779986280454),(1505,68725986992195),(1506,53330676228116),(1513,55529833930793),(1515,69825498636355),(1517,712771),(1531,1153045214564941984),(1537,1013431976714764496),(1539,923334691372802184),(1553,140204511707358),(1556,9335178535360133562461),(1558,7181320242),(1564,140203236311206),(1565,123616465476733269268643844),(1569,1040435979876712614),(1570,5839167558),(1571,8818588628805050040516),(1575,88859885128367218314510342),(1581,563017029805056045),(1591,10773348927599706152964),(1595,292763115857453076),(1598,69826371084375),(1600,2576128491667288936085707345477676),(1608,19948751844240868136501252),(1611,1153060608801571021),(1615,454892702778335252),(1632,140203236565190),(1635,9445881521099197178046),(1644,572025877991931983),(1651,990895282853200005),(1666,17114833127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x334141854f15f1 0x6d42f285f70016 0x165c04183031846 0x29f455340a58042) (w 0x2aaa066c2151566 0x3343ba81bb0cca 0x1e4c0588a8f0442 0x20c426a84710066)) (q (w 0x129c041808b000a 0x20bc0078809014a 0x8601480210b2e 0x184433983030109) (w 0x8601084c50042 0x22c68280311071 0x15144188809106a 0x3c01085431066))) (q (q (w 0xb2c00940318052 0xce2cb8673058e 0xd9c0198031105d 0x151441988311982) (w 0xa400780210a86 0x15546238a008043 0x102433a82d50696 0x39c14f85288063)) (q (w 0xc44188af10096 0x15dc2538221057e 0x1fdc41985431012 0xa4416800f0042) (w 0x3b408e400f874e 0x3bc009800f055e 0x18443c98455117e 0xa401087f70cea)))) (q (q (q (w 0x22fc4c88012801f 0x19d417b8cc70c52 0x3c2cb80210fee 0x19c3fb400f8052) (w 0xa4010800f0063 0x6940c78108801f 0x301c03b808e8043 0x101400940298216)) (q (w 0x8d460380290067 0x122450e816c80ef 0x21613a82b48107 0x4a03bc10b00ed) (w 0x1b32047c4a1091e 0x11aa052c2a5055a 0x10dc31d85df025a 0x28c4a380a30866))) (q (q (w 0x4340fa8324819b 0xec446040cf9282 0x3b6588868e81c7 0x12cc43d89d50085) (w 0x4162f2844681df 0x194c130806500c5 0x19620981f680c7 0x742083c10d1241)) (q (w 0x45e33f841308a6 0x18f208ec0ff11f9 0x49630b88890cfa 0x1e02096c1b90015) (w 0x14d20a1c3130426 0x5ac61c8293139a 0x51e06b86110b2e 0x2504067821b056d))))) (q (q (q (q (w 0x52e0fa81c0819f 0x298c45f808f06ad 0x55623a842a829b 0x4a02dc05b0015) (w 0x3dc42a4159910a 0x160c41e41659076 0x133c11088a482f7 0x94c321417d88fa)) (q (w 0x6b44054189945a 0x656124822e831b 0x1fe20cdc0350f31 0x1bc4404402f805e) (w 0x69611688388343 0x6be328898104b5 0x11629280450a4d 0x211a0dac16704ed))) (q (q (w 0x86c0a5402f805e 0xbbc13b83210492 0x60c12b414b84c2 0x21ec13f88a88307) (w 0x24b43a841b98086 0x6ee08485750766 0x13da0dfc08d04cd 0x15cc07a41c9884e)) (q (w 0x2d0c28041cf855a 0x9d40dc41d18eb2 0x78c08341d3868a 0x213a0ecc2ef04c2) (w 0x1d9a0edc5610a5e 0x1e04203884b0292 0x354496884d105e 0xecc18380890cba)))) (q (q (q (w 0x185c5bd82a91112 0x78e5eb88108293 0x10ac23a81c90041 0x8611e8a170212) (w 0x7260d382db0781 0x4a0f4c2a1122d 0xdc06541f38432 0xab404e818283ef)) (q (w 0x23042678ac0813b 0x185c54084750dee 0x2a0c37782708307 0xbc41e41fb8c2e) (w 0x80603f87f8805f 0x17403b4205908e 0x13c42bf870a80ef 0xd44068842902ae))) (q (q (w 0x3462518761016e 0x2d1406888751059 0x974423816b0c26 0x24a2068c10104ce) (w 0x19e401c8c970b36 0x19e45a2816f0073 0x20f40b586130826 0x344133825d108e)) (q (w 0x1fc3fb40d1840a 0x5be682884880ff 0x6fc102c12d02b5 0x6fe133825d0662) (w 0x26b404780af028d 0x1940ad408f82d6 0x6fc0478870828f 0x3440e182670662)))))) (q (q (q (q (q (w 0x6fe07e80ca81a3 0x802019c40b0065 0x1a3a0e1c2670182 0x9343568099151e) (w 0x20344218101178a 0xe425f80128427 0x46425c854f0432 0x28c5598777082a)) (q (w 0x20f424e812d105a 0x30406881c30426 0x3040b7403984ce 0x71a01cc2670072) (w 0x9c411e897f03ce 0xaf442e815d193e 0x21a451f854f006a 0x30642384af0662))) (q (q (w 0x13541d587350909 0x13405a87330396 0x57409785450302 0x153c01a82bd10ba) (w 0x99c06884af0182 0x211c1288331104a 0x19c0ad404d8072 0xe44028847009a)) (q (w 0x404110803a809b 0x13410280b5895e 0xcc4434882501a2 0x99a026c039108e) (w 0x20140268871036e 0xc243d640c18072 0x1a3c36280610252 0x2174097854505fa)))) (q (q (q (w 0x40454786ad006a 0xcc4434882501a2 0x21c40a380c10072 0xe44238331009a) (w 0x1bc14f8c288073 0x1a42fa80a304ae 0xd441f404d8c06 0x94401b807e80d3)) (q (w 0x384421406f8402 0x3062d8814280ff 0x1a3c34b80bb00aa 0xd441f81e10d0e) (w 0x7245e2809f0132 0x34601b880d0202 0xdc068853f00d1 0x386508882c81a3))) (q (q (w 0x79402388230181 0xd6c06b80770706 0xfc422b84231246 0xe1c11084d707ea) (w 0x38412884af0576 0x3440d081010392 0xe1c1b683f48233 0x4640708251095e)) (q (w 0x132c06881a108aa 0x1fc01c806f0202 0x212425188ba81a3 0x772070c0370c0a) (w 0x3860708119801e 0xbf40f740d181a2 0x28c47741298a86 0x15e4416833f009a))))) (q (q (q (q (w 0x24401a8b850aaa 0x2d40948127025e 0x2032026c07f0202 0xe402680db81b6) (w 0x13607080d100de 0x28c01f803d0245 0xc01b81a4807b 0x6c2017c3c7005e)) (q (w 0x150c2c7815f0dd2 0x313c2c6836280df 0x6c2ee8045808a 0x1afc36887130002) (w 0x642181e90d92 0x6e01f893f0a55 0x25ec2ee823f0d1e 0x1b4434686b30002))) (q (q (w 0x2e2000c1e91086 0x8fc099801b1922 0x3f412b825b0bba 0x60008403054e) (w 0x1afc36887130089 0x1c3c39d401b8d92 0x14941e988d9096e 0x196c32f85d50c3a)) (q (w 0x6a01fc58f05b6 0x4275803d0976 0x4b4416400189c6 0x23f43474045878e) (w 0x30405b809f0132 0x11401b80cb037e 0x1161e3807f005e 0xfc18b8037037d)))) (q (q (q (w 0xbc02281a705b6 0xfc0004045878e 0xf1c02280030146 0xe4026802f00fe) (w 0x2bb410f8b368003 0x14fc1e380910cf2 0x601c804d0002 0x211401e82fd0d1d)) (q (w 0x7c201ec12f09d6 0x2acc04883c703ee 0x6fc01d403f805e 0xfc04b8099124e) (w 0x36c03f849d0122 0x39a01dc3c7005e 0x272c1d8849104be 0x4bc5788b1105fa))) (q (q (w 0x1bc06d802f0076 0x7c4048403b8a86 0x31dc368803d078e 0xec00180a309c6) (w 0x150c037807f078e 0x13406d802f0002 0x34c08d40018072 0x3e420984dd0516)) (q (w 0x114c42480730cde 0xf1c01b86050446 0x602680010232 0x41c02d8167033d) (w 0x2014017c26105de 0x201411480d70002 0x2041bf403b8002 0x16c1ad80d7006a))))))) (q (q (q (q (q (q (w 0x108c63e89230b16 0xe1c26b83f507e2 0xec18381010d02 0x132c3298869104a) (w 0x442384af1072 0x1e0c11b8074807b 0x2d4402810d147e 0x272a01fc82510d2)) (q (w 0x21740978af1083e 0x88401e803f006a 0x20e442384af0576 0x416080390002) (w 0x214c0968838807b 0x41608001007a 0x98433a80ce807b 0x58c2ca805e807f))) (q (q (w 0x2b3c34386bf0eae 0x217427581e102f2 0xec0808bc5006a 0x21c400781bd104a) (w 0xe4000803d0a36 0x11603288528077 0xf4438800f0076 0x8dc029403b8002)) (q (w 0x754019804d8222 0x20140078a3f0f06 0xa7c1d3804a8067 0x22fc0a6885d0026) (w 0x3c0ea8251006a 0x20140198097021a 0x21c428d800f037a 0xf442380390076)))) (q (q (q (w 0x287409040338002 0x21a42d882e5047a 0x5fa029c871001e 0x57c104811f04a6) (w 0x1a3c379806100a6 0x1ab405b80990d0e 0x20940198101151e 0x21c400781bd10d2)) (q (w 0xf401c803b0a36 0x21c400780450002 0xba000c001007a 0xce3fc802f8452) (w 0x4201cc84104ba 0x4e41ea818b02aa 0x12bc1c4852f10f6 0x132c01c8bd703b6))) (q (q (w 0x2032008c0010c2e 0xc1c04480d517ae 0x18a008c0010022 0x212401cc00f006a) (w 0xee00888410ff2 0x132c0bd808f1091 0x44420803b0002 0x1ffc01f88668077)) (q (w 0x1f4130819c807b 0x5ac02d808f100e 0xec01e825d01ee 0x3c41d403d8022) (w 0xec07b803d008b 0x4743be403d8022 0x75409d811300ee 0x3dc022881910ce))))) (q (q (q (q (w 0xaa408f83070112 0x7a029c101038a 0x14c12e816b00b6 0x81c3498a17024e) (w 0x22408f81c503ce 0xc1c15481010746 0x4008803b007a 0x7e20b804c8023)) (q (w 0x2d4a01dc7fd0ef6 0x35c019403d8466 0x13606b802e8067 0xc1c044880d01a9) (w 0x13ac567802080a7 0x15bc01e883f0a7e 0x42404c847d024e 0x203413a842b142e))) (q (q (w 0x79c0298693008a 0xe8c044811f038a 0xc1c154810101d6 0x8600880010066) (w 0xe4c05284751111 0x21404f87330d12 0x354110887b0272 0x2a040ed8389095e)) (q (w 0x132c30b82bb17ae 0xf623e85848067 0x18642318221017d 0x114202fc4a90846) (w 0x18607984cf02fa 0x18e25683cd09ad 0xa3a037c0350075 0xf4348806f026e)))) (q (q (q (w 0x1cc1ae845080e7 0x11426782bf0442 0x2dc07f80f70066 0x7609b801c80e7) (w 0x15411f80c30129 0x112405c801d1922 0x1c9200ec3610952 0x2a741fc805f0d56)) (q (w 0x7b400e84d312ce 0x7604e82750066 0x7402acb6f01b9 0x114039806f09d6) (w 0x2dc07f80f70066 0x7429f806e803b 0xcc02280b701fe 0x474399401d81ee))) (q (q (w 0x17c01e814e80bf 0x221c05d405f903e 0x22943998c3b0bb6 0x27c23e8475007a) (w 0x1ba039c0630132 0x13642548a9d12ce 0x18c02f807309aa 0x7407b8033008a)) (q (w 0x11402f806e80eb 0x14fc00e80f70066 0xfcc037407f80ea 0x14fc03f84ad09ae) (w 0x3dc019804500ea 0x6242b888a480eb 0x26404f806f03da 0x9462d407f8856)))))) (q (q (q (q (q (w 0x13ac02a807e804b 0x184012806f0a7e 0x27c03a80ff01e6 0x3dc0198045003a) (w 0x7402687f2803b 0x7600880210002 0x59c67381f50565 0x4340a5800b0642)) (q (w 0x984238829f0c22 0x29dc537886d05de 0xcc318801d0112 0x7600080110042) (w 0x404039853f0275 0x1782012c3070112 0x186c0128333066a 0x1a4c11e82750856))) (q (q (w 0x22408f81c503ce 0xc1c15481010746 0x440108033003a 0x2ef43fc40118002) (w 0x8603387f8803b 0x4a012c011107a 0xfec0828157018e 0x43c24b84530236)) (q (w 0x1fec01c885480ab 0x1944034039909a 0x1fec11481d880c3 0x114c2438c0280df) (w 0x1ffc4d080c9135a 0x129c037841300ce 0x201a037c1d313aa 0xe403387ff00f6)))) (q (q (q (w 0x974017403980de 0x1fda037c84d0ff6 0x1d602a8073859a 0xe404b80a300de) (w 0x1fea01cc0110002 0xa543fe406f809a 0xd403383a90fe6 0x15c456d407b8a36)) (q (w 0x1ec1d487fd0406 0xc018803500ce 0x27413a80ef00de 0x1ba03dc6170a36) (w 0x1ec04b80a300ea 0x1fec01f885480df 0xc40338060807f 0x1bc01f80618006))) (q (q (w 0x4400080250072 0xc08b8834804b 0x200442781151086 0x152012c011004a) (w 0x540054039812e 0x24b4121877500ba 0xecc18380890072 0xc154888901ea)) (q (w 0x1b4c39a8912802b 0xc00a81e9013a 0xecc0d683070112 0x56154888901ea) (w 0x254a01fc0a30291 0x95c64085df19b2 0x197416c803f013a 0x185c18380891022))))) (q (q (q (q (w 0x222407a83b3035a 0x11200ac0150552 0x15a01fc003025a 0x23c007405580ee) (w 0xfc426885500bb 0x40088025002a 0x90c03b8774802b 0x684092892d08ae)) (q (w 0x61c18380890072 0xaa444480f50766 0xafc3fa406f8006 0x313a03ac38f0966) (w 0x1d446088a5001a 0x8fc09b86bf0a7e 0x96c364816d0bba 0x2240f4809d04ae))) (q (q (w 0xecc0c38199060e 0x36154888901ea 0x115c12180770ef1 0x1bc4088125125a) (w 0x61c1d9800d0146 0x224154888901ea 0xe4022400d860e 0x2841d9819280df)) (q (w 0x78411e81090e66 0x1dc02b822b0156 0xaa404f809903aa 0x10b418380891022) (w 0xd442584eb026a 0x146c42a800f0586 0x4400a800d007e 0x15203ac001004a)))) (q (q (q (w 0x1d40b9831303aa 0xb0c42584eb026a 0xfc42a800f006a 0x22400a851b001a) (w 0x9415483070022 0xe4416400d8002 0x4441e800d0146 0x26ac0ac4015801a)) (q (w 0xfec02d80d70826 0xfe2298497021e 0x96c27f81ad035d 0x27442181a9145e) (w 0x20b2013c2a9004e 0x540068027007e 0x4441e8001004a 0x1944244015801a))) (q (q (w 0x9e0078848804b 0x3400a883d004a 0x7fc034400d8022 0x4006801d08a6) (w 0x6b409781cc8023 0x258c23f809d04b6 0x8441682a90146 0x46000800d0022)) (q (w 0x1dda00ac0531079 0x20f43fc8a3f003e 0x3b40dc401d802a 0x7ec0e78a170da2) (w 0x203441f812f0a8a 0x27c00a80351086 0x9f200ac01d0132 0x23b4071401d8146)))))))) (q (q (q (q (q (q (q (w 0x10c5408af11396 0x7ec0e78a170372 0x332010c617025e 0x96051847b013a) (w 0x68406a8021105a 0x3400a883d1086 0xa52008c0110002 0x285c0dc80ef0ae2)) (q (w 0x7fc0fd81cf03ae 0x63200ac12f0a8a 0x19c3fe403f8552 0x2740e64043806a) (w 0x2dec0d683b30072 0x5402182a91112 0x205200ac4530c2e 0x5600a8bd3006a))) (q (q (w 0x22453b847107d1 0x27401f4015802a 0x3364092403992b6 0xfe04185df0396) (w 0x6b41d980390376 0xc4154888916f6 0x20d40d084cb0c2e 0xfa00ac0150006)) (q (w 0x2dec0d681bb0766 0xc630b82a91112 0x400680150021 0x15c414a81b8802b) (w 0x2742a281fb0ee6 0x5c3b3403f84ea 0x23340818cd9141a 0x212c01a882f083a)))) (q (q (q (w 0x27413a80ef0c2e 0x74a00bc1db0072 0xfc00b83890066 0x27413a803901de) (w 0x584344401783b6 0x73c50b81b90d9a 0xd4425812f03f6 0x28c0ed8031105e)) (q (w 0x62a018c099013e 0xcc1ea81390396 0x185c1c4852f095e 0x540f180170062) (w 0x4600680010022 0x114c42484bd0eed 0x3c26f40158826 0x1ba00acab3002a))) (q (q (w 0x7e200bc0110146 0x440068017002a 0x47c0e28658802b 0x285c15481010746) (w 0xd441f81f9025e 0x7401240179086 0x20f400b800f1076 0x440068001002a)) (q (w 0x114c0ff8060802b 0x217a00bc003008a 0x11400b803500ca 0xecc02540178006) (w 0x5200ec26302ea 0x40068011002e 0xaa42a2801c802f 0x212c40a802a803b))))) (q (q (q (q (w 0x400e80350552 0x10b400b8015001a 0x5d423e804a804b 0x222c5e0402b8a8a) (w 0x6140c08a8f0416 0x1e1402880ff132a 0x201c01582ad003e 0x15145e9842d10aa)) (q (w 0x7e0978a1705fa 0x4bc0ba8ae70095 0x105c014402b8a8a 0xa61488771008e) (w 0x3fc10889951381 0x2f4c103802900a2 0x4bc50b82fd0a8a 0x1dc40ca80288063))) (q (q (w 0x6140ae805104ee 0x754181803104e2 0x18442a287fb02e2 0x4bc50b8011003e) (w 0x5400b80250002 0x18ac0d14029801a 0xa417780318b56 0x400f802b053e)) (q (w 0x5c00a8011001a 0x1c200fc025085a 0x17c547868907e6 0x28fc07f89950132) (w 0x212c40a803b00a2 0x40128035003e 0x3600b8015001a 0x21b417b829f0061)))) (q (q (q (w 0x18c4006808914de 0x592000c0110002 0x5400b8001001e 0x363ca80018022) (w 0x234008c00105d5 0x1e8a00ac00d01ae 0x56000801500ba 0x1e3c15481831111)) (q (w 0x1e3200bc0010f3a 0xe2409c8017005e 0x6cc275861706ee 0x35c216819b02d2) (w 0x12bc00080150f36 0x1a6a00bc011001a 0x7e1288007083a 0x12bc00f80170f25))) (q (q (w 0x4400080150f36 0x8c0544017801a 0x1c6c50b861b0d4a 0xc5440f81730d26) (w 0x15c03183130092 0x1e740ea80770ed2 0x66c27581350996 0xaa400a879b02d2)) (q (w 0x10b40d9878f0f1a 0x400b87a3001e 0x2414c800d0022 0x1e8c007842d0366) (w 0x560068001002e 0x8200bc2510365 0x1c00e879d0f1e 0x5c00a80110a8a)))))) (q (q (q (q (q (w 0x1e8a00fc001001a 0xa7c004801f0062 0x1c015801d0f1a 0x3400b80150a8a) (w 0x27b43d140158002 0x540cd800f0f26 0x60088001001a 0xeba006c3ad031d)) (q (w 0x166400940118002 0x222414480f4802b 0x1364255800c803b 0x2f2006cb1509aa) (w 0x42c0fe401f809e 0x16400540218002 0x96000826a8047 0x2ca014c00104d9))) (q (q (w 0x4239402b8002 0xc600084b0805f 0x4f2019c0010489 0x40a840398002) (w 0xfe00082d08077 0x16ca021c0010b59 0x42e240498002 0x13e00085e88097)) (q (w 0x2ac2029c0010d95 0x455340558002 0x166000817680af 0x192202dc0010c5d) (w 0x4332405d8002 0x186000867080bf 0x31ba031c0010ced 0x43d840698002)))) (q (q (q (w 0x1c6000808a80df 0x2c203ac00104f1 0x405640778002 0x1fe000814480f7) (w 0x9a2002c0010009 0x409f40818002 0x21600082808107 0x2a000c0010135)) (q (w 0xec005407b80f6 0x17400540898052 0x24ca02ec0810066 0x10840a9400d801a) (w 0x257c0a0868f08f2 0x11ec006408b8e0e 0x54a006cbc30c2e 0x1a3c0a0842108fe))) (q (q (w 0x219a046c4f312be 0x11402e8071048e 0x2c42047c00f006a 0x1b4435b808b00d2) (w 0x17342c580410d9a 0x83c10a8777082e 0x9cc2a184f3040e 0x20344218555158e)) (q (w 0x1743ca80711082 0x1401a882d004e 0xa401d87608083 0xcc01880b7012e) (w 0x141c0208319053e 0x143ca80350af2 0xee01a833103e2 0x1c0c01c8b110119))))) (q (q (q (q (w 0x2b0436686d10d6e 0x9cc563803b06de 0x1427980270a86 0x20344218035105a) (w 0x1743ca80711082 0xee01a87928073 0x17403882470f35 0x79201dc0390076)) (q (w 0x81c117818500a2 0x162c43785cd024e 0x193c58185f50c4e 0x155402e80350062) (w 0x135c23883f1007e 0x150c00284af14d6 0x17403880351066 0x104030882e8083))) (q (q (w 0x1142798331111e 0xee01d8039006a 0xcc01880770111 0x2b041b7801d053e) (w 0x13cc02282730076 0x7602e8005006a 0x1c1b7800d0109 0x94402e800509e6)) (q (w 0x740018039003a 0xe401a808f0072 0x1ffc2a182ce801b 0x3402e8071006a) (w 0x1fc012400d80ea 0x1d8400ec02f0056 0x20b43ca80590102 0x9641e800d0066)))) (q (q (q (w 0x204015c0490015 0x2c5406c8a9c8063 0xcc430b87df14da 0x29243ca80590062) (w 0x20fc421883d000a 0x9421687f9101a 0x5c012c075001a 0x64439587228063)) (q (w 0x16341bb81390f02 0x21ec45082d90ac2 0x185c257853f09d6 0xd6006878f0f32) (w 0xcc040800904ed 0xd43cd816b0c26 0xc601280310f1a 0xcc01b801d0ea9))) (q (q (w 0xac19840358102 0xae0128081006a 0x135c06c84751539 0x78c0ed8b1514d6) (w 0x9425781010272 0x87c4a540358c2e 0x162c057805b009e 0x18c425788a101ae)) (q (w 0x3401780810066 0x20c1064039804a 0xea40b58c4305f2 0xd401c82cf0a7a) (w 0x1a0401880330102 0x34329802b0c62 0x9401b87a08057 0x148c09580548063))))))) (q (q (q (q (q (q (w 0x23b463e80a10896 0xd627584af0846 0xe6080825107e9 0x74429d87270d11) (w 0xd630e8c7d006a 0xe1c53583ab0072 0x9cc547822115f6 0x217443488250a8a)) (q (w 0xdc0068101095e 0xe401b88048073 0xc601580250062 0xe1c1d5803507e9) (w 0x2a3c1108a6b04e6 0x151457d87930202 0x29c3fb88351012 0x12bc12880310662))) (q (q (w 0xc600680250056 0x4e41c4836f00d5 0x1401ac4af0c2e 0x1e343c7802503b6) (w 0xd201cc0310056 0xd601281e303b6 0x253c54e403b8202 0x10625784d7070e)) (q (w 0xae4127804313d1 0x3fc3b884170046 0x20043f9804101f6 0x11c423a847d015e) (w 0xe401d880100de 0xc4012802b095e 0xd600280348073 0x343fe8545059d)))) (q (q (q (w 0xc401c80350077 0x92015c0750056 0x1d9a018c02b02b6 0xac0198081003a) (w 0x1784211882a806b 0x1a3c029813114fa 0x109434e80b68073 0x204427581870072)) (q (w 0x1b443cb8a8f010a 0x185c20382730d9a 0x14560884f1096 0x34012802b0ff6) (w 0x2d8413d83648083 0x7a021ca8f084a 0x10c34780118022 0x1b4438980411782))) (q (q (w 0xd40428273151e 0x212c20380051582 0x10b442788110f2e 0xac3fd80310c2e) (w 0x7e03a800d004a 0xb5c62287111151 0x1cc4040816b1886 0x944003853d010a)) (q (w 0xcc012801f105e 0x20fa00fc00d0056 0x740054025801a 0x4b4418401d8066) (w 0x34012801f0006 0xa5423b8140804b 0x7ca015c7df03c2 0x18c0f94031821e))))) (q (q (q (q (w 0xc201ac679093a 0x127401f806311ba 0x211c00f80318cf2 0x6640f0801a8083) (w 0x185c2038ac109d6 0x3c428f8ce68037 0x2d1413b804b0ec2 0x2104309816b11ca)) (q (w 0x210c00f810f0036 0x20406b80050066 0x65c14f80e88037 0x162c2e4856f03be) (w 0x194c5fb84a71142 0x3400f810f0c62 0x126c00a89388093 0x18c400f840d0092))) (q (q (w 0x179c57c4015801a 0x314000806d0382 0xcc06f80e50016 0x166c4aa400180f6) (w 0xa7c02580f50632 0xb41b380128017 0x426d848b0936 0x153c03d80150016)) (q (w 0x20b4563802b1082 0x104c406812d021e 0x6c13986d1003e 0x210c30b84070f2a) (w 0x1402080251582 0x9ba000c7f9001a 0x2ec18b8047040e 0x5ac13b82d7000a)))) (q (q (q (w 0x2e01980810c26 0x429f85451082 0x19c3fc80250f2a 0xb9c00f4001803e) (w 0x4b400f40138002 0xfc46e8034802b 0x43c00e83310cf2 0x14c2f0401b803e)) (q (w 0x320436684230442 0x21c0cc81871182 0x2c56081ab09d6 0x5441a8809000a) (w 0xc00d8617080e 0x6e0128001003e 0x20400d801500e5 0x4c000801f0006))) (q (q (w 0x5401883308037 0x88401c402b803e 0x13ac04381871902 0x430b80250a8a) (w 0x1a22016c6d10d9a 0x2f0438a80430022 0xb454786d30d9a 0x1454782731582)) (q (w 0x4c00a88351012 0xc0158617080e 0x9400d8545003e 0x19c01d40018002) (w 0x6c00f8001002a 0xe040801c8003 0x1e843ca80370231 0x59c02d40118002)))))) (q (q (q (q (w 0x243d1861104ee 0x4e00080330102 0x20401983010369 0x1c42440158c22) (w 0xc022800f0e32 0xe00680010a36 0x54040803300b5 0x219c009800e802b)) (q (w 0x2462140138002 0xcc008801302d6 0x5400740098102 0x2c00088670023) (w 0x201a001c0030012 0x440008003009a 0x2600087a28007 0x2442005c0010089))) (q (q (w 0xa7c349802903d6 0x854435875d050a 0x82008c0010006 0x1da4009c4170046) (w 0x141b780af0022 0x5c03a85450f1a 0x1e5c3ca87990f3a 0x24019800b005e)) (q (w 0x2c164800d0006 0x1e141128078800b 0x2bc01480110096 0x21c4403810106de) (w 0x151402c803700ea 0xcc42f886d005e 0x1400680030002 0x2152004c00100fa)))) (q (q (q (w 0x260008009025a 0xa005c56b0005 0x4c3c1401186b2 0xc02c80370016) (w 0x259c26c400b801a 0x1b4c460803d002b 0x13ac0bc85e10c36 0xc2a28c2d06de)) (q (w 0x2ddc23e8014802f 0xc6168545002e 0x1dec02f8b32802b 0x24c5b0827b002a) (w 0x15ac00c8057084a 0x240058bb7016e 0x1402c8101151e 0x1645ed8003001a))) (q (q (w 0x2e0068003000a 0xc009856b0ee1 0x1403a80090016 0x4c00887788017) (w 0x2c03a87fb0012 0x1140048065000a 0x2621680058002 0x217c2a28007004d)) (q (w 0x400480050006 0x4800f001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h60 h64 h75 h78 h79 h81 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4073,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R u121 Z2945 121)⟩,⟨(R Z376 u136 136),(R (R Z1446 u76 76) u124 124),(R Z2351 u14 14),(R Z3313 u124 124)⟩,⟨Z796,(R u91 Z1597 91),(R (R Z2562 u58 58) u178 178),Z3633⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1868 100),(R u120 Z2794 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4093,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1216,(R u57 Z2074 57),Z3129⟩,⟨Z474,Z1501,(R u78 Z2373 78),Z3384⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,Z2610,Z3670⟩,⟨Z1041,(R u101 Z1898 101),(R u120 Z2842 120),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4126 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1254 57),Z2166,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1537,Z2416,Z3501⟩,⟨Z921,Z1729,Z2651,Z3756⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1938 101),(R u120 Z2901 120),Z4017⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4148,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1327,(R u37 Z2290 37),Z3258⟩,⟨(R u78 Z721 78),(R Z1577 u15 15),Z2484,Z3559⟩,⟨Z946,Z1785,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z1128,(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4081,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1187,(R u120 (R u100 Z2049 100) 120),(R u121 Z2980 121)⟩,⟨Z401,(R u21 Z1455 21),Z2358,Z3321⟩,⟨(R (R Z801 u14 14) u15 15),Z1608,(R (R Z2567 u58 58) u178 178),Z3641⟩,⟨Z1018,(R u37 Z1875 37),Z2804,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4101,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1221 120),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R Z481 u14 14),Z1513,Z2383,Z3420⟩,⟨Z894,Z1657,(R Z2617 u179 179),Z3692⟩,⟨(R u21 Z1049 21),(R u37 Z1906 37),Z2852,Z3987⟩⟩,⟨⟨⟨Z146,(R Z4132 u107 107),Z146,Z146⟩,(R u121 (R u91 Z1274 91) 121),Z2181,Z3206⟩,⟨(R u78 Z654 78),Z1541,(R u79 Z2428 79),Z3517⟩,⟨Z925,(R u100 Z1749 100),(R u120 Z2674 120),Z3793⟩,⟨(R u21 Z1080 21),Z1957,(R u120 Z2906 120),Z4023⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4158,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1337,(R u101 Z2313 101),Z3262⟩,⟨(R u79 Z754 79),(R u79 Z1582 79),Z2488,Z3599⟩,⟨Z969,(R (R Z1817 u67 67) u107 107),(R u101 (R u85 Z2742 85) 101),(R Z3895 u76 76)⟩,⟨(R u21 Z1133 21),(R u101 Z1997 101),(R u121 Z2933 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1194,(R u120 Z2053 120),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z405,(R Z1470 u157 157),(R u78 Z2365 78),Z3327⟩,⟨(R u79 Z811 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2589,Z3647⟩,⟨Z1022,(R u37 Z1885 37),(R Z2827 u56 56),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u78 Z504 78),(R Z1524 u14 14),Z2390,Z3475⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),Z2632,Z3746⟩,⟨(R u21 Z1057 21),(R u37 Z1911 37),(R u120 Z2890 120),(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,Z1296,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3210⟩,⟨(R u78 Z707 78),(R u78 Z1545 78),Z2444,Z3524⟩,⟨Z929,(R u100 Z1753 100),(R u120 Z2680 120),Z3816⟩,⟨(R u85 Z1103 85),(R u37 Z1961 37),(R u120 Z2910 120),Z4027⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4167,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 (R u75 Z1373 75) 91),Z2329,Z3294⟩,⟨(R u79 (R u75 Z762 75) 79),(R u91 Z1586 91),(R Z2537 u81 81),Z3606⟩,⟨Z989,(R u100 Z1849 100),Z2770,Z3903⟩,⟨(R u21 Z1145 21),Z2011,(R u121 Z2937 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1206 u56 56),(R u120 Z2057 120),(R u57 Z3111 57)⟩,⟨Z462,(R u85 Z1482 85),Z2369,Z3353⟩,⟨(R u78 Z818 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2593,Z3663⟩,⟨Z1037,(R u101 Z1892 101),(R u120 Z2838 120),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1229,Z2144,Z3178⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1530,(R Z2406 u15 15),Z3493⟩,⟨Z904,(R u101 (R u65 Z1698 65) 101),Z2645,Z3752⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),(R u120 Z2897 120),Z4005⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4142,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z714 78),Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3550⟩,⟨(R Z933 u81 81),Z1763,(R u100 Z2689 100),Z3821⟩,⟨(R u85 Z1108 85),(R u37 Z1972 37),(R u57 Z2925 57),Z4033⟩⟩,⟨⟨(R u79 Z346 79),(R u91 Z1421 91),Z2340,(R u120 Z3304 120)⟩,⟨(R u79 Z774 79),(R u91 (R u79 Z1591 79) 91),Z2551,Z3611⟩,⟨Z1001,(R u100 Z1862 100),(R u120 Z2790 120),Z3909⟩,⟨(R u85 Z1159 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121),(R Z4069 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4074,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2046,(R u121 Z2977 121)⟩,⟨(R Z378 u136 136),Z1447,(R Z2353 u14 14),Z3317⟩,⟨Z797,(R u91 (R u79 Z1598 79) 91),(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1869 100),(R u120 Z2795 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z475,Z1504,(R u78 Z2374 78),Z3412⟩,⟨(R u21 (R u1 Z847 1) 21),Z1654,Z2613,Z3689⟩,⟨(R u21 Z1045 21),(R u101 Z1901 101),Z2849,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4127 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1256 u27 27),Z2167,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1538 78),(R u79 Z2417 79),Z3503⟩,⟨Z922,Z1732,(R u60 Z2656 60),Z3757⟩,⟨Z1076,(R u101 Z1939 101),(R u120 Z2903 120),Z4019⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4149,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1331,(R Z2299 u173 173),Z3259⟩,⟨(R u78 Z722 78),(R (R Z1578 u15 15) u27 27),Z2485,Z3560⟩,⟨(R Z957 u27 27),(R Z1787 u36 36),(R u37 (R u21 Z2719 21) 37),Z3866⟩,⟨Z1129,(R u101 Z1987 101),(R u121 Z2930 121),(R Z4040 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4082,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1188,(R u100 Z2050 100),(R u121 Z2981 121)⟩,⟨Z402,(R u21 Z1456 21),(R u78 Z2359 78),Z3322⟩,⟨(R u79 (R u78 Z805 78) 79),Z1609,Z2574,Z3642⟩,⟨Z1019,(R u37 Z1876 37),Z2806,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,(R (R Z2112 u73 73) u107 107),(R u121 Z3144 121)⟩,⟨(R Z484 u14 14),Z1515,Z2385,Z3443⟩,⟨Z896,Z1658,(R (R Z2618 u59 59) u179 179),Z3694⟩,⟨(R u21 Z1050 21),(R u37 Z1907 37),Z2858,Z3989⟩⟩,⟨⟨⟨Z147,Z4133,Z147,Z147⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3207⟩,⟨(R u79 Z660 79),(R u78 Z1542 78),Z2435,Z3519⟩,⟨Z926,(R u100 Z1750 100),(R u100 Z2676 100),Z3810⟩,⟨(R u21 Z1081 21),Z1958,(R u120 Z2907 120),(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4159,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1338,(R u101 Z2317 101),Z3263⟩,⟨(R u79 (R u75 Z756 75) 79),Z1583,(R u57 Z2490 57),Z3601⟩,⟨(R u91 Z971 91),(R u100 Z1845 100),(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨(R u21 Z1140 21),(R u101 Z1998 101),(R u121 Z2934 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,(R u120 (R u100 Z2054 100) 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u1 Z414 1),(R u85 Z1475 85),Z2366,Z3328⟩,⟨(R u79 Z812 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2590,Z3649⟩,⟨Z1026,(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1226 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3166⟩,⟨Z505,(R Z1525 u14 14),Z2394,Z3488⟩,⟨Z900,(R u37 (R u1 Z1677 1) 37),Z2641,Z3747⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u120 Z2894 120),Z3999⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4139,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1305,(R u100 Z2260 100),Z3211⟩,⟨(R u78 Z709 78),(R u78 Z1546 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨(R Z930 u81 81),(R u100 Z1754 100),(R u100 Z2683 100),Z3817⟩,⟨(R u85 Z1104 85),(R u37 Z1969 37),(R u120 Z2911 120),Z4028⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u91 (R u75 Z1375 75) 91),Z2330,(R u120 Z3298 120)⟩,⟨(R u79 (R u75 Z763 75) 79),(R u79 Z1587 79),Z2541,Z3608⟩,⟨Z990,(R u100 Z1853 100),Z2771,Z3905⟩,⟨(R Z1154 u151 151),Z2020,(R u121 Z2938 121),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1213,Z2064,(R u57 Z3112 57)⟩,⟨Z463,(R u85 Z1487 85),(R u78 Z2370 78),Z3357⟩,⟨(R u78 Z819 78),Z1643,Z2594,Z3665⟩,⟨Z1038,(R u101 Z1894 101),(R u120 Z2839 120),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z87,Z4123,Z87,Z87⟩,Z1235,Z2156,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u78 Z1532 78),(R Z2408 u15 15),Z3495⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),Z2646,Z3753⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u120 Z2898 120),Z4006⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4143,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z718 78),Z1562,Z2473,Z3551⟩,⟨(R Z934 u81 81),Z1765,(R u120 (R u100 Z2692 100) 120),Z3823⟩,⟨(R u85 Z1109 85),(R u37 Z1974 37),(R u57 Z2926 57),Z4035⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u91 Z1422 91),Z2341,(R u120 Z3305 120)⟩,⟨Z777,(R u91 Z1592 91),Z2553,Z3612⟩,⟨Z1002,(R u100 Z1865 100),(R u120 Z2791 120),Z3910⟩,⟨(R u85 Z1166 85),(R u100 Z2042 100),(R u121 Z2942 121),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4077,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1180,(R u120 Z2047 120),(R u121 Z2978 121)⟩,⟨(R Z379 u136 136),(R u21 Z1449 21),(R Z2354 u14 14),Z3318⟩,⟨(R (R Z798 u14 14) u15 15),(R u79 Z1599 79),(R (R Z2565 u58 58) u178 178),Z3637⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1870 100),Z2796,Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨Z479,Z1507,(R u78 Z2375 78),Z3415⟩,⟨(R u21 (R u1 Z849 1) 21),Z1655,(R (R Z2615 u59 59) u179 179),Z3690⟩,⟨(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),Z2850,Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4128 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2168,Z3204⟩,⟨(R u79 (R u78 Z647 78) 79),Z1539,(R u79 Z2418 79),Z3505⟩,⟨Z923,(R Z1734 u36 36),(R u60 Z2662 60),Z3765⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),(R u120 Z2904 120),Z4020⟩⟩,⟨⟨⟨Z285,Z4152,Z285,Z285⟩,Z1335,(R u101 Z2304 101),Z3260⟩,⟨(R u78 Z723 78),(R (R Z1579 u15 15) u27 27),Z2486,Z3561⟩,⟨(R Z962 u27 27),(R Z1788 u36 36),(R u37 (R u21 Z2720 21) 37),Z3868⟩,⟨(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z2931 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4083 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1190,(R u120 Z2051 120),(R u121 Z2982 121)⟩,⟨Z403,(R u21 Z1458 21),Z2361,Z3323⟩,⟨(R u79 (R u78 Z806 78) 79),Z1614,Z2586,Z3644⟩,⟨Z1020,(R u37 Z1879 37),Z2823,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4114 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1223 120),Z2117,(R u121 Z3150 121)⟩,⟨(R u78 Z502 78),Z1518,Z2387,Z3449⟩,⟨Z897,Z1659,(R (R Z2619 u59 59) u179 179),Z3703⟩,⟨(R u21 Z1052 21),(R u37 Z1908 37),(R u120 Z2887 120),Z3990⟩⟩,⟨⟨⟨Z149,Z4134,Z149,Z149⟩,Z1293,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3208⟩,⟨(R u78 Z705 78),(R u78 Z1543 78),Z2437,Z3521⟩,⟨Z927,(R u100 Z1751 100),Z2677,Z3811⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),(R u120 Z2908 120),Z4025⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4160,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1339,(R u101 Z2320 101),(R u120 Z3292 120)⟩,⟨(R u79 (R u75 Z757 75) 79),(R u91 Z1584 91),Z2511,Z3602⟩,⟨(R u91 Z980 91),(R u100 Z1846 100),(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨(R u21 Z1142 21),(R u101 Z2000 101),(R u121 Z2935 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4087,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1199,(R u100 Z2055 100),Z3105⟩,⟨(R (R Z429 u11 11) u137 137),(R u85 Z1478 85),Z2367,Z3351⟩,⟨(R u79 Z813 79),(R (R Z1630 u64 64) u160 160),Z2591,Z3651⟩,⟨Z1027,(R u101 Z1889 101),(R Z2830 u56 56),(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1227 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3167⟩,⟨Z576,Z1527,Z2399,Z3489⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),Z2642,Z3749⟩,⟨(R u85 Z1060 85),(R u37 Z1914 37),(R u120 Z2895 120),Z4001⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4140,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3227⟩,⟨(R u78 Z712 78),Z1548,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨(R Z931 u81 81),Z1756,(R u120 (R u100 Z2685 100) 120),Z3818⟩,⟨(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z2923 57),Z4029⟩⟩,⟨⟨(R u79 Z334 79),(R u91 (R u75 Z1377 75) 91),Z2332,(R u120 Z3299 120)⟩,⟨(R u79 (R u75 Z767 75) 79),Z1588,Z2547,Z3609⟩,⟨Z992,(R u100 Z1857 100),(R Z2776 u56 56),Z3907⟩,⟨(R u85 Z1156 85),Z2026,(R u121 Z2939 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1214,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z469,Z1496,(R u78 Z2371 78),Z3359⟩,⟨Z823,Z1647,Z2600,Z3666⟩,⟨Z1039,(R u101 Z1895 101),(R u120 Z2840 120),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4124 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2164,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1533,Z2411,Z3496⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),Z2647,Z3754⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u120 Z2899 120),Z4013⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4146,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1325,(R u37 Z2284 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z719 78),(R (R Z1574 u15 15) u27 27),Z2482,Z3553⟩,⟨Z936,Z1782,Z2700,Z3824⟩,⟨(R u85 Z1111 85),(R Z1983 u167 167),(R u57 Z2927 57),Z4036⟩⟩,⟨⟨Z353,(R u91 Z1425 91),Z2343,Z3306⟩,⟨Z794,(R u79 Z1595 79),Z2557,Z3613⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1866 100),(R u120 Z2792 120),Z3911⟩,⟨(R u85 Z1167 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2943 121),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4078,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,(R u100 Z2048 100),(R u121 Z2979 121)⟩,⟨Z400,(R u21 Z1452 21),Z2356,Z3319⟩,⟨(R (R Z799 u14 14) u15 15),Z1606,(R (R Z2566 u58 58) u178 178),Z3639⟩,⟨Z1016,(R u37 Z1873 37),Z2797,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1219,Z2086,(R u121 Z3138 121)⟩,⟨(R Z480 u14 14),Z1511,Z2382,Z3418⟩,⟨Z883,Z1656,(R (R Z2616 u59 59) u179 179),Z3691⟩,⟨(R u21 Z1048 21),Z1905,Z2851,Z3983⟩⟩,⟨⟨⟨Z141,(R Z4131 u107 107),Z141,Z141⟩,(R u121 Z1268 121),Z2169,Z3205⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1540 78),(R u79 Z2424 79),Z3506⟩,⟨Z924,(R Z1735 u36 36),(R (R Z2670 u36 36) u56 56),Z3769⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),(R u120 Z2905 120),Z4021⟩⟩,⟨⟨⟨Z286,Z4153,Z286,Z286⟩,Z1336,(R u101 Z2310 101),Z3261⟩,⟨(R u79 (R u75 Z751 75) 79),(R u91 Z1580 91),Z2487,Z3598⟩,⟨(R u91 Z967 91),(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101),Z3872⟩,⟨(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2932 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4084 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1193,Z2052,(R u121 Z3036 121)⟩,⟨Z404,(R u21 Z1462 21),(R u78 Z2362 78),Z3325⟩,⟨(R u79 (R u78 Z807 78) 79),Z1620,Z2588,Z3645⟩,⟨Z1021,(R u37 Z1882 37),Z2824,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1224 120),Z2135,Z3155⟩,⟨(R u78 Z503 78),(R Z1521 u14 14),Z2388,Z3473⟩,⟨Z898,(R u37 (R u1 Z1666 1) 37),Z2627,Z3742⟩,⟨(R u21 Z1053 21),(R u37 Z1910 37),(R u120 Z2888 120),Z3995⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,Z1294,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3209⟩,⟨(R u78 Z706 78),Z1544,Z2439,Z3522⟩,⟨Z928,(R u100 Z1752 100),(R u120 (R u100 Z2679 100) 120),Z3813⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),(R u120 Z2909 120),Z4026⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4161,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1340,Z2325,Z3293⟩,⟨(R u79 (R u75 Z761 75) 79),(R u91 (R u79 Z1585 79) 91),(R u121 Z2516 121),Z3604⟩,⟨(R (R Z985 u67 67) u81 81),(R u100 Z1848 100),Z2753,Z3901⟩,⟨(R u21 Z1144 21),Z2009,(R u121 Z2936 121),Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R Z1205 u56 56),(R u120 (R u100 Z2056 100) 120),(R u57 Z3106 57)⟩,⟨Z459,(R u85 Z1481 85),(R u78 Z2368 78),Z3352⟩,⟨(R u78 Z817 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2592,Z3661⟩,⟨Z1033,(R u101 Z1890 101),(R u120 Z2837 120),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1228 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3168⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u78 Z1529 78),(R Z2404 u15 15),Z3491⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),Z2644,Z3750⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R u120 Z2896 120),Z4003⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4141,(R Z165 u36 36),(R Z165 u36 36)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3231⟩,⟨(R u78 Z713 78),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3546⟩,⟨(R Z932 u81 81),Z1758,(R u120 Z2686 120),Z3820⟩,⟨(R u85 Z1107 85),(R u37 Z1971 37),(R u57 Z2924 57),Z4032⟩⟩,⟨⟨(R u79 Z335 79),(R u91 Z1389 91),Z2335,Z3300⟩,⟨(R u79 (R u75 Z768 75) 79),(R u79 Z1589 79),Z2548,Z3610⟩,⟨Z995,(R u100 Z1859 100),(R Z2777 u56 56),(R Z3908 u107 107)⟩,⟨(R u85 Z1157 85),(R (R Z2032 u36 36) u56 56),(R u121 Z2940 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨Z473,Z1500,Z2372,Z3380⟩,⟨(R u21 (R u1 Z836 1) 21),Z1650,Z2606,Z3668⟩,⟨Z1040,(R u101 Z1896 101),(R u120 Z2841 120),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4125 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2165,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1536 78),(R u79 Z2412 79),Z3500⟩,⟨Z920,Z1712,(R u60 Z2649 60),Z3755⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u120 Z2900 120),Z4015⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4147,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1326,(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z720 78),(R (R Z1576 u15 15) u27 27),Z2483,Z3557⟩,⟨Z943,Z1784,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨(R u85 Z1112 85),(R u101 Z1985 101),(R u57 Z2928 57),Z4037⟩⟩,⟨⟨(R Z375 u136 136),Z1431,Z2346,(R u120 Z3310 120)⟩,⟨Z795,(R u91 (R u79 Z1596 79) 91),Z2560,Z3632⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1867 100),(R u120 Z2793 120),Z3912⟩,⟨(R u85 Z1168 85),(R u100 Z2044 100),(R u121 Z2944 121),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
