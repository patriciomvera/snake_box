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
private def s1885730 : Store4 := (node (node (node (node (node (lf 57349) (lf 1459221259950268420) (lf 16040911055) (lf 138549740404776)) (node (lf 1252013892092182534) (lf 15101206735) (lf 9445872510601273245884) (lf 1252013892092182534)) (node (lf 26940786663461) (lf 68725987057755) (lf 3260709) (lf 26940786663461)) (node (lf 12953526453) (lf 194620404039779) (lf 3244381) (lf 12953526453))) (node (node (lf 4764917767) (lf 1044953874766020804) (lf 811091) (lf 139652204838996)) (node (lf 7969714099905612644488) (lf 12470404365078758055954) (lf 17249067261) (lf 7969714099905612644488)) (node (lf 3288703013) (lf 139103322218701) (lf 3211569) (lf 3288703013)) (node (lf 3959840795) (lf 1892455) (lf 3260781) (lf 3959840795))) (node (node (lf 13758505101) (lf 7315529805) (lf 16443416757) (lf 13758505101)) (node (lf 1297089473536073752) (lf 9003002017000365523092) (lf 3293443) (lf 1297089473536073752)) (node (lf 35737416605737) (lf 12913288357382577635406) (lf 3162431) (lf 35737416605737)) (node (lf 16980091061) (lf 1908841) (lf 1179664) (lf 16980091061))) (node (node (lf 46732801122323) (lf 5302181903) (lf 17114816731) (lf 46732801122323)) (node (lf 29140078370853) (lf 14564384921) (lf 3293461) (lf 29140078370853)) (node (lf 29140480991253) (lf 17114587343) (lf 3293511) (lf 29140480991253)) (node (lf 35738221944865) (lf 68726792429645) (lf 1376296) (lf 35738221944865)))) (node (node (node (lf 1409359877) (lf 125358554316997) (lf 15906709713) (lf 123157382692916)) (node (lf 1761431) (lf 15101206733) (lf 69826438225983) (lf 1761431)) (node (lf 468400752277372964) (lf 68725987057741) (lf 3211559) (lf 468400752277372964)) (node (lf 12953526425) (lf 55531981545509) (lf 3162463) (lf 12953526425))) (node (node (lf 22541666164743) (lf 1044953874766020744) (lf 2023669) (lf 139653010145376)) (node (lf 155037179535378) (lf 1744981) (lf 17249067201) (lf 155037179535378)) (node (lf 7315234853) (lf 16980353237) (lf 3162419) (lf 7315234853)) (node (lf 68723839311931) (lf 56631493189671) (lf 3211631) (lf 68723839311931))) (node (node (lf 2951623176328392572936) (lf 6241755149) (lf 16577781975) (lf 2951623176328392572936)) (node (lf 1843361) (lf 51682885648454) (lf 3178761) (lf 1843361)) (node (lf 11215841098488869093392) (lf 123710025162959) (lf 3326271) (lf 11215841098488869093392)) (node (lf 1432179870104240174) (lf 7047258153) (lf 139647641436176) (lf 1432179870104240174))) (node (node (lf 46732801122309) (lf 4058707078566841466894) (lf 68727731888189) (lf 46732801122309)) (node (lf 55528088969221) (lf 1008925627905638552) (lf 3277079) (lf 55528088969221)) (node (lf 29140413874196) (lf 53332622934096) (lf 3244363) (lf 29140413874196)) (node (lf 35738289045536) (lf 1639378441399271468) (lf 1753174) (lf 35738289045536)))) (node (node (node (lf 4630683653) (lf 1468229558850871302) (lf 1153052362330144944) (lf 139650057355316)) (node (lf 18143619768329) (lf 1712273) (lf 69826371108926) (lf 18143619768329)) (node (lf 127555698294953) (lf 123709890978005) (lf 3326247) (lf 127555698294953)) (node (lf 101716973658265) (lf 486445941139456036) (lf 3318163) (lf 101716973658265))) (node (node (lf 9739988966106397196292) (lf 745551) (lf 2023635) (lf 138553901154406)) (node (lf 999887088542466190) (lf 50583239802948) (lf 141304224555201) (lf 999887088542466190)) (node (lf 4228259887) (lf 69825498701915) (lf 3309875) (lf 4228259887)) (node (lf 68723839311917) (lf 468430992672604198) (lf 3342703) (lf 68723839311917))) (node (node (lf 3422724115) (lf 15906611405) (lf 8523849851) (lf 3422724115)) (node (lf 12953329809) (lf 9076798002144061571270) (lf 3326217) (lf 12953329809)) (node (lf 12953460881) (lf 15101321423) (lf 3227973) (lf 12953460881)) (node (lf 1581247) (lf 1908967) (lf 105563317338136) (lf 1581247))) (node (node (lf 12147957909) (lf 16040714439) (lf 68727664771132) (lf 12147957909)) (node (lf 10773348923201055662084) (lf 8255152219) (lf 3195163) (lf 10773348923201055662084)) (node (lf 1098981675520925844) (lf 53332488618016) (lf 3178833) (lf 1098981675520925844)) (node (lf 9445602264933595545760) (lf 139104127590605) (lf 2064508) (lf 9445602264933595545760)))) (node (node (node (lf 2617319431) (lf 126458200178887) (lf 1153051262549885104) (lf 126456722931776)) (node (lf 17593863946248) (lf 6107603027) (lf 9445881521099733975230) (lf 17593863946248)) (node (lf 385069) (lf 16980353243) (lf 3260715) (lf 385069)) (node (lf 4094124083) (lf 134156258181349) (lf 3309923) (lf 4094124083))) (node (node (lf 11342585993) (lf 14631420108) (lf 16980549845) (lf 11342585993)) (node (lf 53328528744465) (lf 9003002018649834406084) (lf 3195139) (lf 53328528744465)) (node (lf 7449600047) (lf 69825364451415) (lf 3244349) (lf 7449600047)) (node (lf 11658900734477227950124) (lf 135255904026855) (lf 3277179) (lf 11658900734477227950124))) (node (node (lf 5570224147) (lf 6376005711) (lf 8523833403) (lf 5570224147)) (node (lf 15100813465) (lf 9076798002144061472918) (lf 3178773) (lf 15100813465)) (node (lf 1378133375302656018) (lf 17114587355) (lf 3162439) (lf 1378133375302656018)) (node (lf 1581121) (lf 15638241449) (lf 125354526933016) (lf 1581121))) (node (node (lf 116560313385109) (lf 1712209) (lf 9445872513900345131196) (lf 116560313385109)) (node (lf 56627600613383) (lf 14967087323) (lf 3326241) (lf 56627600613383)) (node (lf 16510337208) (lf 9445746397716005126304) (lf 3293521) (lf 16510337208)) (node (lf 1613893) (lf 69826438291503) (lf 117659019165736) (lf 1613893))))) (node (node (node (node (lf 155653) (lf 14295867589) (lf 17114718415) (lf 139649252048936)) (node (lf 1252047976952643590) (lf 1712335) (lf 2089087) (lf 1252047976952643590)) (node (lf 22542605918217) (lf 68725718605909) (lf 3309861) (lf 22542605918217)) (node (lf 12416622761) (lf 1876069) (lf 3277149) (lf 12416622761))) (node (node (lf 4765048839) (lf 972891882010476680) (lf 811059) (lf 125359358771296)) (node (lf 7969822190145161576596) (lf 14430150867) (lf 141304359002337) (lf 7969822190145161576596)) (node (lf 4094042157) (lf 15101305037) (lf 3260721) (lf 4094042157)) (node (lf 4501284810151336230938) (lf 61029942616135) (lf 3309933) (lf 4501284810151336230938))) (node (node (lf 13892722831) (lf 6241755205) (lf 17114783975) (lf 13892722831)) (node (lf 1297089473536073744) (lf 9003002018649834291348) (lf 3318163) (lf 1297089473536073744)) (node (lf 26941055115281) (lf 123710025195735) (lf 3211583) (lf 26941055115281)) (node (lf 1564735) (lf 7047274597) (lf 98965710602256) (lf 1564735))) (node (node (lf 29138736029701) (lf 7449862223) (lf 2072701) (lf 29138736029701)) (node (lf 55528357437477) (lf 15101272277) (lf 3326229) (lf 55528357437477)) (node (lf 33538661720085) (lf 1843297) (lf 3342663) (lf 33538661720085)) (node (lf 292768064666468384) (lf 68726792429613) (lf 1474612) (lf 292768064666468384)))) (node (node (node (lf 4630585349) (lf 1630279) (lf 15906709681) (lf 125356405981236)) (node (lf 1253401) (lf 1712333) (lf 69827176546398) (lf 1253401)) (node (lf 468396903785332744) (lf 68725718556749) (lf 3227943) (lf 468396903785332744)) (node (lf 12416524441) (lf 59930430971973) (lf 3211615) (lf 12416524441))) (node (node (lf 13745036271621) (lf 1044953874766004360) (lf 2056437) (lf 126459138850916)) (node (lf 1794203) (lf 51132995625029) (lf 141304358772929) (lf 1794203)) (node (lf 7315365933) (lf 16980353229) (lf 3195187) (lf 7315365933)) (node (lf 68723570860085) (lf 61029808136231) (lf 3244399) (lf 68723570860085))) (node (node (lf 2951695242168969052172) (lf 14832738501) (lf 2023655) (lf 2951695242168969052172)) (node (lf 10805780625) (lf 51682885648406) (lf 3211529) (lf 10805780625)) (node (lf 11215908654132681342992) (lf 140202833862871) (lf 3350935) (lf 11215908654132681342992)) (node (lf 1432213955031851066) (lf 15638257893) (lf 1245208) (lf 1432213955031851066))) (node (node (lf 10182836929063844724740) (lf 14027448519) (lf 68726792364093) (lf 10182836929063844724740)) (node (lf 55528894341157) (lf 1794139) (lf 3293463) (lf 55528894341157)) (node (lf 32988905898004) (lf 436900847076114464) (lf 3260747) (lf 32988905898004)) (node (lf 35738154827808) (lf 16980484325) (lf 1835104) (lf 35738154827808)))) (node (node (node (lf 4630814725) (lf 14430101703) (lf 1071986469257216176) (lf 116561118134336)) (node (lf 18143619751945) (lf 15101206673) (lf 572024230268092478) (lf 18143619751945)) (node (lf 127555161366664) (lf 139103322218715) (lf 3162411) (lf 127555161366664)) (node (lf 106115288604825) (lf 468429893160960036) (lf 3342687) (lf 106115288604825))) (node (node (lf 9740061023700435124228) (lf 181425459019852) (lf 2056403) (lf 139653412798566)) (node (lf 999903581619536014) (lf 50583239802900) (lf 17248821441) (lf 999903581619536014)) (node (lf 7449485359) (lf 53332690001999) (lf 3326259) (lf 7449485359)) (node (lf 68723570810925) (lf 495453140528185382) (lf 3252619) (lf 68723570810925))) (node (node (lf 5570207763) (lf 8707854109071898083468) (lf 8389615707) (lf 5570207763)) (node (lf 15100813457) (lf 8191327264458147414166) (lf 3178765) (lf 15100813457)) (node (lf 3959857203) (lf 17114603743) (lf 3260741) (lf 3959857203)) (node (lf 17114341567) (lf 15638257833) (lf 116558433779736) (lf 17114341567))) (node (node (lf 14295441557) (lf 16040845519) (lf 563017030879117372) (lf 14295441557)) (node (lf 10773348927599370608644) (lf 6376087635) (lf 3326235) (lf 10773348927599370608644)) (node (lf 134152768102548) (lf 9445746397716005191888) (lf 3211601) (lf 134152768102548)) (node (lf 9445602264933595480224) (lf 138554371768524) (lf 2080894) (lf 9445602264933595480224)))) (node (node (node (lf 4764803079) (lf 14027382981) (lf 1007715) (lf 138551351017536)) (node (lf 17593863929864) (lf 5704933395) (lf 9445881521099197104318) (lf 17593863929864)) (node (lf 483373) (lf 123709890928845) (lf 3309867) (lf 483373)) (node (lf 8254890043) (lf 129757943210180) (lf 3178861) (lf 8254890043))) (node (node (lf 11342651529) (lf 1679437) (lf 16980549813) (lf 11342651529)) (node (lf 53330676293657) (lf 8117540287063797563540) (lf 3227907) (lf 53330676293657)) (node (lf 1450033) (lf 69825364418639) (lf 3277117) (lf 1450033)) (node (lf 12953559221) (lf 135255501365446) (lf 3309947) (lf 12953559221))) (node (node (lf 1220629) (lf 7449747535) (lf 13946306041455445753914) (lf 1220629)) (node (lf 15100813457) (lf 123709622509781) (lf 3195157) (lf 15100813457)) (node (lf 1482805) (lf 140202699579599) (lf 3211591) (lf 1482805)) (node (lf 35738356260913) (lf 15638241449) (lf 126454038577176) (lf 35738356260913))) (node (node (lf 1237015) (lf 53331750412305) (lf 9445872513900345000124) (lf 1237015)) (node (lf 1324083581899038726) (lf 9224371956933029675162) (lf 3178789) (lf 1324083581899038726)) (node (lf 135252682408086) (lf 9445746397715736690848) (lf 3162451) (lf 135252682408086)) (node (lf 55531042086981) (lf 1648378493358686254) (lf 123156577386536) (lf 55531042086981))))) (node (node (node (node (lf 155655) (lf 15369609413) (lf 139654017630414) (lf 105565196386356)) (node (lf 1253527) (lf 14027448465) (lf 69827243663455) (lf 1253527)) (node (lf 26940786663433) (lf 53332555767885) (lf 3326245) (lf 26940786663433)) (node (lf 12416622745) (lf 59930162520133) (lf 3293533) (lf 12416622745))) (node (node (lf 2582715319200744800263) (lf 1044949476048404616) (lf 679987) (lf 126458870415456)) (node (lf 7969822190145161576584) (lf 14698586323) (lf 141304359002305) (lf 7969822190145161576584)) (node (lf 7315267629) (lf 16980386013) (lf 3309873) (lf 7315267629)) (node (lf 1548349) (lf 61029808365639) (lf 3342701) (lf 1548349))) (node (node (lf 13825605775) (lf 7315497029) (lf 17114783959) (lf 13825605775)) (node (lf 1319065) (lf 1761367) (lf 3326211) (lf 1319065)) (node (lf 35737416605713) (lf 140202833862875) (lf 3244351) (lf 35737416605713)) (node (lf 69823350956091) (lf 57731273498665) (lf 105562780467216) (lf 69823350956091))) (node (node (lf 46730922074117) (lf 6375989263) (lf 68727732019293) (lf 46730922074117)) (node (lf 29139809902597) (lf 14564368537) (lf 3211543) (lf 29139809902597)) (node (lf 32988906012708) (lf 53332690051153) (lf 3162443) (lf 32988906012708)) (node (lf 35738289143856) (lf 1639378441399468108) (lf 1572928) (lf 35738289143856)))) (node (node (node (lf 4630618117) (lf 56630687948871) (lf 17248919761) (lf 126455917625396)) (node (lf 18143619768341) (lf 1843409) (lf 69827176546366) (lf 18143619768341)) (node (lf 468400752277372936) (lf 12839492374438441861196) (lf 3260711) (lf 468400752277372936)) (node (lf 106115288703145) (lf 59930162274341) (lf 3277151) (lf 106115288703145))) (node (node (lf 22541666164741) (lf 647245) (lf 2007251) (lf 138553766936676)) (node (lf 12684845197) (lf 51132995624981) (lf 17249050849) (lf 12684845197)) (node (lf 3984766962290204639244) (lf 1826911) (lf 3227955) (lf 3984766962290204639244)) (node (lf 35738221977645) (lf 495453140528414790) (lf 3285391) (lf 35738221977645))) (node (node (lf 7674638256168252850312) (lf 15906480325) (lf 2023639) (lf 7674638256168252850312)) (node (lf 12953329817) (lf 47834259308566) (lf 3227913) (lf 12953329817)) (node (lf 12953460905) (lf 15101321431) (lf 3178821) (lf 12953460905)) (node (lf 1432213955031851054) (lf 15638257893) (lf 92369177608216) (lf 1432213955031851054))) (node (node (lf 10182981044251920580612) (lf 16040730831) (lf 68727664902236) (lf 10182981044251920580612)) (node (lf 55528894275589) (lf 6376104027) (lf 3326231) (lf 55528894275589)) (node (lf 103366442524820) (lf 53332622934048) (lf 3293515) (lf 103366442524820)) (node (lf 106115557171377) (lf 15906676941) (lf 1867876) (lf 106115557171377)))) (node (node (node (lf 2508919334607006007301) (lf 15503843527) (lf 1153052362329948336) (lf 123158187999296)) (node (lf 17593863946260) (lf 1728595) (lf 9445881521099734106334) (lf 17593863946260)) (node (lf 127555698237576) (lf 15101305051) (lf 3195179) (lf 127555698237576)) (node (lf 864792845361676440) (lf 486445941139210276) (lf 3162467) (lf 864792845361676440))) (node (node (lf 92919001391241) (lf 1695949) (lf 137455464251602) (lf 139654889193596)) (node (lf 1318945) (lf 46734747664404) (lf 3162371) (lf 1318945)) (node (lf 4228243495) (lf 69825498701911) (lf 3178813) (lf 4228243495)) (node (lf 11658630518499585720364) (lf 495452590436827174) (lf 3187075) (lf 11658630518499585720364))) (node (node (lf 1812127763) (lf 1695823) (lf 8389615675) (lf 1812127763)) (node (lf 15101075617) (lf 9076798002144061571222) (lf 3260685) (lf 15101075617)) (node (lf 3557187603) (lf 140202699612375) (lf 3293509) (lf 3557187603)) (node (lf 17114341567) (lf 15638257833) (lf 117657945423896) (lf 17114341567))) (node (node (lf 117110136316053) (lf 16040714383) (lf 68726725247036) (lf 117110136316053)) (node (lf 25841275035655) (lf 8255168603) (lf 3244321) (lf 25841275035655)) (node (lf 134153036538004) (lf 8302034753247350751392) (lf 3244369) (lf 134153036538004)) (node (lf 9445602264933327044768) (lf 1957999) (lf 98967321215016) (lf 9445602264933327044768)))) (node (node (node (lf 1543626759) (lf 15637995717) (lf 1007699) (lf 139650862661696)) (node (lf 119309428007061) (lf 6107619411) (lf 9445881518900173848766) (lf 119309428007061)) (node (lf 483375) (lf 139103322218709) (lf 3326251) (lf 483375)) (node (lf 4228341811) (lf 134155989721284) (lf 3195245) (lf 4228341811))) (node (node (lf 92369178460297) (lf 5436448837) (lf 16443547861) (lf 92369178460297)) (node (lf 53330676293649) (lf 9003002018649834406036) (lf 3252619) (lf 53330676293649)) (node (lf 35737416622121) (lf 12913153249393756520526) (lf 3309885) (lf 35737416622121)) (node (lf 139101174472885) (lf 1108016365787996358) (lf 3342715) (lf 139101174472885))) (node (node (lf 29138736029715) (lf 6375989319) (lf 17114833147) (lf 29138736029715)) (node (lf 15101075617) (lf 14564384981) (lf 3227925) (lf 15101075617)) (node (lf 33538661834789) (lf 14967038159) (lf 3227975) (lf 33538661834789)) (node (lf 35738356260897) (lf 1908905) (lf 138548666662936) (lf 35738356260897))) (node (node (lf 47830433718291) (lf 53331750395921) (lf 9445872513899808129212) (lf 47830433718291)) (node (lf 1324114368627269638) (lf 1810525) (lf 3195173) (lf 1324114368627269638)) (node (lf 16510288022) (lf 9445746396616225063072) (lf 3178845) (lf 16510288022)) (node (lf 55531042021381) (lf 1648386740299874350) (lf 125355600674856) (lf 55531042021381))))) (node (node (node (node (lf 141838207991812) (lf 15369674949) (lf 17248919785) (lf 116560312827956)) (node (lf 14429659287) (lf 15101206735) (lf 69827243532351) (lf 14429659287)) (node (lf 26940786647049) (lf 68725987057749) (lf 3162407) (lf 26940786647049)) (node (lf 12953526441) (lf 59930162520101) (lf 3342685) (lf 12953526441))) (node (node (lf 1122313) (lf 1044953874094915720) (lf 67076786634802) (lf 138553498501216)) (node (lf 7969822190145161560200) (lf 14698602707) (lf 17249067233) (lf 7969822190145161560200)) (node (lf 4094009381) (lf 139103053717709) (lf 3326257) (lf 4094009381)) (node (lf 35738222026805) (lf 61029808365607) (lf 3162479) (lf 35738222026805))) (node (node (lf 44533509398541) (lf 7315628109) (lf 2089207) (lf 44533509398541)) (node (lf 1581217) (lf 52232641372183) (lf 3350935) (lf 1581217)) (node (lf 35737416572945) (lf 15101321435) (lf 3277119) (lf 35737416572945)) (node (lf 69823350956079) (lf 7047274537) (lf 138548129792016) (lf 69823350956079))) (node (node (lf 46732801155093) (lf 7449731087) (lf 68727732019261) (lf 46732801155093)) (node (lf 55528894308389) (lf 15101272217) (lf 3227927) (lf 55528894308389)) (node (lf 32988906012692) (lf 53332690051105) (lf 3195211) (lf 32988906012692)) (node (lf 35738289143840) (lf 1639370194458083372) (lf 1736788) (lf 35738289143840)))) (node (node (node (lf 2483200005) (lf 56630687883271) (lf 1153052362330144976) (lf 138550545711156)) (node (lf 13745439023113) (lf 15101206673) (lf 69827176415294) (lf 13745439023113)) (node (lf 468400752277356552) (lf 12839492372788973043788) (lf 3309863) (lf 468400752277356552)) (node (lf 106115288703129) (lf 486445941139456068) (lf 3293535) (lf 106115288703129))) (node (node (lf 22541666230281) (lf 745549) (lf 2056439) (lf 139653278580836)) (node (lf 990895282853150860) (lf 51132995510293) (lf 17249050817) (lf 990895282853150860)) (node (lf 3288719399) (lf 53332690034775) (lf 3277107) (lf 3288719399)) (node (lf 68723839311925) (lf 495453140528414758) (lf 3309935) (lf 68723839311925))) (node (node (lf 1543675923) (lf 13758931085) (lf 2056315) (lf 1543675923)) (node (lf 15100813465) (lf 51682885550102) (lf 3293449) (lf 15100813465)) (node (lf 11879653521) (lf 140202833862863) (lf 3195205) (lf 11879653521)) (node (lf 1432213954964701230) (lf 128108608659625) (lf 98966247473176) (lf 1432213954964701230))) (node (node (lf 10182981059645083369476) (lf 14966972615) (lf 68727664902204) (lf 10182981059645083369476)) (node (lf 10773132750418941878276) (lf 6241869907) (lf 3162395) (lf 10773132750418941878276)) (node (lf 134153036562613) (lf 53332622835744) (lf 3342667) (lf 134153036562613)) (node (lf 7121298999747529801888) (lf 16980484301) (lf 1884262) (lf 7121298999747529801888)))) (node (node (node (lf 1543577607) (lf 15503909063) (lf 1153052362061512880) (lf 125357211287616)) (node (lf 13745371906056) (lf 5839167571) (lf 9445881521099734106302) (lf 13745371906056)) (node (lf 1044936280432255112) (lf 14832853205) (lf 3244331) (lf 1044936280432255112)) (node (lf 4228358203) (lf 1099008067021611204) (lf 3228003) (lf 4228358203))) (node (node (lf 10268844169) (lf 1794255) (lf 16980549861) (lf 10268844169)) (node (lf 35736342700049) (lf 50583239688212) (lf 3187075) (lf 35736342700049)) (node (lf 7449468967) (lf 69825498701903) (lf 3195197) (lf 7449468967)) (node (lf 11658900736126696767532) (lf 1108016365787996358) (lf 3219847) (lf 11658900736126696767532))) (node (node (lf 3422740499) (lf 5436465223) (lf 8523833435) (lf 3422740499)) (node (lf 12953329817) (lf 9076770979996205891734) (lf 3293453) (lf 12953329817)) (node (lf 3959840787) (lf 14967070935) (lf 3342661) (lf 3959840787)) (node (lf 2089151) (lf 1908965) (lf 123155503644696) (lf 2089151))) (node (node (lf 14295670933) (lf 8781650092566125265038) (lf 9445872513900345131228) (lf 14295670933)) (node (lf 56628003282983) (lf 4501428942933745877018) (lf 3293473) (lf 56628003282983)) (node (lf 12752191638) (lf 9445746397716005191840) (lf 3260753) (lf 12752191638)) (node (lf 9445602263833815416992) (lf 69826438291535) (lf 105564391079976) (lf 9445602263833815416992)))) (node (node (node (lf 2617434119) (lf 14564335753) (lf 1007667) (lf 138552693194836)) (node (lf 6789122479188201341064) (lf 5839151123) (lf 9408965512754617893054) (lf 6789122479188201341064)) (node (lf 163831125229612) (lf 15101305045) (lf 3178801) (lf 163831125229612)) (node (lf 8254906427) (lf 134156258156740) (lf 3244397) (lf 8254906427))) (node (node (lf 1207006484530044932) (lf 6241787981) (lf 16443547829) (lf 1207006484530044932)) (node (lf 1297089471455625232) (lf 9002984002601856041108) (lf 3260675) (lf 1297089471455625232)) (node (lf 26941189333009) (lf 12913288357932669026382) (lf 3326269) (lf 26941189333009)) (node (lf 16980123837) (lf 135255904018630) (lf 83572547584016) (lf 16980123837))) (node (node (lf 46730922074131) (lf 7449731143) (lf 16980599003) (lf 46730922074131)) (node (lf 123708011454617) (lf 15101272279) (lf 3277077) (lf 123708011454617)) (node (lf 33538661834773) (lf 17114587351) (lf 3260743) (lf 33538661834773)) (node (lf 35738356162593) (lf 1941613) (lf 139648178307096) (lf 35738356162593))) (node (node (lf 47830433718279) (lf 1513254010252525584) (lf 9335178535360133824700) (lf 47830433718279)) (node (lf 1384489) (lf 53332555817045) (lf 3227941) (lf 1384489)) (node (lf 16510337174) (lf 6913040483) (lf 3195229) (lf 16510337174)) (node (lf 1459212463857246212) (lf 17114718439) (lf 126455112319016) (lf 1459212463857246212))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18de10683330591 0xb2a31cc451091d 0x1074158463b852e 0x1074247463d88da) (w 0x10fc22082088c7f 0x1204215847c8c83 0x11141ad82d08857 0x10c4219849488fb)) (q (w 0x12561a382388903 0xaea321c4250595 0x11da15dc2c3085a 0xaca161c43908ba) (w 0x111416a4645852e 0x192622884708c8f 0xb4e169843105b1 0x143216cc3490426))) (q (q (w 0xfac30544318b5a 0x35430d450d8c1e 0x33c052464b8c4e 0x193e06680a48c9b) (w 0x11ea328c37f0759 0x159a329c45d094a 0x16b42d046558b6e 0x195e22e847a8b43)) (q (w 0x19660de843b0ca5 0x196e1a984ab06ed 0x185a32ec1d702ed 0x176232fc5f707b6) (w 0xfac1cb466187b6 0x62c2fb4663840e 0x61c2e846658312 0xeea332c6650b9a)))) (q (q (q (w 0x1872333c2170892 0x114424546698cba 0x19b620e848a8cd7 0x80c15c466f8592) (w 0x19ce17386148ce3 0x123233ac2e70c51 0x128c32b467788a2 0x13c62db84f08caf)) (q (w 0xaea33cc0c5013d 0xa341be467b8406 0x19fe1f5842a8cfb 0x15b2261c4c309d5) (w 0x47c119851b0b22 0x984133866e89d7 0x19be0de847a84c3 0x1a0606681d503e9))) (q (q (w 0x147608f84c70a39 0xad2341c44702f5 0x7540594685852e 0x1a1e21183928167) (w 0x1a260e0843b08f5 0x181a273c5b309cd 0x13b2039c07100e6 0xfbc21544ed898e)) (q (w 0x112c1de46078656 0x1a360e081708d17 0x5ea347c43900ee 0x37c302469183a2) (w 0xdfc1c946938c12 0x36406b86148d2b 0x1a661ef842a8d2f 0x1a6e0a684af03ed))))) (q (q (q (q (w 0x45234ec457091d 0xc841b9469f87ba 0x1a8e21282b48d43 0xdea28dc51b023d) (w 0x1a9e06786a586a6 0x1012354c3250d11 0x92c11c427184e2 0xdec1be826f05f2)) (q (w 0x3541a980b284df 0xbe6226817c8167 0x7da346c43b0d19 0x28206bc0d7037e) (w 0x81c1ce46ab806e 0x8cc32a85a88d5b 0x1ac62d984ba8d5f 0x15a2359c0070a2e))) (q (q (w 0x1ac611980070d62 0xe4235ac5b30ad1 0xcd416446b78836 0x131626384c48d73) (w 0x8cc26985b50ac9 0x10841c744c7807e 0x39c08444d38562 0x1af6228846c8d77)) (q (w 0x103a35fc45f0869 0x6bc0f546c187e6 0x12f425d80068d87 0x5a421282b28977) (w 0x1b160178098897b 0x16c2363c1af08e1 0x1ec04a46c98a3a 0x1b36122846c8d97)))) (q (q (q (w 0x47a367c05b056d 0x107c0b346b38d66 0x1b1c0d780670da3 0x1b1c0d786d08da7) (w 0x145e28b811e8dab 0x1b5e159841d08d9 0x26a36cc41b071d 0x15a411946db816a)) (q (w 0xac420e84708ad3 0xd6405582fa8dbb 0x19c0b440ab88c2 0xd660fc82b485f7) (w 0xac236fc41f091d 0x12d400346e1860a 0x1ec16744b5896e 0x1b8e22e8496896f))) (q (q (w 0x4e41fd81c50d91 0x26a372c48b091e 0x107c23846e780c6 0x13be2da84ee8dd3) (w 0x17e62fc83350c05 0x162a375c2a305a9 0xd0432ac2330caa 0x29e01d80a68ddb)) (q (w 0xdd2377c14703d5 0x7e415d46f1869a 0x1bd621183908de7 0xdfc1d746f782d2) (w 0x153e2db854e8df3 0x1ec33446fb8ae6 0xfdc1fc84ea8cd3 0xc84144837c8dfb)))))) (q (q (q (q (q (w 0x1c0604382f88dff 0x1c0e143834906f5 0x11ea382c3f50759 0x74c0bc4707864a) (w 0xb6c3754709888e 0x1c2e0fc83928dd7 0xefa23cc3eb08f1 0x1314003470d8892)) (q (w 0x1c3e22183b8898b 0x1052388c34b05a5 0xd2c323441587be 0x1c4e1bf83b08c8f) (w 0x9da341c1d30d05 0x7440bb42778086 0x8cc35a85508e2b 0x21432e46b58402))) (q (q (w 0x126c217849c8e2f 0x9d613a80448937 0x1a0a16cc2df05b1 0x61438b449d8302) (w 0x1ab621e86ac8e33 0x1a130c33b04c1 0x12e400344c18982 0x1e25f80068973)) (q (w 0x47a25fc513023d 0x146408f45138a2a 0x14562968158823f 0x56228cc52f02b1) (w 0x14c40ac452b8a56 0x14a629481588a5b 0x8ca0acc53302b1 0x159c119452f8aca)))) (q (q (q (w 0x14ce2b582328a63 0x8ca2b2c56d0465 0x15ec15042338ade 0x159e2cb83808543) (w 0xe022b5c5990701 0x16e422d43818b2a 0x15be2de845a8adb 0x150222dc5bb08b5)) (q (w 0x16d428345418b6a 0x15662da85588a0f 0x169a2bdc5b50b11 0x16d425f45898b6a) (w 0x14a62da8528897f 0xa82297c5b50a5d 0x16d41c042a18b6a 0x136e2db84da8703))) (q (q (w 0x14da27ec5b709f9 0x16dc2bf45378b6e 0x16562db859c8aff 0x144a25cc5b70971) (w 0x16dc29545138b6e 0x14c62db85308a57 0x1372266c5b30999 0x16cc27f44dd8b66)) (q (w 0x142e2d9850a89ff 0x15722a8c5b30aa1 0x16cc28a455d8b66 0x159e2d985668a2b) (w 0x154a280c5ad0a01 0x16b426a45538b5a 0x148e2d6852289ab 0x15da2afc5ad0abd))))) (q (q (q (q (w 0x16b400345778b5a 0x47e2d6811e800f 0x133a299c5ad0a65 0x164426b44cf8b22) (w 0x13862c884e089af 0x155227bc59109ed 0x16442b045558b22 0x15e62c885788ac3)) (q (w 0x163a2c2c5910b09 0x1644260458f8b22 0x15962c885648983 0x14122a4c54b0a91) (w 0x152c27945058a96 0x14462a5851089e7 0x138a268c54b09a1 0x152c29f44e38a96))) (q (q (w 0x13e62a584f88a7f 0x562293c54b0a4d 0x39c37b41598a96 0x16461ef839e8a97) (w 0xaec17e859788ea 0x39c1ca4599887a 0x39c34381648b3b 0x5540a986b28b4f)) (q (w 0x5ac0b380e50b5b 0x16d622583ba8b67 0x16de14683dd0451 0xe4c092824509d5) (w 0xa1c1b945b98722 0xffc1dc45bb869e 0x1a1e017810e8b7b 0x10aa37bc0e702c9)))) (q (q (q (w 0x7e4160471b8652 0xafe16e82be8e3b 0x11b238fc54d03fd 0x1ac2390c3910836) (w 0x59a391c29b0532 0x1b4423846a38d46 0x3dc07c86b28e4b 0x1ca622e84988e4f)) (q (w 0x1cae25f85350371 0x2a234ec3310d39 0x13a4041405580aa 0x38c395472d800e) (w 0x17c00f872c8e5f 0x26c04c810d00ca 0x60404486908e63 0xe142134691889a))) (q (q (w 0x1cd602d82b48e67 0x1b2a39bc0a90345 0xbfc15846cb816a 0xbfc198836c8e73) (w 0x1cf622287288e77 0x72e0e5811d0399 0x5d20e6c18102dd 0xbfc1b6473f80b6)) (q (w 0xaf616e82bc8e83 0x10ec194874380ee 0x3a40ff47458546 0xc3a3a3c38f0722) (w 0x1caa3a4c52f0afa 0x84c23e474b8256 0x19c619386708e9b 0x7ca3a7c4a50e51))))))) (q (q (q (q (q (q (w 0x1d4e252875183aa 0x1d562a484590391 0x5ea3abc18103dd 0x7443ab47598302) (w 0x1940fe80148eb7 0x109a00ac0e9005a 0xb7416a42ab8556 0xc1c1b8475d8546)) (q (w 0x1d8629a81b48ebf 0x1d960cd8763897e 0x82c10b86510c61 0x11d43b2846c8ecf) (w 0xa8c22087428ecb 0x11c422986ec8e87 0x65c24647698c92 0x1dae2b286ed0a36))) (q (q (w 0x43c1ca802d03fd 0x1dbe1ae82d28edb 0x12323b8c45508e1 0x12423b9c1310266) (w 0x17923bac1310266 0x12d23bbc0bb0d22 0xe3404c810b003e 0xac4017806500be)) (q (w 0x15e414c827f0566 0xfa42cd85a30a5e 0xdc41b6824104b2 0x7ca3bcc1250eee) (w 0x1d4c2f9477b895e 0x14c42b947538382 0x1dfe39f809a8efb 0x1e063be827f005e)))) (q (q (q (w 0xa404c801f0215 0xa6439f82b28f07 0x134c0fd81c10f02 0xdb412c843b0ef2) (w 0x1d4239fc77706e2 0x17c23bbc4a9018e 0x1654290473f8e7e 0x9043bcc14b07d2)) (q (w 0x166c1f44781824a 0xb408547858a5e 0x17c43a285e68f0f 0x1e2609287848e8b) (w 0x122a3a8c4a90ea1 0x106c1bf878b87f6 0x52c08d81210b72 0x1e3629885210b52))) (q (q (w 0x1e3e0a584bf0a3d 0x1d123c8c0110729 0x1df413f473f8e7e 0x112410b82d08e8b) (w 0x1e4e09283e88efb 0x440ff84c50aad 0x5c60c081708f2b 0x1e5e25a84d900dd)) (q (w 0x26a3ccc1d70e51 0x11143ae479b8022 0x1e7e26f806e8f3b 0x1e0c04184ed0465) (w 0x67428a85168f43 0x1e961fd848c8f47 0x7443abc1bb0ead 0x2ec05a85e50f4f))))) (q (q (q (q (w 0x1eae0cc84268f53 0x1d123d6c13b0f51 0xf84198837104b2 0xfea3d7c45108da) (w 0x843b583870762 0x17c0418783003e 0x1ebc017809b0132 0x13a432481230ee6)) (q (w 0xcc42b285af0a66 0x964228846d07c2 0x1454213476b86e2 0x20c000806e8f63) (w 0x14bc29984d909d2 0xbc04d8099009e 0xdc412c815b0f5e 0x114423683e10662))) (q (q (w 0xdfc213476b8ed6 0x9fa3d9c3fb0f5f 0x11542bc846d07c2 0x14960a5878f0a4a) (w 0x48c23a47b584b2 0x9fa3dcc3e30f6f 0x1da40da853b0aee 0x1ef61b882590f77)) (q (w 0x1efe1f081fb09a5 0x1ee43da811d0f79 0x9fa3dac7bf06e2 0x1f0628d87bd8af2) (w 0x1f0e12c87690352 0xdc23b8c1a90ee1 0x1ee43da813d0f86 0x1e0c39647b58f7e)))) (q (q (q (w 0x1d9414c82b1071a 0x26400a805f0dda 0x51c023813f0136 0x1ee43df87b5005e) (w 0x149200ac37104b2 0x11e1b882590f72 0x149612c815b0f75 0xdc23a8c0d10ea1)) (q (w 0x1b6423645258a4a 0x14923b2c3e1047a 0x1d943dc8047023a 0x1f02023c7ad06e2) (w 0x1dc41b8876504b2 0x1bee37d827e8a4b 0x1ee4023813d0a49 0x1ddc31040478f5a))) (q (q (w 0x18cc224875c8a4b 0x1872224c5250f3a 0x14960a386130f3a 0xdfc21382f30dd9) (w 0x11c40d281990892 0x112603d832d08aa 0x12fc29a81b50ed1 0x1ec292815b0892)) (q (w 0xbc0a3813f0132 0x1dac00a8765008e 0xcb43d6837104b2 0x1cfc3dc813b02b6) (w 0x543d4836c802b 0x841d840158276 0x4cc09786f8808f 0x172406887528893)))))) (q (q (q (q (q (w 0x19404d45258c6a 0xdfc1c8473f805a 0xadc0fd87228ea7 0x60417c475d8566) (w 0x1e7613183ac8ed7 0xb43cd47a984ba 0x26402784c48f37 0x1ed608380e90136)) (q (w 0x1ee621d81bd02e1 0x1262023c01f008d 0x11740eb844506be 0x7fa3ddc61b0c3a) (w 0xd7c31a47c1847a 0x18cc1e8866686bf 0x1f161bf838e8f87 0x1e1a3c8c0e90f21))) (q (q (w 0x166c2d284b50f6a 0x1dae3b585e48f0f 0x1ed621d81bd02dd 0x1ec3b547c78302) (w 0x8bc13f476b8132 0x41c3b547c98462 0x90c12383948f97 0x1f3e02f830e8f9b)) (q (w 0x15a429984bb0b06 0x46c0e4848c8fa3 0x16bc3b9814b07f6 0x159420d85470a4e) (w 0x1d4c1c885330466 0xd9c3e587cd0f12 0x131a293c33705da 0x1cb400e80490492)))) (q (q (q (w 0x1e82124c04f01d2 0x26c02782490f9a 0x149c01781430132 0xd9c1b282ed066e) (w 0xbbc02982a08493 0x17c25a4053855a 0x99c12f830f004a 0xdfc1fd822d0462)) (q (w 0x162404b8053084e 0x9403d817e804b 0x123c24581c3033a 0x148428f84590afe) (w 0x404074814b0f1e 0x1dd42268121020e 0x99e0928778804b 0xab6226808902fd))) (q (q (w 0xe4420d848f0386 0x2e401287cd04ce 0x96c3d940258eea 0x14c247848b0f46) (w 0x147c22c804f0b12 0x52c3c780990136 0x1dd40ad8121020e 0xbfc2a787c084cf)) (q (w 0x96c1fd878d0b52 0xe5420d879b0916 0x1e0413387530722 0x99e1b7823f0eea) (w 0x5d215ec2a30579 0x149e21d84c78382 0x94133802f0ed5 0x7fa012c0150492))))) (q (q (q (q (w 0x92618785830aa6 0x99e3a382af071d 0x1e7a3a3c2470f11 0x714275811f060a) (w 0x13c0ba81a503ce 0x3a404c809b00b6 0x4f405d815b020e 0xcdc176843b0282)) (q (w 0x7142d487a48ed7 0x1d4c20d84eb0a62 0x1dac3bcc7cd0722 0x5417683370e8e) (w 0x1dae0128141027a 0x1e063c9851d0b49 0x122a3c6c2ff00dd 0x96c133879f8836))) (q (q (w 0x137c2ab878d09d6 0x7143c0811f0a3a 0x13c0ba81a503ce 0x3a404c809b00b6) (w 0x50409e815b020e 0x1e8605d836f047e 0x1e043a381c50d39 0x1d4c20d86e48f4b)) (q (w 0xe423d2c7a50722 0x122c0e2841b0f02 0x8fc3d2825b0922 0x1dac1b787a10f4b) (w 0x4f405d80150876 0x99a3b5c0250282 0x116424683fb06fe 0x13ac2d48551038a)))) (q (q (q (w 0xaf2133c5310ad2 0x99c182861f0882 0x1de4083809b00b6 0xbf417683370e8e) (w 0x99e0a0813d0176 0xaf60e28459091d 0x13ac1c7825b0f3d 0x1cec15782bd0f02)) (q (w 0x1e8404d84410c3e 0xdbc11f87a5020e 0x2ec00a876b04ce 0x960128141027a) (w 0x99e25084af0c39 0x18d2376c2ed0dd9 0x99e133861b0952 0x5b23a1c7430c25))) (q (q (w 0x1e060c0876b8376 0x99e13386910f75 0x126a3cfc247071d 0x18d4318835f07fe) (w 0x187e220861e86bf 0x99a124c2af0491 0x85c1db4267804a 0x18d431883ff07a2)) (q (w 0x113402d8527076f 0x11e1bf80468f43 0xd7e31a81d706bd 0x15cc26d878d0a61) (w 0x11340bf44db84fe 0x79c3d2c1c30f1b 0x1eee0e1817e8f67 0x1e823e5c1a503ce)))))))) (q (q (q (q (q (q (q (w 0x94027872d008e 0x41c04c809b01d2 0x1bb23d0c2670176 0x1e4c1ca46ed8f9a) (w 0x15cc2a7859503fe 0xdbc26d827f00be 0xb404a87cd0dda 0x16143e744db8132)) (q (w 0xe543c985a30f0e 0x41426d82310492 0x1e0c04c8095005a 0xbfc29842498f9a) (w 0x16543c983950f82 0x1f3413f85730a9e 0x1e1e3a980fc89b7 0x12e42d285090f26))) (q (q (w 0x42c04d804f098a 0x1bb426d836e8f9f 0x85c148822489b7 0x1bb631985c907a2) (w 0x1bb422e81c108fd 0x10ec17e82b503f2 0x1e4c2d18585061e 0x128437647d387be)) (q (w 0x1f343e9839503f2 0x1f0a1dbc44d076e 0x1f0e21d847708ba 0x11ec0e181a503cd) (w 0x7e4376845d0e7a 0x10ec3e183df072a 0x16438983b706be 0xbf4196825d0e5a)))) (q (q (q (w 0x1f2c23d473d8462 0xe540fc86ed08ba 0xd7c21d87c307be 0x1cb402c844d076e) (w 0x1cf41b782570e26 0x41404784db0462 0x1e0c17e87cf004e 0x4f4124807b0f9a)) (q (w 0x4160ad80bb028e 0x9262cd850701f9 0xe541c9879306fe 0x414016879b0216) (w 0x543d087830f9a 0x99c09e80bb004a 0x14c02c8096804b 0x11bc1c384270542))) (q (q (w 0x147c3c7819d032e 0x2e41b3814b0c72 0x11443b98301060e 0x9ec3c540538242) (w 0xfc0a5804906ca 0x137c2c484d50a46 0x1bc00e804709b2 0x26404d804f0f2e)) (q (w 0x48408380e900a6 0x11443b98309060e 0x70c3ab874280a7 0x4ec05a83670c72) (w 0x20a082c30705fa 0xdfc07e850f0986 0x1e5c3cd82678726 0x42c04c809b009e))))) (q (q (q (q (w 0xd7e3c184510ee6 0xcdc1b7825b0915 0xf8c091846e866f 0x52c017835e86cb) (w 0x41419b852f0a3e 0xc24183815b00a6 0x11441b287730602 0x1bc29784d880a7)) (q (w 0x3a404c809b009e 0x7140f34105820e 0x1de4275846b06bf 0x14c05d8337020a) (w 0xc04184830702b6 0x14e22883650ee6 0x416024827b0a5d 0xede2328387084d))) (q (q (w 0xedc26dc6d908dd 0x47429481b503fe 0x14e401f81050296 0xa842a984d50a46) (w 0x136426f84dd003a 0x26c027806f0f2e 0xc240ad87ad0132 0x41c09083070602)) (q (w 0x6741db401d81d2 0x12fc0d481e709b6 0x154c183830903fe 0x1bc26c84df0542) (w 0x4f404c809b009e 0x41c074801d0176 0xc1c180815b0242 0x79c2358394803b)))) (q (q (q (w 0x150c2a681cf03fe 0x1eca037c513097e 0xc2403781058352 0xa8603d80bb060e) (w 0xb43cd82670215 0x2ec3c182a10006 0x1bc044810484cf 0x26401683070612)) (q (w 0x4f40a080bb04ce 0x54012801d00a6 0x14e3488742803b 0x1be1f186b706c9) (w 0x94183801d00a5 0x562f6801505fa 0xaca00ec00f0215 0x1eda012c05f00b2))) (q (q (w 0xcdc0e74059824a 0x13ac2898543020b 0xa861ff849e84cf 0x5d21b2c44502fd) (w 0x1884220849f80ee 0xd960e3808906ca 0x65c0e181a504ce 0x11a40f581b103d2)) (q (w 0x99e0f583090602 0x4ac08487830f0d 0x151c289843101c6 0x65c395451f8a86) (w 0x155a2c4c1e903d6 0x1d4c3b680fd0a22 0x4ac08487cd0f06 0x16260f5858901c6)))))) (q (q (q (q (q (w 0x1886074802d021d 0x1ade17687c906dd 0x8b411f834106dd 0x15dc2c286b7061e) (w 0x14d429d853d0af6 0x4d4086802f0372 0x65c0ad8119038e 0x99c2c481eb03d2)) (q (w 0x414298426782b6 0x106c3c180fd0a12 0x4ac08487530722 0x65c28f872b01c6) (w 0x56c17f8305060e 0x147e1e88224820b 0x18c43b385898522 0x128423d46b78b8e))) (q (q (w 0x1cb621d86d988ba 0xad40fc86ed0d6e 0xbc25a805f0536 0x1be429a80270052) (w 0x71c09a81b90e62 0x56c08281190272 0x7a40cb81a505fa 0x99c183862103d6)) (q (w 0xbf40294105802a 0x99e21d861e80a7 0x14a30fc1bd0be1 0xffc1de4053820a) (w 0x17c421d81cc8d6f 0xc1c08285e50376 0x5442e0405380a6 0x73605d8742820b)))) (q (q (q (w 0x732376c0770581 0x73602982fd0d22 0x123a398c0bb0bc9 0x14940f9873d8386) (w 0x1a2422781050376 0x17c432980b5095e 0x17c421d80b90376 0xd9c0e683070e62)) (q (w 0x15d2029c2fd00a6 0x1d7413f805f0976 0x1da2082c029005e 0x4140e6c77f034a) (w 0x149612c873f0f7e 0x134e11e824109a5 0x6940f581c10c35 0x134c39f81050efe))) (q (q (w 0xdc41b682590a4a 0xbd41c6846c8a4b 0x12ec39185690562 0x43c0868025003e) (w 0x96439f81050132 0x65c09a872e804b 0x7ac0f4810f021a 0x964012861b020a)) (q (w 0x1cfc1b8836d09a6 0xd9428940258876 0x1dc40d281b10386 0x542f281eb03d2) (w 0x9643b2827f0ae6 0xbc029837106da 0x145c2738082820b 0x7c0f48771026a))))) (q (q (q (q (w 0x26404d804f021a 0x184c22081cc8107 0x96408780e30106 0x4141b8876506da) (w 0x1bea041c053002a 0x1d2a082c7c1047a 0x65c0848395026a 0xd040e3872a839b)) (q (w 0x14ec2bd85770f92 0x73407181b90a6a 0xbc082819704b2 0x7ac0f481a50efe) (w 0xdb412c862102b6 0x542f2826706e2 0x1232041c08300a6 0x1a44041410588b2))) (q (q (w 0x56c01285248107 0x1a440418053002a 0x960eb82ac802b 0x17b434887310029) (w 0x8f4120863c802b 0x20e1e485ec80a7 0xdb20e6c1b10d65 0x20c00a4267860e)) (q (w 0x20e2298470802b 0x146a1a0c1a906bd 0x131a1afc13d0282 0x71c0f4436580ee) (w 0x5600a85e88a4b 0x5c22b9c1c10e59 0x15ee22081bb00ee 0x13aa309c547039d)))) (q (q (q (w 0xa6415846fb857a 0x1cbe2d783fa8e57 0x3460a880d103e5 0x1cc616e82a30ef9) (w 0x1d0e158838b08d9 0xef23a5c25906d9 0x1ce210ac401042a 0x9f41b842998532)) (q (w 0xef60dd816e84fb 0x8e239cc44f08d9 0x100c36046bf8d7e 0xfbc19382c28eaf) (w 0x1d9622481e8864f 0x168a3b3c7a906dd 0x441f382010aaa 0x18f23b4c2b30256))) (q (q (w 0xdc231ec3e103f6 0x95c1d6474b8e96 0x7aa3b3c76704b6 0x4a40774145828a) (w 0x16f61e985bc8edb 0x1de60fe8065056d 0xf9a3bec1af08dd 0x2023bfc4bf0b36)) (q (w 0xdea3c1c00709d2 0x2c23c3c3510502 0xcb41644045808a 0x1e2e1f584768163) (w 0x8023a1c4510e85 0x194a3c7c4b50a9a 0xaca3cbc1bf0652 0x984134479b80ce))))))) (q (q (q (q (q (q (w 0x9a634885f884c3 0x7aa2fcc28d0831 0xdea02cc1b100b2 0x1ea616f87a1851a) (w 0xbce17682f30565 0x12cc06e834d0f51 0x1eb622884268f53 0x1ece14682df06e5)) (q (w 0x12b43dbc29306f1 0xa8622182a08f87 0xd3e201834f0935 0x1662353c4a70d4d) (w 0x10a423d4599840e 0x53434047cb837e 0x6340b646818952 0x1aa622e86a88f9f))) (q (q (w 0x27a3e9c0cb0d55 0x7a201ac0cb006a 0x3741bc40cb828e 0xdee069837a8fab) (w 0xdda3ebc3eb0731 0xa8c15f47d98192 0xb7421c86708fb7 0x100c24d46718546)) (q (w 0x1e2e21b878a8fbb 0x1f3a144c28906e9 0xa341bc47cf8376 0x1f861a883748fbf) (w 0x11e2337c4b10cdd 0x10e43cb4479886e 0x1f8e06483748f2f 0x5921bdc35306f5)))) (q (q (q (w 0x70433f47e5835e 0x11740e084788fcf 0x1fa6141841688f3 0xb523f5c3070561) (w 0xd5c16a47ed854e 0xa341154357854e 0x1fc606c80a28fdf 0x7aa3f9c1d702fd)) (q (w 0x12b433f47f5817a 0xfac25084768fef 0xae23fcc43708ba 0x5ca15cc31d0872) (w 0x5ca3fdc0750882 0xec05247fd887e 0x1fc23ffc2e7014b 0x67c0f247f185ce))) (q (q (w 0x200628580fc833f 0x1ff2401c4470fe5 0xf542da48058306 0x20260d781e6900f) (w 0x202e110824d0411 0x129c11a82870ead 0x1d5e14b82cc850f 0x203612382ed0465)) (q (w 0xeb41d8813701f5 0x9de142827681f7 0x10aa142c09106dd 0x1312407c1bf095e) (w 0x1b72408c06100d2 0x2140bb46dd860e 0x16b40b348138312 0x20560d984708b5b))))) (q (q (q (q (w 0x5ac0aa80130f05 0x16d240bc2af02ce 0x4a43bf4819879e 0x11c42378247076e) (w 0x59409484749037 0x95c108481d8366 0x20862b2845a903f 0xb2a347c1830d1d)) (q (w 0x15e42d748238cda 0x122c19b83fb04fe 0x2ec1b7836d047e 0x110c3714579866a) (w 0x134401846e387fe 0x114419a848a904b 0x20a61838644904f 0x19e2415c3e708dd))) (q (q (w 0x100c3f4482d8076 0x19f6173867c8fd3 0x20c6256882f81b2 0x29a34cc1a50d31) (w 0xec04f40a785ce 0x8042a9853a813f 0x16c3794833836e 0x20d622b84268de7)) (q (w 0xdf241bc23f061d 0x1ae241cc28d05c6 0x20ee19b8257083a 0x1c4a41ec0bb03d5) (w 0x9b420247138786 0x35a136c4110832 0x6fc30340d78276 0x106625086e28823)))) (q (q (q (w 0x1042371c0750bcd 0x129c2dd4411895e 0x11e1e180468b77 0x16f23a8c1510ea1) (w 0x10ec33745bd8886 0x11e625084788cdf 0x18f23a9c3c30ea5 0x10ec0b7463d8616)) (q (w 0x1be090806e907f 0x134a3dfc30b0f7d 0xc2c02944d3847e 0xbfc182823280a7) (w 0xdfc07383929083 0x1f9e19287e69087 0x210a422c0770a4d 0x112408448478786))) (q (q (w 0x3e4014810a9093 0x213625387b69097 0xc6622f83190d11 0x1d623ccc4470f31) (w 0xb8c1b9484f83a2 0x1c6431a4851851a 0x1e52429c60f0bba 0x215604d8099009e)) (q (w 0xdf242bc07d0595 0xa34171831f01ba 0xf24301437d8966 0x1f410686b090b3) (w 0xcfa42dc63b0592 0xac242ec5310b16 0x1e3c42fc2330606 0x1b341584861898a)))))) (q (q (q (q (q (w 0x440e648638616 0x73615982b108e2 0x219625a84d900d5 0x3ca04fc191013d) (w 0x4a41f441918242 0x1084433c393071e 0xae616d82b890d3 0x152a16dc1870e11)) (q (w 0x6c4238486b80ce 0x51605b814490db 0x21be22b83390915 0x13aa438c5630421) (w 0x1e62439c3390676 0x8fc1b648758946 0x62c2ee423f86de 0x20dc299858290ef))) (q (q (w 0x21e62028412906f 0x210c1c8824507d1 0x1322421c0e706fe 0x21f6019887b896a) (w 0x21fe07884c10a05 0x2082440c33b0921 0x2086213875d05e2 0x109c2b683350921)) (q (w 0xc1c23f85dc8adb 0x39c0b4488385fa 0x184e08f8612910b 0x5ba443c0eb02c9) (w 0xb8435548898306 0x222e02788648d57 0x2236199832f0ad1 0x5f2099c13307f5)))) (q (q (q (w 0xb9415d488f8896 0x224e1e583b89123 0x22562b4855d0421 0x12da438c4c510e1) (w 0xee225bc17f0416 0x6143fd48978896 0x22663c182cc8ff7 0x221a15cc2a30571)) (q (w 0x1c2c1604887835a 0x1eee03d87ba8e17 0x226e093812b0721 0x28a114c0370451) (w 0x13aa44ec071030a 0x8a244fc1a90362 0x394087422985c2 0x21ee43d80309143))) (q (q (w 0x7a2451c12703d5 0xc0c23648a58176 0x1843c148a788a6 0x22ae18386d29153) (w 0x1a8a456c45108dd 0x54c0b248af80ce 0x5a403181fe9163 0x140c07748b385f6)) (q (w 0x22de181872a916b 0x43a45cc3ab0215 0x3ea45dc0e30282 0x22f61bf8047058e) (w 0x25a45fc06702d5 0xe4a460c07d00be 0x1c4a461c0e903fa 0x8ca462c0f9041e))))) (q (q (q (q (w 0xb7c37848c78676 0x8cc27c80c28de3 0x232e0cb86769193 0xb8c466c28f06e9) (w 0x234609a810c919f 0x11b2469c24706e1 0x191246ac45305da 0x131246bc63b011a)) (q (w 0x11ba46cc07d00fe 0x1a1246dc4550356 0x2ec40448dd83f2 0x14cc2c1830c9013) (w 0xdd2470c33b11bf 0x90c46f48e385c6 0x113404486ea91cb 0x71c0e2851a8dd7))) (q (q (w 0x23a6023875691cf 0x28a475c29710c5 0x112c0bf48ed85ce 0x23c612f823291df) (w 0x23ce25f8535036d 0x7ca13ec30904f9 0x4e41d748f5837e 0xf7408943af826a)) (q (w 0x23e613c822291ef 0xe62065c0bd0195 0x1fc04b48fb886e 0x8c08648fd8052) (w 0x2406108801b11ff 0x8cc2ad88d9059a 0x8444549038a62 0xa5c31d82c9120b)))) (q (q (q (w 0x24040278756920f 0x15a4271855d00d6 0x3a408749098466 0xd4c43a490b8012) (w 0x243644a82cc90eb 0xb32487c013021d 0x244e31d891184ba 0x4d40cb81270a35)) (q (w 0x7ac086810f0982 0x234047807f03d2 0x24c45180f2922b 0xb32451c10d0212) (w 0x245e46c84c5041e 0x8cc10082ed0e55 0x5c3ab49198aae 0x3e607c820f021a))) (q (q (w 0x1ad42aa88e71101 0x6640f2491b8402 0xe3a48ec52d033a 0x15a40fd82b1101a) (w 0x18ec166825d05ea 0x17c0328297122a 0x130425d891d084e 0x17c0328297122e)) (q (w 0x1c1a48fc37f01f2 0x1d4a383c4ad0382 0x6e4077842708ce 0x226c281853d123a) (w 0x7a40f584c1032e 0x3be1bf808d008e 0xac20d0c1a105ed 0x109a17bc1fb0f3e))))))))) (q (q (q (q (q (q (q (q (w 0x97c1fe44678a32 0x1d4c08086f90e26 0x11242d285b10f26 0x8cc19c82bc8f3f) (w 0x40437c83f70a36 0x16943cf87930ea6 0x4f40a089170982 0x17c0328921918a)) (q (w 0x248e14b837f05ee 0x216c08082630df1 0xabc18183930ad2 0x50414b851b0ee2) (w 0x12ec260837f027a 0x248c492c05f00ca 0xa5c1bf88c505ee 0x79c04689129247))) (q (q (w 0x109c181819d0ad2 0x146c22a87710352 0x19414b84c10976 0x80442f491380be) (w 0xbc4213485f8aae 0x13042c3891d061a 0x97446f4927922e 0x1f431d82cd05e6)) (q (w 0xacc121815b124e 0xdfc14b82b503fa 0x8343ce4927918a 0xa5c48b823310b6) (w 0x13ac1f187528f3b 0x1bf2494c0f70206 0x24ae37c810901c6 0x114421381571252)))) (q (q (q (w 0xb3412e885d06fe 0x1e7403e88c10c76 0x23141bf82970606 0xacc12189271253) (w 0x249e14b82b503fa 0x181c496c3510471 0x12b40e083190fbe 0x97c33543198192)) (q (w 0x24be19d82c90c0f 0xc0c48188030c66 0xbf414b83190c62 0x23a610788e88633) (w 0x1d4a019c0b70065 0x41c179825d0f12 0x1f4460863b059a 0x7f415982431242))) (q (q (w 0x109a498c297056a 0x1d4c2dc846502ae 0x18ec166810704ba 0xc0c3ce807d1182) (w 0x90c1bf88c51262 0xa5c15a81fd0566 0x90c18c45b9827a 0x189414b82b3056a)) (q (w 0xa5c15a81fd124e 0xc642dc85ee8633 0xbcc2c3830c8633 0x90c16682c911b2) (w 0x249e14b82b3056a 0x89c112828d05d1 0x8941058926844b 0x7e404582c50552))))) (q (q (q (q (w 0x24c61e88297056a 0x2404499c2310619 0x23642b18587124e 0x90c4988027012e) (w 0xe8414b82b3056a 0x4d423481e49263 0x142448e80fd084e 0x1fc1c484b90982)) (q (w 0x230404b810d021e 0x42249ac1fd052e 0x109c1c4851b026a 0x24740cb84690362) (w 0x24426081e903d6 0x89410582cd00fa 0x24c449a80270052 0x22c16282a907a2))) (q (q (w 0xad40fe81f90566 0x24c60ad83a1052e 0x24d618682310421 0x1fc46c85630b0e) (w 0x82c1128027012e 0x249c49bc08b058a 0xacc12181f90552 0xe8414b82b503fa)) (q (w 0xe34237493987a2 0x146c07e84550216 0x78425c84c10a12 0x230404b809b00fe) (w 0x24ee09e814103fa 0xe1449ec19d084d 0x11540d4846f03ce 0x1f404884c10a36)))) (q (q (q (w 0xa4112820b059a 0xf4449c893b004e 0x7e404582c50552 0xe8414b82b503fa) (w 0xc64498813d0282 0x106c1bf85788633 0x6e408c889b039e 0x2ec45281eb032e)) (q (w 0x24c640f82c88af3 0x15e42dc888d06de 0xbc15983070486 0x23642b184bb0136) (w 0x130429e84b90a86 0x2ec04a807f00fa 0x15e614b82b503fa 0x240a49cc25d0a5d))) (q (q (w 0x24e42be830d1252 0xad40fe82b30486 0x9741798579052e 0x240c2dc88949207) (w 0xa5c15a82b30486 0x25c014825d05e6 0x1ec31d85b9859a 0xa5c0ad85790632)) (q (w 0xd4c42643198bc2 0x56c48f8318909b 0x23fa481c3191246 0x236426282cd0052) (w 0xb3412e890091ff 0x158c48a82970c76 0x17c032829711fe 0x24a629386309247)))))) (q (q (q (q (q (w 0xd4c0eb84a70935 0x106249dc63507fe 0x149c49d493f83ae 0x24fc31249299252) (w 0x24a649486270c52 0x24ee02d8517057a 0xcec4a0c1330209 0x24a24a1c51711ce)) (q (w 0x16c449d894300b6 0x19426284bb0982 0x24ee09e814100be 0x16ae2d589410a2d) (w 0x4cc17b841b0919 0x14c24a0c5b10466 0x68c2d4842305ee 0x2a4082845907f6))) (q (q (w 0x2a64a084f30a3a 0x77c0f089290672 0x18ec166809904ba 0xa5c49d807f0052) (w 0x4f40a0805f00b6 0x6a423744f39246 0x145c085841b070e 0x12e428480fd1226)) (q (w 0x194047807f0976 0xe1e09e814100be 0x2172041c3030105 0x77c0f080830152) (w 0x97443880290132 0x1efc1c3863b059a 0x17c032829709e6 0x240c491813d0282)))) (q (q (q (w 0x249449040a98632 0xdfc462891f05ee 0xe1e02f8065052e 0xdb412b82ff0ad1) (w 0xa5c1b782c9047e 0x2104269837089e7 0x12ec2798333111a 0x134e05d807f11b2)) (q (w 0x264199802910e1 0xa5c269863b059a 0x56c05483870176 0x2a618c805f00ca) (w 0x178218cc3e308dd 0x7ec15840a98152 0x19412e8870870f 0x60438a490380be))) (q (q (w 0x1872490c61b123f 0xeac249816f0302 0x1b7c3cf4493821a 0x10ec0e086570926) (w 0x124c3e386148927 0x6042f244939242 0x187232bc1c1107e 0x5443ad483f891e)) (q (w 0x192c30d85c70376 0x674249802f0cae 0xbc418184270a5a 0x56c15982fd05fe) (w 0x18ec03e807b0152 0xa5c1bf82f70592 0x107c0d0852c82a3 0x124e02d85268343))))) (q (q (q (q (w 0xc0c22981a1084d 0x1e740a884931242 0x230c17b88d90982 0x2a40ad829706fe) (w 0x18ec03f807d00f6 0x686396861c82a3 0x171e319844b0eb1 0x10ec0d081d10ca6)) (q (w 0x1dd446841a18382 0xdbc22c81c90122 0x68424584910123 0x118c17e807b061a) (w 0x185443a861c8343 0x1d660ce852c8caf 0x6823bac44b109d 0x161c15982430152))) (q (q (w 0x8c425c854311b2 0x7f4438825f04ae 0x18ec03e807f056a 0x68614b82c902a2) (w 0x9d224ec49d0b8d 0x2cc1bc849b051e 0x2ce06a83530956 0x9d631887750c35)) (q (w 0x19ac2f281d10939 0x97c0d082750937 0x2a415a81fd10e2 0x1f403d82970592) (w 0x6860a8863b00fe 0x42c087812f01f9 0x124e24981a08b8f 0x9d4438825f0935)))) (q (q (q (w 0x5440d080650926 0xb2403d807d00fe 0x54605482970c76 0x68614784b306f1) (w 0xbc12e83671191 0x1f446082cd012a 0x2a415982f30f3a 0xbdc46188c502a2)) (q (w 0x195a1bcc29706fe 0x124e21d81c102e2 0x7c224dc0830c35 0x192c31a84ab8956) (w 0x60423886270376 0x664249849b03a2 0xbd419c84270a5a 0x1e74260832f05da))) (q (q (w 0xbdc1bc805b00be 0xa5c1bf88c51186 0xde60a880a902b6 0xc3449389390af9) (w 0xacc15a824305e6 0x23644204493852e 0xacc1b38333012a 0xa404b449b852e)) (q (w 0x842325c8d9098a 0x192c2ad82cd000a 0x1dd6119853111b2 0xb340e8807b0939) (w 0x1dd414b825d0676 0xbcc12181fd0bca 0x127614b82b3056a 0xb34011c0230215))))))) (q (q (q (q (q (q (w 0x171a3bac07f0052 0x12e41668509011e 0x19414b87751206 0x14a43b0479d80be) (w 0xe2423984270332 0xbb417a82b1071a 0xe3435e833e8ec3 0xedc237484f855e)) (q (w 0xfec0828759032e 0x38c22887730a36 0x16a442782b1067e 0x14c42b288ff0b1a) (w 0x1efc03282330a66 0x17c3ce80e30ec2 0x1d8614b815b093a 0x18743f9c07b0fe5))) (q (q (w 0x1d8412e833b059a 0x1d8630c844b052e 0x75c1c687390541 0xcd4183861d0562) (w 0x1864293861b0ec2 0x1e7402d832d052e 0x5441bc80a9093a 0x11b422a81b48543)) (q (w 0x1e04150473988ea 0x5441bc849d00b6 0x1f7a054c5e10152 0x54606e84b1064a) (w 0x237a150c57d0619 0x12421bcc46310de 0xde4420848b0eaa 0x3dc1d588030c3a)))) (q (q (q (w 0x1e3c00580130216 0x1fc03e807b041a 0xacc15a82430592 0x1e3a1bcc63b052e) (w 0x1d5603f849d80fa 0xf341dd47618486 0xb2410586190896 0xde43cec617052e)) (q (w 0xde4335861a86f3 0x42c1d588030c3a 0x1e743c7800b0026 0x18ec03f807d00f6) (w 0xacc15a82430592 0x12b43f34379852e 0x1e76401862f0c52 0x2ec1d581df0922))) (q (q (w 0x4c39f810b021e 0x145a3f3c78f0016 0x43c097850b0282 0x2c009810b0b8e) (w 0x213e03f82bd0ec2 0x143c2bf85611269 0x1cfc2e380bb0a12 0x1f9c3b0800b0026)) (q (w 0x1ec14b82c908c6 0x1f9e121807f00fa 0x166c460c4551055 0xc0c29784eb118b) (w 0x234640186349193 0x5040ef84911192 0x43c0f080f70756 0x2c009873f0216))))) (q (q (q (q (w 0x240e121820d0f1e 0xc34490c45508dd 0xf9c10885130462 0x5042bf85950ac2) (w 0x78409785090a1e 0x42c2e3810f0176 0x1d8400580130e7e 0x90c1bc87e71206)) (q (w 0xa5c16482b3056a 0x18ec03f807d00f6 0x15fe401861c86f3 0xc2c15882450d7a) (w 0xa5c164820d10c2 0x43408c80fc8fcf 0x240e2e3819101e6 0x1ec29387e70c35))) (q (q (w 0x130428189030c76 0x1f9e0ad84b90a12 0x130415e835f1229 0x78a491c07d00fe) (w 0x46c08c8127039e 0x11c20f1c19101e6 0x244c0d484550616 0x5041af879d11a2)) (q (w 0x42c08780f70752 0x1f9c279892303c6 0x14242a185031206 0x23c25c84c10976) (w 0xde402d8065011a 0x1f403d80a902b6 0xa5c164863b00fe 0x8cc28885c683c7)))) (q (q (q (w 0x247a1bcc3ab04be 0x78e0f1863b00f6 0x15f43ce833b0a5d 0x1f9e1b38463061a) (w 0x4141d3c3a7084d 0x21cc0cb89138332 0x13e406181431192 0x187419d84510466)) (q (w 0xd9c14b861b1006 0xa82492c7e7025e 0x68a150c52f1192 0x166c27784bf00aa) (w 0x108c20d846f07ce 0x98c19d83ad11a2 0x7840a081df0542 0xb1c03d87e7124a))) (q (q (w 0x43c085812f06ce 0x127439f800b0026 0xad417988fd0486 0x78c14b82b30152) (w 0x24843ce88d080ab 0x7840a083e70a26 0x1654298833b0afe 0x1ec02a85c70a12)) (q (w 0x42c097873f06ce 0x12740058013021e 0xbcc47e82b30486 0xa5c15a80a903c6) (w 0x6641d3867680ab 0x114427582a1032e 0x171c061833f0286 0x14cc28884f90b1a)))))) (q (q (q (q (q (w 0x4bc1b382970466 0x152061c10f0216 0x1ad202ac07b123e 0xb3404b825d005a) (w 0xad4179824300aa 0x78c05482970566 0x68e0d488c080ab 0x15fc48a835f0282)) (q (w 0x223448c830d0676 0x168c25d84c500f6 0x17c26084b50afa 0xe9e176807f00ca) (w 0x71422c891303cd 0x24540c8835f0216 0xc14277c33f0bca 0x78c17683a7045a))) (q (q (w 0x240c14b858b011a 0x12e428484c10a06 0x154032808f00be 0xe9e0ad80a900fe) (w 0x240c2c5808d09dd 0x12e428484c10a06 0xdc40ad807f011e 0x1d54116822f047a)) (q (w 0x2a414b83a70562 0x23402f806503c6 0x15402d878100aa 0x13140c88774874f) (w 0x1232277c50511fe 0x77c08584590756 0x13e6281819106be 0x109c093848703c9)))) (q (q (q (w 0x43c48e83a901e6 0x21c428184f9021a 0x16aa27cc25d0982 0x4f40c881df09fe) (w 0x83c3ba89010242 0xb3412e809909f2 0x1eaa27cc4ef0ac6 0x116408281e7074a)) (q (w 0x4160a0835f11ce 0x247424383a9084d 0x140c08281e91146 0xa404984c110e2) (w 0xcfc2f2810589f2 0x19402f84ef0b26 0xb3412e815b0152 0x78c1768297074e))) (q (q (w 0xb3412e884100aa 0x17c1d384ef03c6 0x56c054805500ca 0x8bc48c4487852e) (w 0x97408244f9867e 0xa5c032805f059a 0x164c166825d09f2 0xa5c032805f09de)) (q (w 0x1541d381e30bca 0x43a082c15b0152 0x11540da81270246 0x1dd40c88900824f) (w 0x14ec25a8501041e 0x13e627785630a6a 0x2ec1b8823d0401 0x13bc2ab81050bca))))) (q (q (q (q (w 0x2a402a806500be 0xa5c24382b102b6 0x188c0a8862c820b 0x5c621f817082a3) (w 0xc2c0a8c1bb02a2 0x56c277832d0466 0xb3412e82ed052e 0x19402f805b052e)) (q (w 0x14ee0dd8170890f 0x91419f86bd02a1 0x9741968201045e 0x13bc2c98557059a) (w 0x121c14b82b102b6 0x546032805f00b6 0x60406e81d30955 0x121e311862f0376))) (q (q (w 0x12ae08581910219 0x6ec0b887b90c59 0x11d4049812682e3 0x9140b8837108da) (w 0x16c10084f9047a 0x56c2778557059a 0x54442082b103b2 0xb3412e84ef020a)) (q (w 0x154032805f074e 0x2a40ad829703c6 0x24e121878e80ab 0x1e3a02ac0550bc1) (w 0x2c35a40a98016 0x416166809704ba 0xd9c093c00b0135 0xa5c15a82b30936)))) (q (q (q (w 0x18ec179810482a3 0xa5c15982b50486 0x54c44d81b682e3 0x78e30280e702d6) (w 0x21bc1d3c3ab0d75 0x126e15e835f0a5a 0x39c0b581ad1085 0x16ae32e861089f3)) (q (w 0x109c0f1849b09f2 0x8c4178887106fe 0x78e260853d061a 0x39c24dc46b02d5) (w 0xd4c3ef44f990d6 0x19ac3088781894e 0x182411980c904be 0x1ec0f1830309f2))) (q (q (w 0xad412182fd00fe 0x192c2d285870566 0x18ec03e82970592 0x112c223863283c7) (w 0x78c3b0479d82fa 0xa5c15982b50c76 0x182443a861083c7 0x48c47947ab8c1e)) (q (w 0x1f9e17d816b02a6 0xeac24848a38c0a 0x5ac3d5884f1183 0x228c16481df03c2) (w 0xa5c15a82b30c76 0x70c41f484f825e 0xbec0bb865d083e 0x21342e1483f8c0a)))))))) (q (q (q (q (q (q (q (w 0x18e40b586110c12 0x20fc05b81df03c2 0x42c08780b5109e 0x7f400580130e7e) (w 0xacc15a82fd03c6 0x78e31d807b052e 0x19430289230b55 0x1ec0ca81e300ce)) (q (w 0x78e04580550c76 0xbac208892d0fbd 0x12c406a82fd061a 0x23642c386090c1e) (w 0xad415982430c76 0x54c0db4411852e 0x39c17d816b0256 0x14f40ec841110d6))) (q (q (w 0x18ec03f807d0982 0xacc15a863b0ec2 0x19ac3084411852e 0x74441fc25f0166) (w 0xbf427c86090466 0x10443c783030486 0x1ec15982b50486 0x18ec46c807f00fa)) (q (w 0x1842208c2970592 0x20fc119484f8166 0x184241fc2fd0606 0x19c2f148a39006) (w 0x23d2208c41111a3 0x182430781d10962 0x7643f388f5816a 0xeac2e347e78276)))) (q (q (q (w 0x20fc30885110cd6 0xb2430481d10166 0xbf431d807b052e 0x97c275483f8216) (w 0x83427549138cd6 0x112c2238633122b 0x6cc48981d102fe 0x20fc17d816b02a6)) (q (w 0x43c09787e70606 0xad412180130216 0x194016873f0566 0x1ec03f81e30822) (w 0x15414b863b0592 0x23f424e810483c7 0x8cc19d85aa8823 0x18142dc807b11b2))) (q (q (w 0xad412182f309f2 0x65424982970566 0x1276045805503c6 0xad412182f30821) (w 0x1eaa208c2970566 0x170a2d5c8d9118e 0x25401780b50f6e 0x183c25885ab012e)) (q (w 0xbf4179832d0c12 0xa5c15982b50486 0x192c2d283e88b57 0xbec0b581551136) (w 0x16ac43580e7070a 0xa5c15982b50486 0xcec42745ab8822 0x236411981d10b73))))) (q (q (q (q (w 0x6842e1464b80f6 0x3743258097005e 0x12742d584f90c12 0xbcc17e82430822) (w 0x15414b82b3056a 0x14b206ec1e3065a 0x111c0bf41a18982 0x114447582328823)) (q (w 0x234224ec3390676 0xa8206ec0dd00aa 0x5040f086110676 0x22c0ca86050cba) (w 0x7442dc80c289f3 0x182427c81d911ea 0x78c39f82f30002 0x7f4159824305fa))) (q (q (w 0x4bc09d809700f6 0xad4009810b021e 0xb402a829700ca 0xeb42e340c381ba) (w 0x13ac28982630a12 0x13e6085810f025e 0x5ac21181530246 0xb1c08780c305f6)) (q (w 0xbcc04b82430026 0x19401682b3056a 0xa5c0f180dd0002 0x122c04888808187) (w 0x24420c86108123 0x207c12f860503a2 0x21042a185790c1a 0x12e43b0885b0ac6)))) (q (q (q (w 0xb2403f807d11b2 0xc1417f82b50c76 0xa5c15983070c1e 0x7440df877a8123) (w 0x2ec08786050276 0xb439f8013016a 0xad4183860f0122 0xdba048c2970566)) (q (w 0x236411980dd84ae 0xb240488065011a 0x1b820f1c63b052e 0x1d040f1841983f6) (w 0xa5c31d8091011a 0xdac11e878e83c7 0x240c10688410562 0x1304284850303c6))) (q (q (w 0x23404788d90972 0x1fc03e809100ca 0x23e14b82c90c76 0x216c12b82850b8d) (w 0x236425c88410a12 0x1fc03e81fd01ce 0xbfc15a82c90c76 0xa5c03382b3060a)) (q (w 0x48c09788f28123 0x5ac085810f02a6 0x2ec3aa801305f6 0xc1c04880a90136) (w 0x19c15982b5060a 0x18ec03e807f011e 0x1ce4307408f852e 0x18141c681d10e9e)))))) (q (q (q (q (q (w 0x110c1b380bb0562 0x1dd430681210132 0x236448b88ff0052 0x14bc11984bb0a6a) (w 0xccc1968297111a 0x19419a8611065e 0x1064047815100be 0x2ec1b84091852e)) (q (w 0xa16252879883c7 0x69405c87510b85 0xa14307847506e2 0x8f412281e30c0a) (w 0x13bc11988410562 0x544032805f0122 0xccc19682970c22 0x154047832f066a))) (q (q (w 0x19c0a840918186 0x154061808f0122 0x6b4075816a80ab 0x124417888f0811f) (w 0x1304048c8e7091e 0x7f404788d90187 0x1fc03e824300ce 0x18e409c8912850b)) (q (w 0x1542f043678cd6 0x25400d803286d7 0x134446c82cd012e 0x106603d865c8067) (w 0x5541bf87ad0925 0x25c00d84c50422 0x15a446c855d059a 0xacc121833b0466)))) (q (q (q (w 0x19c15a81fd05e6 0x15843974097852e 0x15c213837f0422 0x123c43781c70f06) (w 0x179411882c90042 0x18ec1b5829705e2 0x113c38344a583fa 0x15f4297825f0916)) (q (w 0x175c1648243061a 0xad415985dd0876 0x6c418c44ef852e 0x13bc22883670633) (w 0xb242e785d1057a 0xa5c15982b50486 0x5ec22585ee89df 0x38c0844579830a))) (q (q (w 0x143c048835f01fa 0x12b433e4091857a 0x22040e185788afb 0x1ec46f825f041a) (w 0x18ec14b82c90486 0x15c3d782108b57 0x8cc2b484c50aba 0x84335845104be)) (q (w 0x1824418860e8b73 0x129427785b90b56 0xacc12182fd06d6 0xad40fe863b0592) (w 0x128c35444a5852e 0x173c2eb85df0bba 0x13143cf891c8947 0xdfc21380570982))))) (q (q (q (q (w 0x4d40dc81e489df 0x42407e811d0232 0xe242e38031028e 0x109c29b851109a2) (w 0x84402b855b0ac6 0x6e601084ef10e2 0xc0c2f282430592 0xdac14b823105e2)) (q (w 0x1f7a277c1fd0c76 0x3243c04537894e 0xdac2eb85df0ab7 0xa5c15984a505fa) (w 0x1d4c08086f88b57 0x18a21fec78907fa 0x2394159464b8e32 0x1e7233ec297056a))) (q (q (w 0xa3411046a9830a 0x227239cc3d10dc3 0x1ec39fc2e7019e 0x18ec03d86a88e83) (w 0x13bc2d5867d041a 0xb2425282b3056a 0x19f625287ab052e 0x73c07b81390df1)) (q (w 0x1154234835f03ca 0x131402b84270afe 0x83411985650a92 0x15fe010807b06fe) (w 0x7e433a87390c65 0x1aa4253882e8d53 0x90c17e82970afe 0xa5c16481fd0416)))) (q (q (q (w 0x1ada354c4ef0c76 0x15fc312844307a2 0x16ac33e86a90c52 0xacc12184a509de) (w 0x7f431d82c90416 0x1772252c297056a 0x17c2277c5cf0f8e 0x223a2bfc18f0f6a)) (q (w 0x1a4c2be45ab831e 0x15fc33ec6090c1e 0x13be0ec836b09de 0x175c2ef81d50165) (w 0x63c038876a8167 0x15fe173865a83ab 0x75430486930c22 0x13bc18185b90166))) (q (q (w 0x1ec1b584a503b2 0x90c17e82c90c76 0xa5c15a81fd0566 0x8441d28426894b) (w 0x13be11882f110de 0x15642c085b9861a 0x80402b854d0aa2 0xb2401082430f1e)) (q (w 0x22522c0c63b052e 0x1ad400580131172 0x196e181866b04be 0x1aa603881850d19) (w 0x70c22588c10c31 0x18140c2817702fa 0x1ade14b82c900f6 0x145407e84ef1229))))))) (q (q (q (q (q (w 0x158428985090a2e 0x1adc15e814106be 0x4c087810b025e 0x90c2c080030016) (w 0x18ec14b82c90042 0xb2401082430cb6 0x1eaa2c0c63b052e 0x192e3d5864b0e82)) (q (w 0x1e2a32dc1850cb9 0x130c040473988ba 0x1604325863a8e83 0x4d407981088c97) (w 0xd7c0f281cf0232 0x1414213845508d2 0x155c2aa85410702 0x80410680570a9a))) (q (q (w 0x8412186b50f1e 0x13ac0d482a08a83 0x68c28942a18606 0x171c28481a38b2a) (w 0x4bc0a082a1041a 0x2c009810f0216 0x17942a085958486 0x15061818021052e)) (q (w 0x192a3a7c2e70fa5 0xacc15a85810a82 0x172c31d82970592 0x12aa2a0c36b094a) (w 0x155c21385050752 0x1ad4100805705e2 0x160601082430f1e 0x37c259861f03ed)))) (q (q (q (w 0x12bc33f418f831e 0x63c3118627037a 0x4c087813b0cfa 0x18ec17e8581031f) (w 0xa5c164820d03b2 0x109c1d2886e83ef 0x2a435a805705e2 0x90c10681f70016)) (q (w 0x18ec14b82c90042 0x141c282890283ef 0x141e100854d0aae 0x90c17e81d9031e) (w 0x16ac312418f8042 0x9d60ec82750cde 0x182417381890c9d 0xe04213844f04ea))) (q (q (w 0x2a410080570a9a 0x7dc0c780270016 0x8412182fd00f6 0x63e31d82970592) (w 0x140c0fbc5550401 0x196439f862884eb 0xbf403d88530f56 0x8420c7c63b031e)) (q (w 0x1ad42ae80131172 0x84335825f0ad2 0x157631d82970592 0x121e24380710a75) (w 0x121c30881890d05 0x90c03d855d090f 0xdac0c783030c76 0x97c33584868a77))))) (q (q (q (w 0xc0c29d800b0d6a 0xdac2e58541031e 0xacc15a824300f6 0x129431d82970592) (w 0x30e26280c2831f 0x1a2420684070441 0x70421d82fd1106 0x24aa206c3070bba)) (q (w 0x159444a835f0756 0x1034227848b04be 0x174417f820b057a 0x121c39685de890f) (w 0x173c17485dd0382 0xbf41b582c50552 0x18ec14b82c90042 0x186a243c30706c6))) (q (q (w 0x77c44044a58d52 0x13ac12b825f06de 0x13aa29dc2bd027a 0x145a2a0c20d01ee) (w 0x22040e3855d9002 0x4342a0889504be 0x129415e88bb0a76 0x18ec14b82c90042)) (w 0x2c0c30705fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(10,8412530502476195242009),(14,3837107435808439205893),(17,3837242545447534395399),(18,2089175),(25,1012661249297576467108089462788),(26,6789163011584847675537),(34,8191282198221545455760),(35,56631627014151),(41,68725181653069),(42,6198574430962116272153),(44,563000535318634528),(55,563007134804353069),(57,84122639433780),(65,68725584339004),(71,454899300049461268),(72,305338750364457795820800972133929531388935582911897606),(73,3689767687441614946308),(75,314467298897634611162333487129),(79,6678482550991082406036),(82,7969822195093433688214),(83,8301863588420205617300),(84,3689691126247949672454),(85,140202498285778),(88,122601385640006),(89,66498041206646671684665368),(97,21103401209868102256751613842127110148),(101,436884902143926289),(104,1153027620231151761),(107,9445872482560236527665),(110,436900846203625504),(119,9500909268516295436917059639077431052427531010052),(124,31435871731119442756968455),(125,88859885128367218314510342),(130,16617276999079299553541270503644381204),(143,220455974060076),(147,310765968152494085),(153,1648378493358686257),(162,292766964148019217),(168,3579096240098713477140),(172,1842004136921817106),(184,3689740674640413638676),(199,3407702333959340040817175137951764),(200,10773348927599706152964),(207,553978492321488944),(208,2140056527769685770244),(209,118781573913557492344143916),(220,6328078758358782851999650334023221947707802189649682041593860),(229,174830805057599),(230,20771662115917615945649282286008549382),(234,12953493657),(241,436899746759057433),(251,1824012829767278596),(266,135255501365455),(274,70125593698984025629327496),(276,8560257638483614703761),(281,224306412503116),(287,53332622811168),(292,1643869942170574854),(304,38387453479846891496267846),(307,563003286044188704),(308,76773910803985302521897000),(310,9445877009802585751728),(311,77379554463061318557016224),(312,139654017630407),(314,1319609671501783044),(315,1071978770998018193),(318,563003284902903825),(322,1416234809803246058619917554695154723790725143),(323,9408974512256620175567),(324,8302034753247350726816),(332,53332421550148),(336,20771215912812273885561248038315737132),(341,4501446957881608413234),(342,1761470),(348,1139534415213011140),(349,990910679573102740),(350,69825297129531),(351,9002979499002228670612),(353,9445881522748330311893),(361,999917878962077846),(364,123709488226454),(365,17114341545),(377,52232909922324),(379,3837377684775725842509),(380,14429913238),(381,382835108740366361),(396,563017030409134125),(403,1153061709319676109),(411,572024229395554336),(416,572025876515348512),(423,1153061707440578750),(427,1108005919353659542),(428,108307600261140),(431,1819489987478298665),(434,139104597221557),(435,314474552378742798596153229356),(437,756661917842055193),(444,18445148034966666791827868406056550406),(445,9445881507353825247377),(446,15101239489),(448,213861857525859),(451,454914145604223053),(467,274854124593148583168899940393),(471,468430992672546863),(475,37782953708079925550268453),(478,134153372106933),(510,4081207894249175748197774578928757554517753897),(518,41542756359036509389633204088426111000),(520,17114316950),(522,1153052360450637933),(524,17114267671),(533,1153060608667254972),(536,3285287),(548,468430992873758767),(557,14905536733288342437946),(563,120897083408414749952999442),(572,140204712960181),(574,9408812373322977894598),(576,1153061708313116883),(579,146682152202548246120267607788179071721814079280939049),(585,307038147467718293178493861892),(586,123710025089228),(589,4612176961917619044372),(590,15053115190025522962517),(591,134154714316981),(593,5608377720136916172824),(594,864790644526121024),(597,722988418703555085364703068164),(602,213856219611140),(603,1107994922491560023),(604,216055242866692),(605,218254266122244),(606,414377898519330836),(607,213858904293420),(608,222652312633348),(609,3318039),(610,224851335888900),(611,139104596959380),(614,3252489),(615,3318025),(616,3350793),(617,17282012708760540060641942222846181380),(618,3285261),(619,3318029),(621,4612172464368527114300),(622,3252501),(624,3318037),(625,3350805),(627,3252503),(629,3320765255823988736044),(630,3350807),(631,6612379995671306050116424070217734),(632,3219739),(633,14610258207224705490976),(635,3318049),(636,1159772156797833466235783947336243416435589126),(638,3219749),(639,3252517),(640,3285285),(642,3350821),(643,17282032998594458811666359230486593540),(645,3252519),(646,1067452076055625780),(648,3350823),(649,216057927548972),(650,1787960941393371154),(651,217707194990636),(652,1801471740275482642),(653,222105241501740),(654,224854020571180),(655,1040445876421034120),(657,3285297),(658,571992890025566240),(659,16980025492),(660,1751932144374407186),(661,1769946542883889170),(662,1819486138784964626),(663,213861052039244),(664,216060075294796),(665,220458121805900),(667,1148541614937571488),(669,172879561192054989791622449045166975451177),(671,3350845),(672,2089311044680134223620899460161575),(676,3350847),(677,3984965149811403989012),(679,3219781),(680,3252549),(681,3285317),(682,3318085),(684,3187015),(685,17114603740),(686,3763397025106856566790),(687,3285319),(688,3318087),(690,222657145061452),(691,218259904036963),(692,217709342736460),(693,222108194734179),(694,544472392338743929706584993514618278592562),(695,15053110685878018850874),(697,140204712886453),(699,3285329),(700,855783445271593062),(701,14295769269),(702,1139534415548121241),(703,9408852908467262062745),(704,143687991899629274722358428809589407147376827863212040),(706,3318109),(708,1040440378728259720),(711,3318111),(712,134155788124269),(714,11419141316526902031673972387505248311665636720645),(715,9003042540045457915964),(716,8449581680386408161340),(718,3984965149812410720297),(720,3285357),(723,3837377668281373466665),(726,18135842856281024290144260),(729,18135842856281025699545094),(730,15571148998),(731,1013428676703101064),(732,3880773413854803019972561787611271158955393030),(733,1148541614803321039),(734,17114652841),(739,88859885123832280323784710),(764,1153051262550024368),(771,572025878461669447),(777,567488191557648428),(784,3837377657284981891077),(795,463924093772251215),(796,69827377741886),(797,51682885672982),(798,68726255427661),(799,69825297276990),(800,134703866224821),(801,51682885394454),(802,50583374045204),(803,9408852906269715611798),(804,69827377725500),(806,8302007711854148894856),(808,495453140528439366),(809,9408979022452780179644),(810,192970331111500),(811,1139516267297505344),(813,140199880499350),(814,17114267798),(815,1049444273005002792),(816,1049431632111239192),(817,1139544861714456789),(818,101709120864280),(819,15571149015),(820,864792291981131799),(821,69827377872990),(822,69826371108947),(824,139102651064525),(825,977386682524106816),(826,1144033612632408160),(827,69827377872958),(828,828746454143238280),(829,990910679573176468),(832,1148524020200972441),(833,140200686059670),(834,47834460618772),(835,3837138962656105013265),(837,130857454854342),(838,139100570427540),(839,139102516584617),(840,14429986997),(841,6641553030194527731764),(842,468430992873914404),(843,88520954478656),(844,1153060607592603709),(845,9334921799391558049952),(846,69825498669118),(847,12349415560),(848,77380587521269540660576461),(849,382843355748802580),(850,9445881507353825247392),(851,1148541614534819993),(852,16980025497),(853,7932820611758193541265),(854,15571132629),(855,201766424133708),(856,3320765255821304053764),(857,2140029502323630850052),(858,3689754181594427990020),(859,31904575421972522600630076967808720919),(860,572010484829143110),(861,3837377660034230853670),(862,69827377856604),(863,9335160520959879397580),(864,77380550686333686760734924),(865,562985691106377760),(866,184665178586136593),(867,563017029805154357),(868,201764276387884),(869,88520819679252),(870,563017029805252677),(871,81919790981188),(872,67623992074260),(873,4612100396326712680473),(874,563000535318700052),(875,563009333223923732),(876,1148557009576755388),(877,88512363921416),(878,563003285440069692),(879,69825297104947),(880,1044958823105216708),(881,99516071190612),(882,38387896237737305700835372),(883,238708374114467845),(884,68725651243059),(885,123709958054101),(886,9003002017000365523125),(887,292766963879641105),(888,1013430876867526816),(889,990910679572062229),(890,486445941139071012),(891,454896551270432809),(892,495453140528439334),(893,314465183056012789434441646124),(894,38387490413869084560539692),(895,9445872500154570481824),(896,14429913241),(897,9445746394417134690464),(898,1076417492459208774),(899,1139548161054613685),(900,17114341560),(901,4949452701291341344343972727504932),(902,130857387614406),(903,140203706351847),(904,9408852906269715513494),(905,56631627399206),(906,12953518230),(907,17114267801),(908,17114243225),(909,1153060608667197628),(910,9003002017000365129797),(911,1747442840008957956),(912,4612172464368527310884),(913,3136320334185749331972),(914,563000534983155732),(915,31131979875570177766735876),(916,9445881522749001416894),(917,50583642480708),(919,1819515279198765102),(920,127008492937429),(921,4501496501875354673202),(922,81919321194564),(923,698235057715145910666859528210),(924,1153061709319807196),(925,572010485097603104),(926,105011884277854),(928,1823971044768235526),(929,38388006931716396070641746),(930,405368501919383568),(931,4575283473772683313201),(932,4575211414528975290444),(933,53332488609824),(934,1148536666665402575),(935,1013394038865428625),(937,59380540940324),(939,47834460635158),(940,1819488887564034066),(941,869298094323663008),(942,30528771529027799841030148),(943,563003285440167968),(945,2361457992901419450412),(946,31435871794158843363450912),(947,3837386691975785865248),(948,269901155104287026273338302525),(950,10773389459995748507652),(951,972895730905170070),(952,68725651284027),(953,69827176046639),(955,140200686092464),(956,454914145603756037),(958,563017030878896181),(959,4021840609816753848364),(961,108099036648620036),(962,4575283472122610548780),(963,1153045214162182304),(964,4575283472122610548785),(965,1153060609606852828),(966,14429962390),(967,3689691126247949647876),(968,3984965149810598518789),(969,1639378441399271473),(970,3099395315889445421062),(971,140204712829121),(972,140754603188446),(973,414377900465627161),(974,101165137117286),(976,1153045214564909216),(977,2324523968508660645906),(978,14429634623),(979,106115020226720),(980,15101255873),(981,810717210481524788),(984,119990389043703778071969810),(985,1153045214564942039),(988,139101174407316),(989,16509296663),(990,1824002384541089808),(991,563007134804648013),(992,1459212464192790532),(993,9335065933273747423377),(994,486445941273698372),(996,184724061036560),(997,9445872513900546326721),(998,468429892825489444),(999,106115020169364),(1000,2515249074903823188992562502352900),(1002,9445746397716005126337),(1003,139104597377253),(1004,1153045214564942040),(1005,1098996520874180756),(1006,1153061707239252158),(1007,1153045214564941984),(1008,8302025743848535875744),(1009,1013431976714764496),(1010,562985691106394148),(1012,1153061707910340784),(1013,563003285440184388),(1014,9076798003793396162710),(1015,1044958823105200264),(1016,1013411081497002132),(1017,17114775575),(1018,436884902009765905),(1019,1139536614907412668),(1020,140204712960220),(1021,14295670937),(1022,125906430894228),(1023,8301863588420205617302),(1025,2089110),(1026,125906229469332),(1027,15503769769),(1028,4612122903329531928601),(1029,71637415128356456358346950),(1030,1837528577726980174),(1031,139104060408001),(1032,1842018980395655174),(1033,12953567385),(1034,563017029805056045),(1035,230282539526668469289428901894),(1036,127008962560169),(1037,309521885084379590869811314725),(1038,563000534513369133),(1039,1468229559052197894),(1040,11510708177673530382704159784512483238466725920772),(1041,572017632124526614),(1042,15089544747482167164932),(1043,572025879535558743),(1044,563003285574426644),(1045,110016861820443817507520556),(1046,828755250437603476),(1047,140752589652121),(1049,2515266401832800720248480370884612),(1050,572011034853392434),(1051,37480131907821365780660300),(1052,1153045214430666912),(1053,4685909891720273322016),(1054,436884902009765913),(1056,1837521980522930254),(1057,901257829137551587253078556713),(1058,16980287669),(1059,463926291520200745),(1060,31435871794148946349441060),(1061,3837386660635610390535),(1062,1148541614802862225),(1064,1153045214564942037),(1065,1134976383651840024),(1066,25390246427772384673071110),(1067,423386199231766547),(1068,1144006672785416293),(1069,17115717215089039464917264092310323204),(1070,4649011904371877331020),(1071,1010196854678464927274843602948),(1072,2535548814157015163209898149330948),(1073,563017029335531597),(1074,1918569481602930360324),(1075,110016824845891428028088388),(1076,110016824845891427021455428),(1078,563017029805154349),(1079,69826371084375),(1080,3763487110841554223108),(1081,38386900045993434027507756),(1082,17114833121),(1083,1135008822265348120),(1084,76775497453693314849685680),(1085,885524789128048197636),(1086,1475820599486753849348),(1087,30224768984008543076139012),(1088,572017631654699070),(1090,454892702778335252),(1091,454899300049502253),(1092,134153036538025),(1093,1918569482702643314692),(1094,1783478785128718412),(1095,15503655062),(1096,990909029164458132),(1097,135255904018661),(1098,3763541157889266212870),(1099,15973810407),(1100,26297162157911442179801092),(1101,468429893160902701),(1103,37782252628212986168188974),(1104,3837161484502867968005),(1105,98966113861684),(1106,436884902143983641),(1107,68726725238869),(1108,25691629129781720024924164),(1109,4612122914324849532953),(1110,69827377856572),(1111,382843355748802585),(1112,32989308690468),(1113,97925795604661681705484313),(1114,14905203422929881440260),(1115,68725584339012),(1117,3837377666631099293704),(1118,727940178971597776978400575511),(1119,382838957232390169),(1121,3837377684775725506565),(1122,117270416639039205540323372),(1123,15053115173532513001548),(1124,2535548816574977482903601574953004),(1125,572025879535263803),(1126,8302034753247350358161),(1127,8302034753247149031569),(1128,98961750958101),(1129,490945691066671136),(1130,68726725271643),(1131,3468402264857574121497),(1132,1842020078028251140),(1133,68726724976693),(1134,108307734503444),(1135,4575224926977527496780),(1136,314474250221097398578958753868),(1137,8302034753247149424800),(1138,4575224926977527496773),(1139,1819524072808636460),(1140,463926292795531271),(1141,563017029469773901),(1142,8301863583471933505684),(1143,15503704214),(1147,11812544648),(1148,972886384317628497),(1149,139104060506341),(1152,98531291680769657035685929),(1154,2619671858843062804484),(1155,28412966877247168307175428),(1156,9500898103172103200294135469250187886761919815684),(1157,3837377657284981858309),(1158,252566972055261712116812529670),(1159,3837233542096905895941),(1160,427889798859579414),(1163,123616465476733266517180420),(1164,123314123377395616809844740),(1165,21103725745757153064187735750503399428),(1166,14905261974123822055442),(1167,12953493654),(1168,68726724984891),(1173,21103604058730496046561872340423352358),(1175,572025877991931983),(1176,98531217857769513719308294),(1177,12839492374438441771084),(1179,21194137887091117329000346582587263824231336673284),(1182,549493036112404539),(1183,17114833127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885730,get4 s1885730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc229dc1410a75 0x1504268889b0fea 0xdfc106892b1082 0x133c04845ab85fe) (w 0x2f40e3803109a2 0x95c12f836f1102 0xaf429d85ab112a 0xa5c1648021094a)) (q (w 0x160418382ff0c76 0x112c1e883ba8123 0x22ec08685410c1a 0xaf4164820b0486) (w 0x2f42c485c28b03 0x2254306825706de 0x14ec2c080270b56 0x7e40488605057a))) (q (q (w 0xb24010820b0486 0x7f417f863b052e 0x22542d783fc8123 0x214a1fec13d0aca) (w 0x66c0cf45818d52 0x67e2b281b908b6 0x2440dcc3070b01 0xa4428f860c88b7)) (q (w 0xff42e18637006e 0x183201bc20b028e 0x183c0cf8637127e 0x116c30280370c22) (w 0xdac0fe84870122 0xb24010824303f2 0xc1c17f863b052e 0x13b40018080806f)))) (q (q (q (w 0x97c048c8410d6a 0x7e4206844f0916 0xbfc010820b0486 0xaa416282e9033f) (w 0x11e42ef43fd86c6 0x173c2ec85dd07fa 0x18ec14b82c9060e 0xbfc121809087fb)) (q (w 0x141c41285568123 0x2c487445b8402 0x95c1b780bd08b6 0x8429d80910c6e) (w 0xa5c164824305fe 0x1294302445b8c76 0x116e1fe830708b6 0x18341e6850d072d))) (q (q (w 0x183c30584370c6e 0xff422d81b90122 0x840fc836b006e 0xc1c31d82970592) (w 0x62403d8714806f 0x18ec1b580370b96 0xa5c15982b5031e 0x113c39e817a806f)) (q (w 0x1adc085417b885e 0x222c31d8009001e 0x18ec14b82c90042 0x63e1b580370ba2) (w 0x43a00ec0090039 0x17720dcc009001e 0x1d041af4397830a 0x8402781b907fb))))) (q (q (q (q (w 0x63c15e842f8f06 0x8401b804f06d6 0x63e31d82970592 0x129c30a867306ed) (w 0x174430e80cf06a6 0x128a1bbc2fd0c2a 0x18d222dc4630d52 0x230c15044798cb6)) (q (w 0x6143ce820d0752 0x116c2e584790616 0x6e4085813d0282 0x1ec4838009001e) (w 0x116e14b82c90c76 0xdda243c0db1099 0xdc1b5818f08b6 0x128e35485de831f))) (q (q (w 0x11e42ee44a58ae6 0x19aa23cc07b094a 0x1774185830306f2 0x3c0ea810b0042) (w 0x56c01b89070012 0xdac31d82970592 0x63c01b805b0f72 0x843c1418f82b6)) (q (w 0x18ec14b82c906f3 0x4fe09f8516894b 0xac416480111209 0xdac276c2970c76) (w 0x63c0ad8507806e 0x3840d6816a831f 0x43c0ed86de8a1b 0x2c009816902d6)))) (q (q (q (w 0x14ee03488a88a3f 0x1434121851f0185 0x8421740c3856a 0xdc30282bd009e) (w 0xa5c164818f06d6 0x48c0b5442f8c76 0x1fdc30b451f81c2 0x115c12f88de8b03)) (q (w 0x239a2c4c48f0922 0x16040fbc58903ee 0x59c07380e1034a 0xb24252815502d2) (w 0xad412182fd08c6 0x1e3a2c0c2970566 0x39c0fb45ab81ce 0x1434061815502d2))) (q (q (w 0xb2401085810c2a 0xad412184630c76 0x1fda2c0c2970566 0x5ac30a8617034a) (w 0xc07281fd0186 0xacc15a82fd0b02 0x18ec14b82c90042 0xb2401088a88b03)) (q (w 0x187e034863b052e 0x1602325c6730145 0x841b5842f0a76 0x160631d82970592) (w 0x62448380d70371 0x88206bc4b10b9e 0x193e173828d07ae 0x160401b80d70c11)))))) (q (q (q (q (q (w 0xfa206bc36b031e 0x39c2a5816b0256 0x19661b585ca8b03 0x69432dc7f70bd9) (w 0x5a40b380e70cdf 0xacc17e84a502aa 0x19bc0b54673852e 0xad433980e503fa)) (q (w 0x19be14b82b305fa 0x1e0a32dc1bf0cb5 0x187c337467380d2 0x129206bc0d706d6) (w 0x39c0fe816902aa 0x17aa337c297056a 0x62447640d781ae 0x10bc06f805b0cfb))) (q (q (w 0xdac01b85cf0c12 0x63e31d807b031e 0x90c16481f70c35 0x7de14b82b3056a) (w 0x10be18181ab06cd 0x12940aa816703ee 0xb2407280e701c2 0xa5c15982b50486)) (q (w 0xc0c0d9836683ef 0x5540a980c30c36 0x840fb816902d6 0xad4121863b0592) (w 0x1c520fbc2970566 0x10bc1b3c5dd0312 0x18ec03d815502ce 0xacc15a82430592)))) (q (q (q (w 0x6da217c1f7052e 0x14d42e383ab0cd6 0x147c28b84bf0a16 0x42c0878153025e) (w 0x394005816902d6 0xad431d82c90042 0x384217467f852e 0x19fc252815502d2)) (q (w 0x8429d81f703b2 0x63c31d82970592 0x159206bc36b01ae 0x1b7c245875904be) (w 0x18dc2e3418f883e 0x139427485310862 0x10be28585c683ef 0x1a2608585170a82))) (q (q (w 0xa6418281f70101 0x24008800f0562 0xa5c1648021120e 0xdac01b863b009e) (w 0x18dc35a41f781ae 0x11640cb848e8d6f 0xc1417f889488b3 0x97c48d88328e2b)) (q (w 0x59c35b84590e2a 0x39407084a502aa 0xad431d82c90042 0xc1c337830505fe) (w 0x1292337c2970566 0x5a40aa80c30cfe 0xb2401082b30cde 0x8429d863b052e))))) (q (q (q (q (w 0x7dc31d82970592 0x18ba061c0d706d6 0x1e0a06bc62310ea 0x43a0fbc02101ca) (w 0x54c1bc800b07fa 0x7de01081f702d2 0xde612180e50b55 0x152c44d846b036d)) (q (w 0x90c25d85390f1e 0xb2401082b3056a 0x108c0b5863b052e 0x6da1fec16902a6) (w 0x12fc34485350606 0x42c087851f025e 0x5ac0a983fd0016 0x90c0fb837902d2))) (q (q (w 0xb2401082b3056a 0xe7a1bcc63b052e 0x129621b83fd87d6 0x18b229ac1f901ae) (w 0x14d431385dd0c9e 0x6bc073820b03f2 0x160c2a982008a6b 0x802186c243061a)) (q (w 0xe022d5c5170aa2 0x80435a854d041a 0x90c1868469084e 0x10dc32985f2861b) (w 0x186a329c65701ae 0xc34181865306ce 0x14d40d282fd052e 0x5540b4816701ce)))) (q (q (q (w 0xad403d83790006 0x18ec14b82c90566 0xd9e061836b006e 0x364311857d0bb1) (w 0x28a06cc6230bb2 0x18a433a80df0312 0x15a2051c5df0c3a 0x4fa06fc30b0606)) (q (w 0xc94311413f8286 0x4bc43d810a8287 0x4fe25d8517027e 0x24ca1bcc1ab1161) (w 0x1240a54535845a 0x1c9c09f81088093 0x4b61f2812c827f 0x48c21383a90211))) (q (q (w 0x4fc0d981b70ade 0x19ca091c4bb0a72 0x841b3804f06d6 0x52e31d82970592) (w 0x841f2c04f0f05 0x14e631d82970592 0x18242e7874f0b85 0x6e4158814708b6)) (q (w 0x30c1b585390022 0xa5c1b3807b00b6 0x12222dc14b0c76 0x1a4c2bf456f820e) (w 0x28c05981d50c12 0x4415882fd06ee 0x16c061836b0a72 0x18ec14b807b06ce))))))) (q (q (q (q (q (q (w 0xad2059c45b0296 0x282049c2b30126 0x91423a40a185ce 0x37c43082b10297) (w 0xe042b643678976 0x15342a981a703ba 0x97c100816706de 0xc0aa863704ae)) (q (w 0xb2401081f70122 0xc1417f863b052e 0x2a44504091855e 0x1adc2b541f78f1e) (w 0x14fc0db819b084e 0x5a42ab855501c2 0xc0aa820102ce 0x54c09786888337))) (q (q (w 0x39428f81690216 0x66c3c780a903ee 0xb2401082af0122 0xc1417f863b052e) (w 0x66e010853a8123 0x187c15a41b78592 0xda2048c2970122 0x13c034878f047a)) (q (w 0x8404882b30562 0x2cc31d82970592 0x8f442f409186d6 0xda4034881104ae) (w 0x24418382b30562 0xa5c31d82c90042 0x1fe430740918166 0x11e40fbc6110c16)))) (q (q (q (w 0xbf4061836b0c76 0x30e04880b3060e 0x24606180910a0d 0x55426285a50b01) (w 0xc1418380c383fa 0x39c15982b502d2 0xb2431d80210336 0x24414b836b0166)) (q (w 0x8412487928337 0x1e44085837f025e 0x24007890b1186 0x2cc1b58305120e) (w 0x18ec0cd80370122 0x241a124c2970592 0xdac12482b103fa 0xa5c0cd80370122))) (q (q (w 0x24418384ec8123 0x66c01b80b306d6 0x2462508798806f 0xb9c3d040b3865a) (w 0x92604288028337 0xdc1bbc0b30bba 0x14d222dc5f306d6 0x1e142d183330b0a)) (q (w 0xbcc28687cd07d2 0x39c14b82b30a96 0x13b6192882e88f3 0x42a011c01b0045) (w 0xf441dc4507802e 0xb3400f85068a1b 0x239415a40238046 0x33c256819a8a0f))))) (q (q (q (q (w 0x147c25286228a3f 0x14d606487de8a3f 0x147c2eb84ad064a 0x1f0c2e0451f83f2) (w 0x2d40cd4539819e 0x3643fb81a503d6 0xdac2568539028e 0xac417e8037065a)) (q (w 0x14d206cc5eb052e 0xbf406c85d7095a 0xcd4196851f0562 0xa5c1b5845b006e) (w 0x1f341c340d98be2 0x18426283878466 0x39c23c802300d2 0x116c19c833b01b2))) (q (q (w 0x17ca06cc037052e 0x744409437786ee 0x147e30d85dd08f3 0x203a29ac65b0bc9) (w 0x14d4311861507d6 0x14d425281428a6b 0x14d417e82b103f2 0xddc19a851f052e)) (q (w 0xdde25d859e8287 0xad40b487cd0185 0xe1a061c0e70566 0x204422d83390676) (w 0x50c07380230186 0xdc1b5829701b2 0x20340aa84c48187 0xad42a5816903fa)))) (q (q (q (w 0x226206cc0e70566 0x7f40aa814384ba 0xa5c15a816901b2 0x54c09f40d981ce) (w 0xe1e19c88c6827f 0xeca22dc1550f1d 0x162c07b833f0dfa 0x15a429884eb0ace)) (q (w 0x14d62ab82008a3f 0x15341c080f70765 0x98c29a851d0402 0x11a418684270a3e) (w 0x5a40b380e10356 0xacc185830708b6 0x116e14b82b505e6 0x8042aa85a31055))) (q (q (w 0x38420f815d0a3f 0x15542b545358046 0x7c1d985398402 0x1ad421382cd04c6) (w 0x14d40b38469061a 0xacc185830708b6 0xc3614b82b505e6 0x6cc097868909f1)) (q (w 0x42c087842302a6 0x394005816902d6 0xbcc185830d0002 0x39614b82b3056a) (w 0xabc23982450f1d 0x584011815f083e 0x42e0308069052e 0x8c25d814301bd)))))) (q (q (q (q (q (w 0x50e0308069052e 0xa5c0b0810b0562 0x9141f3410b81ca 0x16940d7881d08ea) (w 0x185434b819a82bf 0xffc44941618ba2 0x74c24c430d8886 0x48c43841d3888e)) (q (w 0xd9c16681630356 0x804116822f0f06 0x20442ab849d02be 0xa5c085806100d2) (w 0x582091c0e5055e 0xf9c23a415f83a6 0x1a410085550b46 0x8c0b180e1055e))) (q (q (w 0x8c0b1814b052e 0x39414b82af0246 0x48e1b580370186 0x52e12e80810599) (w 0x2044003823309d2 0x1e0308069052e 0x586185813d1191 0x5840f288e7067d)) (q (w 0xc1c2b285310b16 0x79a0b0c30b05da 0x13dc2a380bf039e 0x167a0d5c51b023e) (w 0x109c1b3c3e70ace 0x4f40d584551242 0x7c08683b3028e 0x98c19d82cd002e)))) (q (q (q (w 0xc1c14b816104ba 0x114441541618616 0x14c42d1858b067e 0xc2c17683070aca) (w 0x109c1b3846e88b7 0x185425481d286cf 0x11cc253815e88e7 0x1cda0afc367089e)) (q (w 0xecc0af41cb8396 0xb3403d801f0146 0x116c12e82630676 0x3840b1800702c2) (w 0xc1c176830b0286 0x16c08581230562 0xdc196836b01ca 0x4fa051c2970186))) (q (q (w 0xdfc3a9842707c6 0x8c417a82cd10e2 0x1a403080070f06 0x39c3df802301b2) (w 0xdc1b582970146 0x1f7c2eb40a38186 0x36621885c68187 0x18a2070c7390be5)) (q (w 0x35c07084a1095a 0x182206bc2fd10a6 0x238406b40e1895a 0xdc17980a306d6) (w 0xa5c15982b50486 0x7c13a84aa81af 0x412e82cd002e 0x42e00086b501cb))))) (q (q (q (q (w 0x7dc091c0910945 0xcb414b82b305fa 0xdac06b833510a6 0x175a06bc0a3006e) (w 0x3840cd413f8e32 0x18242e780cf065a 0x57e00886b48287 0x10ec35483fd0bb1)) (q (w 0x2143f8416183f2 0xff625685ea83ef 0x6940f581470b7d 0x1f7c3fb80b501a6) (w 0xac417e86a90bb2 0x10c619685eb052e 0x10c425686a90bad 0x19f20a1c14302c2))) (q (q (w 0x173c3028693010a 0x192a0b0c05b0c12 0x18540c28085019e 0x16c0b087b90ba2) (w 0xe5c0fb41438286 0x58630785dd0c4e 0xdc1b5805b0286 0x184206bc0d70146)) (q (w 0xcd419681438122 0x48e196812283ef 0x18720fbc1f7066a 0x214a1cbc5d10e32) (w 0xdac06b833503ee 0x3ca06bc0a3006e 0x66428c41f78252 0x13ec2808381084e)))) (q (q (q (w 0xbd446a808303ee 0x1400880d702be 0xdc05180e50046 0x109a1b5c29701fe) (w 0x804028854d0702 0xa5c0af82f510c2 0x4407f80d7006e 0xf94488438186d6)) (q (w 0x4401b836b0702 0xdae14b80ff00aa 0xb3400f80170955 0x8c0c889010703) (w 0xf9410882cc8863 0x163427e855f0862 0x91435e833f0b16 0xa5c1b5822d045e))) (q (q (w 0x35c051803700aa 0x84600882af01fe 0x17b42f9830d0bdd 0x140412e8380861b) (w 0x1ac26c84df0a5e 0x22521b5c0050002 0xe061f282cd04ba 0x143c29884c30295)) (q (w 0x2400785c70a12 0x52e1b583810006 0x642124c2490c21 0x137c01180f90a02) (w 0x28c14b806b10ca 0x175a07cc0ff00aa 0xb32066c0cd01aa 0x8b412e80e507ca)))))))) (q (q (q (q (q (q (q (w 0x182409f862881cb 0x60421f83bc827f 0x3fc05185e30bda 0x3dc48041918bca) (w 0x132428985590703 0xf9401882cd0996 0xef60118109021e 0xc416683810219)) (q (w 0x13840358005009e 0x140c2ac84bf099e 0x7841de80f309f6 0xdc423a80bd0362) (w 0x1540af823d048a 0xdc19783330146 0x64407f83070ee2 0xe0614b87eb0022))) (q (q (w 0x144c07980f70211 0x13f41af84750362 0x21742c5858f048a 0x28c01b8211067e) (w 0xac400887710702 0xef614b80ff0322 0x14740fb813d0211 0x109c48c83a90a0a)) (q (w 0x13c028886d059a 0x3e411782f511aa 0x28c01b8211077a 0xac400887710702) (w 0x39414b80ff0322 0x15414b82b10022 0x39607f80a3006e 0x7de166825d10b9)))) (q (q (q (w 0x15405182971116 0x3fc01b82ed0702 0x68c27242118616 0x97416681a38102) (w 0x6e409e81410542 0xc2c1b582110006 0xdc14b80e505da 0x64407f80550146)) (q (w 0x206c08440e58702 0x71447381470362 0x12ac33b8031038e 0xb3421383a9074a) (w 0xdac07c888b00a2 0x23ac0a5833b0aca 0xa5c051833908a2 0x39424e84d10a0a))) (q (q (w 0x3fc0c8803700aa 0x4f40a082a081f3 0x57c15880f90372 0xcec19c8381052e) (w 0x39422888eb006e 0x109a072c0ff0322 0x16aa07cc4690a72 0x15c07c83b301ee)) (q (w 0x97413182cd0f06 0x6c40d4810b10ba 0x4f40a381aa81f3 0x42413a80f28297) (w 0x3cc09a855c81e7 0xd9c22a814b03ca 0xeb420d851e81e7 0x153c10040f381e6))))) (q (q (q (q (w 0x5040f281cf0a86 0x15c079811b0232 0x97413182cd0f06 0x28c07c810b10ba) (w 0xdc17982b500aa 0x394159830b1052 0x3ce07f8191052e 0xb3409e81410345)) (q (w 0x4c0058595021e 0xad408588290006 0x39417982b30616 0x15401b80a30322) (w 0x1ad207cc29701fe 0xad407c80f30676 0xacc185803705e6 0x35c07f829701ca))) (q (q (w 0x5c16640d781fe 0x56439940e5821a 0x1a4c0cd40f38d7a 0x226c0da40f98b9e) (w 0x150442484ea8217 0x11d41c683e30233 0xdfc21384550216 0x13c02882cd112a)) (q (w 0x137429f806b000a 0x7f40fd888d0466 0xa5c199832f0fd6 0x3fc01b80550146) (w 0x1504424419181ae 0x97408c88948337 0xf8c011888b059a 0x11c423a8455071a)))) (q (q (q (w 0x15405180370106 0xac40fe87bf01fe 0x42a08cc0d7052e 0x14443241a388aa) (w 0xe341c28023084e 0x11b20d5c2f511aa 0xe241c6853d0346 0xf94035802309c2)) (q (w 0x217412e82cd009e 0x28c02a81190356 0x1efc0c880ff006e 0x35c14b82b103fa) (w 0x1ac02884268323 0x127435e84e3070a 0xac40fe819108a2 0x1540518037052e))) (q (q (w 0x64632280d701fe 0x175c30481d50c29 0x73e176885c8347 0xfc060811d0091) (w 0x135429184f50a52 0x136426f84dd076e 0x5c0358023021a 0xb3402783e5003e)) (q (w 0x73c12e825904ca 0x15140e5404987c6 0x142428584f10a26 0x108c1bf812f0b8e) (w 0x3c48588c3003a 0x12400180010012 0xa5c26d846507c6 0xc1c185803705da)))))) (q (q (q (q (q (w 0x3fc02a80a301ae 0x7da00ec191055e 0xbb414b8049809e 0x644183830b006e) (w 0x5c086412f81fe 0xb3408e856f003e 0x99401f81b50182 0x14f427a825d04b2)) (q (w 0x137429784d50a46 0x219426c84df09c2 0xe54071812f00d6 0xa5c00e846b0f22) (w 0xc1c185803705da 0x3fc02a80a301ae 0x19da00ec191055e 0x1dcc0848137026a))) (q (q (w 0xdfc44a40c188a2 0x13c02882cd084e 0x171a097c451000a 0x2400788c306fe) (w 0x4bc09bc06b0002 0xcec24e851109c6 0xdc1768297003a 0x15405180d70616)) (q (w 0x146a00ec19101fe 0xf8c21381570336 0x4be1bf839108ca 0x3e20cdc4650e65) (w 0x7c207cc6050966 0x12cc0e880cd0376 0xcb407c83970302 0x64418381a3006e)))) (q (q (q (w 0x33607f80550146 0xb34237838d025d 0x109c0ab80570216 0x232c28d40f986fe) (w 0x3f4084806f0266 0x109c23783890182 0x225416680570336 0x16bc228800501f2)) (q (w 0x6640ac406f8aca 0xe241c6842708de 0x14fc03784c50046 0xcec228849d0a22) (w 0x7415a81fd019a 0xa5c0c882ed0616 0x35c07f80a3006e 0x4e40658030803b))) (q (q (w 0x1407b86f9021a 0x6c403589090a3a 0x46426684dd06be 0x8cc2b2877103fa) (w 0xc1c3f58829111a 0xdc14b8333065e 0x35c3df80550146 0x3d4072406f81fe)) (q (w 0x14bc25f835f04ba 0x1ac43284d909c2 0x114439986bc80d7 0x6ac03580510092) (w 0x1dc408c81fd0362 0x15414b86450562 0x35c3df80a3006e 0x177a065c06f01fe))))) (q (q (q (q (w 0x1c405040cd9006 0x28605a88a3019a 0x424013813503d2 0x143c1af851b0b8e) (w 0xc4050804a819b 0x10ba025c10f004e 0x4f40a385170062 0x133c26b803f0096)) (q (w 0x11bc0d481b1019a 0xc60fe83910836 0xfe2ef84a70185 0x2d401f85790491) (w 0x52c0f281eb0386 0xe24213845508d2 0x66c328803101c6 0xb3409f807b00ae))) (q (q (w 0x97412c826504c6 0x15414b8005039e 0x1efc01b832d0146 0x32c17e806f01fe) (w 0x52a018c0d7003a 0x1ec428b403f9242 0x4f401f81a908d2 0x22ec0868389071a)) (q (w 0x1e0c00f80170046 0xc442e825d059a 0x154051829703fa 0xbb403780d70f7e) (w 0x3fc01b801d0196 0x4bc1db838e8063 0xbb4024403f86fe 0x137428581368093)))) (q (q (q (w 0x2406c84e88097 0x28601188650102 0xedc05f87a303cd 0x6a408684db028e) (w 0x1ac00f8017023a 0x28400780e310ca 0x97413182cd0ca2 0x12402584f501be)) (q (w 0x28c14b8031056a 0x1bc06b87bf00aa 0xdc00e80cb05da 0x4bc44a403181fe) (w 0x11ba024c0050aca 0xb3402b819b113e 0x12622880c10092 0x55c02b86fd1219))) (q (q (w 0xe244738427091a 0x114414b804901c6 0x35c3df833b0aca 0x1407f803705da) (w 0xb3401f88948093 0x12415a804f00a2 0xcec2b28297000a 0x32c17680d70f7e)) (q (w 0x3fc00e80370062 0x11bc0d48514800b 0x8c1c4838d084e 0x12c15a81fd0976) (w 0xcec2288569000a 0xa5c06582ed0062 0x1efc02a80a3006e 0x1607f801d01ae))))))) (q (q (q (q (q (q (w 0x15442981230285 0xcd4002832d0146 0x214a00ec0ff006e 0x3fc00280550146) (w 0x58429385ce8063 0x7414b82b300b6 0x3fc02a80a3000a 0x16c3548160807f)) (q (w 0x1400e82970566 0xfc07f80550146 0xfe07f80a30bc6 0x1542e586a90061) (w 0x1405187ab01fe 0x582018c0ff003a 0x28c2ee860f00e2 0x3fc00e800500aa))) (q (q (w 0x7ec39a85268093 0x1406b829711be 0xcec01f82ed003a 0x12401880ff006e) (w 0x182407084ec800b 0x28c02480050b9e 0x1600e80ff00aa 0x17c0fd89170465)) (q (w 0xa5c3bc82b30562 0x9741318650803b 0xa5c15881fb10ba 0x18443cd85de8063) (w 0xfe00285e0806f 0x12601d83dd0fdd 0xacc32c805b0f9d 0x23442e5404b852e)))) (q (q (q (w 0x17b2025c6450096 0x64c34040558ffa 0x12e2f9804b007e 0x1792035c1a50b2d) (w 0x8bc19f404b8096 0x16c346406f845a 0x176447485da8143 0x183402f89168147)) (q (w 0x146a05fc2970b9e 0xf7411540c180b2 0x2f42df80390522 0xac40fc81e306e2) (w 0x75c22381788197 0x3063b880c0819b 0x1a06bc1830cb1 0x16f405f80670146))) (q (q (w 0xe0c35a40078022 0xccc11e8233000e 0xa5c1588011065e 0x33406b86450cb2) (w 0xaa432c82e90196 0x1e1b18297058a 0x13fc051c38d01e1 0x107c4468165103a)) (q (w 0x6bc23a8471048a 0x79a065c6010bea 0x6bc06081eb0262 0x3660d784748183) (w 0x3860258717000d 0x3840c2818b0195 0xac40088005000e 0x1e0258645052e))))) (q (q (q (q (w 0x264262801b0599 0xa5c05d805f11b2 0x39620f816481c3 0x173a06bc18501ad) (w 0x8ca07ac5dd0d8e 0x440f180e1047a 0x3de32282970562 0x27e04280c5013d)) (q (w 0x35c06686030bbe 0x3dc322805b000a 0x3e60258333065e 0x30401a80bd0b91) (w 0x177c31a8611010a 0xcbc07b805b019a 0x4407c80cb0666 0x12c14b82b10c8a))) (q (q (w 0x1c2ef4035800a 0x12c199832f01ee 0x159412280d8800f 0x33401a86350c22) (w 0x3e406580070316 0xcbc32282b10022 0x12c00282970666 0xd606780a6800f)) (q (w 0x29e0d381ad0a35 0x804018865d0c65 0x1ec46c888f0aae 0x1c42e825d059a) (w 0x191414b82b10022 0x7ec02a403181ae 0x191402d85cb0062 0xc606b82970562)))) (q (q (q (w 0x30600287190c05 0x30400380350bd5 0x191402d80d70062 0x11c40d2816c8063) (w 0xbd4322805b01ae 0x19c30440318062 0x1fcc16640c18bae 0x1c0fd885d04ba)) (q (w 0xc401b84470562 0xf3c2ed40cb852e 0x97413183ad0736 0x106c06c885d07be) (w 0x1c07a85cf0bb2 0xa5c02582b103f2 0x3de06586590062 0x974166807f0f1d))) (q (q (w 0x1c07b805f10ba 0x191414b82b10022 0x164c03740f78196 0x82c40c80bf00df) (w 0xb3446c806e817f 0x3642e7860b017e 0x1c06580f7048a 0x191414b82b10022)) (q (w 0x1be32c80310096 0x1bc17a88d101e9 0x1be018804b0c8a 0x6bc1c680e508e1) (w 0x32e2fa80bf81b2 0x62c05f80350c11 0xf342ff40358196 0x97413183ad0736)))))) (q (q (q (q (q (w 0x11c4041841b10ba 0x3640d783df048a 0xd40fc85f50bfa 0xa5c158803100de) (w 0x12c003864500b6 0x1c5c30840bf800a 0x1bc05f818b0062 0x59413a80f0817f)) (q (w 0x914238841f103a 0xd405f80d9035e 0xac4008803100de 0x1414b864500b6) (w 0x18d2003c0070096 0xc606b8007019a 0xd6173803b0b6d 0x1774025c8770e2d))) (q (q (w 0xc430782b300ce 0xa5c00386010c6a 0x2841594007800a 0xc6003829701ae) (w 0x1762024c2e70091 0x17e2037c60b00ce 0x2cc00340a187ba 0x62c042882c800f)) (q (w 0x180c01b82b300b6 0x1414b8031000e 0xc603280e0800f 0xe6a01bc0d70199) (w 0x32429b40bf87b6 0x2172065c2fd065a 0x36617683070616 0xcb418380910c1d)))) (q (q (q (w 0x1822070c037000e 0xdc00380e10196 0xb3403d8802806f 0x1c14b80d904ba) (w 0x38604885dc81b3 0x54407040f180ce 0x38601b832d01e2 0x124c0fe87f90c45)) (q (w 0xa5c15a862705fa 0x1c07085d70182 0xde06c803702b6 0x5540b381a71041) (w 0xad40fe837f0976 0x22c025860081c3 0xcb406c80370122 0x1e00380cb000a))) (q (q (w 0x3ea01bc43f1111 0x1c2f9404b86fe 0x8446b8782800f 0xac4164836d0022) (w 0xa5c31d8645009e 0x35c0c386048123 0xad2065c659019a 0xa5c01888d9024e)) (q (w 0x173c2b985dc8063 0xdbc12b8840819b 0x33405d80d98062 0xc1c065863b0592) (w 0x1c14b809105fa 0x32e03385ca8123 0xa5c066c79b0b95 0x1ec341866881e3))))) (q (q (q (q (w 0x23e207bc0070c76 0x3e604d836f004e 0xf540fe885b0c31 0x1712085c2970cbe) (w 0x9c01c809b0172 0x82c0c3810b044e 0x1fc15a82c903f2 0x3dc332863b00ce)) (q (w 0xa5c07882ff060a 0xba432c8007000a 0x2441b182a9058a 0x20a4455853a81e3) (w 0x18ec14b82c90042 0x8429d864481ef 0x43631d82970592 0x225411080e10cc1))) (q (q (w 0x2104408868503f2 0xdbc279827904ae 0xd8c15482c505d2 0xbfc14b82c90416) (w 0xf7411340e1860a 0x14ec34281f90072 0x43407080bd0b7e 0xaa416282e90cb2)) (q (w 0xb24010820b06c6 0x3c407b863b052e 0x1e6a070c0070122 0xb2407080bb01b2) (w 0xa5c04880f10c76 0xec34f4091800e 0xfc04880d98316 0x1c20c863a8123)))) (q (q (q (w 0x3c617e855a81c3 0x38607080d70bc5 0x24a07bc2e70c99 0x2442f5410d8026) (w 0xa5c07882b28123 0x466033853a81e3 0x18ec14b82c90042 0x24407880e1000e)) (q (w 0x4c0d6887e800f 0x1e00385f28123 0x2ec1b680311081 0x17d40ea86588063) (w 0x38600285f7000a 0x8fc46c82570465 0x234032836f0e76 0x201c2f740f1866a))) (q (q (w 0x48e46c849c823b 0x3840dd814d0eb5 0x3862f185e5018e 0x66c21383a50ad5) (w 0x122c22c8921033a 0x7f4019412f88a2 0xce0028297055e 0x4d602f80650989)) (q (w 0x1914019c0330209 0x23ac14b849d0672 0x3ca09bc00708a2 0x19415786b50ee2) (w 0xcec19c813700be 0x3844758297093a 0x14b2079c00708a2 0x1af41c2842700a2))))))))) (q (q (q (q (q (q (q (q (w 0x4415786b50ee2 0x47209fc56508a2 0x17c0328143922e 0x52e10582970b96) (w 0x52c15a80f30b95 0xa5c166849d007e 0x3c3b640f3800e 0x176c1bf8393071e)) (q (w 0x1a34318400f8bb2 0x50a0a8c88f0297 0x18b20a1c05f052e 0xdfc08e41578d1a) (w 0x1940a1823305ee 0xce414b85cb02ae 0x35c10580070676 0xcc119411d900a))) (q (q (w 0xce415a86450486 0xce14b80070676 0xfa0a1c12103d5 0x3cc2e58033023a) (w 0xce0708297059a 0x127409f8505001d 0xcec19c8005052e 0x1c22880e111d6)) (q (w 0x3c0328122801f 0x1ec4478805000e 0x3e01f80d70066 0x17642ed80470095) (w 0x48c0fe80548097 0xad424e85110096 0x1c0028297001e 0x1ec4478805058e)))) (q (q (q (w 0x3e01f80d70066 0x109c0f381990a55 0xdfc2848489090a 0x55c0a588bd0ca2) (w 0xb1c0028297011a 0x1912025c07d01ae 0x3c2e5804b0a0e 0x1ec06b8805111e)) (q (w 0xfc07082970066 0x1c19d8339066a 0xa5c09b82b4801f 0x12e0fe85ec8067) (w 0x69423783df017d 0xcc46c804b006e 0x8cc0fc84510b96 0xcec19c86450486))) (q (q (w 0x1c14b805b056a 0x1914121833511be 0x16c15a833b0672 0x3840078007052e) (w 0x27c01f400f807e 0x3da025c00f0067 0x1c402540558076 0x37c0e6400f801e)) (q (w 0x18e404081c709ce 0xb2401082bd08a2 0x12e003863b052e 0x2362019c0710065) (w 0x12c181823300ca 0x13c158845111d6 0x1c31d8297056a 0xa5c164866b04be))))) (q (q (q (q (w 0x1d1c1c7404b800e 0x834077837f09de 0x52c0d081570ac6 0x172c4478065026a) (w 0x1ec15e8005100a 0x16c15882c90042 0x18ec14b82b5009e 0x1c019803f01ae)) (q (w 0x12e070800f0096 0x1c602782af0399 0xe942138057031d 0x1c43228303112a) (w 0x19ac47581c704be 0x8415e84510c72 0x38431d82970592 0x20d400e4071800e))) (q (q (w 0x5440ab820d06fe 0x1ec1f28297100a 0xabc06b805b0042 0x18ec14b82c90022) (w 0x13c00881a1000e 0xb2401082bd007e 0x1c070863b052e 0x76007804b00e2)) (q (w 0xda040c88f0bdd 0x7f42ee85d90382 0x1e8c2cd812c813f 0x21bc1d284270a52) (w 0x71c0ee81df08ae 0x27c04d858911be 0x4c0068081041a 0xaf414b800b03fa)))) (q (q (q (w 0x161c2dc400d8486 0xaf426281a10ac6 0x27e14b82c90042 0xa5c164800d007d) (w 0x90c04f803300f6 0x18ec038801d0c8a 0x12c00380e1001e 0x10ec383400d81ae)) (q (w 0x175c2ee80d702f6 0x18ec03d800d00fa 0x1c00780710066 0x134c3c1400d8096) (w 0x26a01fc2970126 0x2c0fe819f0176 0x103406b817a80e3 0xb24105863b00f6))) (q (q (w 0xb141b182e9052e 0x1c401f409f8552 0xd8c174809f00fa 0x7e400e8645001a) (w 0xb1415480330096 0x18ec14b82c90042 0x3600380e1001e 0x178a007c20b0b69)) (q (w 0x2ec06e400d801a 0x7614b82c90062 0x19c06080c90185 0x16c33c403182b6) (w 0xa5c01d8085056a 0x4a40b240338316 0x12e4738676807f 0x1c6246813303c9)))))) (q (q (q (q (q (w 0x3414b80cb0569 0x12b401840338066 0x1401985e08063 0x62c04287fe8067) (w 0x1dcc0f2409f819e 0xcd404f85ea817f 0xce447240c1800e 0x30e00383350676)) (q (w 0x1c19a80970019 0x4142e540cb8b96 0x23ac14b807b0196 0x1c157833908a2) (w 0x4a400980a28197 0x28e0d7846f02d6 0x22cc21180fb0101 0x5c40008013058e))) (q (q (w 0x32c2e580970402 0x14bc2a68511066a 0xabc19c833b11d6 0xcc0608451093a) (w 0x3340028007001a 0x25e14b800d0182 0x3400280a30bc9 0x1c228849d0a0a)) (q (w 0x32e04b81870066 0x19c15780f50ba1 0x114404b81870196 0x340ad800708c6) (w 0xca04bc0c10066 0xc2061c0970186 0x175c2ee8645064a 0xa5c04b80c30f36)))) (q (q (q (w 0x1c19a832d001a 0xc600285e10182 0x18403484bb01bd 0x72204bc2b50562) (w 0x13fc2a1812f0146 0xc0c06f85310aca 0x4e422888eb055e 0x84335825f012e)) (q (w 0x1aca04bc2970592 0x205422c806100d2 0x4e404b86490566 0x18ec164866b0042) (w 0x1414b84510c72 0x25e018800d000e 0x18ec03d818b00a9 0x7740b540558062))) (q (q (w 0x2a4049809b0026 0xabc14b828500fa 0x172c051c0210486 0x1c1b182430b12) (w 0x18ec14b82c9001a 0x1f2c0be40a98062 0x61c2f884b102f6 0xbf4003807b0bca)) (q (w 0x150c0e440c18c76 0x2a406040c38a26 0x15401980970062 0x239c37e849080ab) (w 0x2a40d688168153 0x8410682430aca 0x175c05185888153 0x77440b40a38486))))) (q (q (q (q (w 0x95c12f836f0922 0xbfc00e80a9112a 0x8412182bd0146 0x7631d82970592) (w 0x89405c80390b89 0xaa42e8810b01f2 0x8410581f9058a 0x28e31d82970592)) (q (w 0x54c36f83af0391 0x216c00982fb0846 0x83442085490b96 0xbfc010807b0102) (w 0x18ec14b82c90bd6 0x1540038097003a 0xc4019824301b2 0x140518187001a))) (q (q (w 0xb141748243055e 0x742f582ff0552 0x15406c800d0066 0x1e0038031012e) (w 0x1e6c01881b70c75 0x3400382970566 0xb22002c0050bc2 0x1e14b863b01e2)) (q (w 0x3609c812b0ec5 0x761f583d90731 0xe6a018c3e310e5 0x2fa019c3ed040a) (w 0x9ac10c4055838e 0x1a2a040c2270456 0xe2415a409787ea 0xd413780488147)))) (q (q (q (w 0x24c41b440a9851a 0x25e1058096817f 0x5a404980130569 0x24e18286b48027) (w 0x4c15a82b30006 0x10e021804c8027 0xbea000c0010125 0x13603381670122)) (q (w 0x5aa015c02b0dcd 0x1672048c6a3021a 0x1ca2049c42b07be 0x30622e849704e6) (w 0x152a065c0b90d89 0x105a066c16b0d32 0x20442b140d78802 0x2fe14b82b3017e))) (q (q (w 0x3662fd83c90c45 0xf242f684370fad 0x1406ec3c10bc2 0x3be01d811481c3) (w 0x216431740f18782 0x3d61e485d881e7 0x5342e581930221 0x3e602d835881ef)) (q (w 0x3ee00280ff01b9 0x4160a681870221 0x3ec00283c10bc2 0x1a14093878e81f7) (w 0x3ee07d85e48217 0xe6206bc28301ad 0xfac21b80050782 0x45617f8784821b))))))) (q (q (q (q (q (q (w 0x123c24581c50df9 0x48e1e58398823b 0x26a093c27b06dd 0xad2096c02f016e) (w 0x600982b30002 0x223a009c0290131 0xf5c019412f8306 0x7621b801c8067)) (q (w 0x2a209bc3d10429 0xf1442140a985ce 0x7c10783b4827f 0xf1c2ed401f8f06) (w 0x3d42e6414b8b9a 0x1e19a800681eb 0x54630183c70c65 0x124408c81dd0da1))) (q (q (w 0x95c12f836f0916 0xcd416586b90042 0x1c5405f4157852e 0x55c14b82cb0042) (w 0x2fe14b83350d72 0x122c20f81190001 0x18ec01083a310de 0xa5c19a86b902ae)) (q (w 0xa043f04001800a 0x3842de85f28233 0x17b41e185ee82af 0x18320b6c00502c3) (w 0x5b20bcc60b0786 0x33c054415782ae 0xb2446c83868153 0x90c0fe89370eae)))) (q (q (q (w 0x19c34282b303f2 0x141e082970552 0xe8405f85ea82f7 0x1ae410583ba82fb) (w 0xa5c304818f8896 0x55c0be80050782 0xe840bd417d81f6 0xd8c231809f0b96)) (q (w 0x5f40ab85e301c2 0x2fc312417d8bda 0x140be81790786 0x188a05fc0fb02ae) (w 0x5e405f862b0002 0x3ec0ab800502fa 0x5ec04f85da8003 0x55c07084630786))) (q (q (w 0xd8c002817d02f2 0xcb436f409f8002 0x24405a81dd0fbe 0x1fc03e810b009a) (w 0xacc0b8824305fa 0x2a403785d90d0a 0x38407f8297013e 0x55c002817d02f2)) (q (w 0x43400084ad01f6 0x1361d182c88003 0xf04007c00f0ead 0x4097807b000a) (w 0x6002816101c2 0x1be2f983ff0e1d 0x6070801d0001 0x16b2048c0e70199))))) (q (q (q (q (w 0x23e047816b01da 0x159440f82ef0591 0x1fc165409f8ac2 0x2a62b2809f05de) (w 0x1ab205fc01901f9 0xfac09140cd879a 0x3ee1e8806e81c3 0x112c09b83ef0471)) (q (w 0x3f623d845f0856 0x3f2085c3290bcd 0x8c3c140fd8652 0x48e09e8524821b) (w 0x152a097c0c9119d 0x42f3413d8792 0x38621b80e082af 0x70c1fa84b70d15))) (q (q (w 0x63c20e863f0916 0x23a0b8c44b066a 0xe4a0bcc1c703ba 0xf540b8417b8016) (w 0x82c1fa83be82fb 0x63e22582cf1046 0x50e0d6814302d5 0x20e201cc0390085)) (q (w 0x17ac021c31d0192 0x5f40c8c0010bce 0x63c03d888e82fb 0x64e05d81e6831f) (w 0x5f40ca8335031d 0x5c20bec3fd0322 0x3f20bec17d07a2 0x179c0be8439037e)))) (q (q (q (w 0x3f60be84af0002 0x17ca009c07f0025 0xb2a07ec0fd127e 0x1364036417d853a) (w 0xa7c165406d896a 0xdd2036c06d07ca 0x6942d3418f819e 0x66e37a86f68323)) (q (w 0x11dc31183df01ce 0x16c38e419d8f16 0x67e21c80910b4e 0x5aa0d1c05b0575) (w 0x69e07385a70de6 0x6ae0b581550f29 0x37606e801d02c1 0x1c2a0dac7970bc9))) (q (q (w 0x10d20dbc2950842 0x6720e0c239054a 0x67621c819f0866 0xb040cfc1f90b39) (w 0x11ec215843307be 0x24402d819d034a 0x2114304419d8872 0xd7c01184c08397)) (q (w 0x10940a981550022 0x39c37b85a702d6 0xca40ce41cd8792 0x24a0e7c5fb01b2) (w 0x8fc1b6879505fa 0x6d42f940938002 0x6941ef819a83ab 0x39c21c847b0586)))))) (q (q (q (q (q (w 0x1e540c8419b88ba 0xb2c011804f0126 0xbf4048805b036e 0x10e4000823f06da) (w 0x172a027c0e70792 0x1ec04681770312 0x24402d81b70596 0x42c07383c90872)) (q (w 0xcd4027800103a2 0x21142f140918bca 0x7542f080910127 0x73c31140918bda) (w 0x24604881cb0122 0xf24194819b0be5 0x732085c0930bc2 0x6e4036417783c2))) (q (q (w 0x22140bc86de80db 0x1aec087801900da 0x39c02780bb02ee 0xcd400085e10792) (w 0x68401688ba809f 0x13c04941778f46 0x13e2f680910216 0x3642fd819d0395)) (q (w 0x35a027c04f0c46 0xca4027409187a2 0x24e10384a4809f 0x44086404f809e) (w 0x10940aa8643011a 0x169c07386f702d6 0x2360b785e28023 0x8fc473883b0f79)))) (q (q (q (w 0x5040a381e706de 0x1f2206bc33503d6 0x12bc2f2402b8056 0x1d2206cc363009e) (w 0x6ac2d3410b8f9a 0x2362086c0e70dee 0xa43e84141805a 0x55646c80950132)) (q (w 0x19420bcc02d0dcd 0x20ec1b74189841a 0x43c00c806c8323 0x1b607385810d76) (w 0xdb41b480bd0e89 0x36400084630e92 0x67625085f28337 0x16c40848511017d))) (q (q (w 0x1b941fd80e31176 0x15c07481a0817f 0xdfc1d584270212 0x77c0ee8011017e) (w 0x71c16582c90042 0x76c1d3809e8023 0x71c1e480d7014e 0x178a02bc36f06da)) (q (w 0x4402b809f8d52 0xaf422b869d10de 0xb241658021033a 0xd8c027819b053a) (w 0x29e2f083c901b2 0x38c20d837f0dc9 0x1f34121838f017f 0x2fc1ca40d7848e))))) (q (q (q (q (w 0xda4120823d071e 0x364053819d01ae 0xd8c02785e10792 0xd7c036809e814f) (w 0xc3c2c185850b42 0xf24000846306d2 0x8c4116808b0bc2 0x13c25085f3057a)) (q (w 0x1b606c80a706c6 0x95c12d866d0d71 0x128405385f300da 0x672036c363009e) (w 0xd8c027806d066a 0x27e0aa823280db 0x23641b880cb04fd 0x14bc119809f0ae2))) (q (q (w 0x123c15e8010813f 0x2ec17885df0916 0xa741e4836f06d2 0x15c1b285ce814f) (w 0x10e42ef869d10de 0xa7416482cb0042 0x1b41b1804f0942 0x2fe0cd80d90bc2)) (q (w 0x4fc42a800b06ed 0x6b407e8633108e 0x4231815b021a 0x38e1b286108197) (w 0x1cba065c4390196 0x5dc213837f0152 0x1a74437812300ae 0x2fc03e80cb057a)))) (q (q (q (w 0x841e4836d05e2 0x29c14e82c90596 0xd8c02784a10336 0x15e2f080d900da) (w 0x115c34e801110dd 0x15c05d85df057a 0xf2406c819b053a 0x13c250806d0bc2)) (q (w 0x1f4065401186c6 0x95c2ef82cf00fe 0xf2406c836f1076 0x13c250806d0bc2) (w 0x62202bc01106c6 0x211407e85db07ee 0x4402b80bb0bbe 0x1b42f083c901b2))) (q (q (w 0x461b1804f0942 0x173c120823d0b39 0x177c06b884506d2 0x44116823f0176) (w 0x1b42f083c901b2 0x461b1804f0942 0x188404d87890f21 0xb61e4809f005a)) (q (w 0x15e21c80e701c5 0xdc4120823d0729 0x2ec01680570216 0xcd4199832f0bbe) (w 0x423184a10022 0xf2406c8363009e 0x642008c06d0bc2 0x442f6402d866a)))))))) (q (q (q (q (q (q (w 0x13e1fa84128023 0xfea008c0930021 0x225202bc48b0272 0x8616482cb0042) (w 0x2242036c4390cc5 0xb940524093840e 0x44062818b010a 0x18c02e84c4813f)) (q (w 0x29e04f85ca814b 0x26414f806310f9 0xb3c10782cb012a 0xa7403187d0817f) (w 0x8fc1b682cb012a 0x12e42bb802a8197 0x54c0e485430a8e 0xe9403f807d084e))) (q (q (w 0x21bc16582c90272 0x20dc14e82f10d3a 0xdb411f85f30322 0x6d4231800106de) (w 0x17ba015c5e3014e 0xae015809f01fa 0x64c0e180c10381 0x128419386d9034a)) (q (w 0x111c22e80a70872 0x9ec00d80ca8183 0xdbc05f8099059e 0xdb417e80c0817f) (w 0x3b40bd40c18056 0x1f0443340cb8dce 0x32c26285570b4a 0x1b42f640d786fe)))) (q (q (q (w 0x1f403f80d707ba 0x8fc00880ff017e 0x118c00080a706de 0x71c1fd406d8bc6) (w 0x16bc41b869d10de 0x304319802d0152 0xdbc1b6823f00da 0x29c00084630056)) (q (w 0x2cc015c09f01fa 0xac19a85f280db 0xae008868f00da 0x2d40c381bf0d35) (w 0xac05d80110bca 0x740b0802b814e 0x62c078401d8022 0x4400e802b01fa))) (q (q (w 0x2aa008c0110d1e 0x35441c401d854a 0x4600885ea8057 0x4600884ad0085) (w 0x10e03f820f059d 0x2332036c29f10ad 0x2f4377407d81b6 0x29e25987d4813f)) (q (w 0x1df2054c42d05a1 0xc441ba40ab87be 0x21c0bf40b3868e 0x30618987d8817f) (w 0x55a06bc34503a5 0x36e2f480d98022 0x1c0a071c08905f1 0xd0c06040e985be))))) (q (q (q (q (w 0x2a621480a88183 0x3a607486cb05b1 0xb2200ec3170039 0x25204bc66b012e) (w 0x21ca004c0990012 0x145a078c1b10352 0x1d7207ec0590ee2 0x1de404a809b002e)) (q (w 0x5c00587228213 0x25404d82b70566 0x6400d83b08017 0xe6a00bc0470132) (w 0x6bc0b3841f0156 0x10f42c8846e8033 0x199c2f4401b840e 0x2ae18a8238808f))) (q (q (w 0x1c02085c14d0221 0x62c3804111830a 0xa8c21c8434827f 0x2ae19180aa82ab) (w 0x178c039844102e9 0x1ce2f381a5035e 0x55e0e1808511dd 0xcf20aac45d02a9)) (q (w 0x91c01841778caa 0x19ac0e281c708de 0x1bc33b84510c92 0x179c03980cd0bda) (w 0xc61e88047000a 0x5ee2f0818b01dd 0xc320c2c3c10792 0x17bc01881850cee)))) (q (q (q (w 0x17bc2f281570063 0x6261e88046830b 0xfd40c285f101b2 0x85c38641858bde) (w 0x4cc1f086ae8317 0x3342f681e508de 0x179c039833b0672 0x55c01880050c72)) (q (w 0x3642f884510bde 0x62c2f488970782 0x110c28640318bde 0x17bc0c280310be6) (w 0xf742f040318bca 0x6c2f680e7019b 0x178c0b3816b083e 0x178a00dc05b00ea))) (q (q (w 0x178407380758ff6 0x7e41bf839307ba 0xbf404982bb0bda 0x24e17283c108e2) (w 0x16642f686f70199 0x24c20f87fb0bc6 0x179c03982e50036 0x17c401883c1000a)) (q (w 0x178a00dc5e501b2 0x11c420f87fb0dee 0xaec01d82fd0bc2 0x1cc17282c50102) (w 0xe8435685ed0552 0x3642f880310bca 0x4ce073817a8127 0x24c0fc839300ea)))))) (q (q (w 0x1ab42f6816106fe 0x1d600d80310742 0x179c00283c702f5 0x1d600d803100ea) (w 0xec077809d0101 0x1a141e381f90bc2 0x16c16283a1000a 0x17b4099816a8077)) (w 0x1cc37186ad0bc6 0x1d402d803b0bce 0x3642f880310036 0xdc5cb0bca)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,6980034645),(3,4685909891720541315093),(4,17593863946245),(5,27808430148951556166459412),(6,33551713172779043142451252),(7,1044962112982130710),(8,16980287575),(9,391835709717291015),(10,8412530502476195242009),(11,31435871794176983291863047),(12,70126147029208501911461908),(13,12885614616),(14,17114554581),(15,272377942098592401989392547844),(16,30831076793430702073430092),(17,3837314625581896466439),(18,2089175),(21,1153045214430666945),(22,572010484829118496),(24,12886155366),(25,1876173),(26,123708347064473),(27,125906699329705),(28,7674777876554405118097),(31,490925348289396781),(33,463922444504342535),(34,8191282198221545455760),(35,15571148886),(36,123708212846745),(37,14905541237436853002284),(38,4095650118955552137298),(39,1062977069368344687),(41,68725181653069),(42,572024227247915055),(43,110621398517228527652814911),(44,563000535318634528),(53,9003042540049753153628),(54,51682885181459),(55,15571148926),(56,906210496653136089734894305340),(62,1013431976714764433),(65,68725584339004),(70,134153036562484),(71,30527775292244086690578438),(72,140752992198832),(75,70126220505436424407539794),(79,436884902009708561),(80,1153051262079860905),(81,3726688205987186515988),(82,1842001386330562566),(83,1013431976714698945),(84,1103503968993730758),(85,15101305038),(88,122601385640006),(89,8302021240249244057760),(95,135254360178841),(96,9445872500154771898583),(97,288265014660677676),(101,31435797993665150559920133),(102,1908776),(104,1153027620231151761),(107,9445881521098324664513),(108,2072663),(109,2072790),(110,16980426857),(111,1783494178157273166),(112,16980435173),(113,1761464),(114,67623992074276),(116,9445746393866840514580),(120,314474552415622775944287592494),(121,1144039660952993897),(122,1026913084218613784),(123,127556302217240),(124,108311895253074),(125,1892478),(126,14610384306913283522592),(130,15570837673),(132,30528771529027800646492180),(133,127556302340265),(134,257522056647699677509469937670),(136,14429888665),(138,307042076550446038619471314988),(140,1013430876934627488),(142,314473646016437503046470606892),(143,220455974060076),(145,571992889958408224),(147,436900846203306001),(150,292756517445337105),(151,1013431976714739857),(154,1842018978516606982),(155,16510673103),(158,486444288650321940),(159,14429790361),(160,15089828488003660734473),(161,292763115857379348),(162,292766964148019217),(165,1035920283473354776),(168,1144040760464621673),(170,1148557009710932181),(172,1842004136921817106),(175,3689754181594427990037),(176,15436906601),(182,126459138728021),(184,1044962115666583639),(187,3542202753600629358668),(188,238713322386694149),(190,51683154124822),(196,1892438),(199,8302034753247350751385),(201,436884902144081945),(207,7268503610982702424105),(209,990910679573102613),(211,544758907138607916221928480809),(276,8560257638483614703761),(281,224306412503116),(304,38387453479846891496267846),(307,563003286044188704),(308,76773910803985302521897000),(310,9445877009802585751728),(312,139654017630407),(315,1071978770998018193),(318,563003284902903825),(323,9408974512256620175567),(324,8302034753247350726816),(332,53332421550148),(341,4501446957881608413234),(342,1761470),(348,1139534415213011140),(349,990910679573102740),(350,69825297129531),(351,9002979499002228670612),(361,999917878962077846),(364,123709488226454),(365,17114341545),(381,382835108740366361),(390,8456552548),(396,563017030409134125),(411,572024229395554336),(416,572025876515348512),(423,1153061707440578750),(427,1108005919353659542),(431,1819489987478298665),(443,200662080077828),(444,68723436593188),(445,9445881507353825247377),(446,15101239489),(471,468430992672546863),(520,17114316950),(522,1153052360450637933),(548,468430992873758767),(556,69825297096763),(563,120897083408414749952999442),(572,1581209),(574,9408812373322977894598),(576,1153061708313116883),(579,140202833838225),(586,123710025089228),(589,4612176961917619044372),(591,134154714316981),(594,16980418756),(604,216055242866692),(605,218254266122244),(606,414377898519330836),(607,213858904293420),(608,222652312633348),(610,224851335888900),(611,139104596959380),(621,4612172464368527114300),(629,3320765255823988736044),(649,216057927548972),(652,1801471740275482642),(653,222105241501740),(654,224854020571180),(658,571992890025566240),(662,1819486138784964626),(663,213861052039244),(664,216060075294796),(665,220458121805900),(677,3984965149811403989012),(680,3252549),(690,222657145061452),(691,218259904036963),(692,217709342736460),(701,14295769269),(718,3984965149812410720297),(723,3837377668281373466665),(726,18135842856281024290144260),(729,18135842856281025699545094),(730,15571148998),(733,1148541614803321039),(771,572025878461669447),(777,567488191557648428),(796,69827377741886),(798,68726255427661),(800,134703866224821),(801,51682885394454),(803,9408852906269715611798),(804,69827377725500),(807,1031448023015129241),(808,495453140528439366),(819,15571149015),(821,69827377872990),(824,139102651064525),(827,69827377872958),(829,990910679573176468),(834,47834460618772),(835,3837138962656105013265),(840,14429986997),(842,468430992873914404),(846,69825498669118),(848,77380587521269540660576461),(850,9445881507353825247392),(851,1148541614534819993),(853,7932820611758193541265),(854,15571132629),(856,3320765255821304053764),(857,2140029502323630850052),(858,3689754181594427990020),(862,69827377856604),(863,9335160520959879397580),(864,77380550686333686760734924),(865,562985691106377760),(868,201764276387884),(870,563017029805252677),(871,81919790981188),(873,4612100396326712680473),(874,563000535318700052),(875,563009333223923732),(877,88512363921416),(878,563003285440069692),(879,69825297104947),(880,1044958823105216708),(882,38387896237737305700835372),(884,68725651243059),(885,123709958054101),(886,9003002017000365523125),(888,1013430876867526816),(891,454896551270432809),(893,314465183056012789434441646124),(894,38387490413869084560539692),(895,9445872500154570481824),(898,1076417492459208774),(900,17114341560),(904,9408852906269715513494),(905,56631627399206),(909,1153060608667197628),(911,1747442840008957956),(912,4612172464368527310884),(914,563000534983155732),(917,50583642480708),(920,127008492937429),(929,38388006931716396070641746),(933,53332488609824),(934,1148536666665402575),(939,47834460635158),(940,1819488887564034066),(942,30528771529027799841030148),(943,563003285440167968),(946,31435871794158843363450912),(947,3837386691975785865248),(948,269901155104287026273338302525),(951,972895730905170070),(952,68725651284027),(953,69827176046639),(955,140200686092464),(956,454914145603756037),(958,563017030878896181),(959,4021840609816753848364),(962,4575283472122610548780),(963,1153045214162182304),(966,14429962390),(970,3099395315889445421062),(978,14429634623),(979,106115020226720),(980,15101255873),(985,1153045214564942039),(989,16509296663),(991,563007134804648013),(994,486445941273698372),(1005,1098996520874180756),(1006,1153061707239252158),(1009,1013431976714764496),(1010,562985691106394148),(1012,1153061707910340784),(1013,563003285440184388),(1014,9076798003793396162710),(1015,1044958823105200264),(1026,125906229469332),(1028,4612122903329531928601),(1029,71637415128356456358346950),(1032,1842018980395655174),(1043,572025879535558743),(1044,563003285574426644),(1052,1153045214430666912),(1054,436884902009765913),(1059,463926291520200745),(1061,3837386660635610390535),(1064,1153045214564942037),(1066,25390246427772384673071110),(1073,563017029335531597),(1076,110016824845891427021455428),(1079,69826371084375),(1081,38386900045993434027507756),(1084,76775497453693314849685680),(1091,454899300049502253),(1094,1783478785128718412),(1099,15973810407),(1106,436884902143983641),(1107,68726725238869),(1110,69827377856572),(1111,382843355748802585),(1114,14905203422929881440260),(1115,68725584339012),(1119,382838957232390169),(1121,3837377684775725506565),(1122,117270416639039205540323372),(1129,490945691066671136),(1132,1842020078028251140),(1133,68726724976693),(1134,108307734503444),(1137,8302034753247149424800),(1139,1819524072808636460),(1141,563017029469773901),(1147,11812544648),(1149,139104060506341),(1166,14905261974123822055442),(1167,12953493654),(1175,572025877991931983),(1182,549493036112404539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5ac073813f0bc1 0x1ce10986be8077 0x55203ac35d0471 0x4442f14081888a) (w 0x24e00d85e90b96 0xf5c1d8820b0451 0x5ac21185ed0202 0xa4402d81670076)) (q (w 0x2d40a385c10d56 0x21c0d781e703ca 0xf1c22680bf0386 0xe7a01dc13f0bc2) (w 0x27621b820507e2 0x84c03982a70471 0x1d2039c09d086e 0x1cc16b82d3054e))) (q (q (w 0x84c3b74073813a 0x1a7444386fc80eb 0x17ac36f82bd0922 0x70c2f285f3069a) (w 0x104022409d865a 0x31423f8253015a 0xa2c1f781f90656 0xb54219842d108e)) (q (w 0x178411d81d7013a 0x17c403985ed027e 0x1d401885e50076 0x113405f808705c2) (w 0xd5c11c40318bd2 0xb8403a80310077 0xc62f48087089a 0x1061aa835b0471)))) (q (q (q (w 0x582022c3230511 0x24a019c3a10066 0x6e2e5801b0062 0x172a018c3d70d59) (w 0x232039c01b08f2 0x1d62f181bd0876 0x178a043c07702e5 0x131c2f1408d893e)) (q (w 0x178a049c05b00ce 0x24e03380930876 0x23204ec3070dad 0x8e2046c1a5035e) (w 0x2b60648119008a 0x2fe18d83110471 0x113404481d102fd 0x3be14786f0818b))) (q (q (w 0x40602f80650981 0x44622082fd0dd9 0x1d92099c05d0971 0x1bda09fc37f075e) (w 0xf143b341478dd2 0x4940f5415586fe 0x96413f41578256 0x1fb20b9c37106da)) (q (w 0x634085417b8686 0x61618f88e282ff 0x14e183805306e1 0x11f205cc0b90135) (w 0xa3c1bd418b8902 0x15e02b848e831b 0x65c236800d0cd5 0x3622886390c92))))) (q (q (q (q (w 0xdfc22480170d65 0x4ce03181328323 0x15c22c81390d91 0x114419c886f0c72) (w 0x38607085f0832f 0x66e33b87bb0ead 0x179c1dd80e10416 0x225c1fa830d0bd2)) (q (w 0xc422583a10706 0x792070c3cd0cce 0x98c247419d824a 0xf9c2cd852f091a) (w 0xc0c0d78451033a 0x19240d788ad0616 0x904275419d835e 0x7ac0f384750262))) (q (q (w 0xdca02cc0590ee2 0xd2c14684a7017e 0x68616e82a30e9a 0x2340d5c4410bc5) (w 0x17ac0dac1931012 0x68604085f10342 0x70c0f380b50d49 0x6aa0dbc4a70bca)) (q (w 0x6dc046c08d035e 0x6d42f5828d05c6 0x6842f480d90be2 0x68600d85e50386) (w 0x2ac20182130315 0xa341a582df06e6 0x3e41ce418b894e 0xf040b0843f02ea)))) (q (q (q (w 0x6420dbc005052e 0x5d421f85ed02c2 0x2c02d805f00ca 0x99c3af805304b2) (w 0x17ac45280bb060e 0x178c0db85e90316 0x6940d481af0362 0x2e24180fb0bde)) (q (w 0x2ac00283c10fd1 0x129c0c584870bd2 0x2ec05b85eb0b82 0x2c0f281e70276) (w 0x179c00d85e50386 0xf5c47d400b8342 0x942f4405387d6 0x179c00585f10002))) (q (q (w 0x1ac0ba400b8342 0x19c15785e3087e 0x19aa012c1f900b6 0x6a02fc6390272) (w 0x1104043406b81ee 0x3de1a686ea810f 0x35a03bc0770bc5 0x34c07740d788c2)) (q (w 0x5e1e1801681a7 0x19c077c8dd0031 0x3ba09cc0050782 0x1aa077c0050782) (w 0x17c2035c0050782 0x82c0cd81918002 0xf041dc83f50b6a 0xaca0cdc44b000a)))))) (q (q (q (q (q (w 0x29a0afc2b102be 0xcb419c815f05fa 0x1ad434241a1852e 0x1c2001c00300a2) (w 0x1464028c7590332 0x159c2d484270006 0x15a429985310aca 0x63e173818e80e3)) (q (w 0x20c45387690e55 0x20e14b822f0606 0x17da0ccc19b01f5 0x63a0cdc619078e) (w 0x1440ac418f85fa 0x186421381390006 0x15940d085670b52 0x8411985690a62))) (q (q (w 0x18cc22888eb125e 0x6641c1828d052e 0x2312028c07305d6 0xfe429786fd01e2) (w 0xe6a025c5650096 0x21e2078c80501f2 0x178407885c3029e 0x6c40a288ad07be)) (q (w 0xe0c1e081390096 0x11444758005078e 0x22b207cc297125e 0xdc07881a507be) (w 0x68407c85e481e3 0x14411b8199051a 0x1144475892f00e6 0x56614b838305d6)))) (q (q (q (w 0x564026c04d0cd5 0x17cc0288297000a 0x1262028c0010be2 0x35c23083450016) (w 0x14602884a7088e 0xe206bc32d014d 0x6642f74039829e 0x8e400587dc829f)) (q (w 0xf1c2f0803305b6 0x53c02885f306a6 0x129c2f94033800a 0x5142e140338066) (w 0x3e402580390362 0x66414681390192 0x1144475892f0906 0xf0407883830106))) (q (q (w 0xa5c0c88033009a 0x7a01cc5e5000a 0x83c3f287570846 0x204403480610252) (w 0x674077877d0912 0xe42e885cf0096 0x23ac497804d0466 0xf0407883830106)) (q (w 0xcc2288297000a 0x4e4306401f8322 0x3c400f85db0c32 0x66400283c1052e) (w 0x1c200fc1910066 0xe0c04185db0272 0xa5c497845111d6 0xe41e385e08073))))) (q (q (q (q (w 0x664002801f0336 0x8200fc1910066 0x24bc00f81a1009a 0xcc228808311d6) (w 0xe0c1468297000a 0xd42f0401f8322 0x7c14b82c90416 0x63a019c005078e)) (q (w 0xd6196801f051a 0x218c22886a702a1 0x193c10c825502be 0xd415881f90092) (w 0xa5c16280830066 0x6440cc8383051a 0x17bc002801f05ce 0xce0b6801f8332))) (q (q (w 0x229c041838b0e55 0x57a01ac0050606 0xdd417e80398e86 0x23ac010832d019e) (w 0x1401a8451125e 0xcc1d0828d052e 0xf24300404985ce 0x2c41b9404b8c5a)) (q (w 0x103c40582510416 0x3cc1ff84a70d82 0x3d4173804b0092 0xa5c00082a900d6) (w 0x7c14680050782 0x2ac06b40498066 0x53404885f1012e 0x141e082970002)))) (q (q (q (w 0x1362598033051a 0x68405382fd0e85 0x24bc4758021065a 0x134025803508a2) (w 0xa3414b8001000a 0x12e01983a1003e 0x22b43be81a90a59 0x22fc48e404d88a2)) (q (w 0x11ac1f381250252 0x166c2138003009a 0x37c29785650ace 0x114447580390c2e) (w 0x1414b8035125e 0x4d40fe86848007 0x8cc007807f11b2 0xa5c01a892f0c7a))) (q (q (w 0x12401980050782 0x18b2007c0010be2 0x4025800f0006 0x12401983a1003e) (w 0x11c2000c03301f6 0xe42001c45305da 0x974303400f8242 0x96c12c866a803f)) (q (w 0xd61e187c48067 0xe604a81410135 0x2142024c33500bd 0x14bc38f404b894e) (w 0x1460ab88ac809b 0xdc2015c4b30055 0xbf43f1405980b2 0x18612186cc80bf))))))) (q (q (q (q (q (q (w 0x82034c4ad0d41 0x1d72010c335125e 0x20a2035c3070ef2 0xbf40a3407180ce) (w 0x11ac0cf82ba8107 0xc6c33d409185fa 0x29e3a58108812f 0x2c6119888d024d)) (q (w 0x12f2067c31b0055 0x42f440d780ce 0x42f340df8bce 0xb8c259878681df) (w 0x35606f823901aa 0x37c06a83110055 0x3560bd82388057 0x25a015c7a90055))) (q (q (w 0x33c06f409785c6 0x5aa015c02b0f52 0x33e0d988ad0252 0x5ba003c0071051) (w 0x54238843f034a 0x1144241818104d2 0x31c3d340df866a 0x3206fc0df029a)) (q (w 0x362f180df03b2 0xc1c2f1857b0bcd 0x3d2006c5f1001a 0x37e0c083c10216) (w 0x174c00286910ba9 0x52a078c5e30af6 0x3c406f80e1006e 0x178a01bc5e30376)))) (q (q (q (w 0x3401b8085123e 0x17ca006c02b0bd6 0x178c0c0800d0e12 0x362f1818100ea) (w 0x74406c82ad0bd1 0xde20f877c8057 0x1c842a5805b0121 0x6c428e407581ce)) (q (w 0xde01b8166810b 0x178a041c083034d 0xcbc0be4015802a 0x6cc01f846e8123) (w 0x3660ae82aa807f 0x178a06fc2970fd5 0x4442f140e18376 0x3ce0d1809a81e3))) (q (q (w 0x108c21080a305f5 0x14447340a380ce 0x86c027865080a3 0xdb2027c20b043a) (w 0x48407240f58602 0x6b40ab81eb0efa 0x3e60ba85e281cb 0x178a03cc15b00f1)) (q (w 0x10fc2f141098c82 0x4460c185e28217 0x178a090c15b0329 0x5fc2f14087810e) (w 0x18e41318176824f 0x22b209cc451091a 0x5060d281ed082a 0x282042c1a90109))))) (q (q (q (q (w 0x1202050c4b3029a 0x1c44323820b0e0a 0x51625382df0696 0xf9a007c125001d) (w 0xcdc275414b848e 0x4760bb811c829f 0x52a087c029021d 0x46c1bc88db01ce)) (q (w 0x172c05c85c08237 0xe400980a48173 0x14602881e68073 0x2960fa814103e5) (w 0x53a0a0c4a7069d 0xc2418081250682 0x1df405d805503d6 0x52e22881af0c92))) (q (q (w 0x35a0a7c33101e9 0x3e206bc0670936 0x40445a41518d9e 0x11ac15b406580ca) (w 0xfdc19d82608203 0x1dcc29240338066 0x15941198051010a 0x114405e827d029e)) (q (w 0x21608b85e080a3 0x1205ec0df0321 0x37e2f685e70792 0x6a08bc405081d) (w 0x18401a415783b2 0x11401d406187c2 0x2241a682d905be 0x61201dc0b5089a)))) (q (q (q (w 0x179c03b8097092a 0xd4409740458002 0xa4c2f3831f008a 0xec2f485c10002) (w 0x17ac0ab80b7016a 0x1bfa01dc1570176 0x19c42f380930db6 0xd2411c4045895a)) (q (w 0x7c2f940978686 0x40c0c582330e26 0x1efc04a8099026a 0x17bc1bf8017078e) (w 0x62403980f70bce 0x4e42f940b7858a 0x1ec3c681450386 0x211c3df803b016e))) (q (q (w 0xf1c1b1837f0d2a 0x17942f785e1116e 0x3dc2f382c50312 0xb6406a40b783f2) (w 0x17b4102808905be 0xdda044c44d016e 0xa6c43488c30052 0xad41bf823b008a)) (q (w 0x14c04985ed0412 0x17841e380890be2 0x179c2f782df03f2 0xb140c4807301ee) (w 0x1a41a581168053 0x1942034c235095a 0xd0408e86fd003e 0x129c05a85f308a2)))))) (q (q (q (q (q (w 0x22dc1a687b306ea 0xe3c09480690be2 0xf7405085e50d2a 0xa3416f836303f2) (w 0x92c11d85ed06fe 0x179c2f78209049a 0xb140c4816101ee 0xa4423800c803f)) (q (w 0x17bc0fc801f0bc2 0x7e2f682c50312 0xe6420782710151 0xdcc17e86bd07be) (w 0xf7c08483988053 0x179402f86bd0da6 0x62c2f980290966 0x8141eb85f1012e))) (q (q (w 0x1cc2f3801f00a6 0x62407b82df051a 0x2c0a0401f858a 0x2cc08c82388053) (w 0x192417e80c905c6 0xdf42f2808d051a 0xa405f405f8406 0xd1411c406986fa)) (q (w 0x80c034804b0b76 0x442f8404b85c6 0x17a402585f300be 0x7c2f480ef003e) (w 0x12e4238014803f 0x5c3c2806500d5 0x49c2f280bb0ece 0x17e2f0812906fe)))) (q (q (q (w 0xc1c05a87670f09 0x19c0d282b7015e 0xf7402f88af00f2 0x1f14094804b0bc2) (w 0x22c1bf82990d2a 0x62403985ef02c2 0x92c11d85ed03f2 0x7c2f58209049e)) (q (w 0x7e405e405f8bce 0x17c2f3801f0bd6 0x7ac0d2871a80bf 0x4ec0a685e50176) (w 0x9b2032c01f0bd6 0xf7c02f806507ba 0x17b40fc85ef006a 0xcc415e84be80cb))) (q (q (w 0x1a61f487850b36 0x1d9c034824111a5 0x12bc2f280bb027e 0x1a54094837f00ca) (w 0x17c40fc85ef006a 0x7c2f585f30bda 0x7e42f7804b0bc2 0x17a402f80810bda)) (q (w 0x6242f8801f0bd6 0xf0402380dc806b 0x58201ac5f1006a 0x3d2023c3c1008e) (w 0x148429880038006 0x4fc04681eb0292 0xf7408240658176 0x111402082d080d3))))) (q (q (q (q (w 0x4ec028804f0be6 0x2343b381eb00ca 0xb7403485e50176 0x17841ef83e10406) (w 0x1a5402587c50252 0x11c0c485ef06fe 0x7c2f581f9006a 0x17c2f482a30bda)) (q (w 0x24bc0cb403580e6 0xf8421080fb0042 0x16741c985ef0256 0x8607388470b4e) (w 0x42403b80e101f1 0x7e400885f10042 0xd400f85eb0bda 0x1bea010c05f0406))) (q (q (w 0x114419a8337029e 0xd8420182768083 0x742f78239009e 0x170402085f301f6) (w 0x4ec092813107c2 0x20f426d809f03ce 0x442f883f3011a 0x80c01a85ed03f2)) (q (w 0x7c2f580bb00be 0x7603980210bca 0x8600e80690bc1 0x23da027c07b0821) (w 0x17cc0278099004e 0x49409883e10082 0x20f426d81c30276 0x179405d808d036a)))) (q (q (q (w 0x7e400885f10042 0x17ac039805f0bda 0x742f08035003e 0xf0403781608023) (w 0x740b88160803b 0x17ac01a80110782 0x6940a84011803e 0x1ca00ec3070dba)) (q (w 0x74010c2b700ce 0x14c2f8401d860e 0x8408540358022 0x179c01a8307003a) (w 0x4400f85eb03f2 0x38a008c0110062 0xae42f580150242 0x178400d808b058a))) (q (q (w 0x7e06d8011094a 0x30411c832101a5 0x170425682df01d2 0x862f2801b025a) (w 0x4f40a182450229 0x5402580a702aa 0x17bc01085eb0176 0x64404985e90312)) (q (w 0x17b42f0801f0bce 0x17942f88011094a 0x1e94452401f8036 0x1ec01381130276) (w 0x8605d80950136 0x24c2f384390fb5 0x11411c403580b6 0x30411080270426)))))))) (q (q (q (q (q (q (w 0x12b416f828d0fde 0xf7401a80210bd6 0x17c42f2801f0022 0x6e2f880db0036) (w 0x6a00fc08b00e5 0x179a00dc5f10056 0x1c40c8402180ee 0xd60d780368057)) (q (w 0xca01bc45100a9 0x1c0c84033841a 0x5e1bf8016800f 0x1782020c0750105) (w 0xf642f04045829a 0x1461e985e08097 0x1782029c1870bc1 0x3fc01e40558222))) (q (q (w 0x17e07f8120807b 0x179a032c10b0739 0x10f41ce40698062 0xc42f6406b8096) (w 0x1792039c3c900e3 0x17c0714075818a 0x17e00f807503b2 0x642f284b30f65)) (q (w 0xc1c2f5809705fa 0x172c03383df0dae 0xe6c1f6801b003e 0x6602f804b0022) (w 0x22ba023c2c5008d 0x19c06b838d0202 0x1af406c88ac8097 0x17ac0c585f308a2)))) (q (q (q (w 0x12c1c8838f013a 0x19c00d80470146 0x642f6801f0b96 0xbc2ba81728033) (w 0x212c0ff88550aa2 0xcb439885ef108e 0x39c1f0846b06da 0xb742f680830082)) (q (w 0x179c03981790062 0x6c00f85cb0032 0x108c23583908083 0x1ba025c16902d6) (w 0xc24358405180a2 0x32c047805900ba 0x17bc1bf80170ece 0x64c098800300a2))) (q (q (w 0x1ac2f6804703d6 0x2ec0d780410296 0x179c00d801100ea 0x10600f85cb0032) (w 0x179c02080f70bd5 0x10c37240198032 0x24bc439877f011e 0x20e425385f3006e)) (q (w 0x91c21281530192 0x59c0b5812908ca 0xaec02d86d5006a 0xdf42f281af063e) (w 0x6c00f85cb0022 0x7d201ac0190bd2 0x74401bc04500a6 0xe7a020c16b01ce))))) (q (q (q (q (w 0xd2021c39d0816 0xbc05c403585c6 0x7cc06880450b82 0x7440638725034a) (w 0x11e00d801f0b96 0x1142e080730d0d 0x58c0f980d10276 0x172c0e880c7034a)) (q (w 0xd42f58047003e 0x17e21e839e808f 0x17c2f68147006d 0x744023847507be) (w 0x11e00d8011018e 0x74406380e7006d 0x1dda033c0710952 0x12c0d283c9008a))) (q (q (w 0x31c254801b0082 0x31c25480368083 0x4342128022806f 0x43c3ca402382ca) (w 0x11ac3bb83950276 0xdc0398023034a 0xc42f6804100ba 0x11c18481d100ce)) (q (w 0x7c2e582a90952 0x17ac00c85e90036 0x190c01f4023806a 0x150c099851300fe) (w 0x18e402484510392 0x33c0614031866a 0x18e402483790062 0x179401185f3066a)))) (q (q (q (w 0x642f480350bd6 0xc600d801f0b96 0x59c2d6807f0c85 0x104c10f8084806f) (w 0xdc02d82bb019a 0x192445682fd07be 0x3b402981ef034a 0x11403585ed01d6)) (q (w 0x209c1fa80490022 0xcd406386390386 0x642f480230be6 0x172c01a85eb0036) (w 0x101c0524037803e 0xe7402f80430812 0xdc07385ed087a 0xfd40e180c70062))) (q (q (w 0x17cc19a88270c72 0x17ac00d80110046 0x179400c85e9006a 0xd7c08d80fc8047) (w 0x16cc02e84c10976 0xe400981790b4a 0xc240584013835e 0x131429080fd0292)) (q (w 0x18c02e81330976 0x2ec0d78003011e 0x17ba018c8090262 0x17b4018801700a2) (w 0x394098801300d6 0x2ec0a586c31012 0x17ac008801b0046 0x17a400f85cb006a)))))) (q (q (q (q (q (w 0xac2f540138032 0x17a400f85cb0002 0x4e00985e70032 0xb64055834d0159) (w 0x1ec22682df02f6 0x5e00f85cb0132 0x17041a680ab00f9 0x8ac10980cd005e)) (q (w 0x4414682df0446 0x5c013801f0b96 0x5c009803a802f 0xafa00bc7a90bca) (w 0xa8c0d580110042 0x27200cc0130bce 0x741cf83df004a 0x38c02a80150216))) (q (q (w 0x6c16280130022 0x7c2e580170bd6 0x4403240158032 0x17a400283c10026) (w 0x1c0284017802a 0x17b406f83c30bde 0x1400085eb002e 0x17a400f85cb0552)) (q (w 0x1540434001802a 0x179c0098073000b 0x4c00240078002 0x1b82002c0010bce) (w 0x5e143821905c6 0x184c14a84551279 0x7ac02c800f01e2 0x55404681b50006)))) (q (q (q (w 0xec09f80170bd6 0x118c008800d0bca 0x1c00085e70026 0x5400d801f0b96) (w 0x1bc2f7837f000a 0x1a52001c5ed0be6 0x1640838309009a 0x24404c800903d6)) (q (w 0x554005804f011a 0x1c00085e70bd6 0x17a400d801f0b96 0x1e2f28005002a) (w 0x2600a80290431 0x24111818d0079 0x1c171828d094e 0x342f785e50076))) (q (q (w 0x442f9800307a2 0x7c00085e70026 0x119a001c5ed000a 0x1594439829d00da) (w 0x11441bf803300c2 0x3ca003c11f0a36 0xb8c3f78027017e 0x179c00f85cb0022)) (q (w 0x15a004c3d10002 0x242f58335005a 0x1c2f7844b026e 0xd0418c851d0b62) (w 0x342f2803b0246 0x17a400f85cb0026 0x6c2288005002a 0x1a2001c5ed0006))))) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h60 h64 h78 h79 h81 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s1885730 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1735 u33 33) u36 36),(R u120 Z2838 120),Z4032⟩,⟨(R (R Z533 u15 15) u27 27),(R u100 Z2042 100),Z3210,(R (R Z533 u15 15) u27 27)⟩,⟨Z990,Z2332,Z3493,Z990⟩,⟨(R u91 Z1421 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3745,(R u91 Z1421 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u100 Z1865 100),(R u57 Z2926 57),Z4123⟩,⟨Z613,(R Z2086 u33 33),(R u120 Z3292 120),Z613⟩,⟨(R u21 Z1077 21),Z2369,Z3546,(R u21 Z1077 21)⟩,⟨(R u21 Z1464 21),Z2594,Z3814,(R u21 Z1464 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1908 37),(R u121 Z2982 121),(R u78 Z288 78)⟩,⟨(R (R Z800 u14 14) u15 15),Z2168,Z3325,(R (R Z800 u14 14) u15 15)⟩,⟨Z1193,(R Z2408 u15 15),Z3606,Z1193⟩,⟨(R u78 Z1545 78),Z2647,(R u81 Z3899 81),(R u78 Z1545 78)⟩⟩,⟨⟨Z469,(R u37 Z1971 37),(R u121 Z3143 121),Z469⟩,⟨Z894,(R u100 Z2258 100),Z3418,Z894⟩,⟨Z1296,(R u79 Z2428 79),Z3649,Z1296⟩,⟨Z1620,Z2770,(R u81 Z3982 81),Z1620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1763 u66 66) u97 97),(R u120 Z2897 120),Z4041⟩,⟨(R u91 (R u79 Z557 79) 91),(R u100 Z2048 100),Z3231,(R u91 (R u79 Z557 79) 91)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2343,Z3500,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u91 Z1426 91),Z2551,Z3750,(R u91 Z1426 91)⟩⟩,⟨⟨Z149,(R u100 Z1869 100),(R u121 Z2930 121),Z4140⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2117,(R u120 Z3299 120),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1083 21),(R u78 Z2374 78),Z3553,(R u21 Z1083 21)⟩,⟨Z1504,Z2610,Z3820,Z1504⟩⟩,⟨⟨(R Z375 u136 136),(R u37 Z1914 37),(R u121 Z3039 121),(R Z375 u136 136)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351,(R u79 (R u78 Z807 78) 79)⟩,⟨(R Z1205 u56 56),Z2413,Z3612,(R Z1205 u56 56)⟩,⟨(R (R Z1574 u15 15) u27 27),(R u60 Z2662 60),Z3917,(R (R Z1574 u15 15) u27 27)⟩⟩,⟨⟨Z479,(R Z1983 u167 167),Z3168,Z479⟩,⟨Z899,(R Z2272 u124 124),Z3427,Z899⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2777 u53 53) u56 56),(R u81 Z3998 81),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1788 u33 33) u36 36),(R u120 Z2907 120),Z4049⟩,⟨Z570,(R u120 (R u100 Z2056 100) 120),(R (R (R Z3236 u59 59) u64 64) u191 191),Z570⟩,⟨(R (R Z1037 u82 82) u83 83),Z2356,Z3506,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1434,(R (R Z2563 u58 58) u178 178),Z3756,Z1434⟩⟩,⟨⟨(R Z163 u36 36),(R u37 Z1879 37),(R u121 Z2937 121),Z4152⟩,⟨(R u79 Z772 79),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3306,(R u79 Z772 79)⟩,⟨(R u21 Z1131 21),Z2385,Z3560,(R u21 Z1131 21)⟩,⟨Z1515,(R (R Z2618 u59 59) u179 179),Z3825,Z1515⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1939 101),(R u57 Z3106 57),(R u1 Z414 1)⟩,⟨(R u79 Z811 79),Z2217,Z3359,(R u79 Z811 79)⟩,⟨(R u120 Z1228 120),(R u79 Z2417 79),Z3635,(R u120 Z1228 120)⟩,⟨(R u91 (R u79 Z1585 79) 91),(R u120 (R u100 Z2679 100) 120),Z3925,(R u91 (R u79 Z1585 79) 91)⟩⟩,⟨⟨(R u78 Z497 78),(R u101 Z1996 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z497 78)⟩,⟨(R Z906 u17 17),(R u37 Z2284 37),Z3443,(R Z906 u17 17)⟩,⟨(R Z1337 u89 89),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689,(R Z1337 u89 89)⟩,⟨Z1655,Z2796,(R u81 Z4014 81),Z1655⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1817 u67 67) u97 97),(R u120 Z2911 120),Z4072⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u57 Z2070 57),Z3260,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1044 21),(R u78 Z2365 78),Z3522,(R u21 Z1044 21)⟩,⟨(R u21 Z1452 21),(R (R Z2589 u82 82) u113 113),Z3773,(R u21 Z1452 21)⟩⟩,⟨⟨(R u100 Z186 100),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2978 121),(R u100 Z186 100)⟩,⟨Z795,Z2164,Z3319,Z795⟩,⟨(R u21 Z1144 21),Z2394,Z3601,(R u21 Z1144 21)⟩,⟨(R Z1525 u14 14),(R (R Z2642 u83 83) u113 113),Z3870,(R Z1525 u14 14)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z1960 37),(R u57 Z3118 57),(R u1 Z421 1)⟩,⟨(R u78 Z816 78),Z2221,Z3412,(R u78 Z816 78)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u79 Z2424 79),Z3642,(R (R Z1256 u17 17) u27 27)⟩,⟨Z1606,(R u120 Z2686 120),Z3932,Z1606⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2011,Z3206,(R (R Z509 u66 66) u73 73)⟩,⟨Z946,(R u101 Z2304 101),Z3475,Z946⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2485,Z3694,(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩,⟨Z1712,Z2824,Z4024,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1749 100),(R u120 Z2840 120),Z4033⟩,⟨(R (R Z538 u15 15) u27 27),(R u120 (R u100 Z2043 100) 120),Z3211,(R (R Z538 u15 15) u27 27)⟩,⟨Z992,Z2335,Z3495,Z992⟩,⟨(R u91 Z1422 91),Z2541,Z3746,(R u91 Z1422 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z1866 100),(R u57 Z2927 57),Z4133⟩,⟨Z614,(R u121 Z2093 121),Z3293,Z614⟩,⟨(R u21 Z1078 21),(R u78 Z2370 78),Z3548,(R u21 Z1078 21)⟩,⟨(R Z1470 u157 157),Z2600,Z3816,(R Z1470 u157 157)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1910 37),(R u121 Z3036 121),(R u79 Z335 79)⟩,⟨(R (R Z801 u14 14) u15 15),Z2169,Z3326,(R (R Z801 u14 14) u15 15)⟩,⟨Z1194,Z2409,Z3608,Z1194⟩,⟨Z1553,(R u60 Z2649 60),Z3901,Z1553⟩⟩,⟨⟨Z473,(R u37 Z1972 37),Z3158,Z473⟩,⟨Z896,(R u100 Z2260 100),Z3420,Z896⟩,⟨Z1305,Z2435,Z3651,Z1305⟩,⟨(R (R Z1627 u28 28) u160 160),Z2771,(R u81 Z3984 81),(R (R Z1627 u28 28) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1765,(R u120 Z2898 120),Z4042⟩,⟨Z565,(R u120 (R u100 Z2049 100) 120),(R (R (R Z3232 u59 59) u64 64) u191 191),Z565⟩,⟨(R (R Z1013 u28 28) u148 148),Z2346,Z3501,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u91 Z1428 91),Z2553,Z3752,(R u91 Z1428 91)⟩⟩,⟨⟨Z152,(R u100 Z1870 100),(R u121 Z2931 121),Z4141⟩,⟨(R u79 (R u78 Z648 78) 79),Z2122,Z3300,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1085 21),(R u78 Z2375 78),Z3555,(R u21 Z1085 21)⟩,⟨Z1507,Z2613,Z3821,Z1507⟩⟩,⟨⟨(R Z377 u136 136),(R u101 Z1936 101),(R u121 (R u91 Z3040 91) 121),(R Z377 u136 136)⟩,⟨(R u79 Z808 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352,(R u79 Z808 79)⟩,⟨(R Z1206 u56 56),Z2414,Z3613,(R Z1206 u56 56)⟩,⟨(R (R Z1576 u15 15) u27 27),(R u120 Z2674 120),(R u81 Z3921 81),(R (R Z1576 u15 15) u27 27)⟩⟩,⟨⟨(R Z480 u14 14),(R u101 Z1985 101),Z3178,(R Z480 u14 14)⟩,⟨Z901,Z2276,Z3428,Z901⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2457 u44 44) u176 176),Z3666,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2790 120),(R u81 Z4000 81),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z1796 100),(R u120 Z2908 120),Z4068⟩,⟨Z576,(R u120 Z2057 120),(R (R Z3237 u59 59) u191 191),Z576⟩,⟨(R (R Z1038 u82 82) u83 83),Z2358,Z3517,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1437,(R (R Z2565 u58 58) u178 178),Z3757,Z1437⟩⟩,⟨⟨(R Z164 u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2940 121),Z4153⟩,⟨(R u79 Z775 79),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3310 120),(R u79 Z775 79)⟩,⟨(R u21 Z1133 21),Z2387,Z3561,(R u21 Z1133 21)⟩,⟨Z1518,(R (R Z2619 u59 59) u179 179),Z3854,Z1518⟩⟩,⟨⟨(R u1 Z415 1),Z1957,(R u57 Z3111 57),(R u1 Z415 1)⟩,⟨(R u79 Z812 79),Z2218,Z3372,(R u79 Z812 79)⟩,⟨(R u57 Z1242 57),(R u79 Z2418 79),Z3637,(R u57 Z1242 57)⟩,⟨(R u91 Z1586 91),(R u120 Z2680 120),Z3929,(R u91 Z1586 91)⟩⟩,⟨⟨(R u78 Z498 78),(R u101 Z1998 101),(R (R Z3183 u58 58) u190 190),(R u78 Z498 78)⟩,⟨(R Z908 u17 17),(R u37 Z2287 37),Z3449,(R Z908 u17 17)⟩,⟨(R (R Z1338 u82 82) u89 89),Z2482,Z3690,(R (R Z1338 u82 82) u89 89)⟩,⟨Z1656,(R (R Z2804 u86 86) u117 117),(R u81 Z4016 81),Z1656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u100 Z1845 100),(R u57 Z2923 57),Z4077⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u57 Z2074 57),Z3261,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1046 21),Z2366,Z3524,(R u21 Z1046 21)⟩,⟨(R u21 Z1456 21),(R (R Z2590 u82 82) u113 113),Z3810,(R u21 Z1456 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1905,(R u121 Z2979 121),(R u100 Z187 100)⟩,⟨Z796,Z2165,Z3321,Z796⟩,⟨Z1182,Z2399,Z3602,Z1182⟩,⟨(R u78 Z1538 78),(R (R Z2644 u83 83) u113 113),Z3871,(R u78 Z1538 78)⟩⟩,⟨⟨Z459,(R u37 Z1961 37),(R Z3129 u53 53),Z459⟩,⟨(R u78 Z818 78),Z2250,Z3413,(R u78 Z818 78)⟩,⟨Z1288,Z2425,Z3644,Z1288⟩,⟨Z1608,(R u100 Z2689 100),Z3933,Z1608⟩⟩,⟨⟨Z512,Z2020,Z3207,Z512⟩,⟨(R (R Z957 u17 17) u27 27),Z2325,Z3488,(R (R Z957 u17 17) u27 27)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z2486,Z3697,(R u91 (R Z1390 u89 89) 91)⟩,⟨Z1729,(R (R Z2829 u53 53) u56 56),Z4025,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u100 Z1750 100),(R (R Z2858 u87 87) u117 117),Z4035⟩,⟨(R u91 (R u79 Z544 79) 91),(R u100 Z2044 100),Z3225,(R u91 (R u79 Z544 79) 91)⟩,⟨Z995,Z2340,Z3496,Z995⟩,⟨(R u91 Z1423 91),Z2547,Z3747,(R u91 Z1423 91)⟩⟩,⟨⟨(R Z113 u131 131),(R u100 Z1867 100),(R u57 Z2928 57),Z4134⟩,⟨Z616,(R u121 Z2096 121),Z3294,Z616⟩,⟨(R u21 Z1080 21),(R u78 Z2371 78),Z3550,(R u21 Z1080 21)⟩,⟨Z1500,Z2606,Z3817,Z1500⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u37 Z1911 37),(R u121 Z3037 121),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R u79 (R u78 Z804 78) 79),Z2170,Z3327,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1196,Z2411,Z3609,Z1196⟩,⟨Z1557,Z2651,Z3903,Z1557⟩⟩,⟨⟨Z474,(R u37 Z1973 37),Z3166,Z474⟩,⟨Z897,(R u100 Z2264 100),Z3424,Z897⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2437,Z3661,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2774 u53 53) u56 56),(R u81 Z3988 81),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1782,(R u120 Z2899 120),Z4043⟩,⟨Z566,(R u120 (R u100 Z2054 100) 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z566⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2353 u14 14),Z3503,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1431,Z2560,Z3754,Z1431⟩⟩,⟨⟨Z155,(R u37 Z1873 37),(R u121 Z2933 121),Z4146⟩,⟨(R u78 Z705 78),Z2124,(R u120 Z3304 120),(R u78 Z705 78)⟩,⟨(R Z1102 u150 150),Z2382,Z3557,(R Z1102 u150 150)⟩,⟨Z1511,(R (R Z2615 u59 59) u179 179),Z3823,Z1511⟩⟩,⟨⟨Z404,(R u101 Z1937 101),(R u121 (R u91 Z3041 91) 121),Z404⟩,⟨(R u79 Z809 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353,(R u79 Z809 79)⟩,⟨(R u120 Z1226 120),(R u79 Z2415 79),Z3632,(R u120 Z1226 120)⟩,⟨(R (R Z1578 u15 15) u27 27),(R u100 Z2676 100),Z3922,(R (R Z1578 u15 15) u27 27)⟩⟩,⟨⟨(R Z481 u14 14),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z481 u14 14)⟩,⟨Z903,(R u37 Z2278 37),Z3430,Z903⟩,⟨(R (R Z1335 u82 82) u89 89),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668,(R (R Z1335 u82 82) u89 89)⟩,⟨Z1643,(R u120 Z2791 120),(R u81 Z4002 81),Z1643⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u100 Z1797 100),(R u120 Z2909 120),Z4070⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2064,Z3258,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1039 u82 82) u83 83),(R u78 Z2359 78),Z3519,(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1446 u124 124),(R (R Z2567 u58 58) u178 178),Z3765,(R Z1446 u124 124)⟩⟩,⟨⟨Z184,(R u101 Z1889 101),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z4167⟩,⟨Z777,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317,Z777⟩,⟨(R u21 Z1140 21),Z2388,Z3598,(R u21 Z1140 21)⟩,⟨(R Z1521 u14 14),(R (R Z2620 u59 59) u179 179),Z3866,(R Z1521 u14 14)⟩⟩,⟨⟨(R u1 Z417 1),Z1958,(R u57 Z3112 57),(R u1 Z417 1)⟩,⟨(R u79 Z813 79),Z2219,Z3376,(R u79 Z813 79)⟩,⟨(R u57 Z1245 57),Z2420,Z3639,(R u57 Z1245 57)⟩,⟨(R u79 Z1589 79),(R u100 Z2683 100),Z3930,(R u79 Z1589 79)⟩⟩,⟨⟨Z501,(R u101 Z2000 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z501⟩,⟨Z942,(R u37 Z2290 37),Z3471,Z942⟩,⟨(R (R Z1339 u82 82) u89 89),Z2483,Z3691,(R (R Z1339 u82 82) u89 89)⟩,⟨Z1657,Z2806,Z4017,Z1657⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u100 Z1847 100),(R u57 Z2924 57),Z4078⟩,⟨Z607,(R u57 Z2076 57),Z3262,Z607⟩,⟨(R u21 Z1050 21),Z2367,Z3525,(R u21 Z1050 21)⟩,⟨(R u21 Z1458 21),(R (R Z2591 u82 82) u113 113),Z3811,(R u21 Z1458 21)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u37 Z1906 37),(R u121 Z2980 121),(R (R Z188 u66 66) u67 67)⟩,⟨Z797,Z2166,Z3322,Z797⟩,⟨Z1187,(R Z2404 u15 15),Z3603,Z1187⟩,⟨Z1539,(R Z2645 u83 83),Z3872,Z1539⟩⟩,⟨⟨Z462,(R u37 Z1969 37),(R u121 Z3132 121),Z462⟩,⟨(R u78 Z819 78),(R u100 Z2251 100),Z3415,(R u78 Z819 78)⟩,⟨Z1293,(R u79 Z2426 79),Z3645,Z1293⟩,⟨Z1609,(R u120 (R u100 Z2692 100) 120),Z3938,Z1609⟩⟩,⟨⟨Z516,Z2026,Z3208,Z516⟩,⟨(R (R Z962 u17 17) u27 27),Z2329,Z3489,(R (R Z962 u17 17) u27 27)⟩,⟨(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2487,Z3742,(R u91 (R (R Z1391 u83 83) u89 89) 91)⟩,⟨Z1732,(R (R Z2830 u53 53) u56 56),Z4026,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u100 Z1752 100),(R u120 Z2896 120),Z4039⟩,⟨(R u91 Z548 91),(R u120 Z2045 120),Z3227,(R u91 Z548 91)⟩,⟨Z1001,Z2341,Z3498,Z1001⟩,⟨(R u91 Z1425 91),Z2548,Z3749,(R u91 Z1425 91)⟩⟩,⟨⟨Z141,(R u100 Z1868 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4139⟩,⟨Z617,(R u121 Z2102 121),(R u120 Z3298 120),Z617⟩,⟨(R u21 Z1081 21),Z2372,Z3551,(R u21 Z1081 21)⟩,⟨Z1501,Z2607,Z3818,Z1501⟩⟩,⟨⟨Z369,(R u37 Z1913 37),(R u121 (R u91 Z3038 91) 121),Z369⟩,⟨(R u79 (R u78 Z806 78) 79),Z2188,Z3328,(R u79 (R u78 Z806 78) 79)⟩,⟨Z1199,(R u79 Z2412 79),Z3610,Z1199⟩,⟨Z1562,(R u60 Z2656 60),Z3916,Z1562⟩⟩,⟨⟨Z475,(R u37 Z1974 37),Z3167,Z475⟩,⟨Z898,(R u100 Z2267 100),Z3425,Z898⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2439,Z3663,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2776 u53 53) u56 56),(R u81 Z3996 81),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1785,(R u120 Z2906 120),Z4048⟩,⟨Z567,(R u100 Z2055 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z567⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2354 u14 14),Z3505,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1432,(R (R Z2562 u58 58) u178 178),Z3755,Z1432⟩⟩,⟨⟨Z158,(R u37 Z1875 37),(R u121 Z2935 121),Z4147⟩,⟨(R u78 Z723 78),Z2135,(R u120 Z3305 120),(R u78 Z723 78)⟩,⟨(R u21 Z1130 21),Z2383,Z3559,(R u21 Z1130 21)⟩,⟨Z1513,(R (R Z2616 u59 59) u179 179),Z3824,Z1513⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1938 101),Z3105,(R u1 Z408 1)⟩,⟨(R u79 Z810 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3357,(R u79 Z810 79)⟩,⟨(R u120 Z1227 120),Z2416,Z3633,(R u120 Z1227 120)⟩,⟨(R (R Z1579 u15 15) u27 27),Z2677,Z3923,(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R Z484 u14 14),(R u101 Z1995 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z484 u14 14)⟩,⟨(R Z904 u17 17),(R u37 Z2281 37),Z3441,(R Z904 u17 17)⟩,⟨(R (R Z1336 u82 82) u89 89),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670,(R (R Z1336 u82 82) u89 89)⟩,⟨Z1653,(R u120 Z2793 120),(R u81 Z4004 81),Z1653⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u100 Z1799 100),(R u120 Z2910 120),Z4071⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u57 Z2067 57),Z3259,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z1041 u82 82),(R u78 Z2362 78),Z3521,(R Z1041 u82 82)⟩,⟨(R u21 Z1449 21),(R Z2588 u113 113),Z3769,(R u21 Z1449 21)⟩⟩,⟨⟨(R u100 Z185 100),(R u101 Z1895 101),(R u121 Z2977 121),(R u100 Z185 100)⟩,⟨Z794,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318,Z794⟩,⟨(R u21 Z1142 21),Z2390,Z3599,(R u21 Z1142 21)⟩,⟨(R Z1524 u14 14),(R Z2641 u113 113),Z3868,(R Z1524 u14 14)⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1959 37),(R u57 Z3117 57),(R u1 Z420 1)⟩,⟨(R u78 Z815 78),Z2220,Z3378,(R u78 Z815 78)⟩,⟨(R u57 Z1254 57),(R u79 Z2421 79),Z3641,(R u57 Z1254 57)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u120 (R u100 Z2685 100) 120),Z3931,(R u91 (R u79 Z1598 79) 91)⟩⟩,⟨⟨(R u78 Z504 78),Z2009,Z3205,(R u78 Z504 78)⟩,⟨Z943,(R Z2299 u173 173),Z3473,Z943⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2484,Z3692,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨Z1658,Z2823,Z4019,Z1658⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u100 Z1862 100),(R u57 Z2925 57),Z4122⟩,⟨Z612,(R u57 Z2080 57),Z3263,Z612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2368 78),Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1462 21),(R (R Z2592 u82 82) u113 113),Z3813,(R u21 Z1462 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u37 Z1907 37),(R u121 Z2981 121),(R (R Z272 u5 5) u14 14)⟩,⟨(R (R Z799 u14 14) u15 15),Z2167,Z3323,(R (R Z799 u14 14) u15 15)⟩,⟨Z1188,(R Z2406 u15 15),Z3604,Z1188⟩,⟨(R u78 Z1542 78),(R (R Z2646 u83 83) u113 113),Z3895,(R u78 Z1542 78)⟩⟩,⟨⟨Z463,(R u37 Z1970 37),(R u121 Z3137 121),Z463⟩,⟨Z822,(R u100 Z2254 100),Z3417,Z822⟩,⟨Z1294,(R u79 Z2427 79),Z3647,Z1294⟩,⟨Z1614,Z2753,Z3939,Z1614⟩⟩,⟨⟨Z521,(R (R Z2034 u36 36) u56 56),Z3209,Z521⟩,⟨Z989,Z2330,Z3491,Z989⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),(R u57 Z2490 57),Z3743,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u120 Z2837 120),Z4027,(R (R Z1734 u33 33) u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
