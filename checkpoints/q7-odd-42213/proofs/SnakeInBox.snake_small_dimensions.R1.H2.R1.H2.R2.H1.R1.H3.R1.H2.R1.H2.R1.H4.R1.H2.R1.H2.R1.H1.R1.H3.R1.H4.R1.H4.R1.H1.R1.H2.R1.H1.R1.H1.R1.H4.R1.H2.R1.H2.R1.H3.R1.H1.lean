import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211583) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 1679555) (lf 7047274597)) (node (node (lf 11342585993) (lf 15301640227) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 132506252353741) (lf 110620845065368920025317422)) (node (node (lf 14295408773) (lf 17047249022) (lf 14295408773) (lf 14295408773)) (lf 531458844581576726) (lf 14564384981) (lf 958565)) (node (lf 303139) (lf 17248526513) (lf 17114587355) (lf 141304358887615))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 7315628109) (lf 7584161833)) (node (node (lf 13892722831) (lf 11275165736) (lf 13892722831) (lf 13892722831)) (lf 16174686383) (lf 14430150867) (lf 1974385)) (node (node (lf 14429642887) (lf 16913186902) (lf 14429642887) (lf 14429642887)) (lf 8254906427) (lf 14832853147) (lf 974903)) (node (lf 95119098552453) (lf 1613893) (lf 9445746397716005191888) (lf 141304224686305))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 7449747535) (lf 1941739)) (node (node (lf 936845489248256136) (lf 16912908340) (lf 936845489248256136) (lf 936845489248256136)) (lf 3959873587) (lf 121510599237781) (lf 974965)) (node (node (lf 14496727176) (lf 15772467302) (lf 14496727176) (lf 14496727176)) (lf 12685107381) (lf 139103053766869) (lf 8255135803)) (node (lf 56628003282983) (lf 1026937276495052932) (lf 4280131071041755430948) (lf 3326217))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 16040714383) (lf 132507057627309)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 522450545680875540) (lf 531476438915366934) (lf 2056437)) (node (lf 6241624097) (lf 12819292335) (lf 69825364451415) (lf 9445872513900345000124)) (node (lf 127005875364007) (lf 1035941177349128326) (lf 4353927054535982596134) (lf 3326245)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 1794255) (lf 7584161895)) (node (node (lf 95117487743109) (lf 16107044899) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 1080987069898670284) (lf 132507192058063)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 1794139) (lf 7852564533)) (node (lf 1351717) (lf 140750240579760) (lf 17114587343) (lf 9445881521099734106334))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 15906513101) (lf 128108608659625)) (node (node (lf 13892968591) (lf 139649252048936) (lf 13892968591) (lf 13892968591)) (lf 132503030833321) (lf 14430134419) (lf 4169459615997977296944)) (node (node (lf 118209782145171) (lf 15033262176) (lf 118209782145171) (lf 118209782145171)) (lf 12685107379) (lf 16846119067) (lf 7986798679)) (node (lf 125905424130181) (lf 6778691653) (lf 1153045214564909264) (lf 1157564759124345056))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 7449862223) (lf 1941613)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 8117540287063797563540) (lf 958515)) (node (node (lf 12550627475) (lf 16107044971) (lf 12550627475) (lf 12550627475)) (lf 16980091061) (lf 139103053717709) (lf 16980598971)) (node (lf 30239724199943) (lf 5302181895) (lf 130307766132901) (lf 3211543))) (node (node (node (lf 22541129293831) (lf 15771762704) (lf 22541129293831) (lf 22541129293831)) (lf 3154436111) (lf 7583965263) (lf 9298240007368016167084)) (node (node (lf 3556941843) (lf 15301640259) (lf 3556941843) (lf 3556941843)) (lf 134702322458773) (lf 119311441748167) (lf 2056439)) (node (lf 414364153214615564) (lf 17114325167) (lf 12913288357382577635406) (lf 2089087)) (node (lf 1035923583082487942) (lf 57179973926980) (lf 135805324288167) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 7047274537)) (node (node (lf 112161729937549) (lf 100066832859176) (lf 112161729937549) (lf 112161729937549)) (lf 62125695672361) (lf 1080987069898653840) (lf 132507191861423)) (node (node (lf 1252047976952643590) (lf 16913170516) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1107989974220062870) (lf 6376087635) (lf 16980549813)) (node (lf 55528894308389) (lf 565315) (lf 53332690051105) (lf 9445881518900173848766))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 13758931085) (lf 128108541542568)) (node (node (lf 2951623176328392572936) (lf 116560312827956) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16174686377) (lf 51132995510293) (lf 141303419363561)) (node (node (lf 118209782145159) (lf 139653010145376) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 6510321755) (lf 17114783959)) (node (lf 125906229436549) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3227907))) (node (node (node (lf 4764917767) (lf 3342715) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 14966989007) (lf 13429734148749317144652)) (node (node (lf 3025491222364862709779) (lf 126456051843126) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 837769598330101906) (lf 9003002018649834291348) (lf 1007715)) (node (node (lf 2214813717) (lf 17046683755) (lf 2214813717) (lf 2214813717)) (lf 1564735) (lf 1135028616763703500) (lf 139105067180221)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 8707908163813707907236) (lf 3244315))) (node (node (node (lf 2751537157) (lf 11274616867) (lf 2751537157) (lf 2751537157)) (lf 4058562945784431820814) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 5704425477) (lf 1925187) (lf 5704425477) (lf 5704425477)) (lf 1098977826827436180) (lf 135804653068487) (lf 2056419)) (node (lf 104463940632718) (lf 17114325179) (lf 123710025162959) (lf 69826975227999)) (node (lf 22542605918217) (lf 57179973910536) (lf 9076870068535266394310) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 7315529805) (lf 860261)) (node (node (lf 9731956871) (lf 117659019165736) (lf 9731956871) (lf 9731956871)) (lf 11879702697) (lf 5704933395) (lf 140203773255855)) (node (node (lf 1237127) (lf 126458199326806) (lf 1237127) (lf 1237127)) (lf 4094124083) (lf 4501428942933745877018) (lf 2023543)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 53332622934048) (lf 17249067261))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 8707854109071898083468) (lf 893035)) (node (node (lf 114910844559497) (lf 126455917625396) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 522468140014665748) (lf 8892402629997261095088)) (node (node (lf 118757323341960) (lf 131956697071716) (lf 118757323341960) (lf 118757323341960)) (lf 1548349) (lf 6510321741) (lf 16577650871)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 59930162520101) (lf 3326211))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 16040714439) (lf 132507057823949)) (node (node (lf 14161191059) (lf 16912924726) (lf 14161191059) (lf 14161191059)) (lf 522450545680990244) (lf 47834326425623) (lf 811059)) (node (node (lf 4093911061) (lf 17047715966) (lf 4093911061) (lf 4093911061)) (lf 1432213954964701230) (lf 69825498701915) (lf 141304224522429)) (node (lf 127005338443943) (lf 118211393151111) (lf 1892455) (lf 3178789))) (node (node (node (lf 11342520455) (lf 1597475) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 12147925139) (lf 16107724912) (lf 12147925139) (lf 12147925139)) (lf 30239992635415) (lf 9076770979996205891734) (lf 1859763)) (node (lf 122058542596238) (lf 17114325167) (lf 15101321423) (lf 572024230804963390)) (node (lf 468396903785332744) (lf 647235) (lf 9076870068535266164902) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (lf 97318121824393) (lf 1794253) (lf 7047274597)) (node (node (lf 756683911430455428) (lf 15435874339) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 123709085556881) (lf 110621361578709332567638062)) (node (node (lf 14295670933) (lf 117661971955796) (lf 14295670933) (lf 14295670933)) (lf 531454995955236886) (lf 15101272279) (lf 958549)) (node (lf 319523) (lf 12752224432) (lf 140202699579599) (lf 141304358756543))) (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 3984911095072614285324) (lf 7584161833)) (node (node (lf 113811198713999) (lf 15771959336) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 14698586323) (lf 62129856946257)) (node (node (lf 14429905047) (lf 139652339056726) (lf 14429905047) (lf 14429905047)) (lf 8254873627) (lf 16846151899) (lf 8523800679)) (node (lf 125905692598437) (lf 5704884293) (lf 1013431976714764496) (lf 17249050865))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 6375989319) (lf 1958123)) (node (node (lf 936845489248239752) (lf 139650057355316) (lf 936845489248239752) (lf 936845489248239752)) (lf 3691405331) (lf 119311307415701) (lf 1007733)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 16980091067) (lf 123709890928845) (lf 13946306040904549089338)) (node (lf 30239321546759) (lf 1630279) (lf 4280113054993776934948) (lf 3178765))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 8781650092566125265038) (lf 139104127590605)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 531472590289027094) (lf 2007267)) (node (lf 4093812749) (lf 1564855) (lf 69825364418639) (lf 9445872513899808129212)) (node (lf 127005338427527) (lf 5436399685) (lf 4353900032388126785574) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (lf 128104447385737) (lf 1925327) (lf 62129454243881)) (node (node (lf 112711552868493) (lf 2064419) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 1008921229322190992) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 14227955796) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161190) (lf 6376104027) (lf 7852433461)) (node (lf 29140078370853) (lf 17181425840) (lf 9371954918371161194702) (lf 9445881521099734106302))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 14027432077) (lf 132506789404841)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 8043744303020015894674) (lf 508967238012370992)) (node (node (lf 12282159239) (lf 15772418144) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 9224371956933029675162) (lf 7986798647)) (node (lf 99517413499013) (lf 5704818693) (lf 1153045214430691536) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 7449731087) (lf 62129722662989)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 9003002018649834406036) (lf 1007735)) (node (node (lf 14698111123) (lf 16108052592) (lf 14698111123) (lf 14698111123)) (lf 16980091053) (lf 1008927827197329612) (lf 17114816731)) (node (lf 56628540203047) (lf 6912925767) (lf 130307497435301) (lf 3227927))) (node (node (node (lf 1140924423) (lf 131951059927056) (lf 1140924423) (lf 1140924423)) (lf 7449468967) (lf 62128917192783) (lf 8855504637150434525356)) (node (node (lf 5704425491) (lf 15302418532) (lf 5704425491) (lf 5704425491)) (lf 846776247694688404) (lf 122610110881991) (lf 2023651)) (node (lf 414364152811913228) (lf 2089151) (lf 123710025195735) (lf 69827243663455)) (node (lf 1035927981531652230) (lf 43985163288584) (lf 128108608413863) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1679437) (lf 7584161893)) (node (node (lf 112161729912964) (lf 11274838056) (lf 112161729912964) (lf 112161729912964)) (lf 62125695639569) (lf 1728595) (lf 140203773452495)) (node (node (lf 1237139) (lf 139652204838996) (lf 1237139) (lf 1237139)) (lf 9076653868811560468630) (lf 8255168603) (lf 16443547861)) (node (lf 55528088969221) (lf 581699) (lf 53332689952801) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 128655344124076) (lf 15906611405) (lf 131957033582760)) (node (node (lf 2951695233922430500872) (lf 117659824472116) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030800529) (lf 522468140014780484) (lf 141303419314353)) (node (node (lf 14563860617) (lf 126459138850916) (lf 14563860617) (lf 14563860617)) (lf 12550824091) (lf 6241869909) (lf 17114783927)) (node (lf 810742502202318980) (lf 97926681115943859833552900) (lf 15504023779) (lf 3252619))) (node (node (node (lf 4765048839) (lf 9663963152) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 16040730831) (lf 13429734148749316948012)) (node (node (lf 10134659219) (lf 12214689846) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 1761367) (lf 1007699)) (node (node (lf 4093911067) (lf 17047576702) (lf 4093911067) (lf 4093911067)) (lf 69823216705591) (lf 1135030266232471756) (lf 141304224719037)) (node (lf 88859811120685952352403462) (lf 56630687883271) (lf 9003056068993060733092) (lf 3277083))) (node (node (node (lf 2751602697) (lf 12080021539) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 7584096337) (lf 62129856897103)) (node (node (lf 5704687637) (lf 1597547) (lf 5704687637) (lf 5704687637)) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 2056403)) (node (lf 122056126677134) (lf 12819292335) (lf 140202833862871) (lf 69826438225983)) (node (lf 26940786663433) (lf 647245) (lf 9076870068535266394278) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (lf 385069) (lf 6241755205) (lf 7047258153)) (node (node (lf 96216999387271) (lf 123156577386536) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 6107619411) (lf 8855513644349823500462)) (node (node (lf 1499287) (lf 14362173526) (lf 1499287) (lf 1499287)) (lf 8254890043) (lf 14967087323) (lf 1040503)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 53332622835744) (lf 141304358904033))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 1695823) (lf 909419)) (node (node (lf 792713258540826760) (lf 12080472116) (lf 792713258540826760) (lf 792713258540826760)) (lf 3691421747) (lf 119311307530389) (lf 9445818464107209818288)) (node (node (lf 14496743572) (lf 16913301604) (lf 14496743572) (lf 14496743572)) (lf 4094124085) (lf 6241820749) (lf 2056315)) (node (lf 1368103) (lf 125908377182341) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 13893165199) (lf 132507057823917)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 522450545680990228) (lf 52232641372183) (lf 679987)) (node (lf 6241394709) (lf 12819325111) (lf 53332690001999) (lf 139104127525053)) (node (lf 100616656707719) (lf 127007486173319) (lf 56631493189671) (lf 3195173))) (node (node (node (lf 9731907717) (lf 14227767331) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 14295408787) (lf 2064451) (lf 14295408787) (lf 14295408787)) (lf 34638307581975) (lf 9076798002144061472918) (lf 1728691)) (node (lf 999903581216882830) (lf 12819341489) (lf 17114603743) (lf 572024230268092478)) (node (lf 468400752277372936) (lf 876635) (lf 9076870067985174806694) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 548869) (lf 548869)) (lf 128104984289447) (lf 1925325) (lf 57731273498665)) (node (node (lf 1155085) (lf 876579) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 132505178579089) (lf 110621361574202983892762670)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 531458844581478422) (lf 15101272277) (lf 958517)) (node (lf 417827) (lf 140750240579760) (lf 14967038159) (lf 140204578824383))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 14027432133) (lf 860201)) (node (node (lf 11745222791) (lf 131952670539816) (lf 11745222791) (lf 11745222791)) (lf 11879686313) (lf 14295916691) (lf 508967238281003088)) (node (node (lf 12282159251) (lf 125359358771296) (lf 12282159251) (lf 12282159251)) (lf 4501284810151336230938) (lf 14967070875) (lf 8523800663)) (node (lf 99517145063557) (lf 6778626117) (lf 1153045214564942040) (lf 17249050849))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 7449731143) (lf 1925347)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 121510330671253) (lf 958563)) (node (node (lf 3959644179) (lf 16913317990) (lf 3959644179) (lf 3959644179)) (lf 139100906021045) (lf 139103322218709) (lf 17114833147)) (node (lf 56628540153895) (lf 5839118407) (lf 4280131071041755185188) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 1712209) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 531476438915268630) (lf 2007251)) (node (lf 6241624085) (lf 17114325175) (lf 12913153249393756520526) (lf 9335178535360133824700)) (node (lf 127005875298439) (lf 4765294601) (lf 4353927054535982366758) (lf 3227943)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (lf 128104984289417) (lf 1794243) (lf 860263)) (node (node (lf 94567664820356) (lf 17046683683) (lf 94567664820356) (lf 94567664820356)) (lf 62125695688745) (lf 1080978823360118928) (lf 140203907735759)) (node (node (lf 47832446984199) (lf 15772319828) (lf 47832446984199) (lf 47832446984199)) (lf 1107989974220161174) (lf 6241869907) (lf 16980549861)) (node (lf 55528357437477) (lf 17181409456) (lf 1843297) (lf 9445881521099733975230))) (node (node (node (lf 2508919334607006007301) (lf 3228003) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532079) (lf 14832738501) (lf 132506789388457)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 1744981) (lf 508966138500743216)) (node (node (lf 14429642887) (lf 131956428636256) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 1810525) (lf 7986667575)) (node (lf 125906229502117) (lf 6778560517) (lf 1859683) (lf 3187075))) (node (node (node (lf 4764852231) (lf 3277179) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 4058707078566841466894) (lf 62129722662957)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 9002984002601856041108) (lf 974931)) (node (node (lf 14698373275) (lf 2064491) (lf 14698373275) (lf 14698373275)) (lf 139100905971885) (lf 1135030266232520916) (lf 17114816699)) (node (lf 56628540137479) (lf 5839052807) (lf 9003074085041039229124) (lf 3277079))) (node (node (node (lf 2751537159) (lf 16912613392) (lf 2751537159) (lf 2751537159)) (lf 4228243471) (lf 6510223437) (lf 9298240007368015970476)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 1098981675319574692) (lf 135804653084887) (lf 2023635)) (node (lf 14966513807) (lf 12819325111) (lf 140202833862875) (lf 69827243663423)) (node (lf 1384489) (lf 57179302821896) (lf 131407143526599) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (lf 1044928033423917192) (lf 5436448837) (lf 7584161893)) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (lf 11215841098488869093392) (lf 5839167571) (lf 140203773452463)) (node (node (lf 12282159251) (lf 123159664394326) (lf 12282159251) (lf 12282159251)) (lf 1531963) (lf 6376087579) (lf 16443547829)) (node (lf 55528894341157) (lf 680003) (lf 53332555735073) (lf 141304359002353))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 14832738445) (lf 131957033566376)) (node (node (lf 2951695242168969052168) (lf 123157382692916) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16174686353) (lf 522468140014780436) (lf 9445818464107210014928)) (node (node (lf 14563844233) (lf 15301697636) (lf 14563844233) (lf 14563844233)) (lf 16845856923) (lf 53332555767885) (lf 16577781975)) (node (lf 1026915284316102788) (lf 125908377247941) (lf 1053968771944571074) (lf 3260675))) (node (node (node (lf 10134560903) (lf 92368640737296) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 14027448463) (lf 13429720636300764741676)) (node (node (lf 10403094675) (lf 15772074038) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 52232641470535) (lf 1007667)) (node (node (lf 4093861909) (lf 16913399920) (lf 4093861909) (lf 4093861909)) (lf 69823216672815) (lf 1826911) (lf 141304224653533)) (node (lf 100617059377319) (lf 98531217821735768159698950) (lf 9003074083391570215076) (lf 3211553))) (node (node (node (lf 9740061023700435124228) (lf 12214255651) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 6510223377) (lf 62129856897071)) (node (node (lf 46732801122309) (lf 1925315) (lf 46732801122309) (lf 46732801122309)) (lf 1098981675319459988) (lf 8191327264458147414166) (lf 2056371)) (node (lf 122058542629014) (lf 140200551833775) (lf 15101321431) (lf 572024230805094494)) (node (lf 26940786647049) (lf 630851) (lf 8781695141208057757862) (lf 3309867)))) (node (node (node (node (lf 106662426886276) (lf 3260747) (lf 106662426886276) (lf 106662426886276)) (lf 483373) (lf 7315497029) (lf 7047258153)) (node (node (lf 113809185431687) (lf 125355600674856) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 1761431) (lf 15772336214) (lf 1761431) (lf 1761431)) (lf 4228341811) (lf 14832853203) (lf 974951)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 53332488618016) (lf 17249067249))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 5436465223) (lf 876643)) (node (node (lf 936828446616682632) (lf 15772057652) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959857203) (lf 117112149942421) (lf 9445818464106941382832)) (node (node (lf 118757323341960) (lf 139653278580836) (lf 118757323341960) (lf 118757323341960)) (lf 4094074925) (lf 123709890978005) (lf 8523833435)) (node (lf 30239724216359) (lf 954875284410613892) (lf 59930162274341) (lf 3211529))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 16040845519) (lf 139104396091597)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (lf 522446697188851732) (lf 531476438915366982) (lf 4501537042519412064306)) (node (lf 4093911053) (lf 1564859) (lf 69825498701911) (lf 9445872513900345131228)) (node (lf 127005875314855) (lf 127008023044231) (lf 61029808136231) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 123709085573265) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 2064579) (lf 117110136283283) (lf 117110136283283)) (lf 279253416822489110) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (lf 6509830161) (lf 17248542909) (lf 140202699612375) (lf 572022031244836926)) (node (lf 468400752277356552) (lf 12175328519692063703106) (lf 1908841) (lf 3309875))))) (node (node (node (node (node (lf 155655) (lf 3326271) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 1695939) (lf 7584161895)) (node (node (lf 9887797121270329483268) (lf 1925155) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715618958) (lf 132506252353681) (lf 140203907735783)) (node (node (lf 954862087049461892) (lf 125358553464916) (lf 954862087049461892) (lf 954862087049461892)) (lf 100617327796375) (lf 123159866687700) (lf 7852564565)) (node (lf 811043) (lf 17181425852) (lf 17114587351) (lf 140203773386943))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 14832771277) (lf 132506789404901)) (node (node (lf 13892706439) (lf 16912810024) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 14698602707) (lf 508967238281003056)) (node (node (lf 14429642899) (lf 126458870415456) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 14698569883) (lf 8523800631)) (node (lf 125906229469349) (lf 5167947781) (lf 1153045214564942032) (lf 17248952545))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 7315234829) (lf 5302181903) (lf 2056427)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 9003002018649834406084) (lf 958547)) (node (node (lf 1270064576834265106) (lf 139653412798566) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12685058221) (lf 139103322218701) (lf 16980599003)) (node (lf 56627600613383) (lf 6912860231) (lf 130307497681061) (lf 3178773))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 6510223439) (lf 130307497500845)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 122610110882003) (lf 2007219)) (node (lf 270233571573268492) (lf 1564847) (lf 12913288357932669026382) (lf 9445872510601273245884)) (node (lf 819750800968704134) (lf 5436383241) (lf 131407277777063) (lf 3260711)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 1925339) (lf 7047274537)) (node (node (lf 112159850864772) (lf 98967321215016) (lf 112159850864772) (lf 112159850864772)) (lf 26941055115281) (lf 1080987069898670224) (lf 140203907735727)) (node (node (lf 1252030384766599174) (lf 131955623329876) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1107986125593821334) (lf 8255152219) (lf 16980549845)) (node (lf 29139809902597) (lf 1597507) (lf 53332690051153) (lf 9445881521099197104318))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 15906480325) (lf 131957033582820)) (node (node (lf 26940249612297) (lf 13087703092) (lf 26940249612297) (lf 26940249612297)) (lf 11879653521) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 14429905047) (lf 16913268832) (lf 14429905047) (lf 14429905047)) (lf 12819325083) (lf 53332555817045) (lf 17114783975)) (node (lf 125905692565637) (lf 55531042086981) (lf 6913040483) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3309947) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 14027448519) (lf 62129722466349)) (node (node (lf 5570224147) (lf 125356540198966) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 9003002017000365523092) (lf 974899)) (node (node (lf 119859250946194) (lf 2064619) (lf 119859250946194) (lf 119859250946194)) (lf 1135011022429913260) (lf 1135030266232520908) (lf 16846119099)) (node (lf 88858040197222780681601030) (lf 6912794631) (lf 9003074085041039229092) (lf 3326231))) (node (node (node (lf 1140924421) (lf 139647641436176) (lf 1140924421) (lf 1140924421)) (lf 7449600047) (lf 7583965261) (lf 1957999)) (node (node (lf 3556941829) (lf 15436636262) (lf 3556941829) (lf 3556941829)) (lf 1098981675319574676) (lf 122610110881943) (lf 2023603)) (node (lf 14966841495) (lf 140200551866551) (lf 15101321435) (lf 69827243532351)) (node (lf 26940786663461) (lf 57179973926920) (lf 131407143297191) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 6241787981) (lf 62129454227497)) (node (node (lf 1216014783430647814) (lf 116559507521576) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11216124826914795126800) (lf 6107603027) (lf 131407143362735)) (node (node (lf 14429642899) (lf 125358687682646) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 8255135771) (lf 16443416757)) (node (lf 55528894275589) (lf 811075) (lf 53332622934096) (lf 141304359002337))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 15906480269) (lf 1925227)) (node (node (lf 97316511015049) (lf 125356405981236) (lf 97316511015049) (lf 97316511015049)) (lf 8855234388183685070992) (lf 522464291522641940) (lf 9445818464107210014896)) (node (node (lf 10067542152) (lf 15772450916) (lf 10067542152) (lf 10067542152)) (lf 9224227824150620029082) (lf 6510321749) (lf 16577781943)) (node (lf 1026919682362613892) (lf 117111747289221) (lf 1876069) (lf 3293443))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 14966972615) (lf 139104396091621)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 270245118056103956) (lf 52232641470487) (lf 811091)) (node (node (lf 6241624091) (lf 139654083887216) (lf 6241624091) (lf 6241624091)) (lf 1432179320012849198) (lf 53332690034775) (lf 141304224653501)) (node (lf 96218610196615) (lf 127008023109831) (lf 9003074085041038983332) (lf 3244321))) (node (node (node (lf 9731907719) (lf 548899) (lf 9731907719) (lf 9731907719)) (lf 11879702671) (lf 7583965201) (lf 69826572574799)) (node (node (lf 10182981059645083369476) (lf 16107044931) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1499191) (lf 9076798002144061571222) (lf 1859795)) (node (lf 122058542629006) (lf 17114325175) (lf 140202833862863) (lf 572024230805094462)) (node (lf 468400752277372964) (lf 745549) (lf 9076843046387410583718) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (lf 876589) (lf 5167947789) (lf 925801)) (node (node (lf 11745239183) (lf 126455112319016) (lf 11745239183) (lf 11745239183)) (lf 11879702673) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (node (lf 12282159239) (lf 131955757547606) (lf 12282159239) (lf 12282159239)) (lf 4228341787) (lf 16846135515) (lf 974935)) (node (lf 99517413531813) (lf 1859779) (lf 123710025212113) (lf 17249067233))) (node (node (node (lf 13221666949) (lf 3260783) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 6376005711) (lf 1007723)) (node (node (lf 936845489248256140) (lf 131953475846196) (lf 936845489248256140) (lf 936845489248256140)) (lf 3557187603) (lf 121510599237829) (lf 9445818463007429755056)) (node (node (lf 14496743560) (lf 15435915366) (lf 14496743560) (lf 14496743560)) (lf 1423171021246464044) (lf 139103322218715) (lf 8523833403)) (node (lf 25841275035655) (lf 1026932878448541828) (lf 4280131071041755430980) (lf 3227913))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 14966972559) (lf 139104396091565)) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (lf 4279914870218672078868) (lf 423386199232135190) (lf 2023669)) (node (lf 6241394701) (lf 17114325179) (lf 69825498701903) (lf 9445872513900345131196)) (node (lf 127004935774343) (lf 963883583311200390) (lf 4353927054535982596166) (lf 3309861))) (node (node (node (lf 11342520453) (lf 15033172003) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 132505178595473) (lf 69826438094895)) (node (node (lf 12147925125) (lf 17046683715) (lf 12147925125) (lf 12147925125)) (lf 531458844581576742) (lf 123709622509781) (lf 2007157)) (node (lf 158336117121040) (lf 17248542897) (lf 14967070935) (lf 141304358887647)) (node (lf 97318121824421) (lf 1695949) (lf 62129454243941) (lf 3277117))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13723a1c63f0e85 0x1bbc188495b8796 0x1b9c17a43098612 0xb1c18642eb85d6) (w 0x257624a84e08623 0xd7c4afc3690465 0x1b34369877886bf 0x258e3cf85aa92c3)) (q (w 0x137e27286cd09bd 0x13963b386e10ec5 0x1d8e398858309e5 0x1d9e2f186d90605) (w 0x175a4b2c3cb09bd 0xbfa2e8c5d10dc6 0x66c1128355037a 0x1eb43d987d90fe2))) (q (q (w 0x1c9c00787ab0f62 0x1bbc37c85f28baf 0x25a6338877692cf 0x25ae37686f30f11) (w 0x132c32b803f077d 0x1c3c3a3875d098e 0x1b54180496d8946 0x15e42b7841092df)) (q (w 0x1b3c36d84e092e3 0x134437284c892e7 0x1d7437984ca8993 0xaec18044d18e1e) (w 0x1c3c3a2875c92eb 0x25e624a84b492ef 0x4744bdc73109ed 0x44c08c801c92fb)))) (q (q (q (w 0x13d437684fa92ff 0xb3c166814e89eb 0x1f9e42087e689f7 0x22fc4608657116d) (w 0x244432b89069303 0x1ba43ae4983921e 0xd741b38232930b 0x1d143cc8760930f)) (q (w 0x262e08184ca9313 0x226a4c6c84b1031 0x1d824c7c8970a0a 0x1c444c449918e8a) (w 0x1e7c2d249938692 0x1aaa4cbc57b132b 0xddc18449998c0e 0x267636b85c29337))) (q (q (w 0x1ccc4cfc3770619 0x268e32b85cc9343 0xc8e28b8323028d 0xb7228bc7390619) (w 0x15d427b49a58576 0x26a63698774934f 0x1c0c25c49ab89ba 0x12da4d7c537135b)) (q (w 0x1d143af49b18e06 0x262e38b898a9367 0x67c0d389370465 0x26463cb8990936b) (w 0x1dda19bc749066d 0x1f2408749b78e36 0x26ee37782ee9373 0x8ca4dec7c90221))))) (q (q (q (q (w 0x1c144d249bf854a 0x27060118021134b 0x9a6136826905fd 0x1d92136c2b10719) (w 0x271629689c38c92 0xb5e17086c905ad 0xb8644b8103111d 0x22c2364c65709c9)) (q (w 0x40c48949c78e1e 0x1c444e349c99186 0x22fc081890e938f 0x273639d87789397) (w 0xff43fa8827103d 0x1a3c11949cf844a 0x27461a1834b0c86 0x274e07e82cb05dd))) (q (q (w 0x111e223844b1355 0xc32225c2b10709 0xd243b049d586a2 0x27661b5838a93af) (w 0x1fde11287bb0fed 0xc324edc4a10995 0x76c18449dd8e66 0x125425b49df86c6)) (q (w 0x278e1b5817893c3 0x170a4f2c2cf0619 0x1d2411949e78db2 0x25f62c3897c93d3) (w 0x166a3e5c8470f95 0x1eec3e749eb8aaa 0x27b612482328f9f 0xc324f7c36f0465)))) (q (q (q (w 0x27ce16789f186c6 0x69c4fac2b10431 0x27e62d785c293ef 0x27824fdc64909c9) (w 0x15d427a49e18e06 0x27fe39e877893fb 0x280637686fb061d 0x892501c7470a55)) (q (w 0x15ec2d447f58fea 0x281e338877c940b 0x177a504c6e70eb9 0x28362d78a0b8ce2) (w 0x283e152819f0431 0x25fa4f1c57b13c5 0x25fa508c11d11c6 0x1ce4187497f91be))) (q (q (w 0x47c08a801c9427 0x1e4a50ac90111b6 0x9cc1c14a178de6 0x14942c54a1984f6) (w 0x5e40b884571437 0x1d3e3a786fc943b 0x20ea50fc6db05b5 0x288634083fd131a)) (q (w 0x1ec2511c7450f11 0x3c3f88a25908e 0x28a61a68232944f 0x28a2515c52d099d) (w 0x289440d4a29868a 0x1e4a512c3fd001e 0xaec16c4a2d8dea 0x1c942ae84dc945f)))))) (q (q (q (q (q (w 0x28ce33185ce9463 0x1ee251ac2bb05fd 0xb2c07247b98f76 0x28de36b85be8f77) (w 0x9441194a398966 0xc4417882ef06da 0xb3437e4a3b858e 0x12cc1d085cc947b)) (q (w 0x29063518774947f 0x7da4e6c3511399 0x291630b8a438322 0x1bf2523c2cd0465) (w 0x3cc25a4a498e8e 0x293638585371497 0x644527c61d0b85 0x294e39684dc94a3))) (q (q (w 0x294a52ac3390711 0x11cc2ce4a53892a 0x113c330841094af 0x19861cd86bd0d6e) (w 0x296635e824f0d69 0x166a52dc74d0465 0xea42594a5d88f2 0x1ecc3d8800e94bf)) (q (w 0x9ec13983848f63 0xb7436d84b48f67 0x1d3e253874e94c3 0x233a531c3a9116d) (w 0x291c1864a658752 0xb1c1764a6783c2 0x29ae0ec823294d3 0xfba536c3510eed)))) (q (q (q (w 0x892537c4730c46 0x11cc1f44a27944e 0x1fc63f8822494e3 0xff2539c6d905fd) (w 0xd04119481b9036 0xea430a83e894eb 0x29e612882ee94ef 0x173a070c0e105a1)) (q (w 0x1b543bc42d18cca 0x29f629a84b294f7 0x1eae3d687ab001d 0x12d23d6c3630705) (w 0x14dc2cc4a7f8a6e 0x2a0e08484de9503 0x1e2a52dc64714b5 0x1b3c17e4a858e8a))) (q (q (w 0xaec18142fd860a 0x2a1e1dd85d2860b 0x7e2544c3770f25 0xc32545c1910c3a) (w 0xeec2644a8d8572 0x2a460848178951f 0x2a4e44c855d1151 0x2a5625282cf0df9)) (q (w 0x25e254bc3710f25 0x3cc3858a998a6e 0x2a7608481369537 0x138a54fc0810181) (w 0x3cc16d4aa18e5a 0x2a9606a81729547 0xfba553c06707dd 0xccc37e4aa988e6))))) (q (q (q (q (w 0x19c09b4aab866a 0x2092557c109155b 0x15a44c6c3fd131a 0x2a5e3a68a968ad3) (w 0x138a558c27d0155 0x28b44d04ab38212 0x53a516c11b06ee 0x2ad60bc81770226)) (q (w 0x2a7a53ac34714e9 0x19e43ba4a9f8566 0x2ae625084cc956f 0xb7455dc6d90b81) (w 0x1af421486b6957b 0x138c36b85de957f 0xe1c14f8a749583 0x19941af4ac38716))) (q (q (w 0x1d141a4875f070e 0x1bd412482ec958b 0x302563c24f0ebe 0x19c43ba4ac9813e) (w 0x2b3634a82329597 0x13e2567c6710d55 0x2b4639c81290952 0x1c1c1d4899d096d)) (q (w 0xe3412482ea95a7 0xd244a78a7495ab 0x2b662bd878c95af 0x178256dc3a10ba9) (w 0x6d41764add8b5e 0xc3a56fc2290592 0x1a72570c06100c6 0x1b5c2f14ae388b2)))) (q (q (q (w 0x2b9e2d985f295cb 0x4fa574c521029d 0x19c42f04aeb80ae 0x50401982f095db) (w 0xa841c54aef81fe 0x22bc45e897095e3 0xe34156898692e3 0x15d42d44af3870e)) (q (w 0x11ec2b885a895eb 0x9cc08f81e895ef 0x17ea57cc30b061a 0xc2a57dc66f0786) (w 0x179e1b2878b0bce 0x2bf609f80310275 0x1cc57fc47707e1 0x2c0e139838a9603))) (q (q (w 0x2c161a38a75130e 0xe1c1c682ab130d 0xa7c04f8286960f 0xd1c53a8b05130e) (w 0x1bd41774287960e 0x12dc29680e70ec2 0x93c1c64b058966 0x1d7c3b084330cd6)) (q (w 0xd8415682329613 0x2c2e1c3838d06b6 0x178a586c1e10615 0x2c462d78b0f8796) (w 0x8ca589cae509c5 0xd941854b1586b6 0xcc1754b178e66 0x2b9426e40318062))))))) (q (q (q (q (q (q (w 0x195c3af4b198796 0x243c33889089637 0x281e38d8a06963b 0x27b258fc3cb09c5) (w 0x1642fb49ed84ea 0xbd416489ec9643 0x257217ac38d05de 0x40c2664b238e3e)) (q (w 0x2c9e2fd8632964b 0x2ca637186f905d9 0xbc2595c3a107e1 0x2c92596c6e30df2) (w 0x16aa597c7170942 0x10dc0494b318852 0x1ee63dc800e9667 0x17da59ac57309e9))) (q (q (w 0x2cde2d986270e6a 0xfc259cc24f0ba9 0x11dc3564b3b80e6 0xd84581830a967b) (w 0x188430d89389607 0x2d060f2830e967f 0x2d0e4ab829310dd 0x27ba5a2c09f02f1)) (q (w 0x6c417849ef86ea 0x9fc1854b478e2a 0x1ccc3a283750f16 0xc4413d830e9693) (w 0x1d241198b4b858e 0x1cdc5864b4d8dd2 0x2d3e39b8310961b 0x25ea53cca7905e1)))) (q (q (q (w 0xd44184497b8ae6 0x19c43534b518376 0xc2413e817896a7 0x9cc1844b5586e6) (w 0x2d664f7831096af 0x28ea5adc5af0bc5 0x1ccc5ac4a3b9696 0x2c463948b1096b3)) (q (w 0xc425aec25509c9 0xfb25afc3650e66 0x296c3c54b618796 0x21b4149895496c7) (w 0x217c149890e96cb 0x15c02d80ba96cf 0x2dae4c3838a96d3 0x296a5b6c5450995))) (q (q (w 0xd0c1194b6f84f2 0x8b41a74b718696 0x9e45424b73844e 0x1bd43c54b7596e2) (w 0x2de62d985f096ef 0x2d5e1b08b570715 0x13325bdc66f0bf5 0xd8c1844b7d806a)) (q (w 0x1e343478a5a96ff 0x46c4d04b818f22 0x2e025c2c2c71707 0x1cbc3438a9712be) (w 0xd1c156838c952f 0x2e2637885d4970f 0xdc43c64b8b8eba 0x1d7a5c6ca5b0466))))) (q (q (q (q (w 0xbbc17a86f50c82 0x1e4217ac349070e 0x24ea3c7c78f0dd2 0x94c0da47918752) (w 0x16c5584b8f8072 0x1a7e321869e9563 0xf8234dc6430d35 0xe7c2da43e18736)) (q (w 0xf7e1cd83de8b6b 0xef2255c39d0955 0xe641df43bd8732 0xf061cc83c0877f) (w 0x19aa34ec6430d39 0x1904336466b8c82 0x19a632086688cdb 0x2cba070c33301c1))) (q (q (w 0x190c57143338a02 0x194631c865095c7 0x194a32ac6390ca9 0x60c0e746538c72) (w 0x74e0c181d2839f 0xb120e8c18303a1 0xe5424f42c5830a 0xece1c883b2893f)) (q (w 0x6621eac39307a9 0x18ec34141998302 0x1a1631d86848d07 0x16c2340c63b0d01) (w 0x6040cd45b18c7a 0x6760c0819c8337 0x28ca4efc12b13bd 0x1c341684a338e1a)))) (q (q (q (w 0x2a1e3898a8685a3 0x2c42592c7171649 0x1ca44ad4b118c06 0x25a63918968965f) (w 0x2e2a5c8c70914a1 0xd345634b8b8e1a 0x299e39b8a66958f 0x25b2330c22b0cc1)) (q (w 0x158c223496d881a 0x2dd61c08b74888f 0x2b122f3c7330bcd 0x1e945844ac58e1a) (w 0x2c163888b049613 0x175a58fc729163d 0x1edc00745d78302 0x1ebe3d7800e8f6f))) (q (q (w 0x892007c7b5001d 0x1fbc11247b58fda 0x8963f982248fdb 0xff2162c7fd0589) (w 0x20641fe47ef902e 0x1ff640e83fc8fe7 0xff240bc81f07f9 0x208c24f43fd9042)) (q (w 0x206641685b0893f 0x16c240ec8310b61 0x20bc2d8481f9056 0x208642687428b63) (w 0x1d0a411c8510e85 0x21243da4743909e 0x1fbe42487ee8f6b 0x1eba3edc84b0fb5)))))) (q (q (q (q (q (w 0x212c3f647af9096 0x1fce42587f28fdb 0x1efa40fc84b103d 0x211c3ee47bf908e) (w 0x1f9642387e48fbb 0x204a406c8471019 0x211c40c4813908e 0x20ae420883e9033)) (q (w 0x892007c841001d 0x21043fe42259082 0x1ede41387b68ffb 0x201a40bc827102d) (w 0x20243f048079012 0x1fae40487ea8fc3 0x723e0c8090f81 0x101c00e480991ea))) (q (q (w 0xe761ce801c880f 0x721ccc3990039 0x23cc00e482790f2 0xe3e1c7801c905b) (w 0x721cdc39b0039 0x100400e439f873e 0x1036206801c8803 0x72417c8950039)) (q (w 0x237c00e483191d6 0x210647e801c907f 0x72423c9010039 0x238c00e484991f2) (w 0x2136463801c9097 0x72427c8ef0039 0x22bc00e485191ce 0x7642e801c90f3)))) (q (q (q (w 0x104200dc01b0821 0x642084015802a 0x10460c3881c8033 0x207a2d8c1870b61) (w 0x61c40c481d830e 0x207e3888ac69033 0x25b242eca670611 0x1c9422348958806)) (q (w 0x22be3118b00888f 0x2b12463c37b16e9 0x1b6416e48df8f32 0x239e0c88abc91c7) (w 0xb62475c1910b89 0x289a477c19113ce 0xb6c0c782bf057a 0xcc0da48f385ae))) (q (q (w 0x23ba47ac2f114f2 0x1cdc2fb48ef8e12 0x6247ec1dd11f3 0x1d822bbc56d0aee) (w 0x25b6335890184b2 0x132c264842f0de6 0x13462a284d10e1e 0xbc2533c2bb05b5)) (q (w 0x277255ec1a70596 0x4044174ac593de 0x1c044834ac781f6 0xf2c45c4b018e06) (w 0x18ac34386b696eb 0x12741e687b09727 0x22e25cac4e109be 0x24f25cbc8bf0ce2))))) (q (q (q (q (w 0x6941784b998752 0x2e7638882c71737 0x241a5cfc619119d 0x184c4aa4ba18c32) (w 0x25b43ae4ba39276 0x1c0438288b692db 0x2e9e30c88b6974b 0x2cf25d4c6191275)) (q (w 0x76452d4b3d8c3e 0x2e4c3c585f30cb6 0x18b42d9872f0d0e 0x2eae0ee85f29727) (w 0x18b42d98bad8d0e 0x92c5b74baf8e66 0x1c2416c4b6f8f1e 0xda41c54bb18322))) (q (q (w 0x2c52463cb71118e 0xe341c3829f0556 0x2ece1b0838a962b 0x2c5658a8b71053e) (w 0xe1a5dac3a1099d 0xa0405d48c7918e 0xf41764bb784ea 0x2b7e56f82c91773)) (q (w 0xe1c40f82750466 0x28925ddc2f5071a 0xfc2512c499092e 0x11c42ce4bbd88e6) (w 0x2f060c485c2977f 0x12cc07386d705d6 0x19aa5e1c707135a 0x2f1e2198bc584aa)))) (q (q (q (w 0x1bbc3af876105da 0x93c4f44bc98dd2 0x289a4f4c4e50ec2 0x1e325e5c1c1038e) (w 0x1c445dd4bcd8e8a 0x9540da4bbb8692 0x1bd417682ef007a 0xbba5e7c4e50ec2)) (q (w 0x8ca56fc2c915be 0xe0a5e8c2ab053e 0x7142f04bd386a2 0x27fa5eac5af0ce2) (w 0x11c41fe4bd78ab2 0x1cf428c446b88d6 0x2f6e37a876497b3 0x2b725eec64b0d49))) (q (q (w 0x27143564bdf838a 0x18ec3534be18b3a 0x6040fb4be38c72 0x14bc1fe4be58306) (w 0x2fa629b859c97cf 0x2fae40b88370ca9 0x27c25f6c2c30601 0x27c639c82c7025e)) (q (w 0x12ca5f7c0e7096d 0x15642cc4bf18a5e 0x2f325fac52f17e7 0x14b44fd4bf78e62) (w 0xd8c1b588da97f3 0x1d7c219866a97f7 0x2ffe33786aa97fb 0x1d82600c6db0601)))))))) (q (q (q (q (q (q (q (w 0x28405f4c038e92 0x2efe29a8bbe980b 0x161c603c36b17ed 0x14c45f94c098f32) (w 0x6d2605c46b17e7 0x10c40494c0d8492 0x30461d085c4981f 0x304e2178041077d)) (q (w 0x1e3a60ac1c50bc5 0x1c9c5ea4c1786d6 0x3066219876097ab 0x273a60dc6d505fd) (w 0x165c33b873f0a6a 0x30765eb877d0ef2 0x211a60fc1c30605 0x30864a980150032))) (q (q (w 0x1a92611c7991799 0xdac1c44c258c92 0x30a61b1838a984f 0xc5c1ac82251005) (w 0x200e1a88388844b 0x1e4a615c58509e9 0x9943bb4c2d8e62 0xe442594c2f84c6)) (q (w 0x9943be4c31872a 0x1e644d94c3384c6 0x1fbc4198652986b 0x306c6174c378c72) (w 0x1fe260dc26304c2 0x171214bc2970f6a 0xb1c1774c398052 0x30f63ca8a229877)))) (q (q (q (w 0x170261fc3771799 0x1e545fb4c418c7a 0x98c13082fc9887 0x311e13182fe988b) (w 0x31260c1818103f1 0x1702625c0510bc5 0x313e3808c4d8b5e 0x12d44d683af1449)) (q (w 0x11242ef4c519862 0xd2461d4c538886 0x13c6254c558e22 0x315e2c3878c9897) (w 0xbfa62cc58712b1 0xc841ac4c5b86a2 0x1af634386bc86b3 0x30e262ec5af0b7d))) (q (q (w 0x119c40d4c398326 0x1c441a48a6898bf 0x23643d188d698c3 0x106c21085c498c7) (w 0x23ec3d188f698cb 0x31a61ea83ee98cf 0x31ae31f863b0ee9 0x31b64a6899312a1)) (q (w 0x31be3cc87a312ad 0x31bc4aa879d12b1 0x31c621085be98df 0x2442639c6870f1d) (w 0x1c745ad4c758e2e 0x31de220877496b7 0x310263cc55f0b36 0x1041cc4c418c72))))) (q (q (q (q (w 0x31f601381f898f7 0x5400d80191061 0x320638e8adc98ff 0xc4263ac71118e9) (w 0xd443bc4c838e72 0x321e2aa84f4990b 0x322620a84191471 0x321e08483c3190d)) (q (w 0x322e46b82b510b1 0x16fa646c83d0d01 0x1dda647c6390c7a 0x51c0b44c918e7e) (w 0x1334216854e9927 0xd3432f89b2992b 0xf5c2314c978e22 0x1614050847f0d12))) (q (q (w 0x11fe422868088c7 0x32661ea88131035 0x326e34581e10be5 0x212a5efc72117bd) (w 0x247400d80150032 0x327e1b18384993b 0x1dee3be86cb0ef5 0x1df63ce835f1701)) (q (w 0xab4150835f16c5 0x7140fc4b638f3a 0x328e15a83889943 0x132c266842d077d) (w 0x329e00980fd194b 0x1d7a654c4090a9d 0x197c3af4cab8e92 0xfb2656c2331452)))) (q (q (q (w 0x32c62668caf8742 0x205a659c3791701 0x206a65ac55f0ab2 0x2fc265bc55f0ab2) (w 0x6c6104bf1892e 0x161c4894c2192a6 0x32ee3958c149973 0x1e4a65ec12f1341)) (q (w 0xa0c53a4cbf88b2 0xa1e58382871586 0x2b0e15682a10465 0xd7a660c4750b35) (w 0x1bd41784c97992e 0x4241e184fc9987 0x2434143885e998b 0x332615a8868998f))) (q (q (w 0x252c00d80191091 0x17c413f81e69997 0x19142da4ccd8bee 0x2ee65dc82ee8b6b) (w 0x1a6a667c1c503ed 0x12a41ce4cd18506 0x32f61638cbc99a7 0x335632e854912ed)) (q (w 0xa8c66bc09f017d 0x336626282f28547 0xefa66dcc3111b9 0x7ac1094cdd885e) (w 0x84e0e6830283d7 0x337e220843d0bbd 0x73a670c3c307d1 0xe441f44ce3879e)))))) (q (q (q (q (q (w 0x90c0cc4ce58726 0x2eb63158bac99cf 0x15362a984030a99 0x154e00787cd021d) (w 0x2fc060802f0125 0x33a60848308805f 0x93401b84350125 0x2b5201bc0bd0182)) (q (w 0x2b563cf835f068e 0x1e9417ac71105e9 0x33b63d0875c99d7 0x1d72677c5450991) (w 0x93c15b4cf18cae 0x2d5c5b8838699e7 0x231a67ac11b06c6 0x1392463c3650e66))) (q (q (w 0x2eca679c38d19e6 0x2c2c1a18b711586 0x2d0639b8b4099ef 0x2d8e397868716c5) (w 0xfb267cc32b029d 0x4744d34cfb8752 0x15c59049a78a06 0xc3c02b813c9643)) (q (w 0x227430988a499fb 0x34063cc88c699ff 0x33da681c7991509 0x11cc2cd4d058f46) (w 0x342603d81409a0f 0x342e0918a0109f1 0x4fa686c4790d59 0x177a687c0770232)))) (q (q (q (w 0xada688c673078e 0xd7c1c34d1384f2 0x183444f4d15970e 0x34661e583e89a2f) (w 0x346e09d80550281 0x25e268ec71f09c1 0x1cdc0f44d1f81ce 0x1c0c68f4d2184fa)) (q (w 0x348e12787649a3f 0x273a692c60716a5 0x1de422286790e7e 0x5e2693c4dd0ef6) (w 0x1cfc3bc4d298156 0x34b60be8d069a57 0x173a697c71705dd 0x2f0a698c65b035a))) (q (q (w 0x187c4524d338752 0x34de23985969a6b 0x173a52fc70714bd 0x9cc05d4d398b66) (w 0x13e269dc1e7013e 0x2ddc58b4d3d8942 0x7a25bbc1e10d2a 0x11cc3564d3f80be)) (q (w 0x350e14486a69a83 0xe126a2c6770ee9 0x111c2264d47849e 0x2b2a223c677078a) (w 0x1f7440d444d8e46 0x352625084c69597 0xe0a6a5c3a90b85 0x264c4534d4d97a2))))) (q (q (q (q (w 0x5ee0a7817a9a9f 0x29a46a8c35b13d9 0x35562a284e49aa7 0x12da6abc1311a79) (w 0xea44d64a37946e 0x16bc2ff85c09ab3 0x142c28884b49ab7 0x60c0c282fe9abb)) (q (w 0xe1c19789ec9abf 0x1e9447d4d61871a 0xc026b2c5a51ac7 0x1bf26b3c2bb0e42) (w 0xfc2654d698b66 0xb2c63d4d6b898e 0x133c6b6c2eb05de 0x35c606a838e9adf))) (q (q (w 0xe546b9c2bb0db9 0x1a3c3c74d75872e 0x35e614281789aef 0x23fc6bdc3690f1e) (w 0x23842718a310212 0xb6c07384cb0a02 0xaec39083950726 0x4046b84d7d8e0a)) (q (w 0x35fe51888fe9ae3 0x14046be88e10f32 0x293446e8d710996 0x23c41c9833916e2) (w 0x28c44704d7d872a 0xe4c6b884cb0a02 0x293446e4d81872a 0x35f44c488ff1b02)))) (q (q (q (w 0x14842928527072a 0x6c43354d7d91f6 0xbac1658255071e 0x3fc1c74d8185de) (w 0x1d943d18d8101f2 0x35f445683490ec2 0x23ec29085290806 0xe441ca84b69afb)) (q (w 0x22b46c1c0f31b03 0x1bfc387871111ba 0x27826bec8fb1afa 0x23741c88d8581e6) (w 0x3594281850511c2 0x14942908d7d11ca 0x27dc47b4d65918a 0x187c033889311d2))) (q (q (w 0xfac2fe86250c32 0x27de1c8839307d2 0x148429285a708ca 0x262e282898a9b0f) (w 0x35944568d631b0d 0x35964628d7d11ca 0xe441c9861f14e1 0x336a6c3cc671afb)) (q (w 0x23743818d898a6e 0x363630c85be9b17 0x192432b88e90e02 0x168a6c7c3970722) (w 0x121c2d34d918a06 0xe541c98ab29b27 0x365e0d382ea9b2b 0x366639786870f11))))))) (q (q (q (q (q (q (w 0x366e1ca83931461 0x25f6250850112f9 0x224a6cec5371861 0x1fc6cfc3ed0c4a) (w 0x36861c8839300ce 0xe3a6d1c1ff0be5 0x11ec6d2c01b002a 0x1c0c2968c309b4f)) (q (w 0x19c1f64c3191ba 0x23ec2a288dc9b53 0x1c5455e4dab8e06 0x19c0408d9e957b) (w 0x27dc23a885b026e 0x293a4fbc3910726 0x69447488930e02 0x33e417581890362))) (q (q (w 0x35c41cb8391071e 0x14144fb88e4949f 0x35c452780db0276 0x224c040885a949f) (w 0xfb41f5862508ea 0x4ec033850511ca 0x36c1c88393026e 0x367e6d0813699f3)) (q (w 0x23146cac7211b29 0x35c467c838f1b3e 0x47457e4d9f9862 0xe3c6cf88e10a02) (w 0x30c66188d7119f2 0x294267cc73509f1 0x294638283970722 0x19bc34385df11d9)))) (q (q (q (w 0x23fc1b5879d0f1e 0x23dc26e8a310aaa 0x239447086251afa 0xe541c985050a02) (w 0x138a6cfc721072e 0x1c841c988e1153a 0xe4446e84b701ce 0x14dc4724dad872a)) (q (w 0x19c6d68daf8a06 0xe441c9862507da 0x367e6cf8cdb11ba 0x119447b87a70b4d) (w 0x19c1f683eb0c3e 0x13740848555026e 0xe4c470850709c6 0x39c6d78391072a))) (q (q (w 0xe5446e8cdb096e 0x27621f5c7210722 0x23dc6d6c79d0562 0x23845188d7d11fe) (w 0xfac282850111ca 0xe541c98d9f1126 0x367e084813a87d7 0x1c841ca839309c6)) (q (w 0x19c0a04daf9ae2 0x1c4c474861907da 0x36bc47084a10996 0xfac6b883910726) (w 0x36c6d0838e9ae3 0x305206dc13b0282 0x36a60ac3970726 0x2fbc4628c3107d6))))) (q (q (q (q (w 0xe441ca8d7111ba 0x369206dcc31118a 0x1694264842508a2 0x2fbe47885050b56) (w 0xbaa618c4811b4d 0x293c4564d619ac2 0x36c381870511ba 0x172c26740db9aca)) (q (w 0x293e2c4878e8b97 0x35f44724d658d1a 0x36861a5875e9ae3 0x369e332870d0e8a) (w 0x23fa6d7c70f16d9 0x1cec3a286dd0e4e 0x13e26d8c397072a 0x2a826d9c4f708ae))) (q (q (w 0x4da550c3950726 0x1c2c5514db58102 0x132c21684cc9b6f 0x325664a84ca9b73) (w 0x184639586111829 0x1e32618c8f11861 0x13da6ddc335065e 0x13d26dec4f300c2)) (q (w 0x64096c12d07b2 0x117434e4dbf8a8e 0x37062fb85f103c6 0x626e1c4510031) (w 0x16ac29284510902 0x33443c64dc58b4a 0x14b466d4cd18f12 0x934197895e9b8f)))) (q (q (q (w 0x26405e81790182 0x119423a806710b6 0x23c41c98ce507da 0x77c573424d8722) (w 0x23b4474872f0d0e 0x189430686191126 0x4242aa824d0bfa 0x35f447b8aa109ba)) (q (w 0x93639083950726 0x35fa4afc079042d 0x9361ca8393049a 0x25ba6bfcd8911b9) (w 0x14a40a7496f8e42 0x1c846ba4d898e92 0x1404081813a9aeb 0x372e4c383829b93))) (q (q (w 0x1d7c3ae832b15d1 0x1c3c6be88f71b1e 0x1c146ba873b11f6 0x48400b8dc9115a) (w 0x361c46280db1b16 0x2ba412688e095d3 0x5e2126c8c501b6 0xd9c05285251b2a)) (q (w 0x1d841958b71029e 0x23c42a2870f0f4a 0x362412688e5118a 0x33c2292c0db002e) (w 0x1c0c6c04ae98e1a 0x22b41a48d6099e3 0x1e9467880e701e6 0x149447288dd11e2)))))) (q (q (q (q (q (w 0x10bc6e14525849a 0x33c63ae85ab0b4a 0x36f26b0c6f30ec1 0x37126c0c6e90de6) (w 0x2cc42724d878f42 0x23dc50588fe9b13 0x36fc2d28d870f2e 0x18341cb88f10726)) (q (w 0x140c27a83dd11da 0x1e942d24a0b8242 0x15d450585211b0f 0x36c29288e10a06) (w 0x93447288c50e42 0x48455088e081b7 0x1844449424d8212 0x18466e383ea8a4b))) (q (q (w 0x1afa06dc0db11f5 0x1c0c3084a0b8562 0x1846462850511ba 0x30c26c5c1a705e1) (w 0x11ec2b78c318032 0x23c42d585a50902 0x23b26cac6110f4e 0x1496313862d0a4a)) (q (w 0x39260ac7211829 0x45c07c82cb0952 0x369600c8da49b7b 0x30c2655c6571955) (w 0x30c6213847b11e2 0x13744708af71b49 0x150c61885a90aaa 0xe4c3d38cdb0a7a)))) (q (q (q (w 0x2314390839511e2 0x36546d5852d0c22 0x336e4788da49863 0x19b26cac2750d75) (w 0x16cc2e94da584b6 0x275e3d289d69b57 0x36fe1c8839307d9 0x187c308814100ce)) (q (w 0x2372618cc3111ee 0x30c407381031362 0x2c6a4d8c391072a 0x1c146c14b1b8e1a) (w 0x26c446e88ad1863 0x370e61888dc9b07 0x371622884530f1d 0x2db42518cf117dd))) (q (q (w 0xce416d80e70992 0x23c447d870f0ec2 0x35d439d87050576 0x360c3088d630e0a) (w 0x184646289b1115a 0x360c308854511f5 0x131c379875c8c23 0x26c638784250852)) (q (w 0x35c25f7c4770d55 0x6242e84cf18c22 0x39c4d285251ac7 0x231419984cd115a) (w 0x1ada6bac4a10a02 0x2dc41508d838d22 0xaec6d88c671636 0x231447b865711e2))))) (q (q (q (q (w 0x101c12689f69b8f 0x36c6e388ad1b7a 0x936462861111ca 0x36f420381211855) (w 0x36c1268705115a 0x149629288c4849b 0x11642278c670d69 0xeec2628525049a)) (q (w 0x140438786571aea 0x150466d8cf111ee 0x118c476424d8a92 0x20e43e08075182a) (w 0x90c23a865310b6 0x16fc6df85c319ca 0xe4400480050c32 0x184447283f5072e))) (q (q (w 0x23a4462870111ee 0x150466d8cf1049a 0xad442d40058a92 0x1a3423284750d76) (w 0x192447f8ce50f2a 0x23a438085bf1462 0xe541c985fd0a4a 0x184447283970722)) (q (w 0x1e5434686b4849b 0x28c41f488ff08ca 0xe4c30c8d8f07eb 0x18444728391072a) (w 0xe541c983f488c7 0x195c30888e50722 0x371a1fac46311d2 0x173c0d388ad0e0a)))) (q (q (q (w 0x183444988ed0b66 0x23a432b83f50c4a 0x1c3c47b824d08c6 0x239400288e11afa) (w 0x15242a08cdb0c22 0xdac0ba400591f6 0x1e403f838e849b 0x118e1f084f287eb)) (q (w 0x36e42a784090a36 0x237438184b2898b 0xe441ca852d000a 0x4242aa824c800b) (w 0x28c455084dd11fe 0x1c8406d83950726 0x36e30888e5118a 0x1c041cb83911b19))) (q (q (w 0x424181424d8c92 0x1ad615d8db68a4b 0x293446e870f13b5 0xe5419c8a6701ce) (w 0x238447d861111ca 0x231400283eb01b6 0x1d943878dc287d7 0xaec6d8800507d6)) (q (w 0x1c0412688c511f6 0x18446ce88e4849b 0x40c28089da87d7 0x22b43888d7f0f83) (w 0x23944748701049a 0x238447d80050c22 0xfac46e424d81b6 0x36c47080050f82))))))))) (q (q (q (q (q (q (q (q (w 0xfae47d824d0e1a 0xaec6d88c670eb9 0x1446283eb115a 0x93447b86570e1a) (w 0x1f0445643eb91f6 0x14381870511ba 0x93438680db11c2 0x35f41f5400591f6)) (q (w 0x1630888e5000a 0x13da06dc4a709ed 0x27b2126c4a70afe 0x85c1878309059a) (w 0x23b444981dd042a 0x14478860d0c4a 0xfd4167830e87d7 0x1894476889303ba))) (q (q (w 0x23b21fac0050c1a 0x47c67e46118e6e 0x36fc033813e90b7 0x238438f84e2918b) (w 0xe4c4edc1090246 0x11942d349f7872a 0x268e38689a29543 0x12dc60ac0e7026d)) (q (w 0xe441ca8dbf00ce 0xfaa66dc70318cf 0x336c46e43eb87ea 0x336e3d086c887eb) (w 0x319e381860d18cd 0x1d1432b87950eb9 0x9ac3414ce58e1a 0x35f441585e30bbe)))) (q (q (q (w 0xe4c271810f0f9a 0x34004839507f2 0x183400282f7072e 0x140447288e11462) (w 0xe4c63388dd0a0a 0x1ccc5444009872a 0xfe60dd85e2801b 0x157447f86871459)) (q (w 0x137400287370aaa 0x1c3c263482b91da 0x1e5c4bb48ed8a8a 0x7741874a2d8a8a) (w 0x15c02c8d0a9513 0x14146b84c678e72 0x33c430f88c499e3 0x1c7c004882a99e3))) (q (q (w 0x141428088e511c2 0x33c447b83950726 0x183430883ea8013 0x23121f5c0050bfa) (w 0x1372004c3eb0012 0x40c62a46118e3e 0x2316633813e9057 0x22678cd471365)) (q (w 0xfac1fa800513ee 0x141ca839313b6 0xb1c38a82f08013 0x69c07c82f087d7) (w 0x94c0d943f58e2a 0x276e0d383ea84a7 0x20fa4fbc9730605 0x243400c80150036))))) (q (q (q (q (w 0x3e407f883e99fb 0x13dc1ee8cd29ae3 0x1a72669c73509ea 0xb241764d7584f2) (w 0xa644df4d7d834e 0x35fe39b830a937f 0x17c26c6c49509c5 0x1cd41ef4d8f8e5e)) (q (w 0xff26cec5f30bea 0x28f26d8c4210a16 0xd544e74a3d8e6e 0x1040d94db786a6) (w 0x178c13581ce9b7f 0x16cc47e4dc38bbe 0x34463048d109b8f 0x372607680f50f71))) (q (q (w 0x373625280fd0f75 0x53a552c0d31549 0x187c4a14dcf865e 0xc9c1194dd18c1a) (w 0x1d843ae82591ba7 0x252c00a8cca9bab 0x375e08d83089997 0x1da46374dd99562)) (q (w 0x373e6e781729bb7 0x2ac1eb845f09f9 0x377e283813a9bbb 0xaec15f802b0aa5) (w 0x154e25882db05ae 0x3786091850309e9 0xee4333c6670ba9 0x371e3148dc69bc7)))) (q (q (q (w 0x1f740868c1f0335 0x37963fa87f10f6e 0x1a6a6f3c5131045 0x138a6f4c28508c2) (w 0x37ae086830300a6 0x180443889db1101 0x3fc5a349db8c1e 0x60c3948b0e9bdb)) (q (w 0x48c27c4b0f830e 0x2bb657688889bdf 0x41638b81051735 0x37c6399812b061d) (w 0xb1c6f8805f1341 0x61c0c08d4a9be3 0x209a6f9c7010bfa 0x37cc43d80fd13be))) (q (q (w 0x1c441a48bb918aa 0x222c63081a71102 0x4bc1874df5858e 0x25e44f8887c9bef) (w 0x1c0c62a80e70a6e 0x20ac43d4df99116 0x2f926fcc88b1bf2 0x34144444dfb8526)) (q (w 0x1e9458a88531bf6 0x17f46fa8871110e 0x37d66fc887f1116 0x209a5cec0ff1739) (w 0x8526fcc11f022a 0x1e418482171aa2 0x3e407f882703b6 0x21f26a8cdf5110e)))))) (q (q (q (q (q (w 0x220c4ed8739161e 0x2e6a4edcd510e6e 0x1b7c4ed8df901fe 0x92c6e949db858e) (w 0x69403f82eb0432 0x1c444454d51910e 0x3926e9c2c705e2 0x8cc1978a3b0dca)) (q (w 0x35444138dd3033e 0xc445a58df5110e 0xb1c08d830f03b6 0x3fc413432f93b6) (w 0xc3c0ed832f01f2 0xcbe16389db0236 0x21c24edc1e115cd 0xcbe1978ae78c4a))) (q (q (w 0xc424bcc70312f1 0x2c3c4414b4b86c6 0x2d2c39c873710fa 0x1382197c11b065e) (w 0x195c69c49a99352 0x18344408883034e 0x2c3e2fe87110c32 0x2d2e2a3866b0ebd)) (q (w 0x2c3e587861f1111 0x5400c801b104d 0xd44144838a9aa3 0x1c843128d5f17ca) (w 0x2c226e9c32f10ea 0xe1c13683311afa 0x21c41a4838d137e 0x1e9438888871ba6)))) (q (q (q (w 0x2b9e5878ae69613 0xe341c3881f130d 0x2a12587c349110e 0x357a6e9c6870e5e) (w 0x17b427e4df586a2 0x1e6458745ed8dfa 0x60c3d18aec9bf3 0x14b42cb4aed830e)) (q (w 0x214a6fec7651bf7 0x21fc1c182af1a5a 0x1e8c44483491612 0x1ff424f4dff961e) (w 0x380e14483829c03 0x1dcc6ff887117ca 0x22341a48d5f06a2 0x37e619788751bf2))) (q (q (w 0xabc355847910a5 0x2f9443848538512 0x21d2429c28910a6 0x214c1c1832f1bea) (w 0xd243d188891bf2 0x2b9c5878b0910fe 0xcbe19788750e42 0x13f2429c42f0779)) (q (w 0x2c263c98ae78de6 0x1e32197c32f1115 0x183c2f04b0f8e5e 0x37d603f814097cb) (w 0x35f26fcc10909f9 0x165a6bec7150682 0x14347004dff87c6 0x29d41af8af08a1b))))) (q (q (q (q (w 0x1b72578cd15170e 0x11641ef4d15892e 0x1e409b4e018be6 0xac431582169c0b) (w 0x382633786a49c0f 0xb72700ce0111f9 0x382e0c0818501e6 0x382a4fdc33913f5)) (q (w 0x383619788730e16 0xb72707c11b026d 0x21cc708c181030a 0xce41c34e13865e) (w 0x21cc382818105b2 0x6146af8351065e 0x38563478b709abf 0x11cc68381610b2d))) (q (q (w 0x2234444855d05b2 0x1e943cc87a310fe 0x1c144458181030a 0x2b2270bc32f10e6) (w 0x385c6af429b8536 0x15146b08b6c9593 0x22325b6c70f0a0a 0x5642cc855d118e)) (q (w 0xb74445888702ca 0x1c140c0818505b2 0x2b2443a832f10e6 0x2b2622885aa918f) (w 0x23b421780191b0e 0x3ec3798747104e 0x2db46aa87610202 0x141438788870672)))) (q (q (q (w 0x21fc16c88278a8a 0x222c0c08185118e 0x21cc3828e0d10f6 0x1e9444548c7865e) (w 0x15742cc4b6d918e 0x1e640b28159111a 0x1cf436e4d559116 0xb626b0c49b1abf)) (q (w 0x2db443f8e131aaa 0x1c140c08185118e 0x28c2463c32f10e6 0x2db663c843d0da6) (w 0x340a4edc73713b5 0x26a263cc73306ca 0x42437c84df15f6 0x157439b83090616))) (q (q (w 0x231e38f88c69aab 0x21ea709c1dd07c1 0x385e3878e0d9c1a 0x2d6a6a8c8871aa1) (w 0xce45fc4b5b8c02 0x3866390830297f3 0x386e463811d10f9 0x60416c88271c19)) (q (w 0x61419788730e0a 0x106c258850c904f 0x165c1f486dd0cee 0x15541e1871b0eea) (w 0x1d1427b84f9111a 0x61437486f30e76 0x221443b81870016 0x21cc38288c710fa))))))) (q (q (q (q (q (q (w 0x2e239861f065e 0x13d409c83c3154d 0x1d8429685970aaa 0x209c43f84730016) (w 0xb7416c80e70672 0x21f40c081851c36 0xcbc4398705118e 0xd8434e400b8c3e)) (q (w 0xc3c18483d712ce 0x48c39c81dd1a16 0x385c0058888830f 0x2c4438cf68017) (w 0x2694073813a8017 0x21d419788730302 0x1c14708400b8016 0x28d2286c32f10e6))) (q (q (w 0x386c00548278e42 0x21de02083bc8017 0x21f42808e0b10f5 0x21cc382800b118e) (w 0x151c6c4400b865e 0x22162808e0c90ff 0x21f2005c00b1115 0x2bb2442c8c7110a)) (q (w 0x22240c388830c0e 0x231c43e888b0f46 0x1c6c3b488850016 0x35440918db2830f) (w 0x22142658db90a82 0x231c43e84a10e72 0x39c286487d8e1e 0x18a4441450d90fa)))) (q (q (q (w 0x21ec6f98aed1102 0x17f438d800b0a1a 0x26920c3c1871116 0x21cc0c388750302) (w 0x367c181450d865e 0x1c6c44281850306 0x1434073818710ea 0x61e07989a48307)) (q (w 0x60c44687990015 0x1554683400b9116 0x221470d81388307 0xb740738c4900ce) (w 0x614382800b10e2 0x18940c0832f10e6 0x16c2005c00b10e2 0xe5c40c4181872e))) (q (q (w 0xcbe1cb8410830b 0x36921cbc3971039 0x1e646d34411886e 0x16c63ca8dd28a1b) (w 0x1f0240cc1031ae1 0x180464047c18e2e 0x21c63978bac903b 0x32aa439c4271361)) (q (w 0x1ce46ab48758e1a 0x21f638889d690f7 0x2252440c6391b61 0x182c5ea48838a82) (w 0x17fe2ff8a0c910b 0x313a443c70911d5 0x1c5c65348898c02 0x223636f8bc89117))))) (q (q (q (q (w 0x28e244ac63917d5 0x1c1c64448c78e0e 0x26c63938c1a91d7 0x2bc24ebc711179d) (w 0x1e7464b4a0d8f3a 0x2a9e38b8d6e9473 0x2c52576c73716ed 0x1ca45604af18f4a)) (q (w 0x2c5638f8d8c9583 0x37725bbc72d1bd5 0x1c244734bad8e6a 0x2f263888cac91cf) (w 0x111a5e7c3ff1951 0x1cb44fb44478ac6 0x26a639289a893ef 0x35522f6c7350bd9))) (q (q (w 0xffc2474bd58e3e 0x1bac2fc448f8922 0xb2c1fa44918bea 0x17d63028bde87eb) (w 0x222a2fcc7230bfd 0x1c1453345ff894a 0x23ae20b88ea9117 0x111a533c37515d9)) (q (w 0x6444d2444788d2 0x37245f384b295db 0x11b4233806d144a 0x2c07a83e907da) (w 0x14bc29a83fc97bf 0x64438485c297cf 0x189468b4beb8b5e 0x31263008bea9837)))) (q (q (q (w 0x23bc52f8bf9110d 0x312c5134bf98c32 0xb641318317018e 0x28d418181f705ba) (w 0x2c0e2872b0576 0x7dc11c82d8944f 0x289e0e282bb144e 0xaec513802105b9)) (q (w 0x289e0fc82f7000a 0x16bc0e286050e12 0x313e2fa863b0322 0x18ec3f8864d0d05) (w 0x1b72341c00b107a 0x65c16e4c81865e 0x325e3cb8a229913 0xc0a653c79b1b25))) (q (q (w 0x10bc2724ca9838a 0x32b621688769957 0x1fd261fc733187d 0xaf43ba87b70cf2) (w 0x16f416e86d5057e 0xbfa67bc00b0c9a 0x178218cc3170632 0x29ce132826314e6)) (q (w 0xcc47a80790739 0xf2c2ef4d0b8df6 0x2ed26a8c5af1a2f 0x355626e83e90926) (w 0x2c3e3a28799161d 0x12d263fc93718fd 0x25626abc6d70d8a 0x35be46088d9170a)))))) (q (q (q (q (q (w 0x211a471c6c511c5 0x41a6b8c121022e 0x159a6c4c0170022 0x25446c6c7f3104a) (w 0x192c2df4d9391fe 0x369636b86c7074a 0x369e39884a709f9 0x36c608582c30605)) (q (w 0xfba6e9c26b0d09 0x37761e28a53087e 0x34226f5c2370339 0x3e409d4d0981fe) (w 0x2c4448a4df3822e 0x1f0428084c49c17 0x249c70581030e2e 0x26fc10781bb03b2))) (q (q (w 0x1fc495892514ea 0xbac1a482c90dde 0x41437d8103034a 0x382e2828140898b) (w 0x242706c1031be9 0x24625f8043086a 0x21a44a5855d1a59 0x26fc1588953123a)) (q (w 0x38461c5878b055e 0x24844a2855d12c9 0x386e0be859c9c2f 0x1a843158e1718dd) (w 0x34b44344e178f52 0x332c2448015017e 0x15542c4858102da 0x86470b87930f3a)))) (q (q (q (w 0xd240d28e110702 0x253c4c3416d8212 0x387613f820e9c2f 0x387e3218a75137e) (w 0x1bbc02183b702d9 0x385c1648e1f0dea 0xbac1a38349020a 0x9f40bb416d834a)) (q (w 0x103c28d852114ea 0xec26784350a9e 0x38441c0820f02da 0x1bec37a86ef0e2e) (w 0x41470b82c91c3e 0x69417583470692 0x10c3168410820b 0x10e1dd8a870baa))) (q (q (w 0x10c2628105026d 0x2cb41a48e0d0a02 0x4403f81a505d6 0x133a021c1030e2e) (w 0x10341cc81058a9e 0x1c8446d416d8802 0x186449c43b78e36 0x44c0b644118c3e)) (q (w 0x10c1a487170232 0x4641ce44c58206 0x131602184c5094a 0x1bec706ce0502d9) (w 0x1c5c1fa81a705e2 0x13141a480430206 0x1bec1658e0c9c23 0x10c081871705e2))))) (q (q (q (q (w 0x342c09b4e0d8692 0xefc2a784cf094a 0x40c38b8405081e 0x40c09b454f8692) (w 0x5b270fc4c51c2f 0x342e08187171a16 0x21aa082c3bf0209 0x1674710c47308ea)) (q (w 0x1c7c39088ca9c47 0xd240be886c9c4b 0x162c6bc4e239c46 0x388c6bcc79d0d72) (w 0xe2c2968433084e 0x2e8c5de4e2387fe 0x10946bc87a91bb6 0x388c26783a1085e))) (q (q (w 0x261c1c5810507fe 0x342c2528dcd0296 0x19c105808100f2 0x153c53a89bf1c3e) (w 0xd042628e111c1a 0x40c38b83470692 0x372a082c5010086 0xbac0cf822f0532)) (q (w 0x4da262c103020a 0x20242a7c0790232 0xb2c02184c50466 0xbac0cf82ef0592) (w 0x41638b8103020a 0xb240cf89bf1b95 0x40c38b82ef05d6 0x83a262c1051256)))) (q (q (q (w 0xd244974a7583ae 0x2142082c105098a 0x342a262c1190226 0xd24021821712be) (w 0x81c0a0495f834e 0x69c2ff895e9a17 0x257e08181051a16 0x1e44df8a750465)) (q (w 0xb2c64a816d081e 0xd1c1a483410df6 0x40c38b82eb05e2 0x5020b6c1050086) (w 0x5b408281030402 0x133468d839894eb 0x1c5c17786fb0596 0x10e08280430206))) (q (q (w 0x10c4af820b0281 0x40c082816d14ea 0x17ec3218acc8087 0x1b7c544416d8e5e) (w 0x6c00e420b8dce 0x764348019002a 0x1aaa4afcac90b49 0x351253ac26104d6)) (q (w 0x23b2564c6d30d9a 0xdac56c4acd89fe 0x1aac11e889495b3 0x144424f4c958d4a) (w 0xbfc0278110893f 0x2af42ff4d0b8602 0x16427a45ff81fa 0x19344e74d7980aa)))))))) (q (q (q (q (q (q (q (w 0x2c2e185c1083a 0x1cf42b087749b9b 0x25be4b787769bb7 0x2c2b08563139d) (w 0x384630c83e89c1b 0x387e241847d0029 0x1662711c797187d 0x3072713c59b082e)) (q (w 0x2c4794c1d8016 0x2f2e0058bca91e7 0x3a3d5c00b0f55 0x2c3d7400f8016) (w 0x28960058a248f5f 0x1ec23dcc00b0f71 0x2c3db47b18016 0x1fd600587f48f6f))) (q (q (w 0x1fc23fbc00b0fed 0x2c3da47f18016 0x1fb600587ec8f6b 0x31425cac00b1729) (w 0x2c4e74c518016 0xa5e0058296939f 0x349a112c00b0449 0x2c6db4d278016)) (q (w 0x154e00585529b6f 0x37926e4c00b1b91 0x1b3c53d400b8016 0x1edc3f481d08d9f) (w 0x37963db87f494f7 0xf3434087b11079 0x38a65978a31088a 0x17ca715c967061d)))) (q (q (q (w 0x38b62d981dd0c52 0x38be48b81911131 0x1f7a718c47510d9 0x1aaa719c19b0f6e) (w 0x15743bd4e3588e6 0x5400c88509c6f 0xff271cc92b0036 0x7145884e3b8f72)) (q (w 0xc0c36c85e09c7b 0x1ce409484f69c7f 0x10b46554e418952 0x13943a3854a9957) (w 0x64416e4e438ebe 0x385670a8d029c8b 0x1d72504c6f51411 0x391e3a28a850dbe))) (q (q (w 0x392638d871d128d 0x53a725c5030b55 0x4e2071c0e30a4e 0xc32293c1211af2) (w 0x393637d86ed0246 0x393e66983e109e9 0xb6416d80271c65 0x351e12c8d469ca3)) (q (w 0x19dc3ba843f0d49 0x12dc16a85c49ca7 0x395638283a90c32 0x1c6c2b183c509b9) (w 0x26e63d789b89caf 0x3966382819505b1 0x1cd40ef83dd0bed 0x156c2ab881a9cb7))))) (q (q (q (q (w 0x397e3928bd69cbb 0x291a730c2650d01 0x291e1848ac503aa 0x168a562c9ef0f25) (w 0x38ea731c4330852 0x1cdc5444e658746 0x14b407989ac9513 0x253c1d4864109ca)) (q (w 0x17ea733c37b06fe 0x79c2fd4e6983ba 0x252c15888a29cd7 0x191c386875e9cdb) (w 0x21dc2e74e6f8c82 0x190420288778b9a 0x39bc4a74e718c8a 0xdec1bf8e67126e))) (q (q (w 0x39be1b289529ccf 0x39ce312861f1cd9 0x252a73ac7371c59 0x11d42398869056a) (w 0x191c387875e9cef 0x1641ef4e798c82 0x243473c894e9cf7 0x399e1bf837b1cce)) (q (w 0x338273ec36311a9 0x1cdc5d54ce18742 0x39fe03981fc9757 0x7f2740c6270be5) (w 0x12ec37e4e838322 0x191c1638c3b0e6e 0xc0225dc7170c8a 0x62415c81fd155e)))) (q (q (q (w 0x41417582ef1146 0x141438b82890206 0x12ec46a872106a2 0x39cc1bd8e67117a) (w 0x35b437d8b24820b 0x1c5c0818d1b05de 0x190c1048da28977 0x18c2f84b258c8a)) (q (w 0x368e32286430be6 0x22f41bd81050975 0x1c444a741059cce 0x7dc0c482ed0977) (w 0xa240dd82051146 0x1bf2742c5fd117a 0x17ec1ee84ab0976 0x191c00b8da31d0a))) (q (q (w 0x22f4322840f0c86 0x1bf406c88088957 0x19143238bb905de 0xdec08284ab0976) (w 0x253a082ce67117a 0x41436f84ab8ebe 0xdec1bf86410c8e 0xdec37384aa820b)) (q (w 0x414320837f0c8e 0x12ae1ef85fa820b 0x12ee36f86ef1771 0x190432387110ebd) (w 0x3a160e282fe9ccf 0xdfc1bd8e67129d 0x3a1e0e281fa86f7 0x1c74742c2bb1d09)))))) (q (q (q (q (q (w 0x39f61a88e7d1d13 0x3a2e38284951495 0x3a3608a811f1011 0x22f44518e7d1281) (w 0xdac56789529cfb 0xac400e894b08ee 0x10141448e7d055e 0x4144a0840f0816)) (q (w 0x183c736437b86f6 0x25041bd8acf8c0e 0x5f45f44105820a 0xfc40c48ada86f7) (w 0x39b6322864103fa 0xfb41e5812f1939 0x175446a83a10612 0x7ec0c481bb038a))) (q (q (w 0x103c205840503fa 0xa2403986450c82 0xad400e88a3020a 0x2b3c202840f0816) (w 0x333e66788d49cfb 0x6ec0e2830b11a9 0x1b7c373807303f6 0xad400e8acf1cfa)) (q (w 0x103c20584050512 0x34da567c8a3020a 0x1c344a74e7d8aaa 0x18ca748c9371d1f) (w 0x7dc0c485cf0bb2 0x252c30586450c82 0x1047464e939146 0x191432086330b9e)))) (q (q (q (w 0x71446a83090bb2 0x173274ac1bb1146 0x19143208e950c66 0xa247488e930bb2) (w 0x2b3e49b8acf020a 0x3a4630586711c69 0x64445e8ad705d9 0x8bc14481f70312)) (q (w 0x3a5607d88089d27 0x1ccc46a81c51d25 0x18143c586df0dde 0x191c32181051146) (w 0x7a41854e93959e 0x1e644a7412b8256 0x7a2749ce931d2f 0x3a1c46a830918ce))) (q (q (w 0x228c2ec822f00ce 0x4740828289027e 0x3a664518acf0c0a 0x3a1c4a580731991) (w 0x22f464188d5110a 0x140448683a91722 0x414144811d1d32 0x2b3c45186050b5e)) (q (w 0x103c64e8e9312a6 0xc32664c4050816 0x253a69fc30b1a7e 0x2b5c25d4e9398c2) (w 0xb1c57c8e93036a 0x8bc1158e3d11aa 0x2b3c2db85d9020a 0xc4225dccc91146))))) (q (q (q (q (w 0x375a095c2c70256 0x41414481f70376 0x228c56781910c0a 0x382a664c4bb117a) (w 0x33246674e938202 0xa2425d88bd0322 0x12ee4518acf0c0a 0x38e2567c4771331)) (q (w 0x3cc48685451a5a 0x3326207840b080a 0x222a667c5451219 0x1d7c46a83391992) (w 0x1e3c36f87330aaa 0x19043cc8d031c8e 0x103c20582af003a 0x12ec158894b080a))) (q (q (w 0x33263238643020a 0x253c56b87991ccd 0x13ec1864e99845e 0x3a6466488bc89f7) (w 0xa245674cc9929e 0x103c20582af003a 0xac44a58671080a 0x12ee66489530976)) (q (w 0x191c25087390df9 0x1e2a567c2c70c8a 0xf0c5414cc98e5e 0x1b7c5924a838626) (w 0x191432085d10b9a 0x8bc56b8e66964b 0x1cc7414e67929e 0x10142fe862718fe)))) (q (q (q (w 0x173a74dc40f0816 0x17cc49b8e9d8dbe 0x7f40dd81890322 0x39cc0398e9f83f6) (w 0xad400e86410512 0x12ec4a082b11146 0x1014205840f0c8a 0x190c74f4ea18c86)) (q (w 0x173274fc6450c82 0x8ac751c5cf1b7e 0x3a72752c6450c82 0xf0c24885f103fe) (w 0x2c941d0847707d2 0x250432286410c86 0x102c157801d0976 0x3222592c405081e))) (q (q (w 0x1fd43db813701ce 0x254c6d8810d06a6 0x18dc39a872f123a 0xc0c08482ff11e2) (w 0x1c3c55c4e9d8576 0x33dc48680e70a02 0x1dcc035806f0742 0x254c1f783e914ee)) (q (w 0x17c468183c307be 0xaec17f826f1d3a 0x80c0ef88d50e42 0x23c431b81bb03ba) (w 0x12ec4a08705020a 0x193435586430c8a 0x7423b86ad129e 0x2c9463f8289055e))))))) (q (q (q (q (q (q (w 0x103c750894b1ce6 0x852101c40b080a 0x367402c80110372 0x190c11582030922) (w 0x12ec4a086450816 0x252c1698e73164a 0x2c5448e42039d42 0x79c18681090246)) (q (w 0x17c46d1890d0786 0x173c36f86e70e26 0x7dc5228189126e 0x228c320822f0376) (w 0x367258ac6430c8a 0x19c205813700c2 0x39c32186450922 0x3a9446a8c7f15da))) (q (q (w 0x2c542f986df0e6e 0x39cc10188a31d3e 0x190c1448ea11296 0x1914207840b080a) (w 0xb4c25d8941020a 0x2c56076890c8407 0x1fc406781850db9 0x1b41aa83530bae)) (q (w 0xc0c17f818b031e 0x33e15d81f703f6 0x72592c50315e9 0x101414482b51d36) (w 0x12ec4a0840f0816 0x3cc667892a99ef 0x1c343ae8e6d1cee 0x191c14481f1129e)))) (q (q (q (w 0x24dc2fe888b0c82 0xaec19c82d90322 0xc0a667c2030e0a 0x39c66781fb155e) (w 0xa241c383391116 0xaec10185fd020a 0x38d471c4aaf8e4e 0x33c64e876d0a06)) (q (w 0xd4c09f85d71b62 0x63c0338109008e 0x291418182ff0316 0x102c20281f703f6) (w 0x17f44788637081e 0x37f2067c7270576 0x38e43d4855d1cee 0x103c20584050c8e))) (q (q (w 0x1db61c087690c82 0x1b7c3b687a5129d 0x102c32183df0bf6 0x46455789410c8a) (w 0x39c09b811d123a 0x1c1406781f1134a 0x19c14484bb1296 0x333e10188a319ee)) (q (w 0x1c4c705876d1239 0x39c076890d0a02 0x37f63b786dc8edb 0x47448e849d09c2) (w 0xc041a987f1030a 0x39b639386370212 0x3442aa814302e9 0x1c9c085849d09c2))))) (q (q (q (q (w 0x38e41e18a6e9ce7 0x327439a85030bf6 0x1014321876d1ce6 0x414322840f0816) (w 0x39b44a08937155e 0x17f40fe81910316 0x33dc4a580cf037a 0xaec38282890406)) (q (w 0xaec736813f0976 0x252c38280cf037a 0x62c0c884bb19ee 0x80c2fe828903fa) (w 0x206c1d183ec8edb 0x135c288849f07aa 0xc043bc86770dba 0x20541a98c910e7e))) (q (q (w 0x1ee400785d70302 0x127e39387b10f6e 0x1db403b807b1011 0x62c0c7849f018a) (w 0x70c66781fd0322 0x18dc1448705019e 0xaec2fe84bb11e2 0x228c67b82b71296)) (q (w 0xade117822b0406 0x253a24fc0e71115 0x254c39785119a06 0x25040828643056e) (w 0x375c46a42b78976 0x279215bc105056e 0x383a3b6c8091d1a 0x253c38685d5007e)))) (q (q (q (w 0x6240c88067126e 0x191432081f703f6 0xa240dd88a30bfa 0xadc2f481e50eda) (w 0x41410184bb1282 0x33c288895293cb 0x33dc4a587050c86 0x6ec2f489e511aa)) (q (w 0x41414488a3056e 0x33e10184bb1282 0xfa407385bd05b9 0x17ec08483c3026e) (w 0x19143218e9d0606 0x5942cb42b78576 0x1e941808e390ee6 0xce409b83870212))) (q (q (w 0x1c144d282d901ce 0x1382288c7210576 0x12742b085e98216 0x1cd43d787f3123a) (w 0xf0c0e885fb0fc6 0x16f41f88e1100d6 0x19dc15b8511032e 0x102c20286430cf2)) (q (w 0x23c43228637081e 0x192c23b87051282 0xade390894f0c9a 0xada288c72f1a05) (w 0x1aac106820503da 0x1ab44a7851112a6 0x17f4157801d08ee 0x31fc158894b0512)))))) (q (q (q (q (q (w 0x103c10180cf0c52 0x12ec4a0840b080a 0xf7a00ec643020a 0xc242fd8123023e) (w 0x81400e88d50e6e 0x102c3218203019e 0x12ec4a081050c8a 0x1cdc08d8310803b)) (q (w 0x22f425d8941020a 0x3fc40440cf803a 0x1740bd420381f2 0x53a106c01700c2) (w 0x2ac05b813701f2 0x8c4117817502f2 0x2ae082840f0816 0x13ac57e8df30735))) (q (q (w 0x102c1ef811d0156 0x2ac00e88bc8157 0x2de2a885a48157 0x235452985550419) (w 0x4142078231019e 0x2ac1ee891d0786 0x22f2082c4bb1282 0x18402c801d1c2e)) (q (w 0x2ae082890d0156 0x79c02f8057026d 0x190c2fd85f1040a 0x12ec4a08645045e) (w 0x22f408180cf0156 0x2b5c17740ab803a 0x1c5c08180ab0dde 0x2ae117801d117a)))) (q (q (q (w 0x1e94388854b0ec9 0x1014323894f1cce 0x24da067c641081e 0x2ac06741058752) (w 0x8bc56b801d117a 0x2baa00ec01d117a 0x3ec09e405f80be 0x26e427140ab822e)) (q (w 0x14cc29d881a841b 0x1c3c3ae42b78f62 0x2eaa25dc6410c8e 0xbfa275c6450c86) (w 0x128456649e58d9e 0x1c3c2508d6a955f 0x1cdc7344acd8a8a 0x3a52575c6450c86))) (q (q (w 0x1b4468b4bab8202 0x26b24b4c67112d2 0x136c17e4ccf85aa 0x383e0848b1e99ef) (w 0x385e11f82450b81 0xc22734c11d026d 0x1b9c1854e6d825e 0x128439c89a69cef)) (q (w 0x3a563dc88149d1b 0x26f25f5c3a917d5 0x43458949bd8f5e 0x1f743f84b1387a6) (w 0x3a7608e84f49d37 0x3a7e36f86ef05d9 0x1c0c45e8acf1219 0x26e2567c6ff0e0a))))) (q (q (q (q (w 0xd446744ea181da 0x3a9e03183e099d3 0x341a754c675139d 0x62416b4eab8aba) (w 0x11cc2ae85969d5b 0x193432589ce9d5f 0x47457e8cd29d63 0x3ad602e83e09d67)) (q (w 0x16fa75bc33905b5 0x1dd2673c5c319ce 0x20ca75cc55f0cf6 0xf4c5ad4ebb8f6a) (w 0x106c2ce43d3838e 0x2fa275ec46d07e2 0x70c3d84ebf88e6 0x1c343b24ec18fe2))) (q (q (w 0x12ee2a284ba9d87 0x1392762c6790fe1 0x12d416d852d0672 0x3b2603083de9d8f) (w 0x102c0ee8aeb0612 0x1aac11e86a495d7 0x3b3629a89ce9d97 0x1672767c3a507d1)) (q (w 0x1c342ea4ed18a6a 0x1672769c6450c82 0x3b5e2388ed58a72 0x1f8a76cc52d14ad) (w 0x110c1f44edb8fda 0x3b6c0e84edd887e 0x253c3d28e669db7 0x43401187b09dbf)))) (q (q (q (w 0xbf46d881f703f6 0x20ec3408e6104d6 0x23c431b881b0fe6 0x3b8e1d587b89dc3) (w 0x127a772c6e5134d 0x62c479449f8672 0xd42644ee785ae 0x1e9400e8c289dd3)) (q (w 0x190424a8ec69dd7 0x22f2763c2bb0e0a 0x3b92776cedf1116 0x3bb419c875f0dbe) (w 0x23540798ec7123a 0x1e9425d890d1dd6 0x3b7c45e86410c8e 0x80a25dc92b129e))) (q (q (w 0x24ae09d813f00f2 0x33a763c79f13b1 0x3aba76fc3491056 0xd243b28ee58a5a) (w 0x1904323894f0e22 0x399a775c4bb12a6 0x3bac4a5894f0f46 0x3bae4b08b2e9ccf)) (q (w 0x1134776c6d10bc1 0x2c644a04eef8ce2 0x134c6eb8aeb0376 0x1cdc27d4aeb8e3e) (w 0x5d4184805b03d2 0x8bc1b1811b02f2 0x63c00544fb881e 0x5644d28aed1ce6)))))))))) (q (q (q (q (w 0xaec38f88f10c6e 0x39ce1aa835306a2 0x1fdc7398c0b0b35 0x15744788637067a) (w 0xd4c73388bd0976 0x3792605c95306aa 0xcf40e1849d003e 0x46418184e11012)) (q (w 0x18dc60581090226 0x12ec2ae871f11e2 0xd4c73388bd0576 0x2e52605c95306aa) (w 0x62c00587f10216 0x222c16c80270322 0x157438f88f10c6e 0xd4c15d87050976))) (q (q (w 0x1cc1f74e7386aa 0x3bce3d1894e9de3 0xce460583891296 0x254c00e83511ce6) (w 0x222a605ce67117a 0x1d9419c8e7382b6 0x191c7578d070a5a 0x3bd625d855d0c82)) (q (w 0x63c49b8c650b2d 0x3b84714862708da 0x17ec36f8ef51296 0x42c1e184450922) (w 0x6ec0de8a311282 0x397c7428301129e 0x302c51a89610ef6 0x190c27d88d50576)))) (q (q (q (w 0x162c38f88f10c8a 0x134c207840b0b1a 0x1c1425d89530aba 0x302e4518e67117a) (w 0x12ec2ae836315d5 0x38a6079890c95d7 0xe2c3d487531de9 0x2bac46a801d0706)) (q (w 0x254c73388bd1816 0x3b8635084bb0b1a 0x3bd41e186df0bf5 0x253c0dd8a311282) (w 0xd4451a8961140e 0x235432286431dc2 0x399c45e8c0b15d6 0x1c7c25d89530aba))) (q (q (w 0xd44779838a95d7 0x1ada733c94b003a 0x2cbc3d189410c56 0x252c7338961129e) (w 0x74320864315d6 0x302c25d89530aba 0x17c46d183de95d7 0x368e13786aa9817)) (w 0x302a733c10d0f61 0x102c321862b0e5e 0x744ec4c0b8c8a 0x575caeb1d2e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,10779756650938334606390874889960962898313741484036),(6,1148555359906676919),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,1925297),(23,7674764365755724210318),(24,103366240837765),(27,8154397711225463095432),(33,123159597981865),(47,14496882823),(72,4482949852765715331843720806989957),(85,972895731307405448),(91,633901470742785174534197248204),(103,129206844883125),(109,9076798003793396162710),(112,100067639189659),(113,14161494171),(130,129207917781061),(149,74357424264358147300638888),(150,999917878962151559),(182,77077544414117043620905126),(189,67103426624814250410000526),(192,222108194734179),(193,122603130593312),(194,218259904036963),(195,46732935602212),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912193109417990),(245,4706088535477877643381044008779910),(257,129204764188806),(261,1103508914581086358),(262,2393539759583294909731088946479108),(265,4353895502396998729735),(274,4649056922774018572332),(294,1108005919353659542),(297,810740302977540228),(308,531454995955310607),(310,140753663131817),(323,140753193312401),(331,33853833920188962826453008),(333,936844941103079560),(337,1085481871150817420),(347,262471398990104467993576652804),(354,14905230450026009223186),(360,9335097462319832473764),(363,32988905898004),(368,756686656652083240),(373,103366241058964),(378,140754468380820),(382,34088551759894),(386,531454996156563478),(388,104465886920854),(392,1107989974220185750),(396,531458295094239270),(401,155039394127890),(407,224307217989731),(409,118211795779765),(411,9334908288592877338778),(428,1432213958991274030),(431,140203437580460),(445,53332018855953),(455,80273342496835),(459,216060880781411),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(473,11953940565911115702276),(475,17047142519),(478,116561924366468),(479,125358017388676),(480,125358554259588),(489,463926292795170823),(490,12027736550504854511622),(495,117661570228358),(496,126457663250566),(501,1031424932129833108),(506,125906229469331),(508,6161744002556537618502),(510,15053020595190753755202),(512,112709740839044),(515,113809252466820),(518,120406322233476),(520,16107995241),(547,69826572378191),(549,1153054008510218409),(550,572024230469492830),(561,609136020754362200886062203014),(565,123314603042287727034376258),(575,15053047628335000698926),(583,131956429430928),(584,1071984270166769830),(591,103913848496181),(597,609138438938087858917432672390),(605,1925216),(610,123155436830816),(612,990910679573102740),(616,633901773527669425848832401556),(623,51682885550102),(626,1153060608667254972),(629,1058473471284535465),(634,999917878962077846),(637,129207515930792),(646,140204712960173),(648,1148557009174192318),(651,968378385771675798),(658,680108418610380838),(659,999917878961668231),(678,138553499295956),(679,11342610567),(681,2352989796563120464672618579156998),(692,311992929939422362203222278210),(699,9408893443614701092999),(728,1148557009375518910),(730,15436906723),(741,604186376475677435718452682900),(744,1062977070777794724),(747,1416241616446957777358985134688689933623803908),(755,77380661420841874503426226),(756,4353854987594686193683),(758,5071206587893929989214439466221718),(762,495452590638030889),(764,572019281996062790),(767,972894629648474259),(776,51682885648454),(808,1639371844329701452),(809,1639371844329504812),(810,1639370194458083372),(816,633898146676441616215547707565),(819,73752924623204367514050724),(820,1135039063399366828),(821,1080994217999302828),(822,1135039063399170220),(832,13503521126143398363182),(833,980486596373007170792585642030),(834,13503584176538181550126),(845,1080995317645164718),(846,1144046262788145326),(847,1144045712428351662),(858,46733271162933),(862,77380661380308928101482672),(868,9445872508951536042172),(871,69825297104947),(929,1819523526945357882),(935,74357940935341591244529842),(945,9408812373322977894598),(947,35667149065308140458000406),(950,9076856534643418120324),(957,69826371108926),(958,9408947495607060906156),(967,1153061708313116862),(968,138553766617157),(981,1751936540138848260),(982,12617965744),(983,1769950938648330244),(984,1787965337157812228),(985,140750106255527),(986,1751958533056086060),(987,1823994134176776196),(988,1842008532686258180),(989,7748447747163028619411),(991,3252489),(992,120960709206197),(997,3252503),(999,3350807),(1005,3219749),(1006,3252517),(1008,3350821),(1010,3252519),(1011,3285287),(1013,3350823),(1014,1769972931565568044),(1015,14352044320389790793794),(1016,1783483730447679532),(1017,14499618272979467206722),(1018,1819512527466643500),(1019,1842030525603495980),(1022,14794766178158820032578),(1025,140750106263615),(1027,3350847),(1028,129202415255684),(1030,3252549),(1033,3252551),(1035,14942340130748496445506),(1036,99515802632276),(1037,14610298737421724516418),(1038,60480052568102),(1039,1153060604975915181),(1040,1801509128435875898),(1041,1837537925454839866),(1043,34088551882790),(1045,139102516601013),(1046,80273342496875),(1047,756685010740740136),(1048,1026900988382969956),(1055,954843394345042004),(1056,138548264091780),(1059,1143994578694602878),(1060,1080944183911415920),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1064,1008886589873487968),(1065,130306356584580),(1069,9076770962401871954055),(1070,8634116662475879710870),(1080,9408924972110828724393),(1081,9445872495206566863053),(1082,9445872508951535780027),(1083,73753182904656193365115084),(1084,810728206269186100),(1085,7969961830873688367239),(1086,1139548159779504309),(1087,9445872500154570481852),(1088,15053034108739421585474),(1089,9445872508950864920789),(1090,4685981958111746252841),(1091,3984965149812410720297),(1092,59380540940324),(1093,32989040254996),(1094,77380587620358628872519861),(1098,32946918338680239438708780),(1111,62126970707985),(1122,972895729294164103),(1123,3984965149814021595204),(1135,1148557008905740469),(1137,54429382639636),(1139,3984965149811403989012),(1141,468429892288651341),(1142,9335065929974743187652),(1143,3837377668281373466665),(1145,19275956037725488262696618095085256710),(1146,73752887527039391577047177),(1148,8560329705973257527462),(1150,8560329705973257527465),(1152,77380587633871627382128813),(1173,1058464671835955350),(1197,531481387187494994),(1198,531476438915391510),(1199,1153045214430691535),(1200,69825297276990),(1201,1148541614803321040),(1202,56631157776406),(1203,1071984270166614182),(1204,38387748713329811161538622),(1205,1153061708313116883),(1206,633901773896676373164203933900),(1207,4686004479955556556822),(1208,1013432525396541492),(1209,51682885394454),(1210,531458844581601302),(1211,9445881522748330311893),(1212,50583374045204),(1213,9408852906269715611798),(1214,17114521813),(1215,116558367064148),(1216,1067452075250319412),(1217,1067469667436363860),(1218,9445872512251077689564),(1219,15705039020),(1220,1148557009576755388),(1221,1013430876733325493),(1222,12950091770787864870978),(1223,977373484559269928),(1224,9408979022453115945148),(1225,140204712886453),(1226,1148541614937571544),(1227,140202833838296),(1228,508967237945262128),(1229,140200014823574),(1230,4280113054992770301988),(1231,1148553157192073366),(1232,140200014921878),(1233,9335137996365948010692),(1234,30240126828564),(1235,135255031472338),(1236,572017632124526614),(1237,4686004479957704302662),(1238,50583239688212),(1239,53332018757652),(1240,69822679752751),(1241,9445881522748867313852),(1242,6863004042621361627236),(1243,69827176546366),(1244,2435213424755130548228),(1245,1112523260997050516),(1246,3173137230899041058820),(1247,128655344148649),(1248,30240126607365),(1249,9335178535359059820653),(1250,9335178535356911689821),(1251,139104663273524),(1252,1143996227424780340),(1253,1080945831702069300),(1254,1130508518354239582),(1255,262470492037476332793191841836),(1256,1148557009375584445),(1257,1098995419684708499),(1258,1107986125593690175),(1259,77380587534779238151790760),(1260,17181958320),(1261,8781695141208258961583),(1262,1148522370866495638),(1263,12282306695),(1264,47834460618772),(1265,140202833264782),(1266,4686004471159463534630),(1267,4280113054991763529764),(1268,633901773675270397285614624942),(1269,122602056712224),(1270,1053947328648847525),(1271,1148546560659218604),(1272,14429905077),(1273,135252212367507),(1274,1085495064887853192),(1275,423386197419933718),(1276,4280113056093489889316),(1277,1153060607592603709),(1278,1013428677844189334),(1279,572022030171070526),(1280,116010759012502),(1281,9335052421375286984858),(1282,1153061707440652496),(1283,572019281996005438),(1284,1153060608667254963),(1285,9445818463007429755049),(1286,140203907694773),(1287,1044934630963486856),(1288,10134519894),(1289,968374537145335958),(1290,1143997327339405366),(1291,9408947493956988068030),(1292,12617900199),(1293,9371954918370892693659),(1294,76775054650753708889129102),(1295,522463190534496276),(1296,2271904730338006202848682145497134),(1297,9445881522749001547998),(1298,262468981064678267941168398340),(1299,19275956131821928861193880229355241508),(1300,1139539361270243502),(1301,9002970490152766570589),(1302,1148557009039925461),(1303,522450545815232548),(1304,572010484829143110),(1305,9335097462319832735908),(1306,531458844581601318),(1307,35062833733974059618172948),(1308,9408979020804452245685),(1309,74357940971350594772189332),(1310,75566866777478066511241399),(1311,4949492321115697447244426442874962),(1312,38387896309805347179839569),(1313,3837377660034230853670),(1314,4169419053361002782758),(1315,77077654932443652016119958),(1316,76473634987712128990462130),(1317,522468140014780469),(1318,53332018872373),(1319,1153061708312993982),(1320,55529833930793),(1321,423386199433461815),(1322,140750240481341),(1323,62128917282848),(1324,9445818464106941382829),(1325,140204578291884),(1326,508960090515308561),(1327,55531511914578),(1328,4280059002999135305748),(1329,1026919676791791668),(1330,1026920776303419446),(1331,1153061707843035311),(1332,1098981675453816996),(1333,8634116660276118233255),(1334,860257356004376686),(1335,508960088904769544),(1336,508963939007643716),(1337,35667149065299893718212646),(1338,508963937866604583),(1339,508962288934977606),(1340,1098977826827509908),(1341,252559716987521837668862312452),(1342,4280081520999218651204),(1343,522470888793849876),(1344,53332622876704),(1345,609126650398519927660924878935),(1346,9445881522749001547966),(1347,8560320698775009263749),(1348,1040432131183288470),(1349,454892702174330888),(1350,1107989974219931699),(1351,8449599696438547349637),(1352,122058542530583),(1353,9371909852130196578344),(1354,75566940623001156706558099),(1355,77380661380310027613225132),(1356,522470888928092180),(1357,53332153114677),(1358,9933226007),(1359,1085481870748164238),(1360,1153045214564941905),(1361,522464290046124082),(1362,122055791108238),(1363,66498779337639292866560134),(1364,508963939007643656),(1365,9076897086833086128283),(1366,10067542025),(1367,1139534415213011140),(1368,113260906021007),(1369,680108420758126662),(1370,999918976795885710),(1371,4686022498755535421487),(1372,9002984003701568995476),(1373,4280131071041755045924),(1374,1031423831812767891),(1375,9445818464106941358256),(1376,4058752127208035762198),(1377,132506856145073),(1378,631424986976139924156146180268),(1379,959359089606967336),(1380,572019281391935567),(1381,10810269458237556883522),(1382,9335065929974877429893),(1383,129207046168693),(1384,972895730301067411),(1385,468429892288282644),(1386,9408893443612553420948),(1387,12685058222),(1388,1153061709118619873),(1389,9003074083391569952837),(1390,4353927054535982620710),(1391,9003038032051945513128),(1392,1107994922022486151),(1393,1144046262788087982),(1394,4353900032387120152614),(1395,9261373532570748764310),(1396,9445872513900143747292),(1397,15771435095),(1398,454893802491289620),(1399,1098997068482363525),(1400,1139539363686178961),(1401,140753663508668),(1402,1153045214162247888),(1403,9445818456959042117839),(1404,74357424264358147099336872),(1405,9076838540034976899143),(1406,14496743557),(1407,508963937061052424),(1408,15302557813),(1409,1153056756819443887),(1410,633901771608996313068376571972),(1411,140753193369745),(1412,631423777755100336306609701014),(1413,1153054011463008439),(1414,1040435979809603759),(1415,1148557008704356542),(1416,56631627538470),(1417,35667149065317486306836487),(1418,1058462464221552659),(1419,140200014921894),(1420,4353900032387858489382),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,56630687973398),(1424,9076843046387410083975),(1425,51682885672982),(1426,140752589611216),(1427,609139043659283615057878253734),(1428,124807187701924),(1429,108308875313160),(1430,124806717800596),(1431,56631157776466),(1432,9445800442560801079501),(1433,130303671771268),(1434,9408852906269715513494),(1435,8892371100950437871782),(1436,73752924623199418436657316),(1437,468418346275381265),(1438,62129655119889),(1439,131956697014313),(1440,1040432131183132807),(1441,9372026932528314458153),(1442,999903582626168977),(1443,1031423832416747653),(1444,9445881522744773197999),(1445,42540427933790804778689814218281549996),(1446,76473819410093227761827990),(1447,1040435979809628310),(1448,100615380787239),(1449,4685981960860727042096),(1450,122058073038998),(1451,140749770711190),(1452,9408893420522138075286),(1453,56631627399206),(1454,9445872497403912102053),(1455,140200014946454),(1456,468430991934390280),(1457,1148550411835990193),(1458,1135039057156775977),(1459,8855391997672062066729),(1460,792725353370058887),(1461,140753193271468),(1462,38387748641262869798314016),(1463,77380661425339424065429681),(1464,139103925936302),(1465,138551150149807),(1466,1035926876180766772),(1467,391858251249369095),(1468,9076870068535266418886),(1469,9076838540037124833391),(1470,73752444949314401467441285),(1471,12282282134),(1472,77380661402831873436532908),(1473,17114259634),(1474,17114259637),(1475,140753663074477),(1476,9261364533069014925476),(1477,77380587570812985120686244),(1478,77380661402828025145704620),(1479,125355601207437),(1480,454917442998018089),(1481,633902378027486234306999091369),(1482,119990241451739539201769476),(1483,8855473082259450224692),(1484,1144039658134085701),(1485,9002826357370692731013),(1486,1139511323186765957),(1487,125356540239926),(1488,125358553505876),(1489,138554573095017),(1490,15302295669),(1491,125356406022196),(1492,16913301609),(1493,129206911672454),(1494,571993285661066193087746924678),(1495,9408924972111030050985),(1496,454896551270432809),(1497,140749770719407),(1498,9003002017000365129797),(1499,860283745827127432),(1500,1098981675319574661),(1501,9445872505103177916584),(1502,508963939007627272),(1503,508960089911697440),(1504,6087948019062310453316),(1505,56826191711672146827321412),(1506,1080994217999302821),(1507,1080994217999442085),(1508,633901773896662859063968047278),(1509,2150190453584585897409895756611588),(1510,9445881522749001416894),(1511,138553499295951),(1512,128655344148625),(1513,12617908287),(1514,69822476669742844266422359),(1515,572022030372397118),(1516,4685896383670841393178),(1517,9335151509363249086643),(1518,4169459613798752714829),(1519,157908632631870382021973398417985130274837),(1520,42041906573270440252408935167459459104),(1521,62129588469808),(1522,4353927053985890770982),(1523,123314344747336099095494722),(1524,53332018855968),(1525,3837386693624247787561),(1526,531458844581347347),(1527,508967238012108817),(1528,522470889196527684),(1529,69825498669088),(1530,572010485097603104),(1531,9445881522747390746814),(1532,633901768398830479985848262697),(1533,12818825270),(1534,5192923331761572848961158693486764),(1535,1076422440328495152),(1536,531470389923471382),(1537,9445872510600199241915),(1538,936862533758886028),(1539,1153061709319749847),(1540,17114833111),(1541,9408924974310187778217),(1542,1026918033095172228),(1543,108313439215748),(1544,7268539641978946363428),(1545,130307430326437),(1546,10067443733),(1547,140754603065566),(1548,77380587633871627382005948),(1549,15436415081),(1550,1416257952161376868510977119390625790215700524),(1551,4353679326865501896711),(1552,1144034165945630846),(1553,1148557009710989502),(1554,1067415241476603984),(1555,140754602655920),(1556,17181368496),(1557,972895730905170070),(1558,9408965508355497582782),(1559,572024230804594735),(1560,5704802357),(1561,572022030170726447),(1562,1148557009576886460),(1563,33853944744784538091667500),(1564,35062833733974056664997893),(1565,1098981675453816980),(1566,9408979023553701462238),(1567,1153061709319749815),(1568,522476387627212836),(1569,9408979020803647135934),(1570,30239858483222),(1571,4353679326866038972454),(1572,463926291520200745),(1573,4353900032388126400519),(1574,4280131071041889673252),(1575,463926290647785513),(1576,2353021987840693798823959604543492),(1577,4353900032388126990415),(1578,139100503318676),(1579,9445881521099733917886),(1580,138553432137854),(1581,860252403705200678),(1582,4280131071041889673284),(1583,119687567288490562035482690),(1584,139100503318692),(1585,141299458900022),(1586,4280113054993441464356),(1587,972895729294057607),(1588,807168341448901064183173414918),(1589,69826908086366),(1590,120958426792043),(1591,17248010352),(1592,35062686146509022329151556),(1593,9445881516150925017278),(1594,16443154516),(1595,4686022498754260246607),(1596,140204713033911),(1597,108312969494662),(1598,3837107435808439205893),(1599,1026940575633997924),(1600,1010195948648322625541547638834),(1601,968378385771700374),(1602,860257356004376670),(1603,972895723387936791),(1604,4280099517803394138117),(1605,819752446477123600),(1606,14610325770565971460142),(1607,522476387627212868),(1608,572022031244574779),(1609,698225990771489792647470661644),(1610,2292184663457042605729569818902594),(1611,9408979023553500029150),(1612,2150187984959095415146879673450502),(1613,74357830281905344559374511),(1614,981902380337037398),(1615,140750106321072),(1616,3837386668332527419400),(1617,1153054008510218385),(1618,73752887684684622807072900),(1619,9408924968812025708689),(1620,4353895502396998885398),(1621,1153060606586691772),(1622,121510263562405),(1623,108308875231240),(1624,604180029024783576819063898120),(1625,77380661402831873436410028),(1626,122408425186410819356295234),(1627,119688342092277903713206338),(1628,1004420928631717972),(1629,3837386691973973729321),(1630,140202162446517),(1631,77078245480477032680317118),(1632,53332622442513),(1633,1130537659036631188),(1634,9076798001593969074199),(1635,1153038064986783760),(1636,9445881521099197178046),(1637,1080983771162443888),(1638,609136625549358428175966994566),(1639,3394583752918373408805),(1640,633902378359595187678180262094),(1641,8523395679932774531204),(1642,9445881522748665798861),(1643,936845491261546636),(1644,604181540181999570305777287332),(1645,9335137994716412084412),(1646,130307430326404),(1647,4353900032388126875727),(1648,109414628261968),(1649,88859848090739691953127463),(1650,1148557009375502556),(1651,5922750837791199965689772211765252),(1652,100616454529047),(1653,139103321890964),(1654,76473782561672966145056988),(1655,9335065929974743072916),(1656,77380661434358717948068013),(1657,633901773527633376708029382800),(1658,140754468815031),(1659,3505273226209220026406),(1660,8523368657784919343254),(1661,468429892288561160),(1662,981901280825409620),(1663,1080989266169634856),(1664,140204713001143),(1665,1148557009711120574),(1666,139104396066999),(1667,62128917299232),(1668,118759403692165),(1669,84024698282161779601981458),(1670,4169450606599229276177),(1671,14496702599),(1672,531486885349703759),(1673,8855513613009849483408),(1674,36876591452319024235061298),(1675,4353927054535982596183),(1676,468430991934488644),(1677,14496727175),(1678,51682885648406),(1679,81919790997589),(1680,9113515823514512384134),(1681,76473782561661418051346605),(1682,572019282331623472),(1683,1416257952161376861082128031654718503565901868),(1684,67102983902949884310978694),(1685,572022030170832955),(1686,62128917299217),(1687,959370086871089300),(1688,73753367372096930460377261),(1689,6936790980428728860757),(1690,131952670482472),(1691,62128917299292),(1692,9003074085041173471396),(1693,55012323650655255618715782),(1694,9076770979996407218326),(1695,74357424264358147099312296),(1696,508966138500882480),(1697,797199263834407016),(1698,4686022498755535421519),(1699,140753394712749),(1700,9003002018649968648388),(1701,4280113054993777074212),(1702,1053946779027325073),(1703,1148538863406612520),(1704,4353927054535982620759),(1705,73753108933009770930413745),(1706,40545916528959928835857149559910826054),(1707,54432000286740),(1708,55531511914516),(1709,4280153591239049781284),(1710,522469789684899860),(1711,38387748726837310703419442),(1712,38387748726837310703460402),(1713,1062977070777794597),(1714,1153061708514320574),(1715,34088551882774),(1716,75566940623003906559590578),(1717,9003002018649834406021),(1718,9002898420463094104198),(1719,138546921259060),(1720,1144032512986611838),(1721,36876591452319023630835765),(1722,1144046262788145329),(1723,9445881516150320775343),(1724,999917878961578119),(1725,1153061707238989974),(1726,125906632220841),(1727,1040435979809603750),(1728,1130525566757953671),(1729,77380144848956864486310063),(1730,47834460618805),(1731,1139534415682830552),(1732,116560313360519),(1733,9003042531802678108308),(1734,311992929976338370547801489474),(1735,9408911461862038323398),(1736,1013431976714756304),(1737,76771438557433324471173196),(1738,77380144857966262831538351),(1739,1031427680908943508),(1740,9445881521099398504670),(1741,69825498636355),(1742,71939646596776409689276550),(1743,14496727063),(1744,9445872513900345131181),(1745,4169432579004298559535),(1746,508963939276185677),(1747,9408839397120100843670),(1748,75323526398020),(1749,9003056070092773687460),(1750,17114734761),(1751,9335065929974743187604),(1752,531472588476825619),(1753,9076770979996205965462),(1754,92918800089233),(1755,2576128490155799620174094440783916),(1756,9002984002601856114836),(1757,9445881518899099820187),(1758,118209647952019),(1759,887308094182588581),(1760,5152341178370962201361577613508743),(1761,5963320608758734235036160794886150),(1762,1153061706366836926),(1763,1040457421293019305),(1764,15089819494550180372486),(1765,128655478358188),(1766,1293597046759004971236982133828322460260745252),(1767,8191336258459235664014),(1768,16108011625),(1769,13503584176538181550119),(1770,633901773896676369865131942062),(1771,12752183462),(1772,927845989125062799),(1773,572022031244812375),(1774,3837314627233714200584),(1775,1008923978503471252),(1776,1013431976379072695),(1777,73752924623204365970473093),(1778,262463237744553761983627837444),(1779,1837537925454880826),(1780,131957436235919),(1781,10773348927599706152964),(1782,125906229543045),(1783,9076770979996205891767),(1784,140200014946439),(1785,118761685688467),(1786,118758598410373),(1787,1108003718115508390),(1788,9076798001593970114583),(1789,121502545199184),(1790,314472437570251251481435430962),(1791,436900847076040773),(1792,4990047236500344315675665480597638),(1793,12752224305),(1794,92918800089223),(1795,1085494515132055688),(1796,1076422440597127248),(1797,123709353525384),(1798,2576128491667288936085707345477676),(1799,83020040822866),(1800,55530706485316),(1801,7600954875310838702214),(1802,77078356160951922109956285),(1803,4280113054993776877613),(1804,30239925518358),(1805,53332488618001),(1806,8818336396986193051784),(1807,8634089656273022886021),(1808,131951059804241),(1809,1148557008301703351),(1810,14362787959),(1811,53332622811168),(1812,129206843777045),(1813,74357719601440899416244374),(1814,9076870067985376010409),(1815,8412679160296561352741),(1816,138548129570897),(1817,247607956756593339174915981316),(1818,508967238012510256),(1819,572017632325853246),(1820,1008926177124515936),(1821,262470492037476332790507159556),(1822,463926292795285545),(1823,35667370430758766541848598),(1824,999917878961954963),(1825,633901773675279406685503455420),(1826,4280099517803394310164),(1827,77380661434355422500454590),(1828,17047535735),(1829,1153045214430683344),(1830,118211661512887),(1831,67103352950438941372235908),(1832,19275834343267866352692088810019897350),(1833,38387896309805347112812623),(1834,3984951630218375176245),(1835,69824827506767),(1836,454896551270432813),(1837,8560329705974398263431),(1838,119687567288493311217205314),(1839,572010485097619518),(1840,13503521126143398363185),(1841,1067476821644869837),(1842,2150158272886700103058918511525892),(1843,119989097627488584571437060),(1844,14429618312),(1845,4990062091780815668180820811907206),(1846,118210252169382),(1847,129205435555966),(1848,1099007517265797332),(1849,418867754385711137),(1850,1071983720276615337),(1851,1108020211259728038),(1852,1153060608600088764),(1853,117661570228361),(1854,122603130593372),(1855,468400752277356561),(1856,74357830308926942525276326),(1857,3837377660034230853640),(1858,4353895506245625225257),(1859,3837386668332997222408),(1860,463904850171043881),(1861,50583374045237),(1862,123709488275639),(1863,16443597029),(1864,4685981958111477760041),(1865,123709353427077),(1866,1472713363241877508),(1868,17114685621),(1869,1319612968828518444),(1870,122060287959238),(1871,135802303979684),(1872,210469755947025351500909035524),(1873,604186074354943536044875022504),(1874,9003069581441411481768),(1875,126457663250599),(1876,18777597050402363529304283675741339692),(1877,572019281593294880),(1878,90713736257556),(1879,572019281593335895),(1880,2292182188181463838263381710028846),(1881,127008492945623),(1882,126457663250575),(1883,851244104804614164),(1884,4686022498754864357455),(1885,1643872141999194156),(1886,468427692728123400),(1887,62128917225504),(1888,17613609726801645310645872814238875652),(1889,9335178530961617551548),(1890,119688342123810798424244268),(1891,17114603696),(1892,117661570228375),(1893,508967238012370989),(1894,17614238568165740802326436309092384812),(1895,468429891953074246),(1896,436895898468458528),(1897,1139539913710534820),(1898,53331683287072),(1899,62128917159968),(1900,121503618965536),(1901,262474118076930293647676858374),(1902,57180980633668),(1903,139103992996021),(1905,15089819496200320204806),(1906,995365344221339735),(1907,2353021977261412141442458062061574),(1908,8117540287059636330629),(1909,572013783833829438),(1910,4538430527368699109414),(1911,38387748713329811161595942),(1912,468418346409598993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178274bc1cd1625 0x4f2770c26704de 0x140458a413d8202 0x19c03681390f62) (w 0x1f3258ac0e711e2 0x9c779cd0b001e 0x28d416c804f018e 0x3bd615d888b1ace)) (q (w 0x4dc28080350779 0x175477bc4050276 0x39c0c48191126e 0x191432082db05b2) (w 0xae43738aeb123a 0x1ce4641830d117a 0x2bac48e8acf0246 0x2b5c1c14acf9146))) (q (q (w 0x21a277cc01d045e 0x19c6574efb82fa 0x13e409c85d50786 0x243425085010e26) (w 0x39c322864101e6 0x3a1a657caeb123a 0x1a843f88297162a 0x2504319835306aa)) (q (w 0x1cc439a8ea512a6 0x228c31b8caf0dbe 0x2c56575891d117a 0x12c42ea87131219) (w 0x1cc2cb83f10742 0x19143208b1508ea 0xd4477c88a30976 0x63c0c8818b126e)))) (q (q (q (w 0x222c08e82d90312 0x3be445e87050576 0x24741a88acf11aa 0x3be258ac8a315d6) (w 0x305416d4caf86a2 0x76c15c876d00fe 0x48c39c8309061a 0x2c54575891d06a2)) (q (w 0x305665788bd0e0a 0x39c09d85011c51 0x6ec03f820e9c53 0x48408b83031012) (w 0x38a4390801d0212 0xaec44582d90312 0x2bac48e8c1511aa 0x32bc45e8705162a))) (q (q (w 0x305676f894e962b 0xea44a58627126d 0x17cc1e183ed14de 0x7144a087350bf6) (w 0x12ec32286430376 0x254a657caeb123a 0x3a6639089e51d32 0x17ec1ee8203026d)) (q (w 0x32bc4a080670e6a 0x190c74c81bb038a 0x305446a8b150c8a 0x3bda60acaeb123a) (w 0x243274cc3330206 0x2bac48e8e99182a 0x228c575891d023a 0x14dc6ac89b4982b))))) (q (q (q (q (w 0x8bc0738135041e 0x26d625d801d0462 0x11d41fa810507e1 0x20403c88691012) (w 0x202625d806700fe 0x24c5408b691df5 0x4dc07f8203136a 0x1014115892b1012)) (q (w 0x1634021890d003a 0x305408e8ea58976 0x252a60acaeb123a 0x24dc1e186271552) (w 0x7c439a85fb0be6 0xb640dd89410322 0x1c8415d8a351d0a 0x247425d86450c86))) (q (q (w 0x3b4a554c70515d6 0x6240c889371dee 0x1b3c16d82d901ce 0x2b3c1b28953129e) (w 0x2bac48e8aa911aa 0x22f44518705162a 0x2aa446a4acf982a 0x24744518acf0246)) (q (w 0x305445e8b1515d6 0x1b3c737830c9553 0x14dc6ac4acf8572 0x4042ea890d126e) (w 0x76c373876d007e 0x19143208309061a 0x39be1b187390976 0x76c3b6807f026d)))) (q (q (q (w 0x39bc1b187390612 0x1c1471482df0312 0x3bd23b6c739159e 0x23c43b688d50e42) (w 0x1c1458a8aeb123a 0x1db65548c15117a 0x4240918d6711a9 0x2c54575891d0eda)) (q (w 0x2e423b6cc15117a 0x238e0c883a911c6 0x1db419c8103019d 0x1c5461d88d49553) (w 0xcc0fc81b5195e 0x228c115813700ce 0x1db419c82eb0312 0x3a64486422b9552))) (q (q (w 0x3a94575891d0456 0x8ae575891d023a 0x1db419c801d0f59 0x152c761894e9553) (w 0x190420784050c8e 0x2b3e19c84bb0b1a 0x1ab258ac191126e 0x14dc2cb4b91848a)) (q (w 0x252c714c473182b 0xd441c4894f0f46 0x12ec3b68339003a 0x12c41f385969cdf) (w 0x17ec4d283c317be 0x32bc4a081f10e6a 0x39bc51a8e850376 0x23c432286370c86)))))) (q (q (q (q (q (w 0x23543908aeb123a 0x22f438284bb1552 0x16bc51346378456 0x14b469b48f18322) (w 0x1e8c38787651296 0x12ec32086471cf2 0x1db419c8647929e 0x18de4518637121a)) (q (w 0x20443484751829 0x26940c4820f10d3 0x253e25d801d01ce 0x6ec4a78869026d) (w 0x741c18351146a 0x2aa446a87210976 0x8ac45e876d0672 0x191c48646378c6e))) (q (q (w 0x18de3b683390c6e 0xce400e8bd30601 0xaec39081090eda 0x247431b812311aa) (w 0x8ae11588bd15d6 0x13f231bc3a91339 0xeac77946478df6 0x2b5c25680ce8edb)) (q (w 0x155427d40cf845e 0x269458a82da845f 0x8bc46a82bb01e6 0x12b438180cf117a) (w 0xf82067c8a30456 0x13dc39a840b0a4e 0x2434250850109ea 0x2bac48e8555019e)))) (q (q (q (w 0x1740b9422f8456 0x8bc07d8bab029e 0x33c486850109ea 0x2bac48e840f0462) (w 0x4da067c22b0aaa 0x16c0b9422f9012 0x8ac2aa892b136a 0x3e40a78203019e)) (q (w 0x33c117840f0462 0x375c70984fc8407 0x1ce4526849306c6 0x1554575891d0816) (w 0x22f406784bb0456 0x2b3c082422f8406 0x1c0c15d82db135a 0x3cc25d8537095a))) (q (q (w 0x8ba082c203117a 0x33c08288d513be 0x80e20583e0820b 0x80c117c079027d) (w 0x140427a84f70e6a 0x33c082890d0942 0x8ac2aa8aeb123a 0x33e575891d023a)) (q (w 0x2692082c0f50f61 0x189406742038312 0x24dc7478e708457 0x12b406785fd0c32) (w 0x4dc08489f68463 0x157410b80e70376 0x254c0c48081134a 0x1ae460585cf0916))))) (q (q (q (q (w 0x187c49b894b0e26 0x247402188bd0c32 0x190420584050c86 0x12ec2c6801d0c8a) (w 0x8ac45184eb11aa 0x8c4486860d1282 0x2aa00ec0cf0bfa 0x17342e78c7b0402)) (q (w 0x367430c89370e26 0x228c00e8e5b0a02 0x243430689410456 0x191406785fd0462) (w 0x76321840b0c82 0x33e224843f0d55 0x7f2100c57b1c45 0x4343dc422b8056))) (q (q (w 0xebc63884b28463 0x101628786dc875f 0x1254205c3a9096d 0x1c0c54c440f8e06) (w 0x12ee36887768917 0x236a205c7030815 0x2fec4c48947169e 0x74a275c7110692)) (q (w 0x13ee0fc81fd04c2 0x158c271810909d5 0x14c0fc44eb8886 0xd243d289d68a4f) (w 0x190e1b58b0e8c83 0xb12322c71f1bb5 0x1dd2404c19d043a 0x74a434c7650e76)))) (q (q (q (w 0x37ac0ce81fb0436 0xd243d648a389f6 0x22f65bf88d88f5b 0xe2246ac6a51291) (w 0x1d0c36e490d8512 0x1f8c3ef88a28e87 0xff248ec7af0f6e 0x38243c9492b8746)) (q (w 0x3a1c6f581f8926f 0x264c46d4941838a 0x37ac0fd494b91b2 0x38243c7494f83f2) (w 0x1cdc399894692a7 0x804461499d861e 0x80645588c1116a 0x29fa162c7b70589))) (q (q (w 0x42c45149b58e06 0xff43f087eb0f72 0xf141f283cb0a66 0x2c8c00480510836) (w 0xeac24a871f09ba 0xeac1e28e3a93af 0x12d44eb84b6944f 0x275e20784950e06)) (q (w 0x24c44ac86e910f9 0x252c1638b5f061e 0x230c4cd88aa9297 0x1e941c6494b9296) (w 0x3b1c4ac4a998692 0x264c4984aa99532 0x2bae554892f159f 0xbb41c3874913d9))))))) (q (q (q (q (q (q (w 0xd2443e87a51532 0x1c5415c894d161f 0x24a445d89350dba 0x103c4eb863f0c7a) (w 0x1c7c38184b50a5a 0x273a207c01d092a 0x1b721e8c3d10382 0x9411549d78636)) (q (w 0x10f42228c248457 0x12d429b840e962b 0x281a207c4950e06 0x2d325afceef16a2) (w 0x7942fb4b4d803a 0x1d844e683869757 0x1cec642830c939b 0xd841194bdf8dd2))) (q (q (w 0x302e00e830d06b6 0xf1415bc0f1056d 0x31f2638c009184b 0x3c44dc4c7d8042) (w 0x137402880c70012 0x32be59184950e3e 0x3676010802703f9 0x376e31f863d0db9)) (q (w 0x37ae21e84450d49 0x1d944968b15056d 0x1bd43d287a31bb6 0xd241778b050572) (w 0x39c00487030e22 0x1c7c26e84b10a5a 0x25346124b05892a 0x31c26e8051160a)))) (q (q (q (w 0x2424a871f1646 0x26e2582c2d3081e 0x125438f84dd00a2 0x233258ac0091646) (w 0x1fc2612cc5519d6 0x2a646ef428b8516 0xa2455681fc9c13 0xd2417581891c12)) (q (w 0x103c07384d3095a 0x3826591810905a6 0x253c51382fb13fd 0x1edc3ef83a90746) (w 0x125438f84dd00a2 0x4dc0338e139646 0x12542598b230212 0x382458a8703129a))) (q (q (w 0x2c8c06384b30052 0x39c00484950e06 0x2c1658282d3081e 0x24704c0f51d41) (w 0x62c11c82d69c47 0x39c639e83fc9cdf 0x39e63bd8779088a 0x27fa747c0091371)) (q (w 0x62c2eb8a2706a6 0xaec08589a50322 0x2c8c38f84dd00a2 0x1c0c25a84b70836) (w 0xea448e49ff892a 0xadc259491d8052 0x19c1e283cb123a 0x4240048703026e))))) (q (q (q (q (w 0x125438f84dd00a2 0x2c8c06380e71176 0x13741f28e129d33 0xa4709c4950e3e) (w 0x2c8c06388bb0012 0x3a66582840f1d32 0x1c7c26e805118e1 0x2c8c06388bb092a)) (q (w 0x1c0c2078e990966 0x194a582cb05092a 0x64447382d7048a 0x27fe0c789fe98e3) (w 0x2c2c49c4e99934a 0x302a750c01d119e 0x1d8446b86e90dea 0x3a843868cdb0cca))) (q (q (w 0xe1a750c7a509ca 0x3b0e4678ea586c6 0x1de40c283170fe1 0x1d8439d86dd156e) (w 0x3a841e58ec30e1a 0xb6c0c8818b0672 0x42458a82bf05ba 0x14b43d284dd1646)) (q (w 0x31ac24a8703096a 0x11340e94ab78e3e 0x9843f68ea10fc6 0x1b5415e83390472) (w 0xb7416b81fd03f2 0x2adc0c783b1004a 0x1374028810918d6 0x14b425b8b230e3e)))) (q (q (q (w 0x74e24a8703096a 0xaec4d28ddb13fd 0x125438f870303a6 0x341449c41d38012) (w 0x26e24ffc01d119e 0x2fe255bc05101ea 0xd4c6954bf98752 0xaec0c585d69d43)) (q (w 0x2c1407981d29d87 0xb7415f8b1483a7 0x125425b81910762 0x19942ea4ec78e06) (w 0xf2c49385b310ba 0x2c8c084818906c6 0x12dc1d0871f09ba 0x1c3446684950e06))) (q (q (w 0x3b1e00e8ec7124a 0xf940fc8b510d9d 0x4244668ec705ba 0x12dc591871f09ba) (w 0x2474c84950e06 0x6447614ec79252 0x74c0798ec69d87 0xf940fd41d3960a)) (q (w 0xe0c18482890376 0xb6c19c88d906c6 0x13745918109057e 0x125438184b70e3e) (w 0x13ec29983d09d8f 0x98473787f10fca 0xb740fc81fd057a 0x1374028818f004a)))))) (q (q (q (q (q (w 0x12dc20d8b230e3e 0xf4624a8703096a 0x241e88ec71629 0x1440048e09129a) (w 0x1c7c591849509ba 0x2c5604c806487a3 0x25341e880f31d31 0x74e00481d3160a)) (q (w 0x2429b8e130965 0x125438f870318d6 0xf466578b23018e 0x205c14888431cc1) (w 0x39e4222873f0fee 0x71429a877b0ef2 0x12cc5f88c3305f6 0xa40138d9d03f2))) (q (q (w 0x103c65783d10042 0x125426e8b230012 0x74c38f870318d6 0x1cfc18b877887a3) (w 0x125452683d0960b 0x9ac35441d383a6 0x363a1e8c28d03f6 0x30ce31386870b66)) (q (w 0x106c0048533144d 0x14438184b5096e 0x2c8c24a871f09ba 0x382640b81809b3b) (w 0x1d0a709c3c50796 0x1d0e1e28e13102e 0x1d0a730c1810db9 0xb6c0c885330676)))) (q (q (q (w 0x246ce82bf05ba 0x1c0c25a84b70836 0x367624a871f09ba 0x376c39982b9133d) (w 0x4246ce88d312a2 0x1c7c381840f1646 0x2a126cec1d3092a 0x1fc2737c73306ca)) (q (w 0x195274cc291051a 0xa3c1454ec78842 0xf2c1f2891c8517 0x24760638e8e851f) (w 0x3672769c4dd00a2 0x6042024caf995e 0x12dc0c8841b144e 0xaec6ed89a5096a))) (q (q (w 0xf2c381871f092a 0x143c18d8822880b 0x1c343ad85d48637 0x3d40c789a48a1f) (w 0x1d6c3db84048eb7 0x3b7e49584b29b3b 0x42c00480f31b39 0x15ec54b4d9d821a)) (q (w 0x7449e89391266 0x12cc6ed82b6952f 0x7f40fb83e505f2 0x24a455488ba9deb) (w 0x297c64782b69553 0x264c4974ef78752 0x1b7277cc931116a 0x3bf617f8efb8642))))) (q (q (q (q (w 0x1b740bf832302d1 0xf8c4a780b305f2 0x25c15b84b307ca 0x8fc120821b043e) (w 0x1f443e28ef5033a 0x1edc3ef87b10fae 0x5fc0b440978012 0x1fc414582390476)) (q (w 0xbe436e83230e82 0xe8c513894f037a 0x2aa415b84b307ca 0xf2c0c080970512) (w 0x36742078703078a 0x74c24a871f09ba 0x1f7c3d887d70fa2 0x434004810b0f6e))) (q (q (w 0x22ea04bccaf1646 0xf1477b40b398da 0x1c0c04b81d3892a 0x103c086810b0012) (w 0x125438f84dd1b3a 0x103c0788caf1646 0x32bc59184dd1b3a 0xb6a04bc4950e3e)) (q (w 0x289c15f874313ae 0x22fa10fc4951c26 0x230c45b88c119ca 0xc8e29b80968517) (w 0x1c0c2598dff09b9 0x25c207c4950e3e 0x315446d40978646 0xdac2d843239186)))) (q (q (q (w 0x25623a0c8b9117e 0x27bc5e643238646 0x1d7446b86650e66 0x74386874515d2) (w 0x1e5c3ca892c8f8b 0x21b42328ef08fa3 0x1f5e3cd8ca70b4e 0x30fa10fc3cd043d)) (q (w 0x3ab45c549d78f2a 0x2aa632b86c90672 0x289a636c04707dd 0x2332513c3a3079a) (w 0x12c2934ca7987e 0x13c02381f88a4f 0x27fa293c52709c6 0x87c3eb4aa99552))) (q (q (w 0x2aa44ac894d125e 0x87e1d08c6f0012 0x255449c87c512ad 0x1f14526821e8f8b) (w 0x12dc6ae852d0836 0x31bc2aa8495096a 0x1e8c554421f81e6 0x235c3d28cf48f8b)) (q (w 0x1f1600e87c5125a 0x11ec3ebcdd902f1 0x169c1b1811b090e 0x23644aa892f0f4e) (w 0x12dc29683a10f8a 0x87c2ae80f3096a 0x20d210fc555092a 0xec415f8c710f62)))))))) (q (q (q (q (q (q (q (w 0x12d425b82dd18ca 0x64429380f30322 0x2438f8097043e 0x1ab210fc703092a) (w 0x329c49847c5883a 0x175401c82529553 0x11ac3e283fc84a7 0x1ccc1b28c228f8b)) (q (w 0x1d82653c8cf18cb 0x329e3a28ca70e1a 0xafc15e8bcb0bc1 0x23440c7818b0db2) (w 0x1cbc33782d705b6 0x308c3c783390e66 0x2bc43eb4ca7994e 0x236c6c9811b0876))) (q (q (w 0x245548bfb194e 0x267a3ebc01d0aaa 0x1ccc08d8ad90dea 0x1f5c4ac88d9125e) (w 0x234a3ebc41b0a5a 0x744a8894d1a02 0x1e643d28930933f 0x25643cf892e9553)) (q (w 0x12dc6ae87d71552 0x3cc4cf8495096a 0x267e03381fa8faf 0x1c7c3818a4d0fad) (w 0xfba3ebc097092a 0x1ee45138ca780da 0x19c40c286dd057e 0x11941d58c950ed6)))) (q (q (q (w 0x7467a4caf8b4e 0x24a455086a499cb 0x2332550c6390c76 0xff440d8ce5195e) (w 0x155400484951542 0x32be2b185610aba 0x33d60c5833d05ad 0xc345edc66517b5)) (q (w 0x7a45b8873710ba 0xc240bc805b04fa 0x249438683630236 0x106c65787a5119a) (w 0x1c0c25a84b70a5a 0x15742aa84950e3e 0x7410f87d7012e 0x2a863d28aa08faf))) (q (q (w 0xe0a3ebc0f30fad 0xe8419c85d5049e 0x7ea657c4b705b6 0x4dc033807b16ca) (w 0x21040d78caf01ce 0xc3415c86e7059e 0x7a42d9873710ba 0x5e40dd805b04fa)) (q (w 0x236408d83630612 0x125438187d71276 0x87c35080970aaa 0xafc3dc421f803a) (w 0xb741d888810faf 0x64425a84b711ce 0xafc221820c995f 0x12dc16e8caf0762))))) (q (q (q (q (w 0x3cc0c88009092a 0x1c0c10f81910a4e 0x83604b84950e3e 0x602068c10b01a1) (w 0x6f436e84490bca 0x2c410840507fa 0x3c3db87b91d86 0x1d6c19d815701a2)) (q (w 0x35745bb871f1bb6 0x12dc20d82bb05b6 0x62c24a8703096a 0x42c271421f934a) (w 0x208638685d2880b 0x71474287730bc9 0x7143b78c80995f 0x87a640c3030602))) (q (q (w 0x83404b800901e6 0x87c0c88186843f 0x1a1c740420d841a 0x1e3210fc72f0b66) (w 0xfb26c9c73306ca 0x17926cec3cd00da 0xf944514dd9838a 0x3346ffc4e3163e)) (q (w 0x1f7c3f483ab0f72 0x2438f881707fa 0x12d425b841b1aba 0x13ea740c4950e06) (w 0x1f3401580250fce 0x177c066810f1372 0x3a04221844909c6 0x12dc36c80090e3e)))) (q (q (q (w 0x20223f3c703092a 0x10fc65348098fbe 0x149c40488170886 0x106c3f380070002) (w 0x1c0c25a84b71aba 0x1f9e00484950e3e 0x24bc4668c611169 0x8343f380969013)) (q (w 0x1d7408d8b4c8fcf 0x336c32b87a1069a 0x2a844a4434d8e22 0x14b429b8929069a) (w 0x155424a8703096a 0x22ec49a894d11a6 0xd363f3820d012e 0x1f9e45a87a1117d))) (q (q (w 0x2a863b586711cc1 0x138a5a6c24303f9 0x31b6221843f18da 0x1b44a7804f09c5) (w 0x31b440b87df079a 0x1ba41864c6d8002 0x33b41b1811b1412 0x260445f87e70e1a)) (q (w 0x329e45a88b71156 0xd241c38d530719 0x336a676c01d0e22 0x233c46688d70692) (w 0x1e8c3d2892c9aa7 0x329e6538d5319da 0x87418b808702cd 0x32c368877706ae)))))) (q (q (q (q (q (w 0x138c2ef817f0382 0xf8c23b88a3129e 0x329c5508c9507ce 0x20143f487df0f72) (w 0x1fbc3e187d5102e 0xff43f988250ace 0x246ed841b18da 0x357425a852d0e3e)) (q (w 0xeac24a8703096e 0x32e24a8703096e 0xc440b3c05b1a41 0xd8c08d8179117a) (w 0x32c46083e791b2 0x25c106834d0aaa 0x17940dd894a8197 0x8046b7810909d6))) (q (q (w 0x110c224856309c6 0x1c0c25a852d0196 0x83404b84950e3e 0x47c42040cb8916) (w 0x29e45ac81150403 0x256438a82c7168e 0x74460893b11b2 0x1f7c3f48dfe869b)) (q (w 0xa3c271448b818e 0xa400484951372 0x230c61f88aa851f 0x15541a68aa9184a) (w 0x122c147434d81ce 0xa41d18c6d102e 0x149a147c009092a 0x32416283eb0312)))) (q (q (q (w 0x241118ddb126a 0x1bc42e642c581ce 0xb16162828e87d7 0xada245c8d3051d) (w 0x246ce84eb81d6 0x309445d828e900b 0x115455848a381ce 0xc240bc838b0172)) (q (w 0x46c3d281370b4e 0x309445a88ab06c6 0x1c0c45184b30a5a 0x39c2aa84950e3e) (w 0x2e61a685630ac2 0x1cdc1478b611289 0x46c09b80671476 0x230449d88d90e2a))) (q (q (w 0x15842b180b9129a 0x74073871f069a 0x2e6065820d012e 0xd364618c651155) (w 0xb1222ac55d0aaa 0xa42ab855b092a 0xb162ab855b0916 0xb14245c5370965)) (q (w 0x1c0c38f8455092a 0x32c05c855d1ade 0x376205cc20d012e 0x1e3c45c8b750cde) (w 0x1d1456c836b0e5e 0x384c6fe40cb8f4a 0x42c16184e30602 0x230c2b183fd0f72))))) (q (q (q (q (w 0x22ec63683ab0196 0x1554004871f116a 0x12d425b841b1aba 0x325a162c4950e06) (w 0x250c514872f0d2a 0x1d7412c8a9715d2 0x7438887450ec2 0x2494574892c88ab)) (q (w 0x11563a287d108aa 0x195c3e8c6270b99 0x24f44a389570b66 0x2fb222ac71108aa) (w 0x198c24648a38216 0xd242d384e5160e 0x2b3c00e8993127a 0x11246ec84550d42))) (q (q (w 0x2aa46c6843b0886 0x11262aa80090166 0x11561618dfd1145 0x252e24a81811dc6) (w 0x1ee4015802503f1 0x7144a54a979b62 0x252e40b83fd152e 0x158c004849518da)) (q (w 0x24a415c8b0e9563 0x1c442248ab11bb6 0x14b46ae871f058a 0x12d425b841b0742) (w 0xb1600e84950e06 0x278c1c3827715ad 0x4243cf8aeb06d6 0x25646c6844309c6)))) (q (q (q (w 0x9de497894d0e3e 0x31b413b85631295 0x106c162894d1182 0x12d425b8d5d0a5a) (w 0x2424a871f0e06 0x22e410f88be858b 0xbd2224c8b71186 0x2b541c3494b9552)) (q (w 0x2ac61a489e3803a 0x70c271804b129d 0x1f6e3ed87af021a 0x19bc36c8c5b0f1d) (w 0x2b3e0e28dd90bc6 0x3632575c5070271 0x252c2244b0f8a76 0x3a645a686a88893))) (q (q (w 0x6f46e987f10892 0x1b744a782c10376 0x1ec43d5832f0fb2 0xf341f183e50f72) (w 0x20ec2b383fb0a26 0x2424a87db104a 0x1aa64a588c28893 0x39c01480eb0891)) (q (w 0x112624a84db163e 0x5a23a0cab10e81 0x7dc0ce8241047e 0x2bac0bf87411d32) (w 0xbe44a7806700e6 0x144c28a86dd0582 0xcbc3ec856707f6 0x1ec43d587d5104a))))))) (q (q (q (q (q (q (w 0x31c08687db0f72 0x11242718acf0212 0x2424a84d3095a 0x2aa401484b10aaa) (w 0x32a0b4c0e70d52 0x37740338aeb1562 0x5a422184e30212 0x134c2568aa90d52)) (q (w 0x5a60738555092a 0x1c340bfc5b30fa1 0x22dc45c8981117e 0x90600e835e833b) (w 0x261a119c01d0465 0x7442e42f9803a 0xfee00e8a3a86bf 0x2bca224c01d11bd))) (q (q (w 0x744f64513803a 0x1d0600e89ee8a2b 0x2c1a3e8c01d1615 0x745b547d5803a) (w 0x217600e8b708fb7 0x2e3246fc01d1451 0x7400a494b803a 0x261e00e8bba802b)) (q (w 0x2f424f4c01d13d1 0x7400c49ed803a 0x6e00e801a8033 0x2f222bbc01d0aed) (w 0x743be49ef803a 0x28a600e8ad48efb 0x2b0a143c01d050d 0x745064a3b803a)))) (q (q (q (w 0x28e600e8a38941b 0x3412558c01d16c5 0x746804ac3803a 0x2b5600e8d4c959f) (w 0x3752575c01d15e1 0x744df4af1803a 0x2bce00e8e1e937f 0x2b12583c01d1b95)) (q (w 0x745354ac5803a 0x2c2e00e8e1494d7 0x24a200ec01d148d 0xe8c40b4a4799d6) (w 0x291c51384550302 0x39c0048495033a 0x2d1e2b185610742 0x158445d80eb144d))) (q (q (w 0x205c32786a6969b 0x6040c287f11d32 0x11540de877306a6 0x291c5138db11146) (w 0x2424a8b47169a 0x5a42b1856101ce 0x2d1e381871f058a 0x2cc2858009161d)) (q (w 0xb140b484b30a5a 0x125405c871f012e 0x3b740f6820d0e06 0x25c10682c502d2) (w 0x1c0c0f680b90e3e 0x2cc2b188048167 0x291c38184950966 0x83405c82c501ce))))) (q (q (q (q (w 0x20120b4c1ed012e 0x125425981691176 0x83405c82c50e06 0x7b404b80b30ac6) (w 0x2a841608e9882d3 0x24aa587c6a50d5a 0x1ee45a6c0e7148e 0x2d660048029018e)) (q (w 0xff420a841d161d 0x1edc5ac88bb033a 0x31c08687b90f62 0xe840148b4709c6) (w 0x1c7c381849502d2 0x83405c82c50012 0x25c05985630ac2 0x15845a6416983da))) (q (q (w 0x2c4c54b80b30ac6 0x5a40e2871f0012 0x2e404b820d058a 0x22ec4954b0f83da) (w 0x8340048a97161e 0x25c05985630ac2 0x2e40b481c51626 0x22ea587c71f03da)) (q (w 0x2c3c25984eb148e 0x158c0b481c51626 0x125416280e70166 0x83404b871f0e06) (w 0x2ce0f680b90012 0x39920b4c2c11df9 0x25c05985570ab6 0x138a523c0090052)))) (q (q (q (w 0x1254523810d144e 0x155c05c80090e3e 0x291e0f680970166 0x291c49a844912a1) (w 0x112604b80b30aba 0x190e46186431171 0x1d0a1acc3590db9 0x376c1d18e131df6)) (q (w 0x42c06488a309c6 0x1c0c24a86430892 0x1554004820d0e3e 0x2cc2ab855d0172) (w 0x24aa224c1ed012e 0x25c05985570ab6 0x2438f8b13152e 0x1d0e0f680b9038a))) (q (q (w 0x1d0c31d83cb1bb1 0x7b405c871f0892 0x2cc38184950916 0x2cc381849514fe) (w 0x3241ac88a28167 0xa454b87b9037a 0x39740c28c6d100e 0x155c2ae855b07fa)) (q (w 0x25c38f84950746 0x25340f68009041a 0x253414787030166 0x156c059820d0e3e) (w 0x122c0f680970aae 0x1ab2147c703092a 0xd663528685051a 0x138a224c1ed0171)))))) (q (q (q (q (q (w 0x2b5a245c10d079a 0xdac3c783870d2a 0x61422a47438f3e 0x31b41fe881b0f72) (w 0x1d0c4ac85610ac6 0x25344608945125e 0x83438f8703092a 0x7b404b85550012)) (q (w 0xa4224828f0166 0x11260898840830b 0x2b5a0c2c3a30309 0x1e7c4f1838b04f2) (w 0x125440284b284f3 0x230222ac1850e06 0x11541f9856304ee 0xa3c0598009041a))) (q (q (w 0x614259850b0a5a 0x7b404b8703092a 0x3b7a059c0b3129a 0x1e3a0c2c2b70f72) (w 0x383c09b427984f2 0x1eac3ec894f00ce 0x7146d88c7d1626 0x125407380b30172)) (q (w 0x7b4004820d0e3e 0xa3e00a88788167 0x125405c8a7f0589 0x7b410680970e06) (w 0x59c0bc40b38166 0x46c1b18309061a 0x1c5461d40b9858e 0x2ca0b3c925119a)))) (q (q (q (w 0x363215bc49514be 0x125452f42c59b6e 0x6341aa8e0c88ab 0x70c29382c105fa) (w 0x23020c6c10d16ee 0xf4606434d869a 0x190446688090f5a 0x33921f3c3e7184a)) (q (w 0x230445587438f4a 0x83429b83e7116a 0x16dc0f680970aaa 0xf9e15b852d0166) (w 0x12da402c537056d 0x190413b480789d6 0x16dc00484950a76 0x3be405980970a16))) (q (q (w 0x83415b852d100a 0x32c461427783da 0x155438f82771182 0x201477c83e7012e) (w 0x7b410682b70a5a 0x6360c684ea8197 0x632106c3a90165 0x158c15b80090e3e)) (q (w 0x83425b80970196 0x1c0c05983e7092a 0x213204bc2b70a76 0x2102065c0150036) (w 0x64427418d8036 0x323a106c0150036 0x2cc04b82778752 0x2b5c1c340978e06))))) (q (q (q (q (w 0xade1588c288167 0xe2c1c38341137d 0x9e21f3c36b0f3e 0x223a13cca290f3e) (w 0xaec5bb464181e6 0x1f6a495cdc9100b 0x28a63d382b1170e 0xe2c1c683470481)) (q (w 0x2b5c1208386948f 0x291e5238299054a 0xa3a559c3c31565 0x902147c01b0032) (w 0x2c3e1c3838d054a 0x18b40d1865b0b9d 0x2d1e03583ee9627 0x21225a6c097114d))) (q (q (w 0x377c107811900fe 0x1e343c9879f04fe 0x2b5c37786f50482 0x365c4df82f1068e) (w 0xfd46be81a70e2a 0x2d662aa84d31272 0x1bbc37a8649126d 0x2cb417885d506fa)) (q (w 0x24ec0d387151b2e 0xe8452b8593148e 0x155438184950966 0x39c13c892f01ce) (w 0x36b45ac42798aaa 0x9e607384ad04f2 0x115413c80f31181 0x196c2e84279969a)))) (q (q (q (w 0x230a22ac62d0346 0x9e44ac493781e6 0xddc00e427992f2 0x268437a878c803b) (w 0x2d36399811b06ee 0x2c3c5acc343137d 0x112a5b0c79913b2 0x6c4174a399472)) (q (w 0x1e6451c4b63802a 0xbd43204a398692 0x1c0c24a84b501ce 0x9e45b08799012e) (w 0x4640d288468c83 0xbbc6ef82eb0596 0x12b438883491a3e 0x163404b88a909a6))) (q (q (w 0x2c1c0d1821896d7 0x25e45b5893696e3 0x39c07986a896d7 0x35f43a48b4a8d53) (w 0xa6440f89bf13d2 0x1c441a48a9904da 0xe1c1ad89be84db 0x26fc5d9435b871a)) (q (w 0x2d2e1ad834310ba 0x19045b586a90969 0x9e613c8703092a 0x5e21bcc3791aed) (w 0x29e08c80a71b9e 0x24aa320c6df1375 0x312c6e146a9892a 0x26ee3148daa9257))))))))) (q (q (q (q (q (q (q (q (w 0x63600a80190319 0x5e22edc5db03a1 0xdc43c78b6b9bd2 0xdc64a582330e5e) (w 0xdc25bac66f0f1d 0xa245ff43719af6 0x2e1e29b827896ef 0x3be404b83e71a9d)) (q (w 0x2e365c382790a5a 0x2ece38a81a71375 0x2ea4fcc18913f1 0x2d844474bbb813e) (w 0x2e365c688c1012e 0x12dc1f483cd09d5 0x8ca275c703092a 0x21025e4c29d0552))) (q (q (w 0x12da5e8c8a713be 0x159c20d88291b92 0x24ba2b3c50b1b1a 0x2e1c414c89b16c2) (w 0xa9452d4bed812e 0xd6c6c9838b16e6 0x23625b9c79f06ca 0x31944484bff96c2)) (q (w 0x31945b94c0d914e 0x155404b8c0d17fe 0x2dce5c68bed05a6 0x66a2edc5db0db9) (w 0x208c3ec86dd0b76 0xcf406887b90f56 0x12dc015833b02ae 0x1407989a505b6)))) (q (q (q (w 0x2dcc17b88050576 0x1c7c3818495171a 0x55e13c850b012e 0xdb61b9836d0465) (w 0x2d2a1b9cdc7128d 0x9e446d85371552 0x55c4ac80971152 0x24c4554826c9047)) (q (w 0x55c4ac80971152 0x3adc1c34b73970e 0x144c214848c971b 0xce42d387d509ca) (w 0x3cc21d82db1552 0x230c40282bb0ace 0x208c5c3893116e6 0x14b40ab88ff12b2))) (q (q (w 0x1c0c24a855504f2 0x16ec18d86dc82af 0x55c20742798f72 0x322413c431b8a6e) (w 0x9e625b82dd05b6 0x159e26e80511c45 0x15ec1b58d7b0165 0x223c591879f0212)) (q (w 0x377a059c0971136 0x12b44bc80e707ce 0x208e591810909a6 0x14b44c983e7125d) (w 0x55c18d80b31046 0xf9c5b088c087cf 0x2ce18d81570166 0x2cb44a286290ba5))))) (q (q (q (q (w 0x1e4438a81a70796 0x80446c43e78742 0xf1451388068403 0x201e2998703092a) (w 0xc6e18d80971051 0x2512411c70d1321 0x2ca414c7911b8e 0xa941c5499181e6)) (q (w 0x229a596c79f06ca 0x725b9c891159e 0x2ffc5918109165a 0x38ca596c09716e6) (w 0x12dc015823f04f2 0x42c4d282db096a 0x2cb415d88051646 0x1c7c38184951322))) (q (q (w 0xc6c0598157012e 0x645b140b38012 0x32e00c80ca84f3 0x174a18dc82911b1) (w 0x2172102c20503fe 0x2e621adc35b16ae 0x20a61e183cb06e6 0x211c1fa81d31279)) (q (w 0x14409b807f00f2 0x2c8c08480c709ba 0x55c38f8703092a 0x25c05988a911fe) (w 0x2ecc4a341d381ce 0x13741d083cb1732 0x1c7c3818495096e 0x25c05988a902ae)))) (q (q (q (w 0x2cc49b81d383a6 0x2a2437c88fc926f 0x62441089589323 0x236c31485b3134a) (w 0xf2c4148b99128e 0x137449b84b70742 0x2cc45481d31186 0x1c7c381849502ae)) (q (w 0x367c59140b3812e 0x12b42c6855d0a0e 0x99c0e8415789a6 0x229a0e9cdb11146) (w 0x39c0ab889b19d6 0x74a0abc0b3012e 0x122c3dc810b163e 0xff405c87e91122))) (q (q (w 0x224c2aa8561102e 0x227c1b18b4e8173 0x42c40348298796 0x42402888291122) (w 0xeac05c8b2309ba 0x55c25b84b50836 0x1254449888f1cae 0x2cc04b871f0e06)) (q (w 0x55e0ee8d7e8173 0x24ba136c7a504d9 0x2f42403c8cd18aa 0x23641638c0b024a) (w 0x19040cf81a519d6 0x2e6c5e8482985d6 0x22f418581250dbe 0x23641b081d5058e)))))) (q (q (q (q (q (w 0x201c414834915ae 0x26fc06a8336900f 0x1eb41a481a510a2 0x20244ef8363058e) (w 0x236219bc8cd125e 0x3540ba47ad84da 0x1dbc1aa85da81ab 0x2d2a2edc3010606)) (q (w 0x13146ef48098f4a 0x11dc2758bc2898b 0x2c1c4aa82af10da 0x9b43c8893b1452) (w 0x365c0cf81a5098a 0x2426984ad05d6 0x1316059855d0ac6 0x3c4075848b0309))) (q (q (w 0x1c0c24a80e7100e 0x158400480970e3e 0x616059855d0ac6 0xeac1f384050f71) (w 0x14ec1fe84b70916 0x1314403834912f2 0x25c38f8703092a 0x15742b185610012)) (q (w 0x2f42262c1850166 0xcde19b87ad04da 0x464275c507027d 0x134c256885100f2) (w 0x3fc07c80b30aba 0xf8c64a47ad898a 0x42c16184e31542 0x12dc1d583a90f72)))) (q (q (q (w 0x25e429d881707fa 0x2104514804512aa 0x1c7c381849504da 0x2cc2b185610012) (w 0x131407f80f9030a 0x3e407f83370f5a 0x157404b80b9098a 0xa9417c41858166)) (q (w 0x1f6a19bc387071a 0xcdc1a58343137e 0x23043d6c7a5098b 0x2cc2ae8185116a) (w 0x14dc20741858172 0xbac1038382881f 0x67c084813705f2 0x2bfa403cb2305d6))) (q (q (w 0x19c4aa886d07ce 0x4dc5148db509ba 0x1c7c24a8b230212 0x103c4038349125e) (w 0x13aa1f3c0b9030a 0x134c2568b230212 0x201e207885100f2 0x289c1e5810b0635)) (q (w 0x13741e180090a66 0x12545918979096e 0x201c136871f0e06 0x75c03c820e900f) (w 0x3e407f880683af 0x61405c83e701ce 0x260431686b687cf 0x22d2403c8bf116e))))) (q (q (q (q (w 0x1eb41f38185081e 0x2e605c83e71182 0xeac25b802107d9 0xf9e1d58e64830b) (w 0xf9a207c7eb03a1 0x19e43bb48298722 0x77c3148214917b 0x25e61978d5e926f)) (q (w 0x1cdc6e38ae31c59 0x28a66c280b8944f 0x25124ffc9ff1275 0x2b0c4964b2d9012) (w 0x7745bf4b4b925e 0x34a25b1c3cb165a 0x19c09b8d8906da 0x119423d848707de))) (q (q (w 0x2d5422a87a70b4e 0x20244aa44878236 0x46c5b189ff090e 0xf2c6e38b2c890f) (w 0x99c3bb49ff8786 0x1794368804f039e 0x289c59686711a2e 0x1a843b489ff09c6)) (q (w 0x20264048790839f 0x20240e78555090d 0x1c7c24a84ad0752 0xe8405c82d3012e) (w 0x106c3f987e30a5a 0xe4405985630ac2 0x155408d8b551452 0x73c74580b8839f)))) (q (q (q (w 0x1fc06a8106839f 0x141c09f813b06c6 0x2e416984d3095a 0x3560e7811b0aaa) (w 0x2334083c7ad11b1 0x356059855d01aa 0xe1a0e7c6790d4d 0xd8c3d2848790ba)) (q (w 0x229c448811b16aa 0x15542ae80d51136 0x264206ac0b3012e 0x3b455b48098c56) (w 0x30c459184b709ba 0x2e438f8703092a 0x1c341f5499181aa 0xfae574862d0cae))) (q (q (w 0xf2c18d87a506b5 0x1c7c26e83c30212 0x1e9c15b431b892a 0xd5a1adc955056f) (w 0x2c8a1abc7ed1002 0xc6e4c880d50636 0x1e44188dc7109d 0x26e40628afd027e)) (q (w 0xea41e585070212 0xe4426984ad0756 0x1441e1831b1322 0x2c8c24a871f09ba) (w 0x41e083831b81aa 0xc6c08385371199 0x3542b38b22820f 0x125438184b50e3e))))))) (q (q (q (q (q (q (w 0x33ca083c0b9020e 0x1e945618b5710ba 0x42444888a715d6 0x35404b81071646) (w 0x388c25a431b8a5a 0x14405c87030636 0x2c8c24a871f09ba 0x293444d40d581aa)) (q (w 0x41c05c849501aa 0x395472c40d5812e 0x1fb444086dd065e 0x1fac133876f06a6) (w 0x176c18183010fc6 0x1c0c24a84db0796 0xbdc00282bb0e3e 0x105c1f441078ac6))) (q (q (w 0x1ee41f383fd0637 0x41c27181850216 0x125440280970e3e 0x1c0c06a82f7000a) (w 0x2cc2b185610172 0xf9c3dc8978820f 0x39e20c2c3ab0752 0x1ee43d887f106aa)) (q (w 0xb74582802b047e 0x3614258841b0aa6 0x41c5298b230216 0x125440282bb0e3e) (w 0x2cc38182f7000a 0x125452580d50172 0xe22059c0b90e06 0xd440ab40b99476)))) (q (q (q (w 0x1c7c68b8777127e 0x35631e863b0c7e 0x6ec0ee85e1127d 0x16fa083c63d0c76) (w 0x24fc6e389350752 0x18e438f87031a2e 0x2cc450863d0c76 0x2ecc49a4157812e)) (q (w 0x1c7c68b893f0752 0x2cc450863d0c76 0x362a1f3c3a1012e 0x323c25b893501ce) (w 0x105c38a8934882f 0x1b7415c83e7191e 0x25c450863d0c7e 0x22ec38f8703092a))) (q (q (w 0x2acc4ce43e78166 0x18ec06a8d1702ae 0xaec46981070572 0x18f424a863f0dba) (w 0x25c450870307ce 0x17da04bc71f0166 0x39ec10b40b38b5a 0x41e0d182d081ab)) (q (w 0x1aea0abc68b0be5 0x103c5f342d18d22 0x103e3d08ae887cf 0x105e32b862d0b9d) (w 0x211a258c1131099 0x1e4420455380f2 0x214c2e7456380fe 0x297a2edc5d30acf))))) (q (q (q (q (w 0x2cc43ae46918a6e 0x8dc353480192da 0x173c01f8852900b 0x72c2f048538ba6) (w 0x6a41de46758cea 0x252e659894a92f3 0x214a4c8c51b0a95 0x3a7a4cecd971652)) (q (w 0x29ac0ab49b9834e 0x27fe37887490466 0x28a629f8547051d 0x259c22c8bc901a9) (w 0x7745448809059a 0x112608c844881ab 0x17e2404c66f0921 0x37a43c94a4b8796))) (q (q (w 0x1e041844a5382f2 0x38ea3c0c1dd1cea 0x1bac2e94ab3879a 0x4642584ab78dbe) (w 0x46408988468963 0x2cb60dd83029647 0x892598c33917a5 0x16aa5b1c30304ce)) (q (w 0xf0c4044b738902 0x2e1e74d819a9013 0x32a4adc72512b5 0x174a5cdc5810b12) (w 0x63c7614bd18312 0x1c9465784dc97a7 0x309613a89e897db 0x2d7a614c28903f9)))) (q (q (q (w 0x2d7e39284e10212 0x170262ac4751675 0x90262dc5af0322 0x323e3c68c6d8a1a) (w 0x1d143c5845d1799 0xe1c40f82f8994f 0x2ff44f44a999532 0x27b414f82ab0e92)) (q (w 0x1fdc64042ab8712 0x32be1a5835e97fb 0x1ece18587b31a7d 0x239a659c27f0611) (w 0x345a4fdc2d713f6 0x1c2c6b94ce58e52 0x33ce32f824099db 0x1d7c1c2865f05f1))) (q (q (w 0x341612881b29a03 0x345e2d88cf31365 0x36fc1de834b1955 0x189c2e685cf0082) (w 0x347e2d9870d0cae 0x1a1c2d88cf30d6d 0x32ac1de4cf39562 0x186c4924d218362)) (q (w 0x2cfc67f4d299136 0x22a43108956967f 0x34fe34a851099ff 0x223a6a6c6950be5) (w 0x8426a7c8bf0c42 0x69c08389bf14d6 0x34826a9c5b31afa 0x347c2e785cd0692)))))) (q (q (q (q (q (w 0x227438685b30cae 0x13142fe8c1b114a 0x12b4312861f0c32 0x2a6c45f4d1f812e) (w 0x1044452892d1aa6 0x1e94312861f1ba2 0x25c2fe8d1f0f46 0x347e07982029537)) (q (w 0x2a8a690c11b16ad 0x183404b4d5f8576 0xd2c1208d3e9adf 0x2d240954d3f90ba) (w 0x4ae163873306ca 0x3b9a5a4c2f90171 0x1a2c42e4d7384be 0x21d451d468b8d6e))) (q (q (w 0x26760d3899c90eb 0x1cbc1198a6b1a99 0x35de31280969a9b 0x362e34386891841) (w 0x38aa6c6c65f0465 0x18146264d978e6e 0x3a8c12885ce989b 0x20260dd88089b3b)) (q (w 0xd7a69cc6271a71 0x46c09f4d9f86da 0x16042c48cca9b57 0x1bc47514dbf987e) (w 0x2f4c16c4dc38eba 0x372e15e89ce9b93 0x373e3ae842912d9 0x3aa26eac06d14dd)))) (q (q (q (w 0x2dac0064ddd8ce6 0xb6a006c3770236 0x1b40fd4b6b8d9e 0x29414284aa9bfb) (w 0xec60740a58152 0x12ae2be8da68153 0x2b32607c2c71bd9 0x46c2584acd89fe)) (q (w 0x369630a8da48963 0x36c256cc79f15b1 0x14040554da78e5a 0x228e39688a28157) (w 0x326a20bc70d082d 0xe545124c9b8e6e 0x32263848c88944b 0x3a1a6a8c7291aa1))) (q (q (w 0x1ccc5624db18c1e 0x2fae30e8bea958b 0x3426ecc72b1bb1 0x1c8c75c40d18586) (w 0x122e396848a9bdb 0x33ca33ac72b0ce9 0x1c2c5304cf38f3a 0x1ca63948b1894c3)) (q (w 0x3a5a4f2c72713c9 0x15d47594b198e5a 0x278e3cf89e29bff 0x3ac2053c017014d) (w 0x18a46a94e0f8c72 0x384e3918eee9aa7 0x37724cec7151339 0x9f40524ddd8c76))))) (q (q (q (q (w 0x2462608090814b 0x2f7a260c1cb14e5 0x1c1c1d74a738dea 0x1e00381d2875f) (w 0x3520e9c60518b5 0x1c1c62840d58c56 0x25be38d896e97bf 0x2a82628c3931cf1)) (q (w 0xe443e247718ee2 0x2a866208dcc8f8b 0x2a62dc7251a4d 0xe440c2400b8e5a) (w 0xe463018d50830b 0x37fa068c49d01a1 0x102405346038a06 0x130639584c0814f))) (q (q (w 0x74a003c72d000d 0x31ac62841d38e12 0x1f165f187c498a3 0x2f8e23780711c75) (w 0x1d8427287491b19 0x105e0d384169a4f 0x20026a8c3511d11 0xc4a6c6c7470a7e)) (q (w 0x3b226e6c6e90dea 0x39d46e380d508b2 0x76030801c9bff 0xfb270ac2450d4d) (w 0x2f8e31183e917c6 0x2b7a60ccc191365 0x87a70fc711068a 0x16241474e2384f6)))) (q (q (q (w 0x181c30788a49c57 0x226c310892c9c5b 0x189430c889c9c67 0x39663128d349cab) (w 0x28c44f288090ef5 0x10941de48098aba 0x14fc2b785a49cc3 0x1bac37c830c9ccb)) (q (w 0x34e41288ea29cf3 0x19846a642518b66 0x5342954bc99792 0x35363068932829b) (w 0x19bc18983510ef5 0x4242fb84910df2 0x1cdc51884e10786 0x46c73c4a318aba))) (q (q (w 0x3a0630688b89cf7 0x285617b8b9d1429 0x8ca5cec6191249 0x300e38888df1806) (w 0xe7a6a6c6191a99 0x3a1600c801b002a 0x22fa743c283144d 0x6444fd4e8b8c3e)) (q (w 0x25c6439897093f7 0x3a5e2a0854904f1 0x190a74dc365194d 0x2622321c5550aba) (w 0xa7c4f44ea99a7e 0x24044bb49e98712 0x2172480c70f0e8a 0x166a6b9c3391ae6)))))))) (q (q (q (q (q (q (w 0x1ee42ae83fd16da 0x252463785310a72 0xc4a756c71f11ee 0xb6c1b681e10572) (w 0x1cdc19c834b10ba 0x3ace2938e8e9d63 0x24c275bc2891c69 0x239a75cc7a10f2a)) (q (w 0x2840bc48e78c36 0x14fc2a38cfc9d87 0x5e422880c09d93 0x8dc3564edf8142) (w 0x146b94ee38486 0x30941c64d7391a6 0x1cdc7004c25870e 0x11bc3524e0183ba))) (q (q (w 0x16cc0d48a869ddf 0x12444b38a829deb 0x25843ba83510cde 0x1cdc2ae8a310da6) (w 0xe7c1cd88fc9463 0x2a0e7438e7491fb 0x192c1d2846f0845 0x158424d8bd88847)) (q (w 0xff43258eee9d0f 0xcf43fa4eef8c8a 0xeb44f34ef78676 0x3bba0cbc1971912) (w 0x369440d49e78cf2 0x111c2708b950936 0x15245cd4eef8aba 0x2fec3978ea91846)))) (q (q (q (w 0x35fa77dc70f11b6 0x19bc1a885fb0df2 0x137c4d489610786 0x391277ec73709c2) (w 0x58468347098e12 0x2022722c55d1d5e 0x137a404c55d12c2 0x1cb4086830300a6)) (q (w 0x3c061e183ec9dff 0x26aa781c61f0d49 0x371c73a83c30cde 0x11bc35549ab8e4a) (w 0x6400d83989ceb 0x2aca1ddc3bb076a 0x2ace1f883ef074a 0x26a45ca84451919))) (q (q (w 0x2d42646c72509be 0x9bc4b04f058212 0x1c9464689a909c2 0x6440c5800a991b) (w 0x3c1e17b80050576 0xa3a596c2bb1659 0x2d1a784c5410a92 0x126c2704b4788ee)) (q (w 0x3232786c5611e17 0x242b0849b1da6 0x193c7624ed38e4a 0x3a6423786ad0d56) (w 0x9c16c464f9036 0x17a624e85e89d8b 0x389c2cd8bf318bd 0x3c3e0ac8bb098bf))))) (q (q (q (q (w 0x3c461aa81bd1469 0x4343d88f0f18bd 0x3bc15d855d191a 0x14e44e74f1381d2) (w 0x2bee57d84dc9e2b 0x309278bc46100c9 0x3c663d28b5710ba 0x15545ab885d1399)) (q (w 0x2d5e4238d870f4a 0x17ea758ceb11849 0x3ac278bc3db1e2e 0x151438787050f4a) (w 0x216a758c11b01ce 0x4e242dc5050e6e 0x1c3c42d8b57006a 0x36bc25286fb0a8a))) (q (q (w 0x3ac408d850519de 0x2bec3bd485b8e3e 0x4044284afb92c2 0x1cdc4f94b5781f6) (w 0x7ec149886293e7 0x214409b806700f6 0x77444d81bb13e6 0x38cc5bf81e516ae)) (q (w 0x27ce4968b7f03ba 0x138424d8b950c9d 0x216c08d89f29d63 0x15143878f1890b7) (w 0x216e08d885b116a 0x3bda05ec0990179 0x26c05d49f38f6e 0xce42aa89cc8137)))) (q (q (q (w 0x211c44587a51b0e 0x1e946124f19909a 0x3c7644583391e37 0x3c744488d731e35) (w 0x114382813f00f2 0x216c38f870f1e32 0x3ec07385050a8a 0x257c1dd4d738202)) (q (w 0x33bc2a287a509a2 0x35cc2828daf0946 0x361c4b885aa99df 0x14142a289718f4a) (w 0x5bc5c64cef99de 0x1e946c387050576 0x3ec0808119109a 0x5be282854501ce))) (q (q (w 0x42427085551b0d 0x14146d784930a8a 0x33bc42d871f02de 0x5be2a2850512e2) (w 0x32243dc89e714f5 0x2f4c4c78937124a 0x242ec8a351146 0x62402282bb1252)) (q (w 0x1dcc73a8db692e3 0x24dc49249e78ac2 0x2f4c3db898f1912 0x3bdc14489e70bd2) (w 0x25c41a883550706 0x2409a861f088e 0xce402282bb1252 0x624445833b047e)))))) (q (q (q (q (q (w 0x1fda49bc0e7134a 0x228c2f48c8104ce 0x2f4c24e810b1b4e 0x8fc15d870515da) (w 0x226a4b8c9a51116 0xcec49b8971045e 0x2d5c44580450232 0x24de494800901ce)) (q (w 0x25c45abc10d183d 0x129426749718576 0x11dc1f888510742 0x4dc431806700fe) (w 0x1edc3b84b8d9b6a 0xc0445181c309ae 0xd4c18c8c91160a 0x2694576818f12e2))) (q (q (w 0x193a60fc2bb0e0a 0x5540b287b11d0e 0x55619d80ef01d2 0x33be4948009183e) (w 0xaec5ab84470c3e 0x1de426b87709ae7 0xd4c39f8c910602 0xaec5ab8bd30f6e)) (q (w 0x1dc60f789e689af 0x135c6d388a30bd2 0x222c16c80270316 0x226c6b98f199762) (w 0x24a43878009171a 0x111c30f82bb0e0a 0xa2412e8b06971b 0x2bfc2de808f0d5a)))) (q (q (q (w 0x2494033807f08ee 0x26ec09b875510c6 0x6244c784c51b6a 0x222c4d28339183e) (w 0x2a6c30f89290012 0x13413489f2811f 0x19c23b80b107de 0x246da813710c6)) (q (w 0x552026c2bb1252 0x58c026889b16ae 0xaec494800902b2 0x2aca026c0e901de) (w 0x11dc57f85bb1ac2 0x4dc431892500ce 0x24a40048db51376 0x2ec426b40b18312))) (q (q (w 0x13416c80b11136 0x12fc04780ef01d2 0x1c3c0048b8d0a92 0x24dc15d87051252) (w 0x13654d84470c3e 0x218c3a489c31679 0x23e14482af137e 0x2c64f387731c29)) (q (w 0x3ac426f83cd14f5 0x380c05841558bd2 0x23a058c3510672 0x23e262820f0702) (w 0x2420b1c18b0ee1 0x83c152808f055e 0xb640c48163131e 0x6ec00f81550162))))) (q (q (q (q (w 0xc0c428835506a6 0x42408981330602 0x2a6c30f8447009a 0x24a438780090bb2) (w 0x4ea026c2bb0e0a 0x24b40268a9b126e 0x111c0588154811f 0xc0c49480090c3e)) (q (w 0xaec180835306aa 0x32042f44091803e 0x62c78387f7093a 0xb646fa889b1762) (w 0xd541a9801f0122 0x424089830110a2 0x24a42ec804d011e 0x24b449b82bb0e0a))) (q (q (w 0x114677404d9536 0x111c78c84470c3e 0x1c1449480090c3e 0x1342a7889b0576) (w 0x24c449688cd126e 0x1c7c54d816f116a 0xe64476404d90b6 0x6400a801b073a)) (q (w 0x16ac4af88830902 0x23e3d085050a8a 0x2aec5d84091809a 0x19240aac1910163) (w 0x58e574875d124a 0x23bc0b7c0e71769 0x38ea2ddc70f13f6 0xe947698e570a4e)))) (q (q (w 0xb5c36d82bf0052 0x240c88bb111de 0x1fdc23f47558c4a 0x1dc60ee8dd688ff) (w 0x13943a4865f1691 0x3bc3db485b8ec2 0x3bdc4b8893781d2 0xaec5ab89290676)) (q (w 0x195c69c49719e22 0xb645d88189124a 0x1e8c262889b12e2 0x2456188cd0576) (w 0x24449887050e1e 0x4b8c04d0e3e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,10847144930335655264275),(4,67),(5,1182075622925584638699248678375628351238979588),(6,9408965509455546138807),(7,1805979735667294212),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,9408735794534576103559),(23,7674764365755724210318),(24,103366240837765),(27,8154397711225463095432),(33,123159597981865),(38,628950013370541408948631371863),(47,14496882823),(71,139104395993301),(72,628950013038472994024095219799),(75,6980034645),(77,6494042123604541374599),(82,9076838540038198648975),(83,14899863687),(84,13221855373),(85,118211795378312),(88,287234733948715482647170981924),(89,9076843046385531273315),(91,633901470742785174534197248204),(92,1153054008510218426),(94,936828446482432135),(101,981897982156128310),(103,508963938873499696),(104,391843405895991315),(106,8892371092701952942230),(109,9076798003793396162710),(112,100067639189659),(113,14161494171),(130,119989023840511190087385094),(131,9335097462319832473769),(149,77380661434351020896854184),(150,999917878962151559),(158,972894627567829125),(166,9224371956933029675195),(170,35062833733974057940328489),(171,74357830281905344559308966),(177,23386847581884974078511643102172806270621613203497),(179,67706782689423851701141558),(180,35667591764654508688728102),(182,77077544414117043620905126),(183,9003002017000364482581),(189,67103426624814250410000526),(191,9003096605238333579460),(192,222108194734179),(193,122603130593312),(194,1416257952659837379307000770799753278118838278),(195,46732935602212),(198,138553096519884),(203,4280113054990756642821),(204,10773132750418941878276),(205,10773348923201055662084),(206,76471790025011701868167220),(231,4685981960860726591535),(232,10847144907794660253702),(233,486445391383273513),(235,792729753027379335),(245,4706088535477877643381044008779910),(256,1134990129024237622),(257,90713400713236),(258,73752924623199418436624551),(261,1103508914581086358),(262,1035947774888738918),(265,4353895502396998729735),(271,1148550411634647206),(274,4649056922774018572332),(277,468412297619251205),(279,118758598426759),(280,123615875086332472095555588),(281,12483674284),(288,17114325164),(294,1108005919353659542),(296,4949504701725126823706373920293032),(297,604186074244249544311061151885),(308,531454995955310607),(310,139103321890985),(315,522476387627212885),(316,981897982156013608),(323,17181352081),(325,8117378109641878962228),(327,981897982156111924),(331,33853833920188962826453008),(333,936844941103079560),(337,1085481871150817420),(341,633901773675297423281559666833),(347,132506252140713),(354,17614218290707897049534109230584750124),(360,77380144848943670346776751),(363,32988905898004),(368,756686656652083240),(373,103366241058964),(378,140754468380820),(380,1564844),(382,34088551759894),(386,531454996156563478),(388,104465886920854),(392,1107989974220185750),(396,531458295094239270),(397,468425493705179204),(401,1143995677668720692),(407,224307217989731),(409,118211795779765),(411,17181409449),(422,999898081778909236),(427,3910993502292410744876),(428,7423673909982550660257605707481129),(429,1135030813437796464),(431,1040435979809554582),(438,12819292332),(440,9445881515600564813974),(441,76775239046128054444212326),(444,1153061708514443439),(445,53332018855953),(455,80273342496835),(456,60480052568151),(459,216060880781411),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(471,3837377684775725842509),(473,11953940565911115702276),(475,17047142519),(477,1031444175731146949),(478,116561924366468),(479,125358017388676),(480,125358554259588),(488,34156139369251540314693640),(489,463926292795170823),(490,12027736550504854511622),(495,117661570228358),(496,126457663250566),(499,144296673199048180279921125094338419023878),(501,77380587593330983257538729),(506,125906229469331),(508,6161744002556537618502),(509,9076897063191639670932),(510,15053020595190753755202),(512,112709740839044),(514,4353823459647710224403),(515,113809252466820),(517,55531042127892),(518,120406322233476),(519,9335178533710396661980),(520,16107995241),(523,9335137994716478873769),(529,508962289404715020),(547,69826572378191),(548,16912670852),(549,1153054008510218409),(550,572024230469492830),(554,1085493417432424617),(561,609136020754362200886062203014),(565,123314603042287727034376258),(575,277332120402588641210264829996),(579,140754468454574),(581,47834259185671),(583,131956429430928),(584,1071984270166769830),(591,103913848496181),(597,1148538315932745878),(600,10134519862),(605,572022031244877886),(608,468430989786751023),(610,17181941929),(612,990910679573102740),(616,633901773527669425848832401556),(619,95043462333976993521221961664758598871750365201711108),(623,51682885550102),(626,1153060608667254972),(629,1008923978503471240),(634,999917878962077846),(637,727940178934492589958258294790),(646,140204712960173),(647,76473007717346079250292900),(648,1148557009174192318),(649,17181843644),(650,105015844151461),(651,968378385771675798),(658,680108418610380838),(659,35667148993257142550298631),(678,138553499295956),(679,11342610567),(681,9371707178055021658238),(689,138549807693961),(691,604184865318429938479120285828),(692,311992929939422362203222278210),(699,1148541615004549255),(728,1148557009375518910),(730,15436906723),(733,42540427859505032139101825391336529961),(741,604186376475677435718452682900),(744,1062977070777794724),(747,1416241616446957777358985134688689933623803908),(749,73753035317191154599231620),(755,77380661420841874503426226),(756,531476438915145747),(758,5071206587893929989214439466221718),(762,495452590638030889),(764,572019281996062790),(767,972894629648474259),(769,15503990999),(776,51682885648454),(795,4280113054992904642596),(800,135802303979668),(801,76471199377912325420539956),(802,69826371084375),(803,9076798001593164652694),(807,65799361937179488720926154768555393065),(808,1639371844329701452),(809,1639371844329504812),(810,1639370194458083372),(816,633898146676441616215547707565),(819,73752924623204367514050724),(820,1135039063399366828),(821,1080994217999302828),(822,1135039063399170220),(826,4169432591651031146543),(832,13503521126143398363182),(833,980486596373007170792585642030),(834,13503584176538181550126),(837,633901773564598946642567602352),(840,55531847458898),(845,1080995317645164718),(846,1144046262788145326),(847,1144045712428351662),(852,123615875171906914477318165),(858,46733271162933),(862,77380661380308928101482672),(868,9445872508951536042172),(871,69825297104947),(900,454892702778335252),(916,468430992404308006),(928,140200551833772),(929,16980385975),(935,74357940935341591244529842),(938,172883050780666916677170254151937983684649),(941,382836208453361669),(945,9408812373322977894598),(947,35667149065308140458000406),(950,19607857435524086253140083835343618054),(952,127006345191593),(957,69826371108926),(958,1148553161084747948),(960,77682892790174936632467606),(967,1153061708313116862),(968,138553766617157),(981,1751936540138848260),(982,16980385961),(983,1769950938648330244),(984,1787965337157812228),(985,633899657538379061644565561512),(986,1751958533056086060),(987,1823994134176776196),(988,1842008532686258180),(989,7748447747163028619411),(991,3252489),(992,120960709206197),(994,1010193228048634083570570797104),(997,3252503),(999,3350807),(1000,140753663131831),(1002,17181409425),(1003,15089733919010300411908),(1005,17181311148),(1006,3252517),(1008,3350821),(1010,3252519),(1011,9482765963555997745204),(1013,3350823),(1014,1769972931565568044),(1015,14352044320389790793794),(1016,1783483730447679532),(1017,14499618272979467206722),(1018,1819512527466643500),(1019,1842030525603495980),(1022,14794766178158820032578),(1024,5192923331761572848961158962184408),(1025,140750106263615),(1026,4169459615997977010213),(1027,633897237842002364170351968308),(1028,70126220505421030774784055),(1030,3252549),(1033,3252551),(1035,14942340130748496445506),(1036,99515802632276),(1037,14610298737421724516418),(1038,60480052568102),(1039,1153060604975915181),(1040,9335097462319832662180),(1041,9408979014206778736828),(1043,34088551882790),(1044,32039855016569794759639046),(1045,139102516601013),(1046,80273342496875),(1047,756685010740740136),(1048,1026900988382969956),(1055,954843394345042004),(1056,138548264091780),(1059,1143994578694602878),(1060,1080944183911415920),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1064,1008886589873487968),(1065,73753035317191154599231637),(1069,9445872510601608790204),(1070,16980091054),(1076,5132053815797784654234915712122974),(1080,9408924972110828724393),(1081,9445872495206566863053),(1082,9445872508951535780017),(1083,73753182904656193365115084),(1084,810728206269186100),(1085,7969961830873688367239),(1086,1139548159779504309),(1087,9445872500154570481852),(1088,15053034108739421585474),(1089,9445872508950864920789),(1090,4685981958111746252841),(1091,3984965149812410720297),(1092,59380540940324),(1093,32989040254996),(1094,77380587620358628872519861),(1098,32946918338680239438708780),(1105,47832917008403),(1111,62126970707985),(1118,4686022498755535159343),(1122,972895729294164103),(1123,3984965149814021595204),(1130,8854932610720404930640),(1135,139100905971886),(1137,454910295165706260),(1139,486444288650321940),(1141,468429892288651341),(1142,9335065929974743187652),(1143,3837377668281373466665),(1144,2353021988747794063949504964796454),(1145,19275956037725488262696618095085256710),(1146,73752887527039391577047177),(1148,8560329705973257527462),(1150,70126220757662196286144644),(1152,9445881522747256512685),(1158,140750240579633),(1166,243207025671061508),(1173,5963320608758734235036160794886167),(1179,1823994136525709318),(1184,5922721126927988574507789111590916),(1189,9445881518900375175340),(1191,722988418703555085364703068164),(1193,633902377326325248144136011856),(1197,572013783833829458),(1198,531476438915391510),(1199,1153045214430691535),(1200,69825297276990),(1201,1148541614803321040),(1202,56631157776406),(1203,1071984270166614182),(1204,38387748713329811161538622),(1205,1153061708313116883),(1206,633901773896676373164203933900),(1207,572017629976780822),(1208,628950013038418932680987697205),(1209,51682885394454),(1210,531458844581601302),(1211,9445881522748330311893),(1212,8449563661043385049253),(1213,9408852906269715611798),(1214,17114521813),(1215,116558367064148),(1216,1067452075250319412),(1217,1067469667436363860),(1218,9445872512251077689564),(1219,1153060608130064552),(1220,1148557009576755388),(1221,1013430876733325493),(1222,12950091770787864870978),(1224,1008928926910283980),(1225,140204712886453),(1226,1148541614937571544),(1227,140202833838296),(1228,508967237945262128),(1229,140200014823574),(1230,8560320691076750287017),(1231,617050326775963686),(1232,140200014921878),(1233,9335137996365948010692),(1234,30240126828564),(1235,135255031472338),(1236,572017632124526614),(1237,69823915515782242878865495),(1238,50583239688212),(1239,53332018757652),(1240,69822679752751),(1241,9445881522748867313852),(1242,53332018872340),(1243,69827176546366),(1244,1112515014659842217),(1246,3173137230899041058820),(1247,12483698857),(1248,30240126607365),(1250,9335178535356911689821),(1251,139104663273524),(1252,1143996227424780340),(1253,1080945831702069300),(1254,633901773675207329294551269470),(1255,262470492037476332793191841836),(1256,1148557009375584445),(1257,1098995419684708499),(1258,1107986125593690175),(1259,1148557009375445175),(1260,17181958320),(1261,8781695141208258961583),(1262,1148522370866495638),(1263,12282306695),(1264,47834460618772),(1265,1148541612655550612),(1266,572008833883758630),(1268,77380587606836832323993745),(1269,122602056712224),(1270,12483698833),(1271,77380587633869974691815598),(1272,14429905077),(1274,1085495064887853192),(1275,423386197419933718),(1276,6087948019062444695620),(1277,633901772789241148365995319316),(1278,1013428677844189334),(1279,626473529050466816413817733289),(1280,116010759012502),(1281,9335052421375286984858),(1282,1153061707440652496),(1283,572019281996005438),(1284,1153060608667254963),(1285,9445818463007429755049),(1286,17114734773),(1287,1044934630963486856),(1288,10134519894),(1289,968374537145335958),(1290,76776124422288498580709502),(1291,9408947493956988068030),(1292,12617900199),(1293,9371954918370892693659),(1294,76775054650753708889129102),(1295,522463190534496276),(1296,2271904730338006202848682145497134),(1297,9445881522749001547998),(1298,32039670540121858879045636),(1299,76775645023141753464930473),(1300,9335065932723052249140),(1301,9002970490152766570589),(1302,1148557009039925461),(1303,522450545815232548),(1304,574474000446755190730780319831),(1305,9335097462319832735908),(1306,531458844581601318),(1307,35062833733974059618172948),(1308,1148557009375109289),(1309,16174760113),(1310,75566866777478066511241399),(1311,4949492321115697447244426442874962),(1312,38387896309805347179839569),(1313,3837377660034230853670),(1314,4169419053361002782758),(1315,140754602598569),(1316,76473634987712128990462130),(1317,572019281996062807),(1318,53332018872373),(1319,1153061708312993982),(1320,55529833930793),(1321,631424986976148929156377723030),(1322,140750240481341),(1323,62128917282848),(1324,9445818464106941382829),(1325,140204578291884),(1326,508960090515308561),(1327,55531511914578),(1328,414377898519330836),(1329,1026919676791791668),(1330,1026920776303419446),(1331,1153061707843035311),(1332,1098981675453816996),(1333,1040433780048076967),(1334,860257356004376686),(1335,508960088904769544),(1336,508963939007643716),(1337,9261089766205899587678),(1338,508963937866604583),(1339,508962288934977606),(1340,1098977826827509908),(1341,252559716987521837668862312452),(1342,4280081520999218651204),(1343,522470888793849876),(1344,53332622876704),(1345,76775645023141754001875113),(1346,9445881522749001547966),(1347,8560320698775009263749),(1348,1040432131183288470),(1349,454892702174330888),(1350,1107989974219931699),(1351,8449599696438547349637),(1352,122058542530583),(1353,9371909852130196578344),(1354,75566940623001156706558099),(1355,67959174866354879753200827082698178566),(1356,1153060607928795317),(1357,16979255381),(1358,9933226007),(1359,1085481870748164238),(1360,157909795706376601273423300837851877720100),(1361,522464290046124082),(1362,122055791108238),(1363,66498779337639292866560134),(1364,141304223744096),(1365,9076897086833086128283),(1366,10067542025),(1367,1139534415213011140),(1368,140203907670193),(1369,144297005587169337887797071298041693143044),(1370,999918976795885710),(1371,1112516666678870180),(1372,9002984003701568995476),(1374,1031423831812767891),(1375,9445818464106941358256),(1376,4058752127208035762198),(1377,16980517047),(1378,9408965508355497320620),(1379,959359089606967336),(1380,572019281391935567),(1381,10810269458237556883522),(1382,1139534415213011077),(1383,17114833079),(1384,972895730301067411),(1385,468429892288282644),(1386,104466222629009),(1387,12685058222),(1388,140204511772897),(1389,9003074083391569952837),(1390,4353927054535982620710),(1391,9003038032051945513128),(1392,1107994922022486151),(1393,1144046262788087982),(1394,4353900032387120152614),(1395,9261373532570748764310),(1396,9445872513900143747292),(1397,139103321907345),(1398,454893802491289620),(1399,1098997068482363525),(1400,77380587633871626241040558),(1401,1013429776952729733),(1402,1153045214162247888),(1403,9445818456959042117839),(1404,74357424264358147099336872),(1405,4990044759106894469259077324824638),(1406,14496743557),(1407,508963937061052424),(1408,15302557813),(1409,1153056756819443887),(1410,572022030170824763),(1411,12617908396),(1412,631423777755100336306609701014),(1413,9408979023553701068989),(1414,1040435979809603759),(1415,140754602655913),(1416,56631627538470),(1417,9003096601389706879145),(1418,7305658333200229924999),(1419,140200014921894),(1420,468430991934283783),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,56630687973398),(1424,9076843046387410083975),(1425,139648111247486),(1426,140752589611216),(1427,609139043659283615057878253734),(1428,124807187701924),(1429,108308875313160),(1430,752166012648333334),(1431,56631157776466),(1432,11811676221),(1433,130303671771268),(1434,9408852906269715513494),(1435,8892371100950437871782),(1436,73752924623199418436657316),(1437,468418346275381265),(1438,62129655119889),(1439,131956697530473),(1440,1040432131183132807),(1441,9372026932528314458153),(1442,999903582626168977),(1443,508963937195270151),(1445,123157584150624),(1446,140754602934455),(1447,1040435979809628310),(1448,100615380787239),(1449,4685981960860727042096),(1450,122058073038998),(1451,4353823444802960957447),(1452,139100905939113),(1453,56631627399206),(1454,9445872497403912102053),(1455,453124441942654536740139360338),(1456,17114833065),(1457,2555875795948240607453007583739926),(1458,1135039057156775977),(1459,8855391997672062066729),(1460,792725353370058887),(1461,38387674840762030773149716),(1462,38387748641262869798314016),(1463,77380661425339424065429681),(1464,8560320677881805349000),(1465,9445818456959310561485),(1466,1153061707239112815),(1467,1076457625304760400),(1468,9076870068535266418886),(1469,9076838540037124833391),(1470,73752444949314401467441285),(1471,12282282134),(1472,77380661402831873436532908),(1473,17114259634),(1474,17114259637),(1475,262473513614020486333089488900),(1476,9261364533069014925476),(1477,77380587570812985120686244),(1479,125355601207437),(1480,4169432579004164341805),(1481,633902378027486234306999091369),(1482,119990241451739539201769476),(1483,8855473082259450224692),(1484,1144039658134085701),(1485,1148540514217672758),(1486,125359358812256),(1487,125356540239926),(1488,125358553505876),(1489,138554573095017),(1490,15302295669),(1491,125356406022196),(1492,16913301609),(1493,74357498236005667501957255),(1494,571993285661066193087746924678),(1495,9408924972111030050985),(1496,454896551270432809),(1497,1040457421158785193),(1498,9003002017000365129797),(1499,860283745827127432),(1500,1098981675319574661),(1501,792729751416569992),(1502,508963939007627272),(1503,508960089911697440),(1504,6087948019062310453316),(1505,56826191711672146827321412),(1506,1080994217999302821),(1507,1080994217999442085),(1508,348491517758056674844917771386238482727081),(1509,2150190453584585897409895756611588),(1510,9445881522749001416894),(1511,138553499295951),(1512,9003056068993060732965),(1513,21103644531929143198848045331077283846),(1514,69822476669742844266422359),(1515,572022030372397118),(1516,4685896383670841393178),(1517,76473561133178539126186157),(1518,4169459613798752714829),(1519,262473817100029646078455365636),(1520,42041906573270440252408935167459459104),(1521,18777495598732707489532599266479063046),(1522,4353927053985890770982),(1523,123314344747336099095494722),(1524,53332018855968),(1525,463926292661051433),(1526,2576123542324983460817662684602409),(1527,508967238012108817),(1528,522470889196527684),(1529,69825498669088),(1530,572010485097603104),(1531,9445881522747390746814),(1532,77380586962747861326274601),(1533,12818825270),(1534,95043462333967464617925754119258216846227187251355670),(1535,140199947739190),(1536,531470389923471382),(1537,9445872497403442348204),(1538,936862533758886028),(1539,1153061709319749847),(1540,17114833111),(1541,1107986125593870486),(1542,1148539962044891176),(1543,125906363785349),(1544,7268539641978946363428),(1545,130307430326437),(1546,53332622876752),(1547,140754603065566),(1548,77380661434362020106969276),(1549,15436415081),(1550,1416257952161376868510977119390625790215700524),(1551,172883050800949321746058711839527003299860),(1552,1144034165945630846),(1553,1148557009710989502),(1554,1153060609204125884),(1555,140754602655920),(1556,797194311400980488),(1557,972895730905170070),(1558,9408965508355497582782),(1559,572024230804594735),(1560,5704802357),(1561,1148550411634647238),(1562,1148557009576886460),(1563,33853944744784538091667500),(1564,35062833733974056664997893),(1565,1098981675453816980),(1566,9408979023553701462238),(1567,1153061709319749815),(1568,522476387627212836),(1569,9408979020803647135934),(1570,30239858483222),(1571,4353679326866038972454),(1572,463926291520200745),(1573,4353900032388126400519),(1574,4280131070491999150116),(1575,463926290647785513),(1576,123315119605163336223219774),(1577,4353900032388126990415),(1578,468427692124217361),(1579,9445881521099733917886),(1580,138553432137854),(1581,172882219891445379294602827415091591757868),(1582,4280131071041889673284),(1583,119688342092277903646015520),(1584,139100503318692),(1585,141299458900022),(1586,140204712902839),(1587,972895729294057607),(1588,807168341448901064183173414918),(1589,69826908086366),(1590,140204712960191),(1591,17248010352),(1592,901254202360083722422404325396),(1593,9445881516150925017278),(1594,16443154516),(1595,4686022498754260246607),(1596,140204713033911),(1597,108312969494662),(1598,468396903785209861),(1599,1026940575633997924),(1601,968378385771700374),(1602,860257356004376670),(1603,972895723387936791),(1604,454892702778163205),(1605,819752446477123600),(1606,314470623664994976676175855620),(1607,77380661434362020241383646),(1608,572022031244574779),(1609,698225990771489792647470661644),(1610,2292184663457042605729569818902594),(1611,9408979023553500029150),(1612,2150187984959095415146879673450502),(1613,8892375605650314944687),(1614,981902380337037398),(1615,140750106321072),(1616,3837386668332527419400),(1617,1153054008510218385),(1618,73752887684684622807072900),(1619,9445881522749001294014),(1620,4353895502396998885398),(1621,1153060606586691772),(1622,121510263562405),(1623,9335092937277245415574),(1624,604180029024783576819063898120),(1625,1076464776828543126),(1626,122408425186410819356295234),(1627,119688342092277903713206338),(1628,1004420928631717972),(1629,3837386691973973729321),(1630,140202162446517),(1631,77078245480477032680317118),(1632,53332622442513),(1633,1130537659036631188),(1634,9076798001593969074199),(1635,1153038064986783760),(1636,9445881521099197178046),(1637,1080983771162443888),(1638,609136625549358428175966994566),(1639,3394583752918373408805),(1640,633902378359595187678180262094),(1641,8523395679932774531204),(1642,9445881522748665798861),(1643,936845491261546636),(1644,604181540181999570305777287332),(1645,9335137994716412084412),(1646,130307430326404),(1647,4353900032388126875727),(1648,109414628261968),(1649,88859848090739691953127463),(1650,495453140528414807),(1651,5922750837791199965689772211765252),(1652,100616454529047),(1653,139103321890964),(1654,36876591371247083512586293),(1656,77380661434358717948068013),(1657,1148557009375527143),(1658,29140078370836),(1659,3505273226209220026406),(1660,8523368657784919343254),(1661,468429892288561160),(1662,981901280825409620),(1663,1144046258022760553),(1664,77380587633871627650302128),(1665,1148557009711120574),(1666,851279296895164548),(1667,62128917299232),(1668,118759403692165),(1669,84024698282161779601981458),(1670,4169450606599229276177),(1671,14496702599),(1672,531486885349703759),(1673,8855513613009849483408),(1674,36876591452319024235061298),(1675,77380661434358721370972348),(1676,468430991934488644),(1677,14496727175),(1678,51682885648406),(1679,90715413995573),(1680,17181368495),(1681,76473782561661418051346605),(1682,572019282331623472),(1683,77380587606848379209351342),(1684,1026943871617933408),(1685,572022030170832955),(1686,62128917299217),(1687,959370086871089300),(1688,73753367372096930460377261),(1689,6936790980428728860757),(1690,131952670482472),(1691,62128917299292),(1692,9003096605238333579428),(1693,55012323650655255618715782),(1694,9076770979996407218326),(1695,140204712976573),(1696,508966138500882480),(1697,797199263834407016),(1698,4686022498755535421519),(1699,140753394712749),(1700,9003002018649968648388),(1701,4280113054993777074212),(1702,15436906601),(1703,1080962877890568244),(1704,860244157368016937),(1705,1139537714687156393),(1706,40545916528959928835857149559910826054),(1707,54432000286740),(1708,55531511914516),(1709,4280153591239049781284),(1710,522469789684899860),(1711,522464290046140469),(1713,1062977070777794597),(1714,1153061708514320574),(1715,34088551882774),(1716,75566940623003906559590578),(1717,9003002018649834406021),(1718,9002898420463094104198),(1719,6912925781),(1720,1144032512986611838),(1722,1144046262788145329),(1723,5839167529),(1724,999917878961578119),(1725,1153061707238989974),(1726,125906632220841),(1727,1040435979809603750),(1728,1130525566757953671),(1729,77380144848956864486310063),(1730,47834460618805),(1731,1139534415682830552),(1732,116560313360519),(1733,8892407130847169839230),(1734,633901773675297423283908731096),(1735,9408911461862038323398),(1736,1013431976714756304),(1737,1153061709118423223),(1738,77380144857966262831538351),(1739,8781695141205171814550),(1740,9445881521099398504670),(1741,69825498636355),(1742,604186074354943536045479067816),(1743,127005875339414),(1744,9445872513900345131181),(1745,4169432579004298559535),(1746,62129185644621),(1747,47832447107091),(1748,75323526398020),(1749,14497013896),(1750,17114734761),(1751,9335065929974743187604),(1752,463901001410486280),(1753,9076770979996205965462),(1754,92918800089233),(1755,2576128490155799620174094440783916),(1756,9002984002601856114836),(1757,9445881518899099820187),(1758,118209647952019),(1759,77380661434356519864295536),(1760,5152341178370962201361577613508743),(1761,42540427918933106160482617329886527656),(1762,1153061706366836926),(1763,1040457421293019305),(1764,1416255228738555616688877610365054853151080454),(1765,2150158270771006118239079124811820),(1766,1130507972356915350),(1767,633901773896676373164203933905),(1768,16108011625),(1769,13503584176538181550119),(1770,508960088904769543),(1771,12752183462),(1772,4058752127206894788649),(1773,531488534885449778),(1774,279808000370424893023302664236),(1775,1008923978503471252),(1776,1013431976379072695),(1777,73752924623204365970473093),(1778,262463237744553761983627837444),(1779,1837537925454880826),(1780,131957436235919),(1781,508966138500735047),(1782,572024229798355023),(1783,9076770979996205891767),(1784,140200014946439),(1785,118761685688467),(1786,118758598410373),(1787,1108003718115508390),(1788,9076798001593970114583),(1789,121502545199184),(1790,468400752277372935),(1791,8892371100950370640041),(1792,70126220951341721758015622),(1793,12752224305),(1794,92918800089223),(1795,1085494515132055688),(1796,262474119626695511910847709250),(1797,123709353525384),(1798,2576128491667288936085707345477676),(1799,279807395833728110513388732462),(1800,55530706485316),(1801,4685981958661636603942),(1803,4280113054993776877613),(1804,30239925518358),(1805,53332488618001),(1806,8818336396986193051784),(1807,1139536062601142440),(1808,131951059804241),(1809,9408924972111030116527),(1810,14362787959),(1811,53332622811168),(1812,62128917299285),(1813,9408843900169234055220),(1814,131952670482535),(1815,8412679160296561352741),(1816,138548129570897),(1817,1080987067146379360),(1818,508967238012510256),(1819,572017632325853246),(1820,1008926177124515936),(1822,463926292795285545),(1823,35667370430758766541848598),(1824,999917878961954963),(1825,633901773675279406685503455420),(1826,572019281593294909),(1827,77380661434355422500454590),(1828,17047535735),(1829,1153045214430683344),(1830,118211661512887),(1831,67103352950438941372235908),(1832,19275834343267866352692088810019897350),(1833,38387896309805347112812623),(1834,15302197353),(1835,69824827506767),(1836,16107503721),(1837,8560329705974398263431),(1838,119687567288493311217205314),(1839,572010485097619518),(1840,116562259910788),(1841,1067476821644869837),(1842,1153060607929049304),(1843,119989097627488584571437060),(1844,14429618312),(1845,4990062091780815668180820811907206),(1846,118210252169382),(1847,1153061709319880887),(1848,123315119627687931564097602),(1849,418867754385711137),(1850,508967238012346416),(1851,1108020211259728038),(1852,124807321936022),(1853,15235268791),(1854,122603130593372),(1855,468400752277356561),(1856,126455917649972),(1857,3837377660034230853640),(1858,124809201172684),(1859,572007736318550042),(1860,463904850171043881),(1861,131953475788852),(1862,123709488275639),(1863,243207025469734916),(1864,4685981958111477760041),(1865,123709353427077),(1866,1472713363241877508),(1867,9335047913926496157736),(1868,14610330271413866733609),(1869,9445881522749001294007),(1870,122060287959238),(1871,135802303979684),(1872,572022030170808375),(1873,604186074354943536044875022504),(1874,17181409463),(1875,126457663250599),(1876,1148557009576845532),(1877,572019281593294880),(1878,42706317420223187500473613957657051140),(1879,572019281593335895),(1881,19608222523852640706446539721904635908),(1882,126457663250575),(1883,797199263834374241),(1884,1157564208629399648),(1885,1643872141999194156),(1886,468427692728123400),(1887,62128917225504),(1888,17613609726801645310645872814238875652),(1889,999912929481638033),(1890,4279914870218671955973),(1891,1639370194458222636),(1892,9335065932723455115348),(1893,508967238012370989),(1894,17614238568165740802326436309092384812),(1895,468429891953074246),(1896,436895898468458528),(1898,53331683287072),(1899,62128917159968),(1900,121503618965536),(1901,262474118076930293647676858374),(1902,57180980633668),(1903,7637807827212045525128),(1904,4353900032388126728239),(1905,508963937866588197),(1906,995365344221339735),(1907,2353021977261412141442458062061574),(1908,8117540287059636330629),(1909,572013783833829438),(1910,4538430527368699109414),(1911,21103888037225259518852892544303546372),(1912,468418346409598993),(1913,2393537278867217863065048172249092),(1914,8560329707623531487365),(1915,1819512527668027438),(1916,1008927271266549812),(1917,9335092949921158905910),(1918,571983612630984110789880373270),(1919,423386197420032007),(1920,109408386842632),(1921,62129789829200),(1922,100609542119447),(1923,17614035657403322253988199937570127876),(1924,9335047913926496256052),(1925,531476439183843350),(1926,572022029969711126),(1927,3726481021160122490901),(1928,4686004449718382747689),(1929,1416249784221415149942065085299193484239249429),(1930,2150175606465544500002193808932908),(1931,609136323133350497794323972231),(1933,1139544861244620988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1344b8808f1169 0x263e1df88ec92e3 0x26ee19c87a51d49 0x2d5c49bc9371ded) (w 0x225c60f8f111387 0x26ec46482bb098a 0x22c4392890b0012 0x26ee54d890f0f4a)) (q (w 0x2cf4457864915b5 0x644483870d0b66 0x217c5b38e7f0312 0x243c310890515d6) (w 0x17a41a98bfc915f 0x135c24e810b1146 0x2ec416c80270316 0x232415d8f111116))) (q (q (w 0x2448789bb115e 0x1eb444b87051216 0x2a6c39288b1120a 0x26ee4858936915f) (w 0x241c4f3c70d1a71 0x2bb44f9c1891306 0xb6255dc6a1134a 0x2aec4dd8bb113e6)) (q (w 0x232415d8f1116ae 0x225c45786a11586 0x1c9448280090f5a 0x25c445887051226) (w 0xaec5d848af9536 0x27ce19c8bb09377 0xe2c1c6827b10b9 0x2b6e3998e9a9577)))) (q (q (q (w 0x2122575c0ef1911 0xcf41124b4981f6 0x2ff669f8d16971b 0x1e3a640c2bb1951) (w 0x3a5c2c0898913a2 0x359466a870f04f2 0x150463f49d186d6 0x1d1438789891636)) (q (w 0x1ccc5cd4c8999aa 0xdac42e8b0b06f2 0x5c422f858a9737 0x189c128445f82ea) (w 0x29c73542518cae 0x1ba43788451089e 0xd9c32f875f0d76 0x1a24561838905f2))) (q (q (w 0x1bb437d830a99df 0x35860e287289a2f 0xde42aa8581041a 0xdac6b2885d1736) (w 0x644626820c9737 0x30d464485410c92 0x1c3c60d8b9b1312 0xdac6b28cd50e0a)) (q (w 0x35ce2628b9b93a2 0x3b3a0b7c16f110d 0x286c0bc4e1588da 0x286e04f8edf02e2) (w 0xa3c119858106f1 0x35941a4834b0686 0x4ac426437986d6 0x5451c89d11c7a))))) (q (q (q (q (w 0x64106828f0036 0xde44c48c890a82 0x1c3c66a8bfd1aca 0x16dc446412b86d6) (w 0x4241b843798692 0x229471681c51c7e 0x24e428682331afa 0x19bc34c894306f2)) (q (w 0x329c46b878f0e5e 0x15246658dbf0b12 0x4ac45f89930a82 0x22a2095c71f06d6) (w 0x230c1a4844b1c7a 0x22360cf82ec86f3 0x27460e2860d0e51 0x22a40e28b5b19ee))) (q (q (w 0xd9c4f786f5111a 0xde41a882f906ba 0xde646183490e1e 0x328c43784751de1) (w 0x6b466c85d493df 0x105c45489ef05f2 0x2c6c1e586f10dea 0xde449e86570d92)) (q (w 0x230c1a4870f0c1a 0xbe437a888c86f3 0xd24158844b1a02 0x27be2db8986882f) (w 0x1adc2a085491b15 0x195c31386c910ea 0xde44a389ef127a 0x4ac46184170692)))) (q (q (q (w 0x21d40da43798e1e 0x40c17a41b5903e 0x327c5dc81b4903f 0xd2420b8c61058e) (w 0xd2c1208b0a836b 0x28e623c886493df 0x2ba41f587470775 0x1bd45e2875e87d7)) (q (w 0x74c4934b0b85d6 0x74e45a889b124a 0x1c3c2dd86f302c5 0x133c1d0888682c7) (w 0x1d8427286f30c92 0x27ec07381630672 0x270c4d241638e1e 0x270e39282bb1e22))) (q (q (w 0xd0c51d834b0fb5 0x2d6c43a838c96b7 0x217451d82d096b7 0x15b46cc42d18686) (w 0x2f1608182ee9773 0x18740c983ad0b85 0x262e379898a98c3 0x38e2644c85d1a4d)) (q (w 0xfac64fc5410a92 0xac46c1885c9947 0x1c3c6b5898e99ab 0x2ed45f1498f8a8a) (w 0x37646d380e70ce6 0xaec0e28b571116 0x3392339c3cb0e3e 0x15543378b2f0dae)))))) (q (q (q (q (q (w 0x19cc4668c651cde 0x3aa4493892911ca 0x142438789890672 0x25dc3318e390946) (w 0x226c4988c9f1df2 0x4242c483708ce7 0x71438f82bb0606 0x33663378a4e976b)) (q (w 0x22d4672c3491789 0x249c377870f176a 0x233444d8ca70e5e 0x24b4719867315b6) (w 0x1436498850d18da 0xd244dc4673898a 0x373c28289629373 0x258e2a2870f0e8a))) (q (q (w 0x2ed645281551271 0x5400d839d11d9 0x361c2b685770776 0x28b433185450a0a) (w 0x641cc84c68aef 0x1bcc08080fb10e6 0x200426885ab1b1a 0x13462a2870f0a0a)) (q (w 0x26e20680770135 0x1514400c50512bd 0x78c1ed85fa945b 0x19bc68146978d2e) (w 0x39c26786ed0722 0x133a67bc70f1116 0x200426846ed8dda 0x1cc43144d18a8a)))) (q (q (q (w 0x267e144899e9a03 0x373c43986f3131d 0x30da4c7c5450e1e 0x2ec444483a51c2e) (w 0x16bc30c81911892 0x1c7c5728bec9113 0x2b960e283cb0c4a 0x23c25f6c05d02f1)) (q (w 0xa8442e48f1838a 0x1c3c5fe8b9a9a4f 0x9ac62986829737 0x1ec41c88b11165e) (w 0x1b6c06482bd0052 0x30d419c8bb105ae 0xf4c62485c10c92 0x1da452885af0322))) (q (q (w 0x4aa064c7050e3e 0x2582341c6a11736 0x1ca44b28b2f05f6 0x134c4548a931737) (w 0x64462088f097fb 0x314c5fe889a98a7 0x2bb2300c7050c02 0x227c49f89471e26)) (q (w 0xff25fec6a10012 0x3a1c2cb846d08ce 0x317c0a8815b18a7 0xb6401387b90f62) (w 0x3bfc2f480091116 0x359638f87050576 0x33bc0be82b510a9 0x216c2968e970b32))))) (q (q (q (q (w 0x22843878d650672 0x360e26988a91526 0x1ec42cc846d1cb9 0x3a407781590b3a) (w 0xce4387885b0a5a 0x363600489c29b0f 0x2ec45ab8c411b0d 0x360c30d819115da)) (q (w 0x2415d871f17fa 0x22bc4934bfd8e0a 0x1806169860117fa 0x1b6c24d867b1111) (w 0xe463828b2f0722 0x236a33dcac31121 0x15741c84bfd9586 0x19ec52886a117fa))) (q (q (w 0x360e56188d094a3 0x32c23a8c8b19dd 0x14b42a085490b2e 0x2b0c3aa833910b6) (w 0x3104350870f1b06 0x1c1433d861b0322 0x29445fe855d0e3e 0xff43eb88888cf7)) (q (w 0xe4420e83ad0ac2 0x249c0e98c4907a6 0x327c49888af0876 0x24a444d8d2902c6) (w 0x1a84300867b11ca 0x58e38282d30d06 0x2c1419e818f0015 0x3c442f48d651386)))) (q (q (q (w 0x23a449a871f0576 0x2b0c467400b8aba 0x249444e893d0016 0xde2005c68302c6) (w 0x6d446d41638d42 0x58e38788c302c6 0xe2a0dac81f111d 0x322415081d386ce)) (q (w 0xd2c01743798e1e 0x215c15a80a119de 0x165c147846508ea 0xde429685410a92) (w 0xde62ae870f1172 0x64c1d680710059 0xf3440d87b1005b 0x57c0ad8531078a))) (q (q (w 0xf4e2cb8d550a72 0x6d471e898706f1 0x58e005868302c6 0x58c4c38ac31155) (w 0x261c45a41638016 0x3b520b1c1630016 0x261c45b41b588da 0x35ca005c00b02c6)) (q (w 0x192405841639b32 0x1c3c3b089770672 0x249a058c7450322 0x7bc40e43798192) (w 0x2db2300c701189a 0xd4c6e4467b8e3e 0x1a0e15d8b570bd2 0x2f4a3ebc4511569))))))) (q (q (q (q (q (q (w 0x1a0c16c8b571a56 0x1a0e63582bb0bd2 0x2fe05f8257005d 0x1bc41a583491d45) (w 0x207632b8ae90d92 0x3032005cb5b0015 0x3aa444f8cf70306 0x2294454888f0482)) (q (w 0x10bc19c870f113a 0x1bb20c1c2590cd6 0x9044458d0301ce 0x1c3c0588e6f119e) (w 0x19bc23986a48163 0x2ed40aa893d0162 0x10bc3248b3f0672 0x22aa058c2590cd6))) (q (q (w 0x3aa445c8e6f1c7a 0x1a9a376c8c30e1e 0x22e4376866f0c02 0x22fc45b88c31d52) (w 0x2cfc38781830162 0x335a0c1c649174a 0x5f442a860193da 0x215a376c34310ba)) (q (w 0x21740be86018c02 0x1bb405888898686 0x10dc2148ba50306 0x2ed2058c2590cd6) (w 0x2cfc2ae83391a0e 0xd0c300885c8307 0x2e940c188bf14ba 0x19ac21b84290c92)))) (q (q (q (w 0x1806058855d04b2 0x233c474cd2110b9 0x157419c81550d06 0x180437688891b36) (w 0x19ac21484370162 0x2cfc38f864904b2 0x16ec46140b1974a 0xf7a214c93d1152)) (q (w 0x18d42f985f103c6 0x113442e889f03c7 0x24e2300c4d3114a 0xce40c185bb0d46) (w 0x60e59f855d0b36 0x2172351cd07117d 0x1a0c2dd88cf1606 0x78c42e45bb8672))) (q (q (w 0x19bc30085bb172e 0x10a42ae8d9b0eea 0x1ba437886f30e76 0x2c44bb875d1412) (w 0x1c7c38784d3174a 0x2c1a48b3f0672 0x27b4051802e8163 0x180642a846503c7)) (q (w 0x1bb61ff8a5d0b36 0xbc22786350be1 0x2154051c9ed0146 0x217444f86ed02fa) (w 0xffc452844d0696 0x78c42b46ed8aba 0x119423c834b10ba 0x2e940c1859b117e))))) (q (q (q (q (w 0x1c7c3ba866f0dda 0xce437984290aba 0x1bc439d87490e8a 0x1c3c1ff896d0dd2) (w 0x28c42b4183967e 0x2e5c1a5885d02fa 0x19bc37681830b76 0x10a42ae8d9b0eea)) (q (w 0x2cfc19c871f174a 0x1bd437986f10dd2 0x25b43a287490e76 0x2c41a4870f07fe) (w 0x1a6452740a38016 0x5f430040b186d2 0x2c454985990b2e 0x3a5c1a1834b10ba))) (q (q (w 0x60e2a4852d09a6 0x30840648d3f0419 0x1e3a064cc7f051e 0xd2c42e82410d32) (w 0xaf412f8aa086d3 0x6445d8885d0db2 0x24f447f88c312ae 0x2e9419c80c906d2)) (q (w 0x15542ae855b0aae 0x16ee2c483688853 0xafc4b980ef1d65 0x2ec416b86db0576) (w 0x16ec49e88c30322 0x32619c871f0192 0x2ec40aa86d51481 0x16ee63f8ccb051e)))) (q (q (q (w 0xafc4b980291d65 0x6445d882d70db6 0x2172300c68311de 0x78e1a5834303c6) (w 0x119445f847910ae 0x24e40f18a388ddb 0x366c2dd86ed0c02 0x10a42cb84650192)) (q (w 0xd2419c871f174a 0x14b42a085490306 0x2c59f870f0146 0x19ac1278c268147) (w 0x26cc4c484330193 0x34b442a424f8e1e 0xd44452870f13d2 0x1c3c3b0873b0ef2))) (q (q (w 0x93c54988a90e3e 0x93c4548ee509a6 0x5bc4fd424f914a 0x2f14461416f8e1e) (w 0x192437986f502de 0x26242728761127a 0xdac6a344298e1e 0x255a2ddc9b30cd6)) (q (w 0x3a43dc46ed88e6 0x105436b83fd0a4e 0x221c62085c11872 0x156c38f819111ce) (w 0x1f5443745278aae 0x16ec4ab84790e93 0xaec7878aec8fab 0x5f443782ab17f6)))))) (q (q (q (q (q (w 0x16742dd893d1186 0x1524296870f0faa 0x261c59f824f0852 0x1664293859c8557) (w 0x1c040aa88e702b2 0x157438f89cc8853 0x2c05182ab0e1e 0x105462d88be8a4f)) (q (w 0x25842e085bf0322 0x24e42388c5a8b77 0x192433582350b76 0x258439d86d10ebe) (w 0x31ac6cd877917ae 0xd441c345bb8aba 0x1c7c5d285970b76 0x14b42a489870aba))) (q (q (w 0x93c59f870f0a4e 0x28e00580a30556 0xb6407488051ca1 0xaec4458b190cde) (w 0x341c2aa8c0d0f1e 0x38b40c189770c92 0x34fc447889f0e0a 0x2294454834918da)) (q (w 0x93e19c85b71126 0xaae4a18d6111ad 0xc0c2aa81091af5 0x235c15d81c50556) (w 0x38b4690871f1286 0xd2469f88bf1286 0xaae005895710ba 0xe4e1c9839509b9)))) (q (q (q (w 0x1884352866f182d 0x21c1118c928a4f 0x1ee43e187d308d6 0x3a40c587ab001e) (w 0x222c16c8b5701de 0x11c4382871f0576 0x27b405f400f88f2 0x21641a1878f1bd2)) (q (w 0x11e40078bfb1df6 0xce429384650b1e 0x1d146c980050aae 0x136c71f40878aaa) (w 0x7143c7866f1bb2 0x21c321834d18da 0xd242aa86210e3e 0x21e4bb86490cc6))) (q (q (w 0x3a43dc81b507f9 0xaec4458b5701de 0x88e47f89510e3e 0x230c1118d2111b5) (w 0xce4043834910ba 0x21e68385570ab6 0xaaa111c9c90645 0x2c051824f010e)) (q (w 0xce4004800e810f 0x3e2cc85570b3a 0x32e63283690195 0xc8e1a48369051d) (w 0x16642aa80cb001e 0x30840f1886e801f 0x16742328479001e 0x21c29685410a92))))) (q (q (q (q (w 0x28c005824f0556 0x2c424480be801f 0x27c0c189770cc6 0x21740be885513da) (w 0x28c00588a90686 0x56c69b4087801e 0x35443c740b19116 0x1ab433782650d0a)) (q (w 0x156c2c988430d4a 0x3a405887b70aaa 0x1c7c5ab888b0012 0x1c1415d82d9031e) (w 0x25dc32483390c42 0x23cc02884dc8163 0x18ec13286db12e6 0x1a9435682db19ea))) (q (q (w 0x60e1c9859502b6 0xce44bb86491a6e 0x164c5fd8952849f 0x25dc324824f0aaa) (w 0x188438f87050162 0xbc6e284888163 0x31b442e89ed013e 0x24041a1834910ae)) (q (w 0x2c40be89770cc6 0x21bc4f687da805f 0xbc1a1834b02fa 0x6c1cf850e805f) (w 0x150400c80150776 0x15541b440b18a92 0x62405884730b2e 0x14b419c82bb05b2)))) (q (q (q (w 0x39f406540b18e0a 0x2c42a485410a5a 0x38ac19140b18146 0x15242a080b10692) (w 0x78c1b387d68163 0x21740be886f013e 0x15240588c210686 0x28c005802f0a82)) (q (w 0x3e04382ab001e 0x1e3c3378d430711 0xa2466c86a6805f 0x1cbc44f8e2d184e) (w 0x26243248e97194e 0x22944548c6d1366 0xdac01740878e1e 0x250c0848ca8805f))) (q (q (w 0x1cbc2c483710576 0x31b456d8ca711ae 0x14b473e40b19996 0x1d844d98649005e) (w 0xbe310870f0e8a 0x2c043871f0162 0x28c4d986630cca 0x1c3c3a287610a82)) (q (w 0x21c017812b001e 0xbe00580a3001e 0x255c5a18d0d10dd 0x192433282f913d2) (w 0x33fc3878ed909ca 0x2caa043c08712ae 0x5f43a440b188e6 0x2c007802f010e)))))))) (q (q (q (q (q (q (q (w 0xa7c0e9400f8146 0x3aac0be8855005f 0x235a043c8a510ba 0xce434180cb91d2) (w 0x1c7c2ae87051b36 0x1574351855d1a0e 0x2f52095c349010e 0x1b546a241d383c2)) (q (w 0x14c467a82db112a 0x157429c815b0306 0xce475781839b36 0x46c5bf41e38196) (w 0x32c31081e2849f 0x1c7c3828d9b0d06 0x215a065c3390aba 0x32c0be885d005e))) (q (q (w 0x4ac1a480870b6e 0xbe00580a3001e 0x21e22686d316bd 0x32e22686d312b5) (w 0x1a0c60f82d51b19 0x1c7c2ae8c6b1b36 0x20ac46b412b8e0a 0x2f4c6c641e3917e)) (q (w 0xaec77f85e9160a 0x1c7c382855d0d06 0x22944a488f70557 0xb5440f88be85ab) (w 0x243216acea511ae 0x192433286ad05f2 0x11cc757852d09ca 0xa2440143238c3e)))) (q (q (q (w 0xda60e28e12869b 0x28c005832305a9 0x2122007c02f001e 0xde445a402f80ee) (w 0x28e44d83491a7e 0x249216ac103099d 0x3c719870f0146 0x3c498850d0016)) (q (w 0x2c3449340a38016 0x2334706836d089a 0x1b5415d82bd0c9a 0x2ec40aa841d0572) (w 0x97c49488e511de 0x19243198dc28647 0xdc638785d91a4a 0xdc41bcc2890fb5))) (q (q (w 0x24943b48971124e 0xd2445a87050646 0xce4051834b10ba 0x226c0058e33125a) (w 0x71c3dc446b801e 0x33d40fb80e901de 0x10641fe88950316 0x19c469286450d56)) (q (w 0x25c449383790a1f 0xc8c2358c9f0876 0xd2442e88b50e0a 0x226c49488e50696) (w 0x2c007892d1c66 0x28e05187690672 0x322191c971124d 0x26cc219800b0a1a))))) (q (q (q (q (w 0x1c3c49887450ec2 0x22d21bcc00f0146 0x1bcc37a816f178a 0x1c3c27287610c92) (w 0x38cc49280a31136 0xc8a0b7c00b001e 0xaf415f80291796 0x2ec447782d70c9a)) (q (w 0xb4c49488e502aa 0x11ae0c88701148a 0x16bc0e086451541 0x11ac19d83230ce2) (w 0x1c043b488e5148a 0xc8e0c882d30876 0xc8c235c2890719 0x40c5858bc48647))) (q (q (w 0x327c19188b50e1e 0x226c492816f0a92 0x28c005892d1c66 0x1dda0b7c00f06f2) (w 0x249c3388371069a 0x1d84332873b12e2 0x24b438f870f09ca 0x1da4051800b001e)) (q (w 0x3c4b8432386f2 0x143a1a6c3790ed2 0x10ec1a6892708d6 0x23941698323193e) (w 0x24b4719889b1252 0xde4051800b001e 0x207c45a40a38b6e 0x3e007816f0146)))) (q (q (q (w 0x3592051c10302cd 0x22a472281679142 0x26a20b7c4d31526 0x19c42fc8b5f09b2) (w 0xdf40e9885c8647 0xd8c08d8a8c83a7 0x166c0b0815b05b6 0x227c39b84730b2e)) (q (w 0x1c040b788910646 0x134c54988a9113a 0x1e8c4528b3f0f32 0x30420b7c58d001e) (w 0x6243b284cf0c92 0x2f1417586f50df6 0x223c1a4870f05c2 0x1c0454d816f1dca))) (q (q (w 0x2cfc3cc88a9113a 0x163400787a3114a 0x2c603380b082df 0x15746b283910ea9) (w 0x37ec1e942e18e3e 0x106463b8c36869b 0xcf438488e70daa 0x16343d1800e86e3)) (q (w 0xb8600482e086f3 0x1bec3b28c13099d 0xd245e282eb0dea 0x2a6c45f89cb0723) (w 0x59417043d38e1e 0x205c41b83d318e2 0x252449c8c6f0cf6 0x341c298852d0012)))))) (q (q (q (q (q (w 0x389c0b7858d001e 0xde459f859b0b32 0x165c743837085c3 0x18040b0815902a6) (w 0x30121b8c7010e3e 0x332c4f68b8f08ca 0x152470f82eb0b2e 0xf4c1a4852d0a82)) (q (w 0x21ac1b888bf1396 0x3c54d893918de 0xde459f816f0b1a 0xdc6170817d0012) (w 0x34dc0b0815b05ad 0x17a41a643d38322 0x244a882231392 0xc341668ad488d7))) (q (q (w 0x136639b836303a6 0x143642b88b91156 0x234437c80771999 0x2f14320813710b2) (w 0x42428683491056 0xc2f483c31dde 0x3c387834d1aaa 0x14b40be80090b1a)) (q (w 0x292c38f8c6b0b2e 0x17a401687b8869b 0x21e402281190a1a 0xd34081810101f6) (w 0x31ac525844707fa 0x1c3c54d863508d6 0x5f40048b3f0e3e 0x56c0af85310a72)))) (q (q (q (w 0x163400787990b2e 0x1d9412a8b06805b 0xb212ac9ed02bf 0x5bc170837107a6) (w 0xb61b8847306f2 0x74c1a6c22915a9 0x6ec709893306be 0x24f41b1811b0612)) (q (w 0xd4440443d38f32 0xd2470f8ad50c6a 0x4ac1b488b71266 0x1e6449e83d3119e) (w 0x5f41b8802d10ca 0x5bc2c6800f05c2 0x372a016c379167e 0x5545d8825f0c9a))) (q (q (w 0x644620833910ba 0x6ec1448a448257 0x2fec08d83090706 0x2d5c3d8415591b6) (w 0x2bb415d80e901de 0x4ac0aa42e18e3e 0x206c17080090f32 0x156c00481911882)) (q (w 0x1c042ae8c6f0aae 0x14b4144815e8257 0x11cc37a859d17c2 0x230c1a48bc505d6) (w 0x1c3c54d87991392 0x31bc76b812b0aba 0x192c21441558aba 0x157463780090256))))) (q (q (q (q (w 0x163400781550b22 0x57e03b81368257 0xc040d58109108e 0xb2c56a835105f2) (w 0x2f1470f82eb0572 0x230c111886f0692 0x1c3c54d87991392 0x5540be812b0aba)) (q (w 0xde459f816f0e3e 0x4ae2c6800f005a 0x157409587991279 0xb62c6800f005a) (w 0x4ae03883ad1779 0x5561c985e90461 0x1ee40aa89731dfd 0x55638f85e90726))) (q (q (w 0x5be23885390b2d 0x2542118c67b0b35 0x127427142e198d6 0x1e645498d0686e3) (w 0x3c3d188a509a6 0x3b1477343938b1a 0x1b6c24e8ef70f62 0x2cbc4b281c1009e)) (q (w 0x318a0e0c7050e52 0x7144b084df19d2 0x1ca459783cb0376 0x1a021e9cc6f0aba) (w 0x2584214c77504de 0x19946cf446b8da6 0x42453987650a1f 0x250c0e9846b09c2)))) (q (q (q (w 0x1c7c15581c118c6 0x7064a48c6f0012 0x1bd4164825505d5 0x22fc4e58349178a) (w 0x2a6c23a886b0382 0x206c40b883b0e1e 0x252411881c18fe6 0x14c4296800918de)) (q (w 0x8c6683859b0b32 0x29bc1f480710765 0x86c44a425588e6 0x9541e583590d0a) (w 0x1fbc3f9880b1076 0x149e2398c950c76 0x2a6c2db855d18de 0x8c42ad80090aae))) (q (q (w 0x16563cc89508463 0x8c2293c0090a4d 0xb42c6800f06f2 0x3b5c63742318726) (w 0x3c1188e270aba 0x8c61c986250b1a 0x2f141bcc2c915a9 0xd4444783938692)) (q (w 0x1b1c4b082db0b77 0x2792300c70f0db6 0x22a438781670b76 0x163400787991526) (w 0x8c40be885509a6 0x59c26c889082cf 0x13841e6810903a2 0x19e43f486010c22))))))) (q (q (q (q (q (q (w 0x56c64a881710aa 0x5bc298817d02c2 0x8c401685b70e3e 0x11cc22388a10012) (w 0x22a4065889f1d5e 0x1e6454987a3114a 0x59e269858d001e 0xb6c1a88393117d)) (q (w 0x1c3c36d86c712c2 0x22fc15588d68727 0x31bc004834903a6 0x1dc55341d38f46) (w 0x272c5e281370df6 0xafc08744d9917e 0x136438282ab05b6 0x250c08487cd03a6))) (q (q (w 0x2cbc27087fd079a 0x14e41c98e570c22 0x2a6c298816102b6 0x1e6417080090e1e) (w 0x5f44358c6f0e3e 0x240e041d38f46 0x117a0e0c46708da 0x13841a881430212)) (q (w 0x142424d8e5f1d0e 0x134c0e985970382 0x1c7c3cc82e10b1a 0x11aa0e0c7a318de) (w 0x126c40b884307a6 0x74e63780090e3e 0x2f1409b82cb005d 0x55445f89cb003e)))) (q (q (q (w 0xd7a017c0090556 0xde21a6c363069a 0x22fc6288bc506a2 0xd3446b82ab005e) (w 0x2cbc27089430212 0x11b423381d30c22 0x70429687590b2e 0x1c3c54d817d10d6)) (q (w 0x1c7c3cc82e10012 0x2722017c7a318de 0x355436d86c705b6 0x56c29383c509ba) (w 0x1c7c0b7853102c2 0x2a6c23985970a5a 0x36da0e0c5b70e1e 0xac0fe84fb0522))) (q (q (w 0x25843dc8071177a 0x1fa41fe80cb093a 0xa4462d41d3902e 0xac54b81fd05f6) (w 0xff40aa8071177a 0x1c7c22381d309c2 0x1c7c38281828557 0x40c286418382c2)) (q (w 0x2ef40338183026e 0xaac08780030766 0xf340e984e10212 0x1ff440587cd04aa) (w 0x5bc0be85310fde 0x1e6417080091536 0x111c23985970e3e 0x16cc31940038196))))) (q (q (q (q (w 0x19240c485d50ba2 0x2cec35681fd0742 0x7020c1c29300e6 0xb42db802f0006) (w 0x3c3cc81670462 0x178c1ac40038b1a 0x1ebc356883b03e6 0xfa4038806d083a)) (q (w 0x1b5c24e84d514de 0x3392017c55b0aba 0x3a42fd88c30dde 0x2a5c0a280d10376) (w 0x20ec42287ed0f5e 0xd641e882910cde 0x10741d386ad0d4a 0x251c004870f177a))) (q (q (w 0x7c45c682d881a3 0xaec1808303037a 0xd4456a41458e0a 0x2f1415c82c90602) (w 0x3440a288c30692 0xd32068c71f0e1e 0x236c5fd811b195e 0xf0c1e685b301a2)) (q (w 0x1c7c58f84e3128e 0xb6407b816a81a3 0x178c17f86c5063e 0x3a641ac82c10632) (w 0x1eac3d888450f8e 0x1ab4004810b152e 0x1c1406682dc81ef 0x3dc111891d1d1e)))) (q (q (q (w 0x107435681f503e6 0xfa4038806d083e 0xbc06884db14de 0x15742ad85570a4e) (w 0x1c7c0048a9b0b6e 0x31bc2ca818310de 0xc2ae85930b22 0x3c38787990f46)) (q (w 0x59c118802d0b1a 0xb63d188a48007 0x163400787a31cb1 0x24ac26f40038006) (w 0xbe59783cb0dae 0x33645c882b11a1 0x46c6cf834b0699 0x1312068c17d10ae))) (q (q (w 0x51600180f78f46 0x39ca0b3c4c50005 0x11cc2cb81c182c2 0x31bc46181d39a0e) (w 0x163402181670f32 0x3bc0cb41f38006 0x16647568939032f 0x54c62942239a0e)) (q (w 0x2bac6b2815502c2 0xaec38f8c6b1272 0x17a4004822303a6 0x16340218ba5028a) (w 0x59c38f81f30006 0x73a0a9c2bb1dfe 0x36dc3bc42239362 0x170c2e286d10c9a)))))) (q (q (q (q (q (w 0x5541d68bbd0046 0x111c757853107fa 0x22fc0b7871f18d6 0x5140f98153116e) (w 0x16340218ba50012 0x341c63740238006 0x21741c1415382ce 0x375c15781d502ab)) (q (w 0x236c0be8bfb10de 0xc0a984c50f32 0x277c0808b4883e7 0x2045ca8109026e) (w 0x318c435819718be 0x2468384751272 0x31ac2c68043174a 0x552118c59b0e3e))) (q (q (w 0xd8c15780811436 0x318c0be886b0236 0x14408741558b1a 0xafc4b987cd09ba) (w 0x14c416d87fd0db6 0x240b7816102b6 0x31ac7578447021f 0x59c11881550e3e)) (q (w 0x16340218ba509a6 0x5140f987690006 0x34468341678046 0x22dc4558323019a) (w 0x5140f9816703c6 0xc2c680430046 0x272450a8db48047 0x33646d886f1186)))) (q (q (q (w 0x18b432b87a31415 0x250a068c59b08ca 0x21745cd8b710c52 0xabc04081678536) (w 0x1194068886b02a6 0xc683859b08ea 0x28434f40d18046 0x1ae40408a9f0536)) (q (w 0x11940b3895682a7 0x165c5b082af0102 0x5f40e981c110d6 0x85c0ec885c82cf) (w 0x22e431481e396e2 0xabc04088c30196 0x59c45f885716c2 0x8c001858d0086))) (q (q (w 0x3460a280d102fa 0x3804083801d12ad 0x16cc31489ab1b8e 0xff43f5802f1286) (w 0x119c29888d71292 0x166c2cc8e271a0e 0x240f6871f09a6 0x13145678154803b)) (q (w 0x18ec087402f91ae 0x1b6c26e83c5192a 0x2438f870505b6 0x14c40b0815b02de) (w 0x1432087c4730b2e 0x334262811b0196 0x2a6c0218b611156 0xbc08780030b1a))))) (q (q (q (q (w 0x134c0a2801d02fa 0x34401185b70006 0x236c06a8946803b 0xbe1b988da8047) (w 0x2e92066c0f7117d 0xacc0a940d18086 0x20415781e281ab 0x42c733410f8c52)) (q (w 0x2acc02487b082a7 0x99c5c6888b01d2 0x39740a983030602 0x156c2ae871f036a) (w 0x5560cb82bb0aae 0x24f20b3cc6f0989 0x2d842ae895102aa 0x1574004816708e6))) (q (q (w 0x163400180d1003a 0x10c5b088c281a3 0xc2c680d102ab 0x2352068c01d0aba) (w 0xeca0b7c6390c76 0x78e1f783e9004a 0x136c1e58dd30605 0x203441d8c9503c6)) (q (w 0x156c2ae8e5d0fe6 0x18ec0f9c4730aae 0x11cc2ce8539192a 0x15740048a9b02ce) (w 0xaec2db85570ab6 0x1c7c001801d01a2 0x1574001858d02aa 0x1e540b140d1803a)))) (q (q (q (w 0x251a0b1c7450aaa 0x375c0dd81dd1622 0x2d8446d893d17f6 0x59e00e855d0006) (w 0x203472e423181a2 0x9561f4841b03c6 0x167214dcb610005 0x354437425584aa)) (q (w 0xf2c12a846508ea 0x18b432b8dff0046 0x25442db80091536 0x134c2ae88db0236) (w 0xf0c1e5802e8047 0x8c3768254805f 0x25442db80091536 0x8c414d855d005e))) (q (q (w 0x8e00e800301a2 0x39743d8815306e1 0x2c641f483ad074a 0x127420240d18796) (w 0x9403a87bd0f5e 0xf2c58c83e907de 0x3a444540258012 0x99c53d8b8d01ab)) (q (w 0x136c1e683030602 0xc0a118c2bb0e3e 0x1efc0a980750092 0xfa41f783a51cba) (w 0x7b40be81970462 0x34415d87050006 0x157414d8951127a 0x2400e80230b26))))))))) (q (q (q (q (q (q (q (q (w 0x107459e40d18e3e 0x941f483ef015e 0x21ba012c71f0796 0x944a3810f02fa) (w 0x2a6c2628c6f03e6 0x2400181ed0e3e 0xa6c4a880230b26 0x16dc15d801d0aba)) (q (w 0xc2c6815501a2 0x1e02012c01d0aba 0x2ffc0068c3f0236 0x1554001816702c6) (w 0x3463a28025003a 0x39ec1c183a10409 0x2fec5bf885d07d2 0x164c3878167005e))) (q (q (w 0x236c2aa811b16aa 0x9400e855d01a2 0x16340aa80230006 0x7600e855d0006) (w 0x2522011c7a3082d 0x1792012c8d313ae 0x183400e402f8786 0x43e087886a81a3)) (q (w 0x250c2cd84750822 0x3440a2801d0006 0x255a068c01d0c3e 0x514068855d0c3e) (w 0x72068c01d0536 0x187c46b41559ba2 0x59e30688d082c7 0x10420aac14502a9)))) (q (q (q (w 0x43a0cbc01d028a 0x5540cb817d0c3e 0x514068801d0006 0x7630689468007) (w 0x2e3d1808f0015 0x179408481bb0611 0x2334068c3631582 0x226c38f88b515ca)) (q (w 0x3c55486710796 0x292c492410f8006 0x16dc6ec80a2828b 0x19c40878349028a) (w 0xf2c44d800f1552 0xc493892d0006 0x23b2051c00b1cb2 0xfa459783a10926))) (q (q (w 0x16ac2d284650aaa 0x43e1e585450a0a 0x43a0a2ca2d0aed 0x399410641559cb2) (w 0x200428285ab10e6 0x2c0aa81978a8a 0x2e05187a50146 0x28e2a2898b10f9)) (q (w 0x13420aac0e70e11 0x2d8449841f38f4a 0x24940058a4b040b 0x2c07b8003125a) (w 0x8340f9808f041b 0x8366008b1e83e7 0xfaa118c0fb0aa5 0x18b42a28cdb19aa))))) (q (q (q (q (w 0x335461a42558cae 0x1c3c12a89311946 0x19cc75c86570c5a 0xe2a14dc0031552) (w 0xa6c2a28f1b16b2 0xa6e0018aa90e1e 0xa6c3d68c6d1261 0x2c0f9829b8006)) (q (w 0x2b0417d85e483e7 0x13143d1892d0ce2 0x24b433880d08557 0xc1e5871f1586) (w 0x1e8c4b4892c81a3 0x34446682ab098a 0x2c001871f0796 0x1e8c12a400b83e6))) (q (q (w 0x2c3d2810e81a3 0x1e940cb400b8c1a 0x2e0058003124e 0x132087c79712c5) (w 0x3c3d1800b05a6 0x40c1c841978006 0xc3878197116a 0x115c22d817683e7)) (q (w 0x440d58ccd05f2 0xf6c6e080a682ef 0x53c31a817710a2 0xbac32086f90596) (w 0x40c4158bc51c3e 0x327c3ac8197116a 0x2c38781f30a82 0x1e6400787a30006)))) (q (q (q (w 0x1be46664177801e 0x8140bb41978dde 0x1da402641f38006 0x2c07b804303e6) (w 0x242026c1770006 0x2c001808f021e 0x13602680a3009a 0x24646f8b5d1805)) (q (w 0x25c2051c7571b39 0xc007800b0f32 0x1bec2e58764801f 0x1c3c5e282eb0dea) (w 0x1a5c428410f8692 0xb240d681b10466 0x2f1432082eb0596 0x1c3c0878c9f0b66))) (q (q (w 0x3c1a4804d0016 0x3e00781030006 0x354c4b887690535 0x3c001804d0016) (w 0x25c43cc8144801f 0xe026800b0006 0xc2a28103021d 0x2ec2001c04d001e)) (q (w 0x1fe2005c709126e 0x116434d400f8f6a 0x17c43308232809b 0x1bc43a5874d1936) (w 0x1e743438ab11992 0x187c4a4410f86ca 0x1ce42fe810f028b 0x15cc632894c82ef)))))) (q (q (q (q (q (w 0x25240b784731252 0x246c4a8893f02ee 0x1894450417791a6 0x31020a2c145175e) (w 0x43c31389350322 0x254449f873902ee 0x5ba0f9c8d31236 0x2542102c94908e6)) (q (w 0xa6e48d8255997a 0x7cc450887102ed 0x51414d88bb0e0a 0x254449f89350b66) (w 0x18ac087414591a6 0x246c4a8873902ee 0x7cc450893f11a6 0x5120bbc1450e02))) (q (q (w 0x95445d41458c32 0x246c469814502ee 0x6400a882c828b 0x36c3728af10a8e) (w 0x1d1439c8e4112f6 0x11641ba857317ee 0x1ce464b879717ee 0x8120bbcb350ae6)) (q (w 0x920f9c9490c0e 0x25442c381f30d42 0x24a42818176804b 0x234c0918951004a) (w 0x9648d8145129a 0x22843128ac30409 0x516091830903ba 0x5de204845b02f5)))) (q (q (q (w 0x140c49481451d4e 0x25342aa84f709fa 0xb3416786fb0612 0xb840918739061a) (w 0x18fc536871b0ed2 0x516469871b0c76 0x5ee31e863b17c9 0x2de20f9c70104ed)) (q (w 0x51401242558d12 0xf8427e40259236 0x9de50f84b4828b 0x38d214dc1bd1d81) (w 0x18c0f342ab8c46 0x1692159c5f30be2 0x28dc45b42bf8a7e 0xd2c272432394c6))) (q (q (w 0x22ca1b9c65f06e3 0x39da1bcc8b11536 0x2a6c41f43918dbe 0xea462e43938006) (w 0xf0c3378b26874b 0xf1619e819a875b 0xf4644c861b122d 0x33f21e9c7391bdd)) (q (w 0xf821edcc9d1536 0x3a741f5c44f0032 0x151c29f87a50b52 0x20c09f44058a06) (w 0x20e00c8015023a 0x151c28184050ae2 0x47409f44058a7e 0x151c2818082882f))))) (q (q (q (q (w 0xaec70c40838a7e 0x15c41eb8e9c883f 0x20e28184050106 0x20c202c5750b49) (w 0x1012041c7a50a06 0x393a202c7a50a06 0x167c5798019023a 0x14fc2a3850308fa)) (q (w 0x11ae3d28b2488bf 0x11ac202845f0105 0x101636f89848107 0x20a15fc56b057d) (w 0x113c74e40838f5a 0x1c0c38288b088bf 0x157c33b877a88d7 0x12763048d188937))) (q (q (w 0x134634983d71b1d 0xbe226cc7870d39 0xd8c28b44db8696 0x30cc031821e89bb) (w 0x13ee31589fe89c7 0x14364658a9b1191 0x383a28bc4770305 0x1952293c6790cee)) (q (w 0x2f722a9c7f71072 0x1574065447188e2 0x296c19485e68197 0xe2c1c3824b0466) (w 0x365a125c36514ce 0x89c0f0835f0506 0x15de1668a3a8653 0x165654d80031209)))) (q (q (q (w 0xac44df8d7d0c5d 0xa3a2cfc20f042a 0xde22ddc5830afa 0x279a1bcc8b30006) (w 0x140c2d445cb8cae 0x18061dd83be8bcf 0x159218dc41b0635 0xf1c1f44611931a)) (q (w 0x1e5458d463d99be 0x3d477946438e8a 0x2c2232ac2bb01da 0x5e4398845b08c2) (w 0x198624c8d0a88c3 0x1792082c0ed0209 0x19ae39581cd079e 0x3302339c4990969))) (q (q (w 0x1a340a2467782fa 0x1cc43c6878f0de6 0x19ee22783e0828b 0x179e3cf85730bcd) (w 0xa52341cedd139d 0xd4c648400f801e 0x1a7e50884fc8d2f 0x1692351c53714c1)) (q (w 0x14f42d246c5884e 0x6ec2fd884e8ddb 0x25bc17e866f0ce2 0x13f4084812f109a) (w 0x1d261ce839b073e 0x1d56281811d13f9 0x13f23abc735109d 0xe6c50887598b0e))))))) (q (q (q (q (q (q (w 0x1e0639884d3073a 0x134c1ce839b0d3d 0x8f468889ce8d3f 0x1a9413386d10642) (w 0x19c47098999089a 0x20fa3c3c61f0e36 0x140c2808e391c52 0x1554200840d080e)) (q (w 0x14d429787868f2f 0x20b429684c7107e 0x11cc1ce8399071e 0x1d5471c84730b2e) (w 0x13e436f8735109e 0x1034203839d0736 0x15543cb811d0802 0x1b446888be68f0f))) (q (q (w 0x1136239844d0b2e 0x26b41f880e71559 0x157c65a8be70746 0x8f43fa87f7089a) (w 0xd543388e350d4a 0x2134427847306a6 0x1cd471c883f1ba2 0x140c28087190e72)) (q (w 0x4743c384f509fa 0xe6c1c7882d0d42 0x10042068407073a 0x17c413f869c889b) (w 0x182c1b4427f8bee 0x1c661a4884086d3 0x1e1e42787350e91 0x1e1a3cbc0831081)))) (q (q (q (w 0x1de43bb85550ce2 0x356a3c3c71b089a 0x3a7c41881891c1e 0x72c0e2882f1372) (w 0x213439a82ff109e 0xe3c2aa89f10e92 0x2f5c24d88410e32 0x1cfc36a871b089a)) (q (w 0x1e5c71c87870d86 0x1c6620684070802 0x6ec16389e51099 0x19bc39a85fb0dfa) (w 0x1c64503877b109e 0xe6c1cf87870e76 0x2104388844d073a 0x181c13f884e8e33))) (q (q (w 0xe6c1cf86a10bfa 0x1da43038757080e 0x42428084f484ff 0x21343bb86d50602) (w 0x281c2aa839b0e72 0x1cd4427871b0ce2 0x8fc76646d5889a 0x19544d2888b096a)) (q (w 0x3244269838f105a 0x19d439e86d30d86 0x1c6443c8a35039a 0x1ddc36885df0886) (w 0x19c45038739109a 0x1cd4427871b04fe 0x9fe36a883f089a 0x210413f80831c71))))) (q (q (q (q (w 0x9fe200840d080e 0x307234fc5550d3d 0x213c33c835f046a 0x281c3bd836308e6) (w 0x20b409184fd0aaa 0x11341ce839b071e 0x10042038e390e36 0x2dec427435f881a)) (q (w 0x13f42aa8a070ef6 0x28d418081bb0212 0x1e5c1af884d0576 0xe6c1cf871910f2) (w 0x9fc38d844d073a 0x140408e84f886bf 0xd7c41f839d0736 0x1e04423427f84fe))) (q (q (w 0x92459c427f84fe 0x17c40ee863486bf 0x1c5c16a444d8bf6 0x32741c9884085ab) (w 0x1034203840104fe 0x1d345e48d8e8dab 0x1a1c31586f10e96 0x326238cc79b1b32)) (q (w 0x29dc5de8deb0096 0xea429a852f08e6 0x3e407f884a8e93 0x1e060818d2e8eaf) (w 0x1e1e03d80771095 0x1e5e03c807f1095 0x12ca3dfca9b12b1 0x95231bc7070c6e)))) (q (q (q (w 0x19642e6425587ae 0x1f1e3968ca88f87 0x2c8c09f82310275 0x302c16682328463) (w 0x21ec02c813e8f9b 0x269446d47d58a02 0x35c44e488470faa 0x244c073803d01f6)) (q (w 0x35c409d47d58312 0x128428084cd0082 0x1f5648987130faa 0x13e428d84570775) (w 0x1f5e39a84a119a6 0x2cb2072c6f501c9 0x140426647db8e42 0x10425089590e1e))) (q (q (w 0x32923f4cd71007a 0xb4c38b89c90a02 0x244c3ea84a1036e 0xcc2808138836f) (w 0x244c3f481b7007a 0x6de38789588067 0x140402084a1194a 0x3ec11788468fd3)) (q (w 0x244c3ea87e90986 0x1046b880330082 0x6de0db84cc8083 0x12840db803d0461) (w 0x6de2a18b72807b 0x244c01980410079 0xc02019c9130a02 0x28ec3d4403d96c6)))))) (q (q (q (q (q (w 0x8c600189588083 0xce48980331246 0x19c0f885250271 0x1f5620a83b28a4b) (w 0x1c342e5897902fd 0x36e2b580da8fd3 0x8423fcc57f0775 0x109c14748018562)) (q (w 0x21e228dc51b08a2 0x32da401c121022e 0xf52402c59b177e 0x188c53b8bbd00da) (w 0x1f7465b480b88e6 0x2dcc147481f929e 0x20de15f8af71452 0x210e098812910f1))) (q (q (w 0x134c435c3791181 0x1b9437b8a3e90e3 0x116c75a487b89fa 0x22cc04188c090fb) (w 0x1cc6d8488790e2 0x1adc32483a49113 0x8dc6ad48d38cde 0x2356380864d1a4a)) (q (w 0xe12472c2b513b1 0x109c2a848e78aee 0x23a62f388b48aa3 0xad445c888910ad) (w 0x23a215ac2891562 0xa2a444c8b50902 0x121442b8c550752 0xa2e31286a1084e)))) (q (q (q (w 0xc7c28c80c71ab9 0x1ed43f787ab17ce 0x1f643f084c1046e 0xf944a78db103f2) (w 0x189445d88ad0756 0xc7e1e381c50e06 0x206c63e80c70f61 0xbfc18f8bf1096e)) (q (w 0x1b6436886d7078e 0x178471f85e50cd6 0x19bc34388b9038a 0x22b445b86590d76) (w 0x1c0c31287211176 0x239442b431f8826 0xa2c18f83a918aa 0xad46bb88b31112))) (q (q (w 0xa2e46188ab0c4a 0x22e431888d30be9 0x230218fc5b703da 0x1c0c18f86871446) (w 0x189c35b431f8c4a 0x37e417e44858d0e 0x1aec1a8874b07d6 0x1cc43c7878912d6)) (q (w 0x12ae1e184aa8a33 0x38fc2f2828f0212 0x71428c866f0d1a 0x1c8432d84851172) (w 0x22da242c5bb0c4a 0x16ec3be8485063e 0x1cc445582b50516 0xa2e6bb88b31186))))) (q (q (q (q (w 0x48c18686f518ad 0x230c398828b06ca 0x21d2145cd771166 0x1bf215ac2a110ba) (w 0x34c06b84f70a46 0x1f5c06e86fc81af 0x35c26584cd0a3e 0x16cc39a87130942)) (q (w 0x37639a825481af 0x9561dd865902fd 0x21e406b80dd051e 0x223c45f8e5b1dea) (w 0x3a04312861f0b66 0x35e5d387130bfa 0x15fc0a580e50a55 0x128426184bf0776))) (q (q (w 0x3940ce88c081cb 0x49c06e860d0c32 0x17f472d8ef510f2 0x187c45f8625111e) (w 0x35c5d38e810b66 0xf7440184f881af 0x13f2072c73510f2 0x22c2093c12f0e72)) (q (w 0x141418fc8b3012e 0x146c22f44858a06 0x14042a5445f86f2 0x1634204842708be) (w 0x1d5445a445f86f2 0x117e1bc844f08be 0x12243d1865f1c85 0x67225fc4fd0dbe)))) (q (q (q (w 0x1a842ec83a10752 0x1194244867b07d2 0xbe442e84bf0786 0x5cc0ba8099013e) (w 0x16740be8857023a 0xde428d852d08ca 0x109c147851d0a42 0x28a445a8f091162)) (q (w 0x1fa444744bf88be 0x3a045d386250cae 0x109c25f84890987 0x117e22f8a291e12) (w 0x12fe61984e307bd 0x26b228cc79d1b31 0x25ac3b1451b8746 0x147e4f680ba8a3b))) (q (q (w 0x147222fc45f1181 0x3a72227c453089e 0x19fc75d44538aaa 0x383a28ecc370ca6) (w 0x90c28e849b0cf2 0x20da28ec5bf0b86 0x14864608379090a 0xa3a109cc4b0425)) (q (w 0xad2291c57f0b0a 0x19941b842b58f46 0xa7c04f80be86e3 0x1e643988c8e817f) (w 0x1bec18384fc853f 0x14ae07389b4860f 0x13d2160c2c10649 0x30f2192c11d0a46)))))))) (q (q (q (q (q (q (w 0x1a342c185238e62 0x18c61d18a7c8beb 0x305206ec62701b9 0x22b461b855f08ce) (w 0x444654467b8d42 0x1f2445583d50332 0x1ebc09388150fbe 0x12c1e187b90f6e)) (q (w 0xfc41f480270aaa 0x124c24c89ad0b2e 0xebc29a88eb0db6 0x16fc121867b07e6) (w 0xde426988ad1a96 0x44630c871b17e2 0xfa20ccc4290ef1 0x157c2338775088a))) (q (q (w 0x44436b8690875f 0x4465d288b714c6 0x215c05ec0770179 0x90c61b8bf302fa) (w 0x16bc62e863d0b86 0x104c21284311172 0xe841df80e510f2 0x132c2638d6b01f6)) (q (w 0x271c25085011e12 0x186445681111162 0x1a845d28379116e 0x1f9c29040e58e36) (w 0x22dc30c80e5116a 0x27bc27240e58d42 0x36ec119865f077f 0x2bc437287311406)))) (q (q (q (w 0xde4291868f1886 0xefa212c7950e8a 0x1cc4212828f0cba 0xde42c3879506f2) (w 0x223a1dfc0e51186 0x1cc414589ef161e 0x22c4461879506f2 0x39607283bf1e12)) (q (w 0xfa41f8804b07a9 0x157c2338596877f 0x24e12b8092884b 0x19d42388697139d) (w 0x95e33885af11aa 0xc3a214c3dd19f1 0x11c639c82cf0252 0x4ea290c10116f9))) (q (q (w 0x404774452381f6 0x21e407d8cb08c7b 0x16141928d790786 0x1c3c78485490a42) (w 0x140406b80670942 0x3c0427c43259182 0x132c26486df0742 0x114c33b44c98942)) (q (w 0x21e4687805910ae 0xc9431e84c901f6 0x140406b8887116a 0x140409f811d00ce) (w 0x1cd427b40d7823a 0x114e11f85c4864b 0xf82264cee10eed 0x77416682cf02ee))))) (q (q (q (q (w 0x2dfc1b189df09ba 0x18f665b8c5e82ef 0x11cc24d82571929 0x22ec45688bf172e) (w 0x95e38d8bd71172 0x19d65038b511c25 0x31ca33dc74b19a1 0xa0c34e467f8f3a)) (q (w 0x16cc31481068d1b 0xec21883bc820f 0x1e4c37a830a8077 0x94c21c430b8e66) (w 0xf7c22b8cbe84a7 0x23ec00188dc8d23 0x16cc0d685da8d6f 0xa0c18945db8e2a))) (q (q (w 0x1d8e39b81e113b6 0x1df6163832705dd 0x3643be80df169d 0x34c5a740d98e2a) (w 0x1bf419683311876 0xb1c2d9873701b2 0x3f42ed40d98e2a 0x6b42e7825905e6)) (q (w 0xb1c2d981e10466 0x4e06c80130e2a 0x4c16380d3061d 0x96417940138e6e) (w 0x34e38a81ad0b9e 0x34c11981250ec5 0xb1c2d980d90026 0x6b442980d28027)))) (q (q (q (w 0x36638a82c70b66 0x1cdc0f28ae111f1 0x20ba06fc2c70b66 0x23f441f884b1aee) (w 0x37e607801301be 0x6207ec7151a61 0x1bf425183bb0f86 0xf7c03083130662)) (q (w 0x8cc38a82c70bde 0x37c2d98c9b01fa 0xe62092c6890e6e 0x2102196c5d3150e) (w 0x79419681b10cae 0x1c5400981250bee 0x173439b80df0b66 0x17dc0f2832d18f6))) (q (q (w 0x4c38a85b3024a 0xcb2092c73701be 0x17c40f2839b0362 0x4c38a85b30be6) (w 0x21222edc73701be 0xcb40d8877d8daa 0x12f42e947b58e2a 0x1d0437e81ad01a6)) (q (w 0x1d8c1898ae30f0a 0x1ed40f288f900c2 0x4c38a82c70b66 0x4942ed873701be) (w 0x31ec19940d38bb6 0x16cc0698013065a 0xf745d540df8e2a 0x1a2433641258e6e)))))) (q (q (w 0xbcc2e78015068a 0xe6401f8c7b0772 0x1dd201fc7150b66 0x362c39d871b0d3e) (w 0x10041ce88490dfa 0xfc2e981b104fe 0x19bc06c82330e9e 0x1cdc2fb85f103c2)) (w 0x37c0098715058e 0xfe2d980d3024a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16980287575),(2,1491011),(3,10847144930335655264275),(4,67),(5,262473816140654823666065154054),(6,9408965509455546138807),(7,32038674262801896899411984),(9,8560329707621518319763),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,139653412798569),(17,1139544862318043305),(18,7181353014),(22,1157564203730337832),(23,7342335626572550955046),(24,103366240837765),(25,139649050722388),(27,8154397711225463095432),(29,14228693133),(30,311996557122578954278853246998),(31,8560329707622524969141),(32,9482770506745560645809),(33,123159597981865),(38,1080995317645107374),(47,14496882823),(65,16980386007),(67,55313042229327946379411543),(71,139104395993301),(72,9445872497403442348197),(73,112162870763652),(75,6980034645),(77,66195182666025101947928708),(81,5213205739551393018564695593222312),(82,9076838540038198648975),(83,14899863687),(84,13221855373),(85,118211795378312),(88,887284450722644065),(89,9076843046385531273315),(91,633901470742785174534197248204),(92,1153054008510218426),(94,114358941220999),(95,936860885364105361),(100,77380661375808077051822268),(101,572019281996030039),(102,1139509673113550900),(103,508963938873499696),(104,9335137994716412027049),(105,8560329707623598710965),(106,32989040254995),(107,118211795648564),(108,70126220964851421128597677),(109,9076811514592278274198),(110,1085494519158989007),(111,70126220964851970884411526),(112,100067639189659),(113,14161494171),(114,9335137994165380874292),(123,16980517033),(126,8892375604550803300525),(130,14647097636781151133702),(131,1139537714687090857),(135,9408947495606926762167),(136,626470506071560215876713750580),(146,8560329705974398378119),(147,999917328870719671),(149,4169432590551452295173),(150,999917878962151559),(158,972894627567829125),(162,5192928280801130306443336580513926),(166,9224371956933029675195),(169,14647106643980540108804),(170,671091873372586025),(171,74357830281905344559308966),(175,82473305383047),(177,131953610006582),(179,126456051867702),(180,35667591764654508688728102),(182,77077544414117043620905126),(183,131948576833616),(187,8191322752060614844566),(189,531483586814353446),(191,9003096605238333579460),(192,222108194734179),(193,4949502223727066353885305421242385),(194,1416257952659837379307000770799753278118838278),(195,46732935602212),(198,138553096519884),(203,70126220825223339737153670),(204,906210496653208166023113195598),(205,10773348923201055662084),(206,76471790025011701868167220),(218,6510190624),(219,9445818456959042101453),(224,51130982113313),(231,4685981960860726591535),(232,10847144907794660253702),(233,508960090515497013),(235,792729753027379335),(241,97926828761958442332684358),(245,4706088535477877643381044008779910),(249,58830852235349),(256,1134990129024237622),(257,90713400713236),(258,131948576833633),(261,1103508914581086358),(262,4353895519989990350870),(265,35667149065323533620887559),(271,1148550411634647206),(273,4685981960860726648879),(274,4649056922774018572332),(277,468412297619251205),(279,118758598426759),(280,139652271947863),(281,12483674284),(288,17114325164),(293,1153061707977646263),(294,1108005919353659542),(295,1499302),(296,626471413245770012427306827944),(297,40546241087151246336802813209816236200),(298,604187585475324561788092661965),(299,39881505273453117446181041397232492596),(308,531454995955310607),(310,139103321890985),(315,4280059002999605207060),(316,981897982156013608),(323,17181352081),(325,77380144596697003048992809),(327,981897982156111924),(331,33853833920188962826453008),(333,2150098843603716459575852614696964),(335,9408979025751919280343),(337,1085481871150817420),(341,508967237542346793),(345,609138438975003871658447847592),(346,139104396026033),(347,132506252140713),(351,9445872500154771898583),(352,4501284810151336271898),(354,17614218290707897049534109230584750124),(360,77380587593334830743019709),(362,990909030104334517),(363,32988905898004),(368,139645896450142),(373,103366241058964),(378,140754468380820),(380,1564844),(382,34088551759894),(386,531454996156563478),(387,74357129229051205103542439),(388,104465886920854),(389,9408911456361728368806),(392,1107989974220185750),(396,531458295094239270),(397,57180846399558),(399,963886880570277940),(401,564555063856147134707543736340),(402,8523395679932775022742),(404,1044962119425319062),(407,224307217989731),(411,17181409449),(422,1040434880297746577),(427,3910993502292410744876),(428,7423673909982550660257605707481129),(429,1135030813437796464),(431,9003042556542897758381),(436,4685981958111276490793),(438,12819292332),(440,1153060608197492909),(441,1153060609002799277),(444,139102583685172),(445,53332018855953),(455,80273342496835),(456,134702926586022),(457,1139490979067232343),(459,216060880781411),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,4280131071041889673301),(470,609139043474784617235405987911),(471,38387896309800398572085316),(473,11953940565911115702276),(475,17047142519),(477,1031444175731146949),(478,116561924366468),(479,98531291680774055686422596),(480,125358554259588),(482,88255274455431388676268036),(488,1026938374059794518),(489,972895731106496695),(490,12027736550504854511622),(493,9335034403677772824780),(495,117661570228358),(496,126457663250566),(499,144296673199048180279921125094338419023878),(501,1035947775090065607),(506,125906229469331),(508,6161744002556537618502),(509,9076897063191639670932),(510,15053020595190753755202),(512,112709740839044),(514,1153060609405583580),(515,113809252466820),(517,55531042127892),(518,120406322233476),(519,9335178533710396661980),(520,16107995241),(523,14497276040),(527,30240126844950),(529,508962289404715020),(530,69825498677327),(532,8523368657784918950023),(547,69826572378191),(548,16912670852),(549,1153054008510218409),(550,609139043659274608960014434487),(551,77380661294731738014687439),(553,35062833733974058477264941),(554,1085493417432424617),(559,121510062096436),(560,9408839394920540651670),(561,609136020754362200886062203014),(565,14228553845),(568,118209782268051),(575,277332120402588641210264829996),(578,1013429225250422836),(579,140754468454574),(581,47834259185671),(583,131956429430928),(584,1071984270166769830),(589,572019281593229374),(590,508963388580823108),(591,103913848496181),(597,1148538315932352583),(600,10134519862),(605,572022031244877886),(607,9408924972111030304974),(608,468430989786751023),(609,76473450376144106573078580),(610,17181941929),(612,314473646569911890550188687407),(616,9408884439714182652111),(619,95043462333976993521221961664758598871750365201711108),(620,8855513638300898812078),(621,16980107453),(622,118209782366358),(623,51682885550102),(625,1148550411634647175),(626,1153060608667254972),(629,1008923978503471240),(634,999917878962077846),(637,76473819464168312482922665),(646,1139528367697477686),(647,9335119981417682362518),(648,1148557009174192318),(649,17181843644),(650,105015844151461),(651,604187283169807904527014502417),(652,1148555360108077278),(653,50583239761940),(654,95043279590510935923470152780764253366278317452804154),(655,837749254814531720),(656,9002984002601855557765),(657,118761551216787),(658,534834831580289346901387812873),(659,314470926228558835352844386362),(661,81920126525522),(678,138553499295956),(679,11342610567),(680,1135028616763703505),(681,32947139744644019507281964),(689,138549807693961),(691,604184865318429938479120285828),(692,311992929939422362203222278210),(699,132503433535665),(714,139103254085719),(719,8486317518358821765256),(728,1148557009375518910),(730,15436906723),(733,9408843898519966613556),(741,1139543212379906212),(744,1062977070777794724),(747,1416241616446957777358985134688689933623803908),(755,140202833797328),(756,531476438915145747),(758,5071206587893929989214439466221718),(762,1148557009375387855),(764,572019281996062790),(767,972894629648474259),(768,8043739796121383903364),(769,15503990999),(776,262472306053458114634320543810),(792,522470888793849933),(795,3837377681477190844452),(798,119688342092277902438055968),(800,135802303979668),(801,1148557009375502524),(802,69826371084375),(803,9076798001593164652694),(807,65799361937179488720926154768555393065),(808,1639371844329701452),(809,1639371844329504812),(810,2393537284609763111715074948112390),(816,688330328327572896684830023730),(819,73752924623204367514050724),(820,1135039063399366828),(821,495453140528062471),(822,1135039063399170220),(825,522468140014272531),(826,55313890842610679671480414),(827,6510329873),(829,633902378211994207992644591822),(831,1148550411634589886),(832,13503521126143398363182),(833,17614380549984726189074495716402249772),(834,13503584176538181550126),(837,633901773564598946642567602352),(838,1144046262788145343),(840,77078245480472634096861318),(843,572022031244550199),(845,1080995317645164718),(846,1144046262788145326),(847,9076766438458326548575),(849,436895896656183316),(852,123615875171906914477318165),(858,46733271162933),(859,5839159363),(862,77380661380308928101482672),(866,9445746397715736699085),(868,9445872508951536042172),(871,69825297104947),(874,80273342496881),(886,9445746397715938083029),(900,454892702778335252),(908,9408924972110761935017),(916,468430992404308006),(928,140200551833772),(929,16980385975),(932,153825576576400222196313027366290872508482),(935,74357940935341591244529842),(938,15101255878),(939,963869836059918422),(940,9408947481311798935702),(941,382836208453361669),(947,35667149065308140458000406),(950,19607857435524086253140083835343618054),(952,127006345191593),(957,69826371108926),(958,131951194325124),(960,117110606307506),(963,963850594338021462),(967,1153061708313116862),(968,138553766617157),(971,963863238788849750),(981,1751936540138848260),(982,16980385961),(983,1769950938648330244),(984,1787965337157812228),(985,633899657538379061644565561512),(987,1823994134176776196),(988,1842008532686258180),(989,7748447747163028619411),(991,139646433157205),(992,120960709206197),(994,1010193228048634083570570797104),(995,3800421122591674408982),(997,3252503),(998,1107986125325435030),(999,3350807),(1000,140753663131831),(1002,11953940565911451246596),(1005,91812912341014),(1006,3252517),(1008,3350821),(1010,3252519),(1013,3350823),(1014,1769972931565568044),(1015,14352044320389790793794),(1016,1783483730447679532),(1017,14499618272979467206722),(1018,1819512527466643500),(1019,1842030525603495980),(1020,8449613206687674122437),(1022,14794766178158820032578),(1024,1085495064887869604),(1026,8032148673972105525225734965575712),(1027,633897237842002364170351968308),(1028,70126220505421030774784055),(1029,54168332993090831429806595813988139049),(1030,3252549),(1033,3252551),(1035,14942340130748496445506),(1036,99515802632276),(1037,14610298737421724516418),(1038,633901773675301929082827800744),(1039,11601851327383645992954925135631111592069212209156),(1040,9335097462319832662180),(1041,9408979014206778736828),(1043,34088551882790),(1044,32039855016569794759639046),(1045,139102516601013),(1046,80273342496875),(1047,756685010740740136),(1048,1026900988382969956),(1055,954843394345042004),(1056,138548264091780),(1057,7932924209393097015348),(1059,1143994578694602878),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1064,1008886589873487968),(1065,73753035317191154599231637),(1069,9445872510601608790204),(1070,16980091054),(1076,5132053815797784654234915712122974),(1077,14362771508),(1080,12080308276),(1081,9445872495206566863053),(1083,73753182904656193365115084),(1084,810728206269186100),(1085,2743312924525897111590563831002038007390445650),(1086,15436669071),(1087,9445872500154570481852),(1088,15053034108739421585474),(1089,9445872508950864920789),(1090,4685981958111746252841),(1091,15100969012),(1093,32989040254996),(1094,9002857884217955950761),(1098,32946918338680239438708780),(1105,47832917008403),(1111,9372085527155850346583),(1118,4686022498755535159343),(1122,972895729294164103),(1123,3984965149814021595204),(1135,139100905971886),(1137,454910295165706260),(1138,140754603090065),(1139,9445818437715709321395),(1141,468429892288651341),(1143,3837377668281373466665),(1144,287234129485814705071961055273),(1146,73752887527039391577047177),(1158,140750240579633),(1179,32038969464754120205443078),(1184,5922721126927988574507789111590916),(1189,9445881518900375175340),(1191,722988418703555085364703068164),(1198,531476438915391510),(1199,1153045214430691535),(1200,69825297276990),(1202,56631157776406),(1203,1071984270166614182),(1209,51682885394454),(1210,531458844581601302),(1211,9445881522748330311893),(1214,17114521813),(1215,116558367064148),(1216,1067452075250319412),(1217,1067469667436363860),(1220,1148557009576755388),(1223,633901773527669425848832401617),(1224,1008928926910283980),(1225,140204712886453),(1226,1148541614937571544),(1227,140202833838296),(1229,140200014823574),(1230,8560320691076750287017),(1231,797212457570738214),(1232,140200014921878),(1233,9335137996365948010692),(1234,30240126828564),(1235,135255031472338),(1236,572017632124526614),(1238,50583239688212),(1239,53332018757652),(1240,69822679752751),(1242,53332018872340),(1243,69827176546366),(1245,454896551404675113),(1246,3173137230899041058820),(1247,12483698857),(1248,30240126607365),(1250,9335178535356911689821),(1253,1080945831702069300),(1255,262470492037476332793191841836),(1256,463922444504588329),(1257,1098995419684708499),(1258,1107986125593690175),(1260,17181958320),(1261,8781695141208258961583),(1262,1148522370866495638),(1264,47834460618772),(1265,1148541612655550612),(1266,572008833883758630),(1269,122602056712224),(1270,12483698833),(1271,1148557009711145149),(1272,14429905077),(1273,851235858467405865),(1274,1085495064887853192),(1275,423386197419933718),(1276,6087948019062444695620),(1280,116010759012502),(1281,9335052421375286984858),(1282,1153061707440652496),(1286,17114734773),(1287,1044934630963486856),(1288,10134519894),(1289,968374537145335958),(1291,9408947493956988068030),(1292,12617900199),(1293,5152286701149666042906178862850184),(1294,76775054650753708889129102),(1296,2271904730338006202848682145497134),(1297,9445881522749001547998),(1298,32039670540121858879045636),(1299,76775645023141753464930473),(1300,9335065932723052249140),(1301,9002970490152766570589),(1302,1153060607929000143),(1303,522450545815232548),(1304,574474000446755190730780319831),(1305,9335097462319832735908),(1306,531458844581601318),(1309,16174760113),(1310,75566866777478066511241399),(1313,3837377660034230853670),(1314,4169419053361002782758),(1315,140754602598569),(1316,76473634987712128990462130),(1317,572019281996062807),(1318,53332018872373),(1321,631424986976148929156377723030),(1322,140750240481341),(1323,62128917282848),(1324,9445818464106941382829),(1325,140204578291884),(1327,55531511914578),(1328,414377898519330836),(1330,1026920776303419446),(1331,1153061707843035311),(1332,1098981675453816996),(1333,1040433780048076967),(1335,508960088904769544),(1336,508963939007643716),(1337,9261089766205899587678),(1338,508963937866604583),(1339,508962288934977606),(1340,1098977826827509908),(1343,522470888793849876),(1344,53332622876704),(1345,76775645023141754001875113),(1346,9445881522749001547966),(1347,8560320698775009263749),(1348,1040432131183288470),(1349,454892702174330888),(1351,8449599696438547349637),(1352,122058542530583),(1354,75566940623001156706558099),(1356,1153060607928795317),(1357,16979255381),(1358,9933226007),(1361,522464290046124082),(1362,122055791108238),(1363,66498779337639292866560134),(1365,9076897086833086128283),(1366,10067542025),(1367,1139534415213011140),(1368,140203907670193),(1371,1112516666678870180),(1372,9002984003701568995476),(1373,140754468339879),(1374,1031423831812767891),(1375,9445818464106941358256),(1376,4058752127208035762198),(1377,16980517047),(1378,9408965508355497320620),(1379,959359089606967336),(1380,572019281391935567),(1381,10810269458237556883522),(1382,1139534415213011077),(1383,17114833079),(1384,972895730301067411),(1385,468429892288282644),(1386,104466222629009),(1387,12685058222),(1388,140204511772897),(1390,4353927054535982620710),(1391,9003038032051945513128),(1393,1144046262788087982),(1395,9261373532570748764310),(1396,9445872513900143747292),(1397,55528894382085),(1399,1098997068482363525),(1401,1013429776952729733),(1402,1153045214162247888),(1403,9445818456959042117839),(1404,74357424264358147099336872),(1405,4990044759106894469259077324824638),(1406,14496743557),(1407,508963937061052424),(1408,15302557813),(1411,12617908396),(1415,140754602655913),(1416,56631627538470),(1417,9003096601389706879145),(1418,7305658333200229924999),(1419,140200014921894),(1420,468430991934283783),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,56630687973398),(1424,9076843046387410083975),(1428,124807187701924),(1429,108308875313160),(1431,56631157776466),(1432,11811676221),(1433,130303671771268),(1435,8892371100950437871782),(1438,62129655119889),(1440,1040432131183132807),(1442,999903582626168977),(1443,508963937195270151),(1445,123157584150624),(1446,140754602934455),(1449,4685981960860727042096),(1450,122058073038998),(1451,4353823444802960957447),(1456,17114833065),(1458,1135039057156775977),(1459,8855391997672062066729),(1460,792725353370058887),(1461,38387674840762030773149716),(1463,77380661425339424065429681),(1465,9445818456959310561485),(1466,1153061707239112815),(1467,1076457625304760400),(1472,77380661402831873436532908),(1473,17114259634),(1474,17114259637),(1475,262473513614020486333089488900),(1476,9261364533069014925476),(1477,77380587570812985120686244),(1478,4649056922774018629678),(1479,125355601207437),(1480,4169432579004164341805),(1481,633902378027486234306999091369),(1483,8855473082259450224692),(1484,1144039658134085701),(1485,4685941425714630418487),(1486,125359358812256),(1487,125356540239926),(1488,125358553505876),(1489,138554573095017),(1492,16913301609),(1494,571993285661066193087746924678),(1496,454896551270432809),(1497,1040457421158785193),(1499,860283745827127432),(1500,77380661420846272550281435),(1501,792729751416569992),(1502,508963939007627272),(1504,6087948019062310453316),(1505,56826191711672146827321412),(1507,1080994217999442085),(1509,2150190453584585897409895756611588),(1510,9445881522749001416894),(1511,138553499295951),(1512,9003056068993060732965),(1513,21103644531929143198848045331077283846),(1515,572022030372397118),(1516,4685896383670841393178),(1517,76473561133178539126186157),(1519,262473817100029646078455365636),(1520,42041906573270440252408935167459459104),(1521,18777495598732707489532599266479063046),(1523,123314344747336099095494722),(1524,53332018855968),(1525,463926292661051433),(1526,999908531435126919),(1527,508967238012108817),(1528,522470889196527684),(1529,69825498669088),(1530,572010485097603104),(1532,77380586962747861326274601),(1533,12818825270),(1539,1153061709319749847),(1540,17114833111),(1543,125906363785349),(1546,53332622876752),(1548,77380661434362020106969276),(1549,15436415081),(1552,1144034165945630846),(1553,1148557009710989502),(1554,1153060609204125884),(1555,140754602655920),(1556,797194311400980488),(1557,972895730905170070),(1558,9408965508355497582782),(1559,572024230804594735),(1560,5704802357),(1561,1148550411634647238),(1562,1148557009576886460),(1563,33853944744784538091667500),(1569,9408979020803647135934),(1570,30239858483222),(1571,4353679326866038972454),(1573,4353900032388126400519),(1575,463926290647785513),(1578,468427692124217361),(1580,138553432137854),(1584,522473088689184773),(1585,141299458900022),(1586,140204712902839),(1587,972895729294057607),(1588,807168341448901064183173414918),(1589,69826908086366),(1590,140204712960191),(1591,17248010352),(1594,16443154516),(1596,140204713033911),(1597,108312969494662),(1598,468396903785209861),(1599,1026940575633997924),(1600,4353895502397200211990),(1601,968378385771700374),(1602,860257356004376670),(1603,972895723387936791),(1604,9445872510601608790190),(1606,314470623664994976676175855620),(1608,572022031244574779),(1610,2292184663457042605729569818902594),(1612,2150187984959095415146879673450502),(1614,981902380337037398),(1615,9335061429123894853728),(1616,3837386668332527419400),(1619,9445881522749001294014),(1621,1153060606586691772),(1622,121510263562405),(1625,1076464776828543126),(1626,122408425186410819356295234),(1627,119688342092277903713206338),(1628,1004420928631717972),(1629,3837386691973973729321),(1633,1130537659036631188),(1634,9076798001593969074199),(1635,1153038064986783760),(1639,3394583752918373408805),(1641,8523395679932774531204),(1645,9335137994716412084412),(1646,130307430326404),(1648,109414628261968),(1649,88859848090739691953127463),(1651,5922750837791199965689772211765252),(1653,139103321890964),(1654,36876591371247083512586293),(1656,77380661434358717948068013),(1657,1148557009375527143),(1658,29140078370836),(1661,468429892288561160),(1664,1008885487810977801),(1665,1148557009711120574),(1666,851279296895164548),(1667,62128917299232),(1668,118759403692165),(1669,84024698282161779601981458),(1671,14496702599),(1672,531486885349703759),(1673,8855513613009849483408),(1674,36876591452319024235061298),(1675,116011228913830),(1677,14496727175),(1678,51682885648406),(1679,90715413995573),(1680,17181368495),(1681,76473782561661418051346605),(1682,572019282331623472),(1683,139104395698353),(1684,1026943871617933408),(1686,62128917299217),(1689,6936790980428728860757),(1690,131952670482472),(1691,62128917299292),(1692,9003096605238333579428),(1693,55012323650655255618715782),(1694,9076770979996407218326),(1695,140204712976573),(1696,508966138500882480),(1700,9003002018649968648388),(1702,15436906601),(1703,1080962877890568244),(1707,54432000286740),(1708,55531511914516),(1710,522469789684899860),(1711,522464290046140469),(1713,1062977070777794597),(1715,34088551882774),(1716,75566940623003906559590578),(1717,9003002018649834406021),(1718,9002898420463094104198),(1719,6912925781),(1722,1144046262788145329),(1723,5839167529),(1724,999917878961578119),(1725,1153061707238989974),(1726,125906632220841),(1727,1040435979809603750),(1728,1130525566757953671),(1730,47834460618805),(1732,116560313360519),(1736,1013431976714756304),(1738,77380144857966262831538351),(1739,8781695141205171814550),(1740,9445881521099398504670),(1743,127005875339414),(1744,9445872513900345131181),(1745,4169432579004298559535),(1746,62129185644621),(1747,47832447107091),(1748,75323526398020),(1749,14497013896),(1750,17114734761),(1751,9335065929974743187604),(1752,463901001410486280),(1753,9076770979996205965462),(1755,2576128490155799620174094440783916),(1756,9002984002601856114836),(1758,118209647952019),(1762,1153061706366836926),(1766,1130507972356915350),(1768,16108011625),(1770,508960088904769543),(1772,4058752127206894788649),(1773,531488534885449778),(1774,279808000370424893023302664236),(1775,1008923978503471252),(1776,1013431976379072695),(1777,73752924623204365970473093),(1778,262463237744553761983627837444),(1779,1837537925454880826),(1780,131957436235919),(1782,572024229798355023),(1784,140200014946439),(1785,118761685688467),(1786,118758598410373),(1787,1108003718115508390),(1789,121502545199184),(1790,468400752277372935),(1791,8892371100950370640041),(1792,70126220951341721758015622),(1793,12752224305),(1794,92918800089223),(1795,1085494515132055688),(1796,262474119626695511910847709250),(1797,123709353525384),(1799,279807395833728110513388732462),(1800,55530706485316),(1801,4685981958661636603942),(1802,468429893093924934),(1805,53332488618001),(1806,8818336396986193051784),(1807,1139536062601142440),(1808,131951059804241),(1809,9408924972111030116527),(1810,14362787959),(1812,62128917299285),(1815,8412679160296561352741),(1816,138548129570897),(1818,508967238012510256),(1819,572017632325853246),(1820,1008926177124515936),(1822,463926292795285545),(1823,35667370430758766541848598),(1824,999917878961954963),(1825,633901773675279406685503455420),(1827,77380661434355422500454590),(1828,17047535735),(1829,1153045214430683344),(1830,118211661512887),(1832,19275834343267866352692088810019897350),(1833,38387896309805347112812623),(1834,15302197353),(1835,69824827506767),(1836,16107503721),(1837,8560329705974398263431),(1838,119687567288493311217205314),(1839,572010485097619518),(1840,116562259910788),(1841,1067476821644869837),(1844,14429618312),(1846,118210252169382),(1848,123315119627687931564097602),(1850,508967238012346416),(1852,124807321936022),(1856,126455917649972),(1857,3837377660034230853640),(1858,124809201172684),(1860,463904850171043881),(1861,131953475788852),(1862,123709488275639),(1864,4685981958111477760041),(1865,123709353427077),(1866,1472713363241877508),(1867,9335047913926496157736),(1871,135802303979684),(1872,572022030170808375),(1875,126457663250599),(1876,1148557009576845532),(1879,572019281593335895),(1883,797199263834374241),(1886,468427692728123400),(1887,62128917225504),(1889,999912929481638033),(1891,1639370194458222636),(1892,9335065932723455115348),(1893,508967238012370989),(1896,436895898468458528),(1901,262474118076930293647676858374),(1903,7637807827212045525128),(1905,508963937866588197),(1907,2353021977261412141442458062061574),(1909,572013783833829438),(1910,4538430527368699109414),(1913,2393537278867217863065048172249092),(1915,1819512527668027438),(1918,571983612630984110789880373270),(1919,423386197420032007),(1921,62129789829200),(1922,100609542119447),(1923,17614035657403322253988199937570127876),(1925,531476439183843350),(1926,572022029969711126),(1928,4686004449718382747689),(1930,2150175606465544500002193808932908),(1931,609136323133350497794323972231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7840ab87510cd9 0x1d3c25382330dfa 0x214c1dc82f3002a 0xe6c0d885d30b9e) (w 0x1c54163873701b2 0x16cc09280df0026 0x4e069803f07ae 0x199a01fc4a71491)) (q (w 0x29a2069c715035a 0x1c541b68ad7035a 0x37e08f8b4081b3 0x303c3be427f858e) (w 0x4e009862704fe 0x1c5439b811507f5 0x3e4009427f8026 0xec2ea401384fe))) (q (q (w 0x225c54d88988077 0xbce58a886284ff 0xc4e38983bb0b99 0x10dc218842b04a5) (w 0xea44634253886a 0x3ec0808406865b 0xd1616685148667 0xdb61a487a51531)) (q (w 0xee61ff84030b15 0x195c0bf8cad0b95 0x57e08c815e8807 0x1d52218c7131ad1) (w 0x10de2d18a2907ae 0x334c21b80db15e5 0x10de30f8575090a 0x327a242c5451d91)))) (q (q (q (w 0xa0c26c44bd8a8a 0x145638b89d289b3 0x17a22c5c3471119 0x4bc26e45a38e5a) (w 0x176e3938ea089bb 0x113a2f4c7270d2d 0xd8406c444f8b06 0xd6e3a1835a81b3)) (q (w 0x3222128c70d04a1 0x1cb45ab43618f46 0x19b630c8cfa8ccf 0x43a1d2c7070749) (w 0x1624230410f8e66 0x154e31c855288c3 0x231227dc6e909f5 0x18ec23f4639823e))) (q (q (w 0xb463d182d088ff 0xd32344c7a31039 0x1874095434d8236 0x28e3a980a28257) (w 0x5ea34bc60f1bb1 0xea431b417b8e3a 0x1d3e3958e3e8c6f 0x84a226c7370899)) (q (w 0x1c9451842138e56 0x181630288f08ea3 0x3bf2106c72b0419 0x188c32747258e4a) (w 0x195600486548c9f 0x60a28bc1ed0a2d 0x1c9c26b41838c46 0x188e306894489af))))) (q (q (q (q (w 0x181e4aa86071289 0x69c6be8a6b1001 0x30ca07ec5b301fa 0x6c00c80150736) (w 0x9cc15947539842 0x2ee2139c6b90be6 0x2e0235cc79b0e96 0x31fa3a0c7330e82)) (q (w 0x11ec24087530c32 0x17f434386b914b2 0x8623a9c79b0ed2 0x1afc24083bd006a) (w 0xaa432d84550346 0x17f43a98c1b1a9a 0x15ec3a044558f36 0x12b404b84550f36))) (q (q (w 0x39547118a5a8d7f 0x1a1c38c8d990f1e 0x9043c747198f36 0x12b422a857b0f36) (w 0x11541204741812e 0x3a023a9c097095a 0x61e0c481a7030e 0x1afc0b38d4d1836)) (q (w 0x15ec25684550e32 0x440f54763812e 0x173c1de80350d5e 0x1b7c3758763156e) (w 0x1e6c2fe87531702 0x1c646a68c1b0d7e 0x25c25684550af6 0x169a01ac7410d1e)))) (q (q (q (w 0x15ec01a879b0902 0x10b40c385d083d7 0x59c01a865903d6 0x15ec38c8c1b1a9a) (w 0x17f425684550d7e 0x187c4aa4035812e 0xd40f5ca9b030f 0x543be4035812e)) (q (w 0x376c70486dc885b 0x7ae0f5809688ab 0x1c545d981a70acd 0x37fc46c45678b66) (w 0x169e0f58a9b09a6 0x1aa4003818513c1 0xbdc00282bb0fd6 0x125438f87031cae))) (q (q (w 0x1aa61d18d84830b 0xcbc676873d07fa 0x125438f8e57030a 0x140f685b7008a) (w 0x176454d894d05ee 0x230401a87bf0b4e 0x17f454d84ad0ace 0x229a197c011012e)) (q (w 0x4c44745a78c4a 0x169a357c6251122 0xcbe04b8a9b065e 0x1afe04b8a9b1751) (w 0x15840cc432f865e 0x1aa4738884507fa 0x1a8407e88c1030a 0x23ec4a685d903d6)))))) (q (q (q (q (q (w 0xd44ac8e570c4a 0x380446c871f0916 0x1afc2d984d30b4e 0x125419780970bfa) (w 0x2a6c31140359536 0x213201ac035012e 0x6161cd839d07a6 0x3b420f5ca9b120d)) (q (w 0x311c0fb432f88da 0xf4e07f8df48737 0x2c6a245c0ff05d5 0x1c343d186571712) (w 0x69c73082728ac3 0x34e42d987350362 0x9ce38a862702fe 0x1aa62ba86c515e9))) (q (q (w 0x1afe54d80031211 0x2462362cd5d0c21 0x360423146bf8d7e 0xffe37986e907fe) (w 0x1be41668b130465 0x229c001889688c7 0x99c13785e48dbf 0xfbc3ea83ec8bcb)) (q (w 0x244401a89208dd7 0x1bb238cc5050a06 0x1874741456f8ade 0x1bb63c883f08c3b) (w 0x1d9a305c60b16a5 0x1cf638e860f038a 0x5b23a0c3211bcd 0x5b637a86f90d22)))) (q (q (q (w 0x18da348c7190281 0xac41c547538a6e 0x4242958dde8ec7 0x125425684d312ba) (w 0x24bc4ac855d0e3e 0x3e44204495806a 0xdac5c9452b81fe 0x188c0c382b10f3a)) (q (w 0x25c5d48097092a 0x287224ac0970b4e 0x29414183df00c2 0x29fa030cae308b2) (w 0x158c348445981ce 0x125448887190bfe 0x17fe24a89110086 0x2d2348c7190275))) (q (q (w 0x28340bc8b65012a 0x15542ae895906d6 0x38c40be886d0b36 0x25603388a710da) (w 0xbe404f83b902f1 0x11cc4aa8a0d017e 0x2b5c49784d308ca 0xe8429682d4816b)) (q (w 0x2d1205fc3f10b2e 0x2d405f855505f2 0xb2c28a8a7915ae 0x1ec03b8841094a) (w 0x169c09b8067012a 0x31d44888691125e 0x2bba04ac5ff092a 0x112405ac5210df6))))) (q (q (q (q (w 0x31d448880bf8282 0x386a16ac095092a 0x1ea21dcc86d1c62 0x2b543588ad70d2a) (w 0xc040dd83510bf6 0x65c1dc82870606 0x134c2968bcf07be 0x1bbc008892f0e3e)) (q (w 0x1f1c4a282c90df2 0xb1c46c88a70572 0x315428f886c832f 0xd1c1d080a9014a) (w 0x65c55384cf15ae 0xb2446c87c7128a 0xae437c86fb058e 0x31d448884d30dde))) (q (q (w 0x169c08488a7092a 0x2eea052c011125e 0x28345b240a993da 0x166c2ae895903fa) (w 0x21b4718817d00e6 0xd040c480390152 0x29417782f115ae 0x169c453849518ea)) (q (w 0x24bc04a81330bfe 0x25422482d50e32 0x28bc49b89a4812b 0x10ac0c640a58e0a) (w 0x2ec0bc80c10b02 0x1dc42040a99dbe 0x38d44aa407b80f6 0xb563ce86bc832f)))) (q (q (q (w 0xbc609081171081 0x1c5c08180bf0275 0x24840818094817f 0x137a04ac0bf0a02) (w 0x157477587291e0a 0x3f431140bf8796 0xd062fe81871752 0x244424a811d1241)) (q (w 0x1b8466143df812a 0x5046f98562899f 0x25448884951242 0x38c41fa86ec8a3f) (w 0xd0403380810ac6 0x248473480951222 0x24bc04a8911092a 0x1254490851f0a06))) (q (q (w 0x25521a0c0951222 0xdac054451f94ae 0x5f443682af0132 0x14dc4208a0d0a3e) (w 0xbc409f8503125e 0xd0407c856301fe 0x25448884951242 0x125c24c88288153)) (q (w 0x11644d684250a3f 0x14dc38180a912b2 0x11409f8503125e 0x3e417885631082) (w 0x25341a080e701fe 0x25448884951242 0x26b428f84b48153 0x4dc03d83b885e3))))))) (q (q (q (q (q (q (w 0x253421282f101ce 0x11400b89590e06 0x244424a89210242 0x15d46bc4341812a) (w 0x24bc28fc503027e 0x125449081210682 0x24ba1a0c0951222 0x248409f85030a6e)) (q (w 0x158e04a8911092a 0x251459b8b65032d 0x284a0cbc3c7088a 0x25041ea45ff858e) (w 0x2f9c40d87e11026 0x1e441d483ab032e 0x14d47188c5507de 0x248447d894d0a5e))) (q (q (w 0x24ba0cbc86d092a 0x17fc46c81970eaa 0x19c03d805900ae 0x229c16983410ac6) (w 0x11400b80a90b4e 0x244424a89210242 0x11dc4364017812a 0x189c062895500f6)) (q (w 0xfb4220893b1052 0x253403383ef0cda 0x17cc2d9893a832f 0x1cd433781970cda) (w 0x65e03384951242 0xd0656b837d1689 0x62438a86371275 0xb2c1a082eb05de)))) (q (q (q (w 0x4dc1dc807b050e 0x12544908537023a 0x2a42d380170a56 0xd062aa80951222) (w 0xd04497811d0d21 0x5c29584951242 0x32621a0c0951222 0x18c44a28197088a)) (q (w 0x1dec0dd81c50386 0x25345eb89e512c2 0x1c0c38d849511f6 0xee629b8910832f) (w 0x7ea35ec92f012a 0x1ec40e181f9046e 0xa8c042816b01e2 0x1f4c11a81470466))) (q (q (w 0x21640d87fd139e 0x2140a1849717b1 0x1eec0a48ad50672 0x1ec4aa80c50952) (w 0x1194718847308da 0xd5435e84250b2e 0x24bc033819706a2 0x176c08e8691026e)) (q (w 0x248447d894d0682 0x169c04a8911092a 0x229c00b852b12b2 0x1cfc28e40858152) (w 0x15543bc877b0da2 0xfc41e1846d09fa 0x24ec3c88bf10cda 0x19c3728715125e))))) (q (q (q (q (w 0x4dc1fd83510a06 0x48c39c83110276 0x5c295808511b2 0x23ec4a689590e36) (w 0x244438184951242 0x5e05485a7012a 0x1d62042cb8511b1 0x60c436807b0952)) (q (w 0x2ef41e187910e2a 0x2a4453806714de 0x244424a89210e62 0x50e4aa8473012a) (w 0x1b6c24c80450ed9 0x39c22c852b135a 0x28340a181370ac6 0x214390849511f6))) (q (q (w 0x1c0c05485a7002e 0x248408e80951222 0x50e04a8911092a 0xe8c0c684ab07d1) (w 0x1254490841308da 0x26429581368293 0xfbc033807310da 0x169c4538443087e)) (q (w 0x248408e81790152 0xd4404a8911092a 0x60e2aa892f0286 0x1254490811d1559) (w 0xbba0cbc0951222 0x34c14282330656 0x1bcc37d86f70f26 0x65c1f783c309fa)))) (q (q (q (w 0x2a42d380170e62 0x248408e817502f2 0xd4404a8911092a 0x285a069c7150286) (w 0x51443d84fd0d62 0x79c10f865907c2 0x11cc04c809f12aa 0xe843c880d31c62)) (q (w 0x14bc5f8818d08b2 0x60c2b48509092e 0x47423081790292 0x1da447d894d0aaa) (w 0xbdc24a89210e62 0x2a42d38017010a 0xd4404a89110e06 0x512069c92f0286))) (q (q (w 0x297c49d821f18de 0x2640f3847312aa 0x4740bc8e31013e 0x1da462c814306a2) (w 0x25448884951242 0x5c04282f70152 0x19b410f893a828b 0x124c27e83c307c2)) (q (w 0x79c29b8145032e 0x26404f89550a56 0xbdc3988e3108e6 0x5e423080a9010a) (w 0x31640a18351023a 0x125449080170ed2 0x244460a80951222 0x21649780d3012a)))))) (q (q (q (q (q (w 0x140c4ca85510bcd 0x140c1ef80db0ae6 0x248400b80850e62 0x5e04a8911092a) (w 0x1b1c360855d09c1 0x71410f8944810b 0xd2c67840958376 0x102c2108a248153)) (q (w 0x342a069c3a9135a 0x12641fe8db70f9e 0x19fa06dc6db092e 0x1b4c1d7414386d6) (w 0xc8c205871b01a6 0x4dc56780e71186 0x2ef4033806d0246 0x35c45883a90256))) (q (q (w 0x16dc45d8743116a 0x23041bc87010c2e 0x51606b88b081a7 0x52646080d706f1) (w 0x22e42e187350165 0x2ce0dd81c503e2 0x204c0b48ddd1015 0xaac222881b144a)) (q (w 0x19343a981f50b72 0x134c45688bb0c96 0x2cc036812b17e2 0x2ef42398e110786) (w 0xea43908887116a 0x1c041bc80d31156 0x1a842db88c10c6a 0x1d22059c61703da)))) (q (q (q (w 0x22d405988c7074a 0x134c45688bb110e 0x230430b83a906f2 0x2ce4608379028a) (w 0x124c29040d3917e 0x516233859a8257 0x37820b4c7131a71 0x34a0c1c3d70ae2)) (q (w 0x215a072c8b701ca 0x189445f8517086e 0x336a0cbc70d06f2 0x28a4072819704a2) (w 0x1cdc1bc81230306 0x39645a88c103da 0x34a0c1c1e510f1 0x22c446088b70222))) (q (q (w 0x173a069c8c301ca 0x17ac1a681af04b2 0x49c0f28bad0d3e 0xc240bc86e7059e) (w 0x15541b184dd1c9a 0x367c11385b30e6e 0x2b0c46041978246 0x305412cc473117e)) (q (w 0x34c357831f032e 0x3940f682f71162 0xca423140d38292 0x22c4461862b0222) (w 0x48c544820b01ae 0x396069888f06f2 0x113427e845d0d19 0x11cc45b8a770786))))) (q (q (q (q (w 0x1be407288bf1506 0x22c454483091402 0x23041bc80d70246 0x34c44781dd0e6e) (w 0x34c30188b481a7 0x7744cd80d390d6 0x394091886a81cb 0x8cc52d8a3c81cb)) (q (w 0x82e16789a0832f 0xa1627e85ef0f25 0x6bc1428de30b75 0x266c6cf86f50dce) (w 0x34c39b89a11c9a 0x22fc05988b70b66 0x21ac09180e5111e 0xa2a072c0d30cfe))) (q (q (w 0x3920d7c7690f3a 0x39643580d30b0e 0x26844cd82cf0305 0x21ac072884301a6) (w 0x2e2069c0d306ee 0x52445840b98f46 0x5dc0f440e58a6e 0xc245aa84fd00b6)) (q (w 0xd8c0bc87391c9a 0x165a069c0d3025e 0x21ac069855504b2 0x1d0c46040d381ca) (w 0x36a069c0d3116a 0xe8425983f108da 0x7e411b81891716 0x71431287211b62)))) (q (q (q (w 0x2ec129828e81cb 0x1cc42b809f1dbe 0x47417c80e500ce 0x223c45588ad1176) (w 0x134c23588b101a6 0x14dc6f683710e1a 0x1bc439d87471172 0x1b24574825106c2)) (q (w 0x4443868657056a 0x223c45881af1186 0x3ac4de40e58f46 0x714178874f18fa) (w 0x100c33788b90cd6 0x195c15a84250d76 0x444296845f0e1a 0x22ec3d1862501ca))) (q (q (w 0x230c23588ab115a 0x34c44788b1035e 0x39645a88c109a6 0x223c0728625063d) (w 0xc0c66285e281cb 0x5de36d84930dae 0x207a0c1c6db0cc1 0xe8c1d581c300da)) (q (w 0x22b445d89ad05e2 0x253a0d7c0d31156 0x1f743d881c300da 0x70e06988ab115a) (w 0x193c39f83530581 0x3ac07881510386 0x165c2ac81af02b2 0x22b445d8537084a)))))))) (q (q (q (q (q (q (q (w 0x11cc06980b31156 0x223c6a7846b1162 0x3ae07288bf116a 0x41d583d517c5) (w 0x60c22a82c30386 0x325433887730ed6 0x20142af87cb1026 0x3ac6838bf5065e)) (q (w 0x1c8445688bb08e6 0x25c059846b1156 0x39445f8d4f1162 0x2ce069888f116a) (w 0x3ae4618c091181 0x3946a7831f0166 0x33842e640b38292 0x2e5c39a85b30be2))) (q (q (w 0x1b4c31840e58cde 0x39464a81498eee 0x22c445685b70e1a 0x1c845eb80d708d6) (w 0x11cc46080d31156 0x193406d40e5917e 0x22ec45b864b14be 0x34c4558721115a)) (q (w 0x22fc21288b109a6 0x52412b415181ae 0x5440728629172e 0x34c45587211d16) (w 0x11ac21288b10166 0x52632488b501ae 0x201a088c1111181 0x1ddc33787a30562)))) (q (q (q (w 0x1a8446080b30da6 0x1c840a481110b6e 0x35c45880d31156 0x20cc3284151916a) (w 0x16dc0a886310fde 0x22ec0a486a10222 0x2f5c21288b1115a 0x1c8445a80d708d6)) (q (w 0x20a2088c0d31156 0x20a2063c0c71896 0xbf418081cd0586 0x173430685ad018e) (w 0xe84316870d033a 0x12d425988b71302 0x22ac39088bb14be 0x11ac45880b301a6))) (q (q (w 0x2892063c6a11182 0xfa41f6846d0042 0x177459b88b88293 0x28820a8c1bb0786) (w 0x22ec261860d0826 0x22da0acc6a1115a 0x564196814902a2 0x9ac027882905e2)) (q (w 0x126417f83010eee 0x22ec06386db0da6 0x11ac5eb84251162 0x22ac39088b501ae) (w 0x31e08888c101a6 0xa3c17f82b9007d 0x17cc33183d70376 0x18a438680e50be2))))) (q (q (q (q (w 0x2e5c45b87350b66 0x11cc781832d0cde 0x44406388bf1d16 0x34c45587211182) (w 0x35c21288b10166 0x2bc14a40c7916a 0x1fb41d187fb177a 0x3c0c11e8e0f0aa6)) (q (w 0x165c2ac87731c6a 0x39621284730b3a 0x44605980cd1181 0x22b445d80e50199) (w 0xd541a980b303da 0x22d446080d31156 0x2cc30f81108167 0x14dc06b88b1018e))) (q (q (w 0x21ac45a80d71162 0x31e3ce87628167 0x21c445980b301d5 0x33612d8b328167) (w 0x34e08e836b08c1 0x2ca06bc4090cf5 0x3a059c3790106 0x3e35286ab047a)) (q (w 0x212a059c0b31181 0x36da072cddf01f2 0x25843ba833d0882 0x1b4c24b84151116) (w 0x1c6c0798a4d135a 0x392075c5370b2e 0x141c6848d0f1422 0x12b42cc817d10c2)))) (q (q (q (w 0x29a072c9150a6e 0x2ec215848908a2 0x2ee04c80770182 0x1c4415a8adf1475) (w 0x1e8c1c682b10692 0x52600b81118692 0x1d7a0a8c1bd0735 0x2834059415985a2)) (q (w 0x16cc31382b28307 0x2be20cec72f0d0e 0x2ca0d7c38b0aee 0x35f405941c395ae) (w 0x14fc2a38c9c846f 0x94e1a480b284a3 0xbe456b81ad05d5 0x3af431e425786ce))) (q (q (w 0x1cbc3a5878c84b3 0x1dbc3fb874084b7 0xc0f5428b8642 0x25845648db683d7) (w 0xa8e0908428851f 0x2d638b81330169 0x2442099c1130ef9 0x35a159c921092a)) (q (w 0x130413840d78afa 0xd54134867d0396 0xb0e4d882708583 0xd54134867d0396) (w 0xc54d890e85a3 0x377c2a7813285fb 0x2ae2099c2eb034a 0xbaa188c7171ada)))))) (q (q (q (q (q (w 0xd2461a8993178e 0xc8647387b2863f 0xc8e38f871d1231 0xca649180351225) (w 0xc22195c3a11ac5 0x2ca02ac05700aa 0xab41c1434193e2 0xd9e1b1811b1b3e)) (q (w 0x122a125c24b021d 0x165448a41ab8356 0x7ae0f5891686e3 0x41c27d840315d1) (w 0xdde2b6825a820f 0x2a21bcc0730c39 0x155c78540a986ca 0x4341e684de8737))) (q (q (w 0xf7e30a8d3287ab 0xc0417f804f0ca9 0x263c2d543ed8576 0x199c00543fb8a8a) (w 0xaec17b800502a2 0xc44059400b8322 0xff607d86d48623 0x2ca215c11d1855)) (q (w 0xff409d44379786 0x128408e82a315fa 0x2e396800a87fb 0x128c21882e30ec9) (w 0x225a171c7470a82 0x541ce44318752 0x6c00c842c887f 0x8542d68bc0885b)))) (q (q (q (w 0x288a220c1df1cb6 0x17ca221c6930b06 0x10fa030c5f700c2 0x3694512443f8032) (w 0x15042a4842c88a3 0x11661d18db688ab 0x53222fc56b04f1 0x131a0a6c4a70afe)) (q (w 0x344417843bb8776 0x118e54d849488c3 0x2762244c11d0275 0x31146d144959562) (w 0x2264001827e8957 0x22a413fc8a71812 0xe2c69383868987 0x70431c889089f7))) (q (q (w 0xd4425d451d958e 0x227c0bc86710bbe 0x13d439a83c310fa 0x1c6c2aa811d09ee) (w 0x12ee26186a11cb2 0x1f04265851d0165 0x12ec68385970a5a 0x1c3c28084a108e6)) (q (w 0x306c06e8e548977 0x225c04b88988a3b 0x1fcc41d81988a43 0x1b7a0ccc4670b1e) (w 0x1404244452b812e 0x151c5b9452f958e 0x1e2a29fcaf704f2 0x252a2a3c68f1b2a))))) (q (q (q (q (w 0xb2c059454f8b0e 0x95638982548597 0x154633c8c2f0d55 0x158e4a680031215) (w 0x134c1b8836d115d 0x4fc4cf83828ad3 0x1de408482fb06a2 0xdb42ae80850a0e)) (q (w 0x1b0c38f84d30ad2 0xc3b4846b0692 0x198c2428990810b 0x30d43978ca7179a) (w 0x244c63689930f32 0x11ac5808349010a 0x21604b80030dfe 0x243c337890d0555))) (q (q (w 0x34fc3cc85b1150a 0x2b641b8446b8e5e 0x1d14397836b08d6 0x11ae04b800309a6) (w 0x3184483456b8ad2 0x17643508627191a 0x8ac148828e8adb 0x1ec40388bbd074e)) (q (w 0x12442b6890f0c9e 0xf0c222866f0376 0xe6c4d489f70dae 0xc38f8d1d09be) (w 0xf5404b86b70ac6 0xe6e2ae85db0b46 0x7e44e782fb1cbd 0x8ac015828d0522)))) (q (q (q (w 0x158c0388bbd074e 0x15742ed80970d6e 0x14c43274071888e 0x111c757807102a6) (w 0x176c04b86b70ac6 0x1e8c27d40718aba 0xe6c038890f02a7 0x11ac48980850ad6)) (q (w 0x11fa115c0970006 0x258403881bd1cae 0xe6c71b85db13ca 0xd4404285d90aba) (w 0x244c11582f9046a 0x15a404b800308d6 0x9b4457407188d6 0x2d8448940858ed2))) (q (q (w 0xc2698371010a 0x1c45b0852a810b 0x3abc0e08d06837b 0x2cc26287a3121e) (w 0x1c429580850aba 0x25c00181bd1226 0x25fc1178818837b 0xd2401183d30266)) (q (w 0x163428381bd18ea 0x134c038852b010a 0xdca011c0970006 0x15ec6bd40718f46) (w 0x2672042c1091226 0x1e7c22741bd8c52 0x67c059422b8bce 0x8be17680b2833f))))))) (q (q (q (q (q (q (w 0x2ca11ac2ef0165 0x40c059426d868e 0xa4617580b28207 0x2ca07cc0f90165) (w 0x1c4405940ff81fe 0xbb638b80b285d7 0x2ca177c7150165 0x69405942e985d2)) (q (w 0xb1e16380b2834b 0x2ca17dc2d3069d 0xb2405942e585ca 0x69e0d380b28593) (w 0x2ca0d6c1ad0165 0xb4c0d941b18362 0x6e616981b88367 0x2ca173c2e70165))) (q (q (w 0xb4c0704347941e 0xc601880b281c3 0x2ca1a4c8df0165 0x2b7c059434f9652) (w 0xbd617a80b286e7 0x2ca1cdcabd0165 0x320c05943a791ea 0xf5653480b287a7)) (q (w 0x2ca222c9930165 0xa1c059444f998e 0x11ae6de80b2850f 0x2ca23fc82b0165) (w 0xfd405944c59032 0x10e02180b287eb 0x362226fcd090165 0x3a7c059452b85a6)))) (q (q (q (w 0x15ae4f180b28ad3 0x2ca2b6ca470165 0x1904059457199d6 0x16664ce80b28aef) (w 0x2ca2ddce1f0165 0x162c05945c38f02 0x24604880b28b17 0x2ca051c2d30145)) (q (w 0xb4c682459f8b3e 0x145628a80b285a7 0x2ca2eecdf10165 0xdb405940d981b2) (w 0x3f607e80b286db 0x2ca2b3c5670165 0x9cc05940138026 0x177e2ff80b284e7))) (q (q (w 0x2ca00bc0170165 0x122c05944cf899e 0x4ce09980b28917 0x2ca072c0e50165) (w 0x1d5c05941118222 0x5260a480b28bdf 0x2ca12bc2570165 0x2d405941ab8356)) (q (w 0xc7e18f80b2816b 0x2ca1efc3df0165 0x6f405942e385c6 0x188414981fc8167) (w 0x17fe2958d1a837b 0xbd20cec19d1231 0x17ba30ac0e701e6 0x185417882f5008a))))) (q (q (q (q (w 0x240c38187a51236 0xbd6128843b0a5a 0x66c30f828d1bf9 0x15843ef81c9123e) (w 0xe8c48b8817139e 0x238448d82f10752 0x26b41d0802b0312 0xcec38184b5092e)) (q (w 0x29846af823f0672 0x94421d82f501e6 0x240c381850d0a5a 0x94c61241c98e86) (w 0x102a128c7a505d6 0xea42df86d701e6 0x240c38181eb0c32 0x1e94272864904a2))) (q (q (w 0x1c3461242f58392 0xbd60e487a505ea 0x94417a83391abd 0x143448187030392) (w 0x94615981c98e86 0xbd61c5899f026d 0x1b8c0dd83ad0ba1 0x62432486ab07de)) (q (w 0x11dc28b81fb0742 0x1cc57f81bd167a 0x7b430f86a10526 0xeb61a98bd2837b) (w 0x1e9443f895f0859 0x17cc55f8e8489cb 0x1d3416486fc8ba3 0x185e3658eec8c2b)))) (q (q (q (w 0x32ea30ec101151d 0xf2c31cc2ff0db2 0x18f60e2860f0e3e 0x1c344878107112d) (w 0x24245d0861f0c4a 0x242448180230f4a 0x1d2c2be8788820f 0x1eb42ca46418e62)) (q (w 0xc3a1850c8ca3 0x21022cac4d30b2a 0xc2434881e501f6 0x17c0f488d90962) (w 0x141408d830915fa 0x1654488892f11b2 0x248474688d880bf 0x1802258c911125e))) (q (q (w 0x1e9415f895f1956 0x2abc2a28acd10ba 0x1d0c46488cb09fe 0x131c21788688a8b) (w 0x13dc25e8e390aaa 0x217438d8db3049a 0x4bc38784a10e72 0x245448288cd0a02)) (q (w 0x2512217c4b10a8a 0x106444a8a4b0ee2 0x111c32286a70d56 0x165446c86b700be) (w 0xd6c02f4419885e 0x165446c892f0832 0x289c5d1405f885e 0x17c2d382b70c0e)))))) (q (q (q (q (q (w 0x10bc2ca892f11b2 0x269c159405f8ed2 0x24bc46c87391c9a 0x72215bc4ad0566) (w 0x1f320e4c4ad0106 0x1cc4318ad50452 0x1ce4097862503f6 0x2454466889b10ba)) (q (w 0xe0a0e4c4630392 0x1ce409787cd054a 0xd6e48a88cd10ba 0x235c42c816317dd) (w 0x21741c482b1055e 0x7241ad87430f4a 0x9bc02f82b708c6 0x86c1aa826304ce))) (q (q (w 0x17ea02fc35104be 0x84c4de41c98d1a 0x84e36d84990606 0x86e0e2872b0c71) (w 0x86c1a88b751bb1 0x99e0a4891e84c7 0x9da054c7990151 0x109c4ca42778e16)) (q (w 0x13f215bc5730bce 0x107406d435b823a 0x382a20cc4b5135a 0x40c1fa80430f2e) (w 0x10be129892087eb 0xa4c039862103f9 0x247c1508b068963 0x40c14881890962)))) (q (q (q (w 0x12f40af8860897b 0x6b4164884b0466 0xa4411a85150362 0xfd444c81030e26) (w 0x136c28943f5885e 0x1e1a25ec7a309f6 0x84a1d3c3a70596 0x67448f42138dae)) (q (w 0x2264310860f07a2 0x9ac1378a34833b 0x2d84490426b8e42 0x9ac35543d19246) (w 0xbd226dc621051a 0x71407383050212 0x67417ac9191116 0xe1c1508ab10672))) (q (q (w 0x1c8417b879d0716 0xbd20cec89906d6 0x1e641c383391a7e 0x67448f86211242) (w 0x2264491836b0e42 0x24820cec42f07a2 0xdac0ce83870f32 0x1dc275419d9246)) (q (w 0xfd41288ddf0bde 0x284428384de8543 0xa861fa82a104a2 0x5f42ce847904cd) (w 0x94448189150a6e 0xa86150886107ea 0x6ba17ac7690339 0xbd446587330496))))) (q (q (q (q (w 0x31e3ce836b018e 0x26f20d7c44b0641 0x247a125c88b18fa 0x14c478a40c7818e) (w 0xc8623c8e1a860b 0xf4625284a3087d 0x1b7a1fac013113d 0x95413c442f88c6)) (q (w 0x95660d8e550a3a 0x4742978d79027d 0x226221fc4ff0aea 0x396221fc43f085e) (w 0x9ac3bb425584aa 0x128e72989ce8897 0x137e28081030911 0x95621782551131))) (q (q (w 0x220c3b280a305c5 0x172c2d985410e8e 0x306c12a86570e6a 0x1c3c2fe8e551cb2) (w 0x10bc44c8501114e 0x17417c81708147 0x337212ac12109f2 0x954374840515d2)) (q (w 0x8b456380fb029e 0xd8426584c71ad6 0x220c38784a100e2 0x12ec4528501005a) (w 0x10bc44c843f1136 0xf0c6d44071914e 0xe8408e842b0272 0x161409683331572)))) (q (q (q (w 0x140405180711d2e 0x229c387842f1132 0x2bdc240845e80e3 0x1e9c2818e4b0b4a) (w 0x94c07588908147 0x228401686c91586 0x229403888971126 0x1ab2096c89b114e)) (q (w 0x28c44c414f921a 0x4b40388897006a 0x226a051c4c30d42 0x396429080831c52) (w 0x1c444b80a3114a 0x396453840a3914e 0x104c43b412d914a 0x11cc7818c950c92))) (q (q (w 0x15642af88a51cb2 0x16dc44984c30d12 0x95638680710146 0x952171c4731e05) (w 0x95645385b30cde 0x3cc00982730259 0x17341d08537135a 0x16cc2f883c30e1a)) (q (w 0x225c39a88a704aa 0xbfc448401380e2 0xae4119877313b6 0xfc3a3814d05c6) (w 0x198c32b8279114a 0x1c6c00986490cca 0x17cc1eb81bb0986 0x229c38682550be2))))))))) (q (q (q (q (q (q (q (q (w 0x4e39a85b30146 0x4c096c0831135 0x48409b4013914e 0x393427e414d80ee) (w 0x15541b183090bd6 0x4c051812f0e6a 0xe5c68a87f284ab 0xc0402781d10fc6)) (q (w 0x1c3411a427385fe 0x14dc44d427984a6 0x9e407384b50106 0x225c38182b90db6) (w 0xbc2199c8a700e2 0x11cc2af8a7507ce 0x9e4073812d072f 0x176405188931142))) (q (q (w 0x229c31388a50e06 0xccc17f8301009e 0x95444884c30e36 0x1c444b80130bfa) (w 0xf74245882e84f3 0xb2c3b284fd0b92 0x94c13c86f50df6 0x4c39a80a30aaa)) (q (w 0x9e6453870d023a 0x4b451a83ed072d 0x9e44ba8a35009e 0x28c44988a1114e) (w 0x229438185d909a6 0x225c00985fd0c4e 0x2244261871b00e2 0x20c453412d84aa)))) (q (q (q (w 0xc060d8848a84f3 0xe8c199c811077d 0x38d411e8c950fda 0x11cc2ac855f05c6) (w 0xd541a982791136 0x954448812d0ee6 0x17f431388a50986 0x224c45085d90026)) (q (w 0x28c2db8071112e 0xf3c03a401389a6 0x2ef41f48021015e 0xe8c19787bd135a) (w 0x8f464a87ed0a6a 0x15642af82e31c6a 0x225c44988a108e6 0x227c338860900e2))) (q (q (w 0x1a9411e87ec8043 0x159423788250d56 0x134c44988a10c22 0x364203ac6710c12) (w 0x2be051855508ca 0x4b6352823d0aa5 0x1d41fb80af0d56 0x8444d86710c12)) (q (w 0x4c44f85b70146 0x11a409680ce8043 0x28c2db802107e6 0x4c44f86710c12) (w 0xc7455183408043 0x17a46488891062e 0x1c8c03888970e06 0x1d644f8671113e))))) (q (q (q (q (w 0x33e2a88a750c2d 0x19c4304872308e6 0x1c8c067412d913e 0x227c30480af0ce2) (w 0x1d4010812d1136 0x1c341b040218026 0xe8c23683e880eb 0x94c0798276815f)) (q (w 0xb436485370672 0x844528071112e 0x16841ff83ea819f 0x1d1c28186f309e6) (w 0x226c3d0840f080a 0x28c2aa8657019e 0x229c0098021114a 0x30bc13086168027))) (q (q (w 0x31ec2e740218e46 0x4c26140cf8b9a 0x226c2ae84c28027 0x4c44c80a3006a) (w 0x5e2009c071112e 0x20c44c40a390fa 0x4b60388897006a 0x4a427e423d914e)) (q (w 0x2b2a094c7390952 0xac0cd84970746 0x28d4027897484ab 0x1c741fa8890809f) (w 0x3d474a42618e42 0x2ef41df84990096 0xe8c31880af135a 0xbc207ac4730e16)))) (q (q (q (w 0x95213cc70b020a 0x8fc52689ad084a 0x22840798a6104ee 0x4c29685b71126) (w 0x1c444b823d1136 0x9ca12ac27f1152 0x88418b8319039a 0x22841a0833f1122)) (q (w 0x225c23188991126 0x1c444b870300e2 0x229472c8d408443 0x8e41228273897a) (w 0x98445385b70442 0x1b4c36d82f104aa 0x26b41d187fd0ffe 0x109445089b5092e))) (q (q (w 0x226c009852d0e06 0x22a40388897047a 0x9ca110c89304fe 0x51c0b582470476) (w 0xd044484147843a 0x1f4c110814701b6 0x126424b83a30ffa 0x224c45089b5135a)) (q (w 0x9842318899114e 0x4c296842504aa 0x9fc454823d1136 0x2152009c071112e) (w 0x3afc164817d15aa 0x12f412b8235114a 0x95411e889b04a6 0x1c444b88a70e1a)))))) (q (q (q (q (q (w 0xcca009c01301ce 0x12c3d541478fe6 0x23ac05787d907e2 0x5ae1228452815f) (w 0xefa10ecccf0c6d 0x16fc40886d10332 0x1c1c61b87f3074a 0x41441a42218a6a)) (q (w 0xfa42df83c90ca6 0x8841d784670da2 0x339a082c5350e0e 0x30dc0138499015e) (w 0x10944d68a5f0b72 0x2be3838bf1118e 0x14d41d78199028d 0xe942df832d0da2))) (q (q (w 0x51e3838bf10e36 0x39520ccc2bf0a7d 0x10f433642218026 0x140c0cc423b87e2) (w 0x6662178899114e 0x356412180f3015d 0x10c411081470c6e 0x66444d85370986)) (q (w 0x1c444b88931142 0x1a842178013113a 0x1a8401688a6815f 0x4b444d402d815e) (w 0xb445288a708e6 0x12cc0788450815f 0x226c29b84251ab2 0xfa41f8804b0106)))) (q (q (q (w 0x1c444b8707015e 0x34d4453842f1132 0x130c4508013113a 0x2274218802d114a) (w 0x942009c0710026 0x28b2016c4ad1536 0x14c5a340718f4a 0x9442c6865080a7)) (q (w 0x1dcc59740af8106 0x32ec13186d70652 0x2bc009863d0d2e 0x41c1e5860d0af2) (w 0x1e94041802d04a2 0xb4083407180e2 0x247a078c60d0106 0x20c00181eb01a2))) (q (q (w 0x186430f801301e2 0x7cc49a40d18c4a 0x2941d6832881e3 0x42c08689831c8e) (w 0x2c337826f06a2 0x4c34b821b0e7a 0x41c48580af0796 0x20c0168251090a)) (q (w 0x1c43d282f7000a 0x23e04786a101a2 0x14143b0874709c9 0x244a096c7a50e1e) (w 0x181458e81eb1046 0xf2c05780131bb2 0x240c48581070046 0x23c0688705025a))))) (q (q (q (q (w 0x1c4041802d090a 0x181426b808481a3 0x2bc00982d90f8e 0x1c1444580e901de) (w 0xaec3d282f7000a 0x23c487885d0672 0x240c06881071216 0x26a042c083005a)) (q (w 0xf444f68daf01f6 0x21cc2468093085a 0x14141fd85ab0c3a 0x3441a1885d010a) (w 0x23c041802d090a 0xb61b687a500e2 0x4c2fe85991741 0x69414840718c4a))) (q (q (w 0xd54393844a810b 0x24e29b88c8811f 0x26e4898a9b1245 0x2be42f8a9b10c1) (w 0x232a068c9ed0715 0x3482083c02d0e86 0x1624131412d8f32 0x240c125805108aa)) (q (w 0x357c0e2830301d2 0x4b446582bb1116 0x1a843cc870511c2 0x217419c80c70c42) (w 0x165a028cd3f0d7e 0x1e3c2aa859b02b6 0x4b623986a50cde 0x71c2f0866f18f1)))) (q (q (q (w 0x222c77386d91196 0xce4470891b05b6 0xc8c35f885d04be 0x1c1406386211a7e) (w 0x25dc324812c828f 0x1440a380f31206 0xd2c69f82410646 0x188408389150f32)) (q (w 0x11cc0a74051818e 0x2454063879918da 0x1c3c61a8649020e 0x30d421987990192) (w 0x1a84028870f1312 0x1782064c0c70c42 0x19bc46586bf0536 0x152c3c78c6504b6))) (q (q (w 0x30d44c484331322 0x38bc19d870d18da 0x1b3436b8499031e 0x26d467a8a6104ee) (w 0x7b4470891b0a6e 0x240c02889150f32 0x31c31081070192 0x146064890301e6)) (q (w 0x232c064cacf1241 0x2842096c769033a 0x40c09d8141016a 0x245c3098266816b) (w 0x4b449141478542 0x22140308918825b 0x232c37c86351a76 0x15dc0098b8f00c3))))))) (q (q (q (q (q (q (w 0x170c0af83a70522 0x2184081804308fe 0x1da40728d2d1206 0x247c12982eb0b1a) (w 0xa8448b89210222 0xe9c03040e5825a 0x15dc0af8013171e 0x40c021847f0b86)) (q (w 0x247c12982eb0b1a 0xa8448b89210222 0x240a030c12d0ed2 0x245c0a380610ea6) (w 0x4a030c1890542 0x14dc48180430962 0x218423c817d0b3a 0x247c2c6818900c2))) (q (q (w 0x10da030c9210222 0x11429b8bdf0762 0x39c08185ef1206 0x51c48d80610522) (w 0x248412982a1122e 0x18609680e50abe 0x245412885050169 0x40c68d406180c2)) (q (w 0x137c03040b58a02 0x4b610c801281cb 0x17120a3c1bd1249 0x34a41d48437138a) (w 0x1bd40c481b1124a 0x94c11a8291010a 0x5c38180ff05d6 0x12220a7c0e5120a)))) (q (q (q (w 0x18407f814f0a06 0x4c07e8830829f 0x18343128619109e 0x5a07ec77d0bfa) (w 0x94c11a415f8106 0x71e00b819985d6 0x57c42880f90596 0x30d20a7c061029e)) (q (w 0xbac12984450866 0x7ce306821a82bf 0x249c00980b31249 0x86630686250c32) (w 0x86e37186f90469 0x30a2110c253002d 0x88414883830312 0x19c03c80130c4a))) (q (q (w 0x624117423d826e 0x10a40fe86e50df6 0x19c03c81350026 0x191c11742438242) (w 0x18d46ba82ef0efe 0x17dc78b85fb0d66 0x9161a783dd0e6a 0x3402123c2eb002d)) (q (w 0x6ec16481fb13da 0x4c1448245045e 0x6ec03982f2848b 0x9140c481f703fa) (w 0x91614483dd0026 0xea411782090881 0x2cc4df89250592 0xa241218247048a))))) (q (q (q (q (w 0x1c0c10c83870706 0x8840908905047a 0xb24123822e847b 0x1cc0c4886313da) (w 0xa240e28db103ee 0x14cc6ee41f78c1a 0xf7c355864d0c96 0x218c4928477167a)) (q (w 0xabc4968315046e 0x7dc00982b1137e 0x183411083830512 0xf4c466823d124e) (w 0x7de48281210012 0x27e211ec37f066d 0xb24492822f0752 0x12f44964243846e))) (q (q (w 0x1e0c4988e13002e 0x6ec03184fd0aaa 0x162c2b4859f0df6 0x91c1218233033e) (w 0x48403c823d071a 0x7e2031c5d90e06 0x39c0c484b707ca 0x1c0c1238235045e)) (q (w 0x7cc17f82b90db6 0xd440318013038a 0x1ac449640638e42 0x17ec1448293071a) (w 0x19c02b8b2103fa 0x53409b821b10c6 0x8f61ee87350242 0x722121c7a3002d)))) (q (q (q (w 0x218c03b8065013a 0xe34121892d0526 0x7f40fc82890376 0x16cc1ee87350242) (w 0x2b4c49281ad0482 0x2760c4823d01ce 0x17241bf8b690bed 0x5c3b28091019a)) (q (w 0x218c24984b50a5a 0x27419880730dfa 0x24942d981ad0466 0x39c17482e515a6) (w 0x1c0c0088189047a 0x1362008c3dd0e6a 0x6ec09a85fb1e2e 0x1bec17f84f909fa))) (q (q (w 0x214c11786270572 0x1cd41a8812105de 0x8ea048c34f07ba 0x14ec17f8a2503e2) (w 0x2b4c21b86db0326 0x24449283a90816 0x114008829101ce 0x249c39083511252)) (q (w 0x24140fb821900c6 0xdfc5878d748023 0xd3c10785fb1e2e 0x2b4a048c1df1c0e) (w 0x39c048809d8312 0x1e40598137124a 0x1cd41ee80110026 0x7dc0908063124e)))))) (q (q (q (q (q (w 0x13e2008c9050432 0x19437b821b026a 0x48439a83dd0bf6 0x1e4650801280c7) (w 0x69c009409180ce 0xf0c56981f3124a 0x24409b806501ce 0xae411740918312)) (q (w 0x4c0e2824705fe 0x18c493809103ae 0x2864141828104ea 0xd4409087210022) (w 0x46482821903ee 0x39c04e824707a9 0x36402b8925026e 0x86400888cd0bbe))) (q (q (w 0x53c0fb89050242 0x147c110806101ca 0x46030814f0242 0x5e202bc26d0355) (w 0x18e04c80bb06fe 0x10da048c3411191 0x219204ec3a90a6e 0x12f4710809d06f6)) (q (w 0x276008801704a6 0x16427e85551829 0x6c43be8121026e 0xa442bb86fb0596) (w 0x16671082530332 0xbc40be842510dd 0x1c0c0b785370b3a 0x3e43be80451c42)))) (q (q (q (w 0x16400880e701fe 0x1840088017013a 0x66202cc0170222 0x264204ec0f90596) (w 0x2640318037084e 0x1dc256858d023a 0x94c180877d029a 0x1641438111013a)) (q (w 0xde0308011002e 0x2aac11785c70ec9 0x139c27682c9066a 0x18c1bf89ed02e2) (w 0x4fc17580bb0132 0xc043be812100ee 0x1de088809d04a6 0x442c68287006e))) (q (q (w 0xde02c8061002e 0x122c01c8bb70465 0x2ec3be803100ae 0xdc2dd89ed0706) (w 0x27412980110b1a 0xde00b80590222 0x31a201cc0311cd1 0x341c409855f1b62)) (q (w 0x1cc048847304b2 0x11442f8b6702fa 0x2ea02cc90f1216 0x15546fd407393da) (w 0x16ec227806300ee 0x243c23981210b1a 0x16403980ad016a 0x163400480b51226))))) (q (q (q (q (w 0x4400b80370026 0xe43be405980c2 0x94c0308059098a 0xe601b8017013a) (w 0x40c28080b50621 0x1c4088803880b3 0x18400b825300b2 0xe431280368073)) (q (w 0x264460340378026 0xdc3cc844502be 0x18400b825300b2 0x1e4a01bc0110b1a) (w 0x13bc0e183811c3a 0x37d40428241099e 0x1df402b81a500fe 0x15b439881170242))) (q (q (w 0x1a5434c83e08073 0x166398879309fa 0x16429480d30859 0x23433484390b0e) (w 0x123c13681c306fa 0x1df423584a90b1a 0x81c120838280b3 0xf0402c8291033e)) (q (w 0x1fc040877d0736 0x153401c813700f2 0x1634021856d16c2 0x18542f685b48073) (w 0x1663a682c90e62 0x13a472d8de900c9 0x1cc43c980590dee 0x8bc0ff82090e9a)))) (q (q (q (w 0xf7434d40598592 0x16437284fd07b2 0x8dc3a685870f26 0x1cc41c189bf0532) (w 0xb9c1c081d680b3 0x4fc1b580590386 0x3e43be812100f2 0x36b42b6803901fe)) (q (w 0xe603080370022 0x2143be81211c09 0x2c1a02cc09d04a6 0x69c4df822f17b6) (w 0x18e12982eb046e 0xd1c10781df0c5d 0x19603c8b07033e 0x38d435683150a4d))) (q (q (w 0x11cc0328289137e 0x14c4489890f120e 0x1df403184110a6e 0x14b4004805901fe) (w 0x10c1dc809d04a6 0xabc05d40638b1a 0xd3c01d825c80e3 0x2c1c032819f0cca)) (q (w 0x38d201dc25305d6 0x196489890f163a 0x26b417884251731 0x1a7402e849100ca) (w 0x5bc2aa80a702f2 0x8bc0ff82090b2e 0x8dc1648b010822 0xa241bf89bf0532)))))))) (q (q (q (q (q (q (w 0xcdc0388e210076 0x3fc3be80450242 0x94c04e805901ce 0x18c2c6804305d6) (w 0xdc01c8149002e 0x25a008c01100c2 0xde418883f0c36 0xdc01cc5071a35)) (q (w 0xc00b403789a6 0xde0088013006e 0x67c09982b1160d 0xa4400884d30086) (w 0x1df400180388077 0xe1c1648a3b0f52 0x6b412b8235160e 0x44269803705de))) (q (q (w 0x377a01bc03b0522 0x134c01b85150226 0xdcc02040378022 0xe1c28382ed0006) (w 0xc417c8b070282 0x134c01b80570602 0x340a018c03b0022 0x1b9c00b831f18da)) (q (w 0xde0e381830aee 0xe0c56a82491a25 0xa442b5803b06d6 0xdc0c181c70592) (w 0xc42b88016806f 0x25a018c221006e 0x1d0c00b40378c42 0x232401680168073)))) (q (q (q (w 0x40c00880350072 0x30d400b40398062 0xb9c17485c10c92 0x6ec03c859f0312) (w 0x1c0471e8b110026 0x183400885d90b5e 0x40c26285dd1192 0xa246a0403b8062)) (q (w 0x31b41c286491306 0x5c1298799186a 0xbbc3068039120a 0xec0188103120e) (w 0x32c0a489ca8077 0x40c482803b1226 0xe600880390062 0xe201dc01d012d))) (q (q (w 0x24ca01cc0111ade 0x27d410b81a703be 0x10603c80390562 0x1046e885670821) (w 0x186431280fd0026 0xc407c810301fe 0x118c00840418bfa 0x15e03c80128087)) (q (w 0x5a02cc2c701bd 0x232400880410046 0x131401c890900b2 0x4602180310206) (w 0x292018c2150025 0x1bc428c403982a2 0x23ba020c58309a2 0xea447184af043a))))) (q (q (q (q (w 0x4c30d804397f2 0x176471801280b3 0x1862c2857f1c71 0x3682031c5030455) (w 0x17c45e40718cbe 0x1ce3a28c1880bf 0x1de46580030a19 0x1c0c1f6804f05e1)) (q (w 0x21631689a280f3 0x23bc5f8816b0209 0x64402e83a90c6e 0x1c6c416838f0daa) (w 0x176009861b0e02 0x55202cc0591061 0x14040c284cd0576 0x212c02c883f0e1e))) (q (q (w 0x20c41cc839d0726 0xb442640598026 0xce41c6408d8e86 0x1e8c02c82b105b6) (w 0xaec38288410efa 0x1752048c0e70022 0x39c04886570406 0x212c28081851572)) (q (w 0xe7c3be80110006 0x246420870f0732 0x1cec05c869f1909 0x1df43d180710dd2) (w 0x2104206809107b6 0x211c11484070802 0x6cc42786430e3a 0x195c2ea817f05a6)))) (q (q (q (w 0xe7c3be80850e1a 0x211a038c8410732 0x1df402c879500ba 0x24441f84631082) (w 0x1df202cc0711062 0x16602c884101ee 0x210402c808d10a1 0x176231856280b3)) (q (w 0x42030c57500c1 0x1c9c788407181e6 0x2363778306810b 0xa2a048c73101ad) (w 0x1cbc221409d8c7e 0x2b628182b6814f 0xa7a059c70d0805 0x1cc42a740b58e8a))) (q (q (w 0x13e390804e8173 0x82066c50107f9 0x1cbc142402184ca 0x35e3d1815881a7) (w 0xb0206cc18f1e0d 0x1cac16840df8e46 0x3de00489bc81cb 0xa3a07cc6cd02ed)) (q (w 0xa9400940fd872a 0x40e153801281ff 0x4a082c2a90025 0xa6400941118342) (w 0x4861578012822f 0x4a099c2b10025 0x18ac00941358c52 0x53614e80128293)))))) (q (q (q (q (w 0x4a040c0810025 0x1f4009407f80fe 0x53e0ea801280fb 0x4a0aac1d90025) (w 0x68c009415983ba 0x5be0d4801282d7 0x4a0b8c1db0025 0x83c00941778422)) (q (w 0x4e10b801282ff 0x7a20c1c1ed03cd 0x7b4319418583da 0x66635085168327) (w 0x17da02cc0590021 0x19f4264419f82b2 0xd940d741a18e36 0xe2c19382fa8347))) (q (q (w 0x60a0d2c7a7071a 0x1cdc0cf418384f6 0x134c01186be833f 0x134c0168370834f) (w 0x6ae38186728353 0x1620d6c7c51779 0x37da0d7c07f08e2 0x17543c841b18e72)) (q (w 0x1f406141b38742 0x34a03ec0890206 0x39344cd89a10dea 0x34e2a889ce8113) (w 0x40e082814d0465 0x5e4379887d06b5 0x2c5a0a6c58714a6 0x1fc74941c382b2)))) (q (q (q (w 0x72608a8522838f 0x1566d5805500b1 0xc3c1a886f915f5 0x56439281090612) (w 0x15c02c41d58e6e 0x5bc0bb41d79b56 0x76e088817e83b3 0xc220eec057082d)) (q (w 0x162098c1710262 0x107a089c1190226 0x1fc09e41198212 0x47c0b8899a827b) (w 0x1e7409989d8823f 0x16cc0b78a8683bf 0x15c09f416f826a 0x28e05184f483cf))) (q (w 0x6c400982cd0205 0x7b622b8ea683d3 0x4a0f9c159035d 0x7de184830f068a) (w 0x24ba0fec159049d 0x81e26981ff86e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16980287575),(2,1491011),(3,10847144930335655264275),(4,67),(5,32040371597466399528099881),(6,9408965509455546138807),(7,2292184664061653044441381033279504),(8,52),(9,1044931881714384936),(10,119860593524869),(11,2064436),(12,119860593524871),(13,119860593524883),(14,139653412798569),(16,572014334193311791),(17,1139537706297778231),(18,7181353014),(22,16980385847),(23,7342335626572550955046),(24,1044926384022028328),(25,139649050722388),(26,15100207189),(27,62128246136873),(28,19608263130756973679159397487015657478),(29,1144040757645729877),(30,311996557122578954278853246998),(31,76473634987712128990503090),(32,9408924972660920344783),(33,77380586976267456502734889),(38,1080995317645107374),(39,34088551882759),(40,9408979005951112028201),(41,508963935114895367),(42,972881985398784132),(43,9195020328),(44,9798992004),(46,876631),(47,4686022498755535437871),(48,122609976574048),(49,140202833797327),(50,628946083992607151607748657200),(56,696341),(57,9445881522748867059900),(58,1139543212245614766),(59,139102583701558),(60,2393586804327692684610056768380981),(61,138548264181897),(62,936843839980740648),(63,9195003944),(64,9731907624),(65,16980386007),(66,571987392802971689),(67,55313042229327946379411543),(68,77077544396111991228784790),(70,8191322751510859112615),(71,572024226576769071),(72,9445881515601102069975),(73,954863183070994486),(74,77078319244939167470526503),(75,6980034645),(77,1144053407936053374),(78,553994985197125676),(81,8486502191785355755670),(82,32038969437732522441342982),(83,9445881522747994726607),(84,1148557009576452269),(85,118211795378312),(86,140202833797325),(87,1139528367697166352),(88,887284450722644065),(89,9335137995816192155860),(90,1148557008570138839),(91,633901470742785174534197248204),(92,1153061708514386092),(93,1080987067683577991),(94,114358941220999),(95,6752080345311889596503),(99,140202094755926),(100,140202095337558),(101,572019281996030039),(102,127008023158897),(103,73753182904656193364574342),(104,140750240563345),(105,11602029752403206963569735448948904740186304757804),(106,32989040254995),(107,76473782561672966144917711),(108,2150150837085366486082543937691666),(109,172883050658922936315089959724831226650668),(110,1085494519158989007),(111,4685941425712012869679),(112,100067571884085),(113,14161494171),(114,572013781216280623),(117,314468810091798112895806922805),(120,125351507066965),(122,153824911881255357140351893032896446349365),(123,387322213545590788),(124,609133602643964089856338354214),(126,2576145826152643252826559937437740),(127,11879686184),(129,132503634845736),(130,132503030833192),(131,139103322161238),(135,1148550411701772471),(136,95118829854760),(137,1237124),(139,11879702568),(140,83016819318822),(143,140200014569512),(144,11879456808),(146,8560329705974398378119),(147,999917328870719671),(148,999917328065290387),(149,9002984002596956577875),(150,1044931881580167208),(152,968378385771323432),(153,16174686248),(154,128108608659496),(158,972894627567804456),(161,140203907670238),(162,53332622827552),(163,74357202556606456040595473),(164,132506789404712),(166,77078097879507243822989462),(167,100617059360808),(168,35667148849124362691092516),(169,16980517054),(170,127005338427432),(171,74357830281905344559308966),(172,127005875298344),(175,140204712763444),(177,131953610006582),(179,126456051867702),(180,8892393620049025999012),(181,125905692565544),(182,42374132410399674451528726692649812102),(183,1040457422299242536),(184,100616522227752),(187,1044931881714614312),(189,58830784634918),(191,792724804889280552),(192,222108194734179),(193,860287595594170409),(194,1035923583015108649),(195,16913399913),(198,138553096519884),(201,131957033582633),(203,631423173033954123608812273836),(204,9003042494414315659281),(205,10773348923201055662084),(206,117656200593463),(207,8560329705973257527336),(208,4686022491058282971183),(209,77380661402831873973387447),(210,9298244504366680997941),(211,1139467887175196727),(212,139094664077367),(213,50583239294995),(214,1010193228048634083570570625032),(215,7932924201695576113192),(216,118209782366374),(217,76171329709803376147603525),(218,6510190624),(219,9445818456959042101453),(220,1026915284114505781),(222,1108011409998159889),(224,51130982113313),(225,1148544910854864936),(227,123709353402408),(228,118761551487123),(231,4685981960860726591535),(232,10847144907794660253702),(233,508960090515497013),(234,69822218163097842706210856),(235,972878134624944168),(236,8560320671284064198696),(237,6494033127949890265128),(238,118761685311528),(239,17114734632),(241,97926828761958442332684358),(243,118757323235368),(244,72846340889406145347780648),(245,139103523487844),(246,126458804101287),(249,8523364136588206456872),(251,609136623778200762978118205480),(254,15503646760),(255,15034138720),(256,1134990129024237622),(257,90713400713236),(258,131948576833633),(259,15033172055),(261,140200014692499),(262,463918594536169494),(265,19608222563467932033285623397015142404),(271,1148550411634647206),(273,4685981960860726648879),(274,4649056922774018572332),(280,139652271947863),(281,12483674284),(288,17114325164),(294,1108005919353659542),(295,1499302),(296,123709421158486),(305,633902377325937933076073472041),(308,531454995955310607),(309,61026586763311),(315,414377898989232148),(316,982956431121395484359301439494),(331,33853833920188962826453008),(333,2150098843603716459575852614696964),(337,1040450275608510599),(341,508967237542346793),(345,16913187028),(346,139104396026033),(351,9445872500154771898583),(353,38387453335714109019439118),(354,17614218290707897049534109230584750124),(362,9408924972660920287408),(363,32988905898004),(368,139645896450142),(369,62129789829217),(373,16980549684),(376,35062759892945772688343046),(378,140202094542903),(380,1564844),(382,139104327958615),(386,262472608211071987804788867116),(388,104465886920854),(389,9408911456361728368806),(393,71335183677961896652873934),(397,57180846399558),(400,62128917282833),(401,15436791927),(402,8523395679932775022742),(404,1144038014773264510),(405,1062977070776754213),(407,53332018831392),(420,139100905914420),(422,127006210973841),(427,3910993502292410744876),(428,7423673909982550660257605707481129),(431,9003042556542897758381),(432,1139544862318362798),(435,132506654834871),(436,4685981958111276490793),(440,139103255052384),(443,9445881510652964200638),(444,454892702644117521),(456,134702926586022),(473,11953940565911115702276),(475,17047142519),(476,138552692973661),(477,604183958291987807583545737422),(478,116561924366468),(479,98531291680774055686422596),(482,88255274455431388676268036),(496,126457663250566),(501,1035947775090065607),(502,35666484901452295575085077),(508,6161744002556537618502),(517,55531042127892),(520,16107995241),(523,14497276040),(524,11601985148189886352928340442184709374491052310548),(527,30240126844950),(529,508962289404715020),(530,69825498677327),(533,118761685901510),(534,131956026753228),(547,69826572378191),(548,16912670852),(550,72544330867513709645316279),(554,1139542661952872654),(556,21103644591358426182450996003482296364),(560,19608465977148021932286744351505285126),(561,712789),(568,118209782268051),(579,140754468454574),(580,14497276052),(586,140754603090151),(589,572019281593229374),(590,508963388580823108),(591,103913848496181),(593,11602029752403207004139510648018681629159356481580),(597,34155991687203214269472790),(606,2072817),(607,9408924972111030304974),(608,468430989786751023),(619,11601962843360800837048674933414710841563989295108),(621,4169324478868675223593),(622,14429905074),(625,1148550411634647175),(634,999917878962077846),(647,9335119981417682362518),(648,1148557009174192318),(653,50583239761940),(658,534834831580289346901387812873),(661,116558232870965),(675,633902378359595188228338614447),(680,38387896309805346844180527),(681,4021840609816753848364),(688,9335137994714465665188),(695,1153045214363582677),(721,51682885427219),(728,1148557009375518910),(741,1139543212379906212),(744,42540285934638844825996181465808109734),(747,1416241616446957777358985134688689933623803908),(749,69825297080375),(754,4353900032386247680047),(756,69826370822199),(762,1148557009375387855),(764,572019281996062790),(767,118761483984949),(769,15503990999),(773,4685981960860659482665),(785,16913317993),(795,468429892758446116),(800,1153061708313092311),(807,8032148673972105493696688343695401),(819,391843407506776071),(821,495453140528062471),(826,55313890842610679671480414),(827,6510329873),(831,1148550411634589886),(832,13503521126143398363182),(833,17614380549984726189074495716402249772),(834,13503584176538181550126),(837,633901773564598946642567602352),(838,1144046262788145343),(849,436895896656183316),(852,1153045214162247885),(858,46733271162933),(860,1148550411634614491),(863,139103657705574),(866,19275956112012469938401830538656104468),(868,9445872508951536042172),(871,69825297104947),(885,97926828761958441661038596),(900,454892702778335252),(929,16980385975),(936,70126220757660545743331415),(938,15101255878),(941,382836208453361669),(957,69826371108926),(958,131951194325124),(967,1153061708313116862),(983,1769950938648330244),(984,1787965337157812228),(987,1823994134176776196),(988,1842008532686258180),(991,139646433157205),(997,3252503),(1000,140753663131831),(1005,91812912341014),(1006,3252517),(1010,3252519),(1013,3350823),(1014,1769972931565568044),(1016,1783483730447679532),(1018,1819512527466643500),(1019,1842030525603495980),(1020,8449613206687674122437),(1028,70126220505421030774784055),(1030,3252549),(1033,3252551),(1035,14942340130748496445506),(1037,14610298737421724516418),(1040,9335097462319832662180),(1043,34088551882790),(1069,9445872510601608790204),(1070,16980091054),(1086,15436669071),(1088,15053034108739421585474),(1089,9445872508950864920789),(1093,32989040254996),(1098,32946918338680239438708780),(1105,47832917008403),(1137,454910295165706260),(1138,140754603090065),(1179,32038969464754120205443078),(1200,69825297276990),(1202,56631157776406),(1203,1071984270166614182),(1209,51682885394454),(1214,17114521813),(1227,140202833838296),(1232,140200014921878),(1234,30240126828564),(1235,135255031472338),(1238,50583239688212),(1239,53332018757652),(1240,69822679752751),(1242,53332018872340),(1243,69827176546366),(1245,454896551404675113),(1248,30240126607365),(1255,262470492037476332793191841836),(1256,463922444504588329),(1258,1107986125593690175),(1260,17181958320),(1262,1148522370866495638),(1269,122602056712224),(1271,1148557009711145149),(1273,851235858467405865),(1280,116010759012502),(1281,9335052421375286984858),(1282,1153061707440652496),(1288,10134519894),(1293,5152286701149666042906178862850184),(1297,9445881522749001547998),(1301,9002970490152766570589),(1303,522450545815232548),(1305,9335097462319832735908),(1306,531458844581601318),(1313,3837377660034230853670),(1314,4169419053361002782758),(1318,53332018872373),(1322,140750240481341),(1323,62128917282848),(1325,140204578291884),(1328,414377898519330836),(1330,1026920776303419446),(1331,1153061707843035311),(1335,508960088904769544),(1336,508963939007643716),(1337,9261089766205899587678),(1338,508963937866604583),(1344,53332622876704),(1349,454892702174330888),(1352,122058542530583),(1354,75566940623001156706558099),(1357,16979255381),(1358,9933226007),(1362,122055791108238),(1372,9002984003701568995476),(1373,140754468339879),(1375,9445818464106941358256),(1376,4058752127208035762198),(1377,16980517047),(1378,9408965508355497320620),(1383,17114833079),(1384,972895730301067411),(1388,140204511772897),(1390,4353927054535982620710),(1395,9261373532570748764310),(1397,55528894382085),(1402,1153045214162247888),(1406,14496743557),(1407,508963937061052424),(1411,12617908396),(1420,468430991934283783),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,56630687973398),(1429,108308875313160),(1432,11811676221),(1443,508963937195270151),(1445,123157584150624),(1446,140754602934455),(1450,122058073038998),(1458,1135039057156775977),(1461,38387674840762030773149716),(1463,77380661425339424065429681),(1467,1076457625304760400),(1473,17114259634),(1475,262473513614020486333089488900),(1478,4649056922774018629678),(1480,4169432579004164341805),(1485,4685941425714630418487),(1486,125359358812256),(1487,125356540239926),(1488,125358553505876),(1492,16913301609),(1494,571993285661066193087746924678),(1496,454896551270432809),(1502,508963939007627272),(1509,2150190453584585897409895756611588),(1512,9003056068993060732965),(1513,21103644531929143198848045331077283846),(1515,572022030372397118),(1520,42041906573270440252408935167459459104),(1524,53332018855968),(1525,463926292661051433),(1526,999908531435126919),(1529,69825498669088),(1533,12818825270),(1540,17114833111),(1553,1148557009710989502),(1555,140754602655920),(1558,9408965508355497582782),(1559,572024230804594735),(1560,5704802357),(1561,1148550411634647238),(1569,9408979020803647135934),(1575,463926290647785513),(1580,138553432137854),(1585,141299458900022),(1586,140204712902839),(1587,972895729294057607),(1589,69826908086366),(1590,140204712960191),(1591,17248010352),(1600,4353895502397200211990),(1603,972895723387936791),(1610,2292184663457042605729569818902594),(1621,1153060606586691772),(1625,1076464776828543126),(1626,122408425186410819356295234),(1627,119688342092277903713206338),(1628,1004420928631717972),(1629,3837386691973973729321),(1649,88859848090739691953127463),(1657,1148557009375527143),(1658,29140078370836),(1667,62128917299232),(1669,84024698282161779601981458),(1675,116011228913830),(1679,90715413995573),(1681,76473782561661418051346605),(1682,572019282331623472),(1691,62128917299292),(1694,9076770979996407218326),(1695,140204712976573),(1700,9003002018649968648388),(1702,15436906601),(1707,54432000286740),(1708,55531511914516),(1715,34088551882774),(1722,1144046262788145329),(1723,5839167529),(1727,1040435979809603750),(1739,8781695141205171814550),(1743,127005875339414),(1746,62129185644621),(1747,47832447107091),(1749,14497013896),(1753,9076770979996205965462),(1755,2576128490155799620174094440783916),(1756,9002984002601856114836),(1762,1153061706366836926),(1766,1130507972356915350),(1768,16108011625),(1770,508960088904769543),(1772,4058752127206894788649),(1778,262463237744553761983627837444),(1793,12752224305),(1799,279807395833728110513388732462),(1801,4685981958661636603942),(1802,468429893093924934),(1808,131951059804241),(1810,14362787959),(1816,138548129570897),(1818,508967238012510256),(1820,1008926177124515936),(1824,999917878961954963),(1825,633901773675279406685503455420),(1828,17047535735),(1830,118211661512887),(1832,19275834343267866352692088810019897350),(1838,119687567288493311217205314),(1841,1067476821644869837),(1844,14429618312),(1846,118210252169382),(1850,508967238012346416),(1852,124807321936022),(1860,463904850171043881),(1864,4685981958111477760041),(1876,1148557009576845532),(1879,572019281593335895),(1883,797199263834374241),(1886,468427692728123400),(1887,62128917225504),(1889,999912929481638033),(1891,1639370194458222636),(1893,508967238012370989),(1901,262474118076930293647676858374),(1905,508963937866588197),(1913,2393537278867217863065048172249092),(1915,1819512527668027438),(1919,423386197420032007),(1926,572022029969711126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8260ac81490025 0x16407f807f03b5 0x1be437d82cf032e 0x70c08f81590dce) (w 0xac01489a483b7 0x89c116816c8053 0x76c0e1811f02b2 0x82a015c3650e5e)) (q (w 0x7dc018416d822a 0x1cc2be8e388063 0x34fc053870d016a 0x7de604837083b7) (w 0x70c482807111c5 0x57c03986e70e1e 0x29c632857d1c72 0xdc40ed89251a7e))) (q (q (w 0x29e0dd882680e3 0x290c0fc8069052d 0xcec05280e90536 0x6443848151067a) (w 0x1a615d8aeb1376 0x1d741a484270a8d 0xbac3a2865d00e6 0x57e07989ae82a3)) (q (w 0x76e0c880f30d45 0x27420fcc33904ed 0x82e1e582630aaa 0xe120a1cc590285) (w 0xd2c1c641f983f2 0x5dc03f81b8841f 0x4e41381bb0026 0x195c34580b30d91)))) (q (q (q (w 0x4c1a881f88373 0x12b407985370372 0x83c00888db0292 0x2aec0bb40138266) (w 0x5de0a481330066 0x7e6104805703e5 0x4e09981770026 0x5de56881ed1c81)) (q (w 0xce449e83a10ac1 0x62413b8d59135a 0x440798537134a 0x6ec08c813c83db) (w 0x1404055817f00b2 0x11d45958ab88157 0x20402c886f01f6 0x74055806700fe))) (q (q (w 0x244c387850103ba 0x2b0c46d81ed0066 0x4e00881330026 0x7615a86270371) (w 0x6247218cab0ac1 0x1c3413b8a610672 0x14dc079893d0cae 0x55a019c4ad03b6)) (q (w 0x42055c14902aa 0x46649c83a902be 0x5400c801b00b1 0xb43a188c8802b) (w 0x244056842c8033 0x1a5407f82328037 0x1e343c783890e9a 0x10b41b583768123))))) (q (q (q (q (w 0x6a056c063015a 0x11ec00a401b80c6 0x52409982d5157e 0x16a2031c6870d72) (w 0x14f400a413d8a0a 0x4f40db85a508f6 0x71c0eb413d8a0a 0x520aac5050392)) (q (w 0x4f40db856f0af2 0x196c0b441578a0a 0x1fc02c415f82d6 0x161c5a6405780ae) (w 0x232404b88ca80ff 0x5ae11c8b9082d3 0x5320dbc60d0d7d 0x536398836b023a))) (q (q (w 0x5320dcc1f7125d 0x1e7c00d414d83be 0x1be0378afe8037 0x38d452d866f1859) (w 0xe0c14480ff022e 0xa44e08bbc83af 0x5b402b8daa83bb 0x7b40ce816883db)) (q (w 0x141c3b48dd1012e 0x118c06341ed829a 0x7b60a681ed0d42 0x83444584ab1719) (w 0x4fc0a0810901ce 0x242c3b48dab1192 0x241423983ef00ce 0x243a0a0c60d0796)))) (q (q (q (w 0x2424481814103be 0x5060a6850703da 0xd400cc0191221 0x5340a081df84a2) (w 0x15f400a41418022 0x7b601a8250829b 0x206c19d80d50f61 0x7cc01840d5939e)) (q (w 0x16cc09281590246 0x40c1044031826a 0x35fc08a836f00ae 0x5240ac89671b2e) (w 0x24c25c41038d0e 0x4563818a6501e6 0x34fc2888b770709 0x454239879918da))) (q (q (w 0x50446b816311b2 0xd940ac8e6c822b 0x1c208ac141022a 0x454466892f0f32) (w 0x30244aa40718282 0x7ce19c86b4822b 0x161c0f9836b03ad 0x1c608a80710c3e)) (q (w 0x3aa4039857d0a95 0x1e6469f870d016a 0x1c603881b880e7 0x345c37c80a9032d) (w 0x5640e18a670722 0x232a054c79906ca 0x118c15980a905ea 0x52038c0710282)))))) (q (q (q (q (q (w 0x1a1c3ce86410082 0x2afc67982b30083 0x4cc3ce86870292 0x2b2038c14100e2) (w 0x1c40f6879f00c6 0x2afc02040638282 0x4cc3ce86870292 0x18e03180108083)) (q (w 0x308a011c61f0045 0xdac23c817d13d6 0x1e644ec812110be 0x243c48281410e5e) (w 0x39b4015407180c6 0x2d1a054c36502b2 0x1c3d840b5879a 0x1c448840078fca))) (q (q (w 0x504020807180c6 0x50408180708083 0x4140dd85d08207 0x9042c48581146a) (w 0x1e542d88a2306a2 0x24440a486870e5e 0x240c38f80710282 0x18c08188c90082)) (q (w 0x27645b780908083 0x1cbc2bd836b15b2 0x4402081410f3e 0xdd46598ac48083) (w 0x1340464063844e 0x18c18489dd185a 0xf0c573878c809b 0x320413183510212)))) (q (q (q (w 0x26b2031c7311d12 0x3752038c2dd0656 0x30240284091879e 0x132081c0411536) (w 0x236409189a10dea 0x1da462c876917f6 0x13608182b30206 0x1da462c80f91499)) (q (w 0x40c31081c50e62 0x40c4a2804d0082 0x3b607681aa809b 0x2554081804d0565) (w 0x6c026c1b90206 0x3e613e81848037 0x6e026801b03d9 0x6c03981db119d))) (q (q (w 0x13646c88cd0082 0x161c09183650111 0x209a026c01b009a 0x11cc14d84db171a) (w 0x22619d8621040a 0x1ad44d280ed031e 0x1da4079853719ea 0x6e402680411862)) (q (w 0x24b40398118809b 0x136026801b12aa 0x13400d879f0159 0x10401b80510037) (w 0x247a026c01b0566 0x10400d804d1aee 0xaec01c401b8022 0x302448840398e42))))) (q (q (q (q (w 0x2b3c488404d8036 0x152039c01b1192 0x82c0d340ad95fa 0x243c31089110f32) (w 0x6c481804100e6 0x16c07c401b809a 0x46c0bc800d1b9a 0x1363128040801b)) (q (w 0x31bc604807f11b1 0x1a843b48463018e 0x5440a6405b8036 0x1cc43ca8c430bea) (w 0xab46134017802e 0x31bc35a83390172 0x1a8423180c70ed2 0x5e00b805b0036))) (q (q (w 0x2362023c04701ed 0x138c0c1407386ca 0x30244a2407f843e 0x50a05cc0411d12) (w 0x1cc405c86871446 0x6c350876918de 0x1a8406385870022 0x5a05cc0970036)) (q (w 0x31c02d80b906a2 0x13404b801b0d42 0x6c4f78910802f 0x1e740d180170e66) (w 0x18a026c7330036 0x1c743ce80111972 0x5c02087690c1e 0x82c481405b8036)))) (q (q (q (w 0x183c02688c900b6 0x10400d879d1212 0x6c3ce8495002e 0x5200dc97d002f) (w 0x40402c40418a82 0x16e65a8d06809b 0x338a031c5371225 0x1fac2fc8add0bd2)) (q (w 0x14e44408895139e 0x2c7401082e31d96 0x157c29b80651212 0x11cc683859d00c6) (w 0x235a010ce49040a 0x178c1f081cd024e 0x355c2aa83e3008a 0x167421289ad05e2))) (q (q (w 0x250c29b80f31502 0x129c204890f12ae 0x1c1400d8e49040a 0x116284801b0042) (w 0x19600d80630b39 0x2e60ac83631cd9 0x16f477b867905c5 0x2e446489a51116)) (q (w 0x14dc0f18e6901ce 0xc6c65b8cb5101a 0x13f402b83c314e2 0x280c102811d0296) (w 0x16742aa852d0772 0x129c23980651a0e 0x174a032c0450e6a 0x16cc38688d70406))))))) (q (q (q (q (q (q (w 0xe8449c8031026a 0x3cc4aa89ad1ab2 0x1cd4032890f0a6e 0x4a2022c009008a) (w 0x19c02b83ef0786 0x13f422e85fa80cb 0x5640d88a010df2 0x31e1eb87350246)) (q (w 0x1dcc3f581d1104d 0x12c17188150cf2 0xc6c75e8421077e 0x295a025c4730836) (w 0x3e600d895700c6 0xce477b89b117c1 0x15c73480e71116 0x205c37986e50952))) (q (q (w 0x24c08e804b09fa 0x155421d84d3018e 0x16741dc8d070a16 0xf5c39a85d908e6) (w 0x341c2ce850b0042 0x814004801b08e6 0x28409080c08097 0x16742328e210102)) (q (w 0x3e4025890f0a6e 0x4c2022c045002a 0x16f4111404b86c6 0x40644589a51dee) (w 0x342c16c81951b6d 0xecc08080e902ca 0x2e404982bb03ba 0x842ec83bf1d7e)))) (q (q (q (w 0x15643e5880d1026 0x16742af8cb7196a 0x6c26984731a0e 0x86382871b0012) (w 0x22c04f885d160d 0x20409080c30182 0x16744aa84651c42 0x814010890f0a6e)) (q (w 0x86022841301f2 0x5640f4847100ad 0x48c09b40458292 0x25643d180128117) (w 0xf1413b40138036 0x40798d5914c2 0x1f7c5f4858f04f2 0xcbc0048817196e))) (q (q (w 0x8400985590abe 0xd440a9894c8003 0x431f863b136e 0x654080210026) (w 0x8400084bd1221 0x4e70186aa8003 0x861aa826b0ef5 0x4a032c0650115)) (q (w 0x1eba009c3510ee6 0xfb43e489ad0052 0xaec004804f1a16 0x53c42e408b81da) (w 0x48404fce6d0706 0x5f44ac886f17f6 0x2f42060c01b11b6 0x234416f85b3026a))))) (q (q (q (q (w 0x32542a886711dee 0x12f465a870d11ae 0x1b4c1d083a314ca 0x26b46ac88d90db6) (w 0x1c6c61880f3149a 0x30e2ac855f0e0a 0xd8c4338ec307c1 0x1ac02485e30172)) (q (w 0x124c09383c307de 0x14ac6ab84b505e2 0x4bc382806501ce 0x30c2af85550e36) (w 0x406085910b26 0x235a024c4d3004a 0x165c46c8473097a 0x217471840658126))) (q (q (w 0x8cc07f807d0706 0xb3c166814f00b2 0xd8c26e804b1cda 0x19429b859708ca) (w 0x4841c140498092 0x22c437833906a2 0x134c031817d0d6a 0x122025c7210036)) (q (w 0x1162032c0010382 0x1e44d68497067a 0x1ae0798a4d0d6a 0x1aa03cc3a301b5) (w 0xbdc002872109a6 0x12f44a6406b8abe 0x12c032806b040a 0x3aa032c0010092)))) (q (q (q (w 0x1c8400d806505c2 0x12402582f7000a 0xd8c04f40498002 0x4c053817e8097) (w 0x26942cb83390312 0x12c46481c11116 0x244425e890f08e6 0x4840408e6901ce)) (q (w 0x124489817d10be 0x72000c01b0002 0x59c30f88d918c6 0x1042009cb9f02c6) (w 0x12639c8dd10062 0x7e40248ac30c45 0x400980490266 0x1261a8808a8027))) (q (q (w 0x61c1d081891041 0x14dc07989ad134a 0x17f46e884110b66 0x1c432b86228097) (w 0x1c146a6853701e6 0x347c2e540658bfa 0x1ad40998b3080d7 0x1c8403583b90116)) (q (w 0x1ac25e8ba880d7 0x134c15d804b00ca 0x1d2009c0010026 0x16cc05589110166) (w 0x183448789090e6a 0x40098ba10c3e 0x355c04884608003 0x18c0798957128e)))))) (q (q (q (q (q (w 0x34a009ce490e0a 0x1b4c24b833b0746 0x293413b89ad084a 0x11cc079853719ea) (w 0x12e0098e490012 0xcec1d181a1139d 0x26b46ab86d3092e 0x33d4526842504ee)) (q (w 0x12c4a1853701e6 0x134c01280130012 0x348a009c01b0002 0x12e1c186f50dce) (w 0x9dc43783390699 0x18c07988db0642 0x3d419d80d280c7 0x109413b86d3092e))) (q (q (w 0x14dc0798cf5149a 0x6c031871b08e6 0x134c01280010012 0x1752031c0130bb2) (w 0x6242d9812f0a1e 0x298449c870d0742 0x76c0798955135a 0x403188d70a6e)) (q (w 0x64431b40138026 0x19661781fa80c7 0x16344ac8c6f0065 0xce42b040338d42) (w 0x192035c3a10312 0xcec03689cf037e 0x9dc17886d30746 0x3cc67a8a4d135a)))) (q (q (q (w 0x9bc1ab40658ab2 0x1b4c4b0833b0eea 0x3cc67a8a4d04ee 0x94382842500ca) (w 0x2429b871b09a6 0x6c00080130066 0x1ad404489568027 0x1d6c079803319ea)) (q (w 0x293403c89ac8067 0x109439080f319ea 0x269403589ac80cb 0x3c44a680f30d6a) (w 0x3b40198065040a 0x2400d84d30a6e 0x1fe2009c0010026 0x120c00a40338b0a))) (q (q (w 0x2fb4093406588fa 0x1646ba81d880d7 0x49423885f307ae 0x1ce42d98159033e) (w 0x29d41614071826a 0x7ea03ac35504d2 0x1ac5d64079852e 0xcec5c3406b82f2)) (q (w 0x1ad416e808f067a 0x1f615d80f30e16 0x36cc12684550775 0xcc26340898942) (w 0x128421584f508aa 0x146c4e7408f823a 0x157c19d833d01e6 0x3ec02b40938ab2))))) (q (q (q (q (w 0x27e08e813f0912 0x29e15c89d50d9d 0x474354824d016d 0x2ce04185030aea) (w 0xaec07480ef1de5 0x2e61498e90816f 0x3062ba83510145 0x1d5457a86a907d5)) (q (w 0xdac08b84868187 0x2172069c79913b2 0x12c18640ed9436 0x367c1a5873706c6) (w 0x3ec026404b8236 0x3c60f3813b009b 0x1560b6836500a9 0x3d616c893705b9))) (q (q (w 0x3e644a828d039d 0x1baa032c0650919 0x2f4416c40fb901a 0x16a080c6d90b5a) (w 0x108c65a405b836a 0x16c0b0815d1a6e 0xaec135807480b7 0x16c77b40758e42)) (q (w 0x66c002c2f7000a 0x77415d870505ba 0xefa02dc7f10fba 0xbc0464103883a) (w 0x19d418485550376 0x19c41b184dd025e 0x2360098912805f 0x2512082c013121d)))) (q (q (q (w 0x3b8c16b41158d7e 0xb44a6411982d6 0x3e44e74025804a 0x496083892081f3) (w 0xb6016874311b5 0x49e26982310651 0x4a649380011231 0x4be48280011205)) (q (w 0x244c49880131245 0x6c46d4131802e 0x6c49041439196 0x4c484414b92b2) (w 0x5460098910829b 0xbfa0a9c0131191 0x248a0aec2251db6 0x1160a4810f008a))) (q (q (w 0x43e48a801b1261 0x1e203bc07711b1 0x51440b40799796 0x5160da8bf3196a) (w 0x58e445823f1349 0x2ac189854106c1 0x52406e85b30cae 0x1e8c00e870f0e6a)) (q (w 0x37626a83e88157 0xb6a020c5490081 0x59638282bd0676 0x24120b3c1251229) (w 0xb449841838032 0xb60a581670036 0x64649e801b122d 0x65e48f801b12ad)))))))) (q (q (q (q (q (q (q (w 0x26a0cfc05d1235 0x9449441a1802e 0xd40018018804b 0x1220d1c37102ce) (w 0x321c6ec40498a5a 0x245a0d3c3691902 0x20c5d441ab8c32 0x6920d5cb9d0356)) (q (w 0x41c128815f0266 0x41e0d581ff123e 0x2ae49680ab125d 0x41e0d581070c06) (w 0x25143d082bf0185 0x249c48c89430a06 0x55a061c61f020e 0x247c12881078f4e))) (q (q (w 0x20c46c413383fe 0x57e301813282af 0x57c0d2c0831289 0x12f449741338266) (w 0x59a099c133125a 0x57e0b381a50c06 0x5fc1ee811100b1 0x1a3402b80ff089a)) (q (w 0x39b42388d9f0df2 0x56409180c70362 0x17c34140598036 0x1b4c6d2849701fa) (w 0x3cc0b181650816 0x17e1d4871b0012 0x19c0408aff10c5 0x33402f8904818f)))) (q (q (q (w 0x249c4928059119a 0x59c0af810f1252 0x30e06181330d42 0x30c0ff80ab124d) (w 0x1b4c03e40ab82be 0xe841de84b7003e 0x26940c48a330ba6 0x1c342db870501e6)) (q (w 0x2ac0668905125e 0x1cd42d98031119a 0x43c4948927026a 0x7e061815f03fe) (w 0xc60e3844901e1 0x7c10385050006 0x7c10380350306 0x71c08980f0806b))) (q (q (w 0x1284192407d8a0a 0x33449140ab8a02 0x52c25e80d3032e 0x204090812c8187) (w 0x5fc08487da819b 0x34e0408121026e 0x1c0c380b512a9 0x6d42aa8e5d0cfe)) (q (w 0x34c436817d0cee 0x62401380e706d6 0x2438282d905b6 0x1742ec80350576) (w 0xe0c1358eb6800f 0xf4086836b02ba 0xd439082bb0c3e 0x17619c895900ba))))) (q (q (q (q (w 0x1744aa8c6f0929 0x1764003833d0676 0x1e061800312b2 0xc4ac802b11b1) (w 0x162015c00709a6 0x2a4022892300e2 0x1e003802b0286 0x20240c483550149)) (q (w 0xaec77f8009019a 0xd42ae871b18d6 0x654182402b8bb2 0x255405284471d5e) (w 0x4d40a480211276 0x2433b886d0056 0x1c6c63582bb1dfe 0x176401a855d0bb6))) (q (q (w 0x2362010c003000e 0xc2ae802103aa 0x1c38d85d9006a 0xae280809e8043) (w 0x132c020811d1b65 0x128439a82a3009a 0x2482022c70f0a02 0x166010802b097a)) (q (w 0x21841d08a2b0641 0x15c0408bbd094a 0x218202ec61f00ce 0x6540698edb00a6) (w 0x245c0028a2f0312 0x107c6b3816f06a6 0x17409b81091422 0x1d4490870f1236)))) (q (q (q (w 0x1c14003861f08e6 0x1601085d9006a 0xb6c08c816500b5 0x11cc03a800501ce) (w 0x1c1448d891f0c3e 0x8400385d9006a 0x1601580590576 0x14003c1fd1195)) (q (w 0x248a002c02b0042 0x1400b89130f7e 0x1425e82b28043 0x8e01182fc80a7) (w 0x3ac35a85370125 0x187c23980750012 0x67c011812f123e 0x163401080530566))) (q (q (w 0x400285d9006a 0x8600285d9006a 0x2322011c0050565 0x14e010800503fa) (w 0x8e0298a9b0045 0x1a029c7a30039 0x1400080210046 0x9c2002c5d9006a)) (q (w 0x9a4260826b0bca 0x2512003c2bb0396 0xc546f24021800a 0x3fc637823303ba) (w 0xe0c1c3810b022e 0xaec0048339007a 0x385472e86768047 0x34c3d88e5110da)))))) (q (q (q (q (q (w 0x39c0c4802701d2 0x1c1401182db145e 0x1c58c82bb0012 0x1e4ac83cb06d6) (w 0x4846378e3102d5 0x8e19c8383070e 0x203c0be81b503c5 0x34c3dc8e3110da)) (q (w 0x624013819501d2 0x58c0738023145e 0x2c641e5836b000e 0x84311819f12b2) (w 0x1419180090e0a 0x7fa003c003095a 0x1e0ce800700fa 0xc2a010c15503fd))) (q (q (w 0x155436b866f07f2 0xf2c4b28b1f1582 0x13402b8a9c8047 0x47c039816d0046) (w 0x188c08a807712b2 0xc00380050646 0x232c06489228047 0x2e6a003c023000e)) (q (w 0x141401840238aba 0x45403b802303fe 0xc00380050c46 0x1c05f8020804f) (w 0xc3118115004e 0x5f40a24021800a 0x3b2c3fa800f004f 0x2433884730bd2)))) (q (q (q (w 0x3e30682bb01ca 0x59c00784bd123d 0x1448c891b000e 0x4da003c0211242) (w 0x5c448f804d00ba 0x1c3c08d824f1586 0x59c00380771242 0xec48940078042)) (q (w 0x6a43068022801f 0x3c159811500ee 0x8600280070282 0x140038141001d) (w 0x8e30680be801f 0x3c08a84630306 0x3e00280070042 0x1ad42f48ecb00b5))) (q (q (w 0x247c338847301e6 0x59c48d8903097a 0x248c15d80e50566 0x3c00289190282) (w 0xacc00281b7000e 0x11e40574021800e 0xe0c14481210d56 0x53c48f885d0ce2)) (q (w 0x248c1278ac306c6 0xacc0b389190282 0x3c002802100ee 0x3c48c860d000e) (w 0x183400f4007800a 0x1c0158000801f 0xae04f80068043 0x4fc43e8aa500ad))))) (q (q (q (q (w 0x1d54244811d0aea 0xc60038005125e 0x3141d5866b0bad 0x1df4063867100be) (w 0x12f420b8afd125a 0xc40418929023a 0x3cc19d833d05ba 0xac0c185ff0d6a)) (q (w 0x134c00f82bb0012 0x3492015c0070e0a 0x26b40378ec7052a 0x20e43fd819b0052) (w 0x1fc43fb87ed0fba 0x1ad4079805f047e 0x19c433585e901ea 0x24a409784bd125a))) (q (q (w 0xac2818501125e 0x7c15d80df0012 0x1834003870509a6 0xb400384d3003e) (w 0x7e00384d30042 0x7c01081571199 0x84007401f800e 0x1a007c00709a6)) (q (w 0x5dc0d74021882e 0x140108c6700ae 0x7a010c007003e 0x140c000892f1586) (w 0xa600380210a02 0x4c4014802f1259 0x6c72484d30252 0x1404000801f000a)))) (q (q (q (w 0x3c00380210a06 0x1633881a70003 0x44a28c4f1275 0x26d43ad8212800f) (w 0x714627890701e6 0x38c2007c0010012 0x109c0268597017a 0x131c55c852d086a)) (q (w 0x15fc019892f002a 0x28c2aa85750b0a 0x1c744871306a2 0x128408e8001128a) (w 0x132c24f885a800f 0x35a00fc70f0f46 0x28c37482f90cbe 0x10ac2c28db307d6))) (q (q (w 0x220c00f85490082 0x128400387a30e1e 0x3047444007823a 0x40a88945125e) (w 0x149403c401f823a 0x39c07480ef0316 0xe2419c888b145e 0x2400782b50cee)) (q (w 0x1e8c35082bb09a6 0x3a241a881c502f6 0x1ad2007c0010e0a 0xa615a802194aa) (w 0x15540078925120a 0x313c1a883530146 0x20c08e80851d12 0x4003801f0f46))))))) (q (q (q (q (q (q (w 0xae0a68926801f 0x1c00f8083001e 0x140c0a8892e801f 0xf3c07d401f8a02) (w 0x62c5e987f1008e 0x222c51780e901de 0xd4c15a83890672 0x313c485890706a2)) (q (w 0x5340098c811d12 0x1c1404284d30012 0xa2018c7a30002 0x2fac744892506a2) (w 0x1e8c0188927120a 0x3c2818501003e 0x3e000801b076e 0xb40468501000d))) (q (q (w 0x1e00d84d3001e 0x4142a483b51a91 0x16142bf892d002a 0x2554051870d0106) (w 0x313c00283511272 0x1608e80011d12 0x7c40f787f70359 0x2dc052816302ca)) (q (w 0x126c51a804f17ae 0x3e00080850012 0xd44051855503a5 0x250c0418927001e) (w 0x474002893f128a 0x1c00d83b709a6 0x26406280ce800b 0x1c340bc86490b5a)))) (q (q (q (w 0xb8c2f0885f01ee 0x2440ee89070aaa 0x4c70986710172 0x320408e84d3020a) (w 0x3a241a881c5189e 0x14ec36240298002 0xf1c36b80f3096a 0x384c3388dd90bc2)) (q (w 0x5ec0148183125a 0x1c142698009038a 0x7c28085030002 0x1404281802a8053) (w 0x6c1db80050052 0x1600080070326 0x23c05184f10111 0x52c046870d0a02))) (q (q (w 0x64400d84d3005a 0x3a24627810906a2 0x1c00289471902 0x400d83b709a6) (w 0x4e40588ab8800b 0xa4c42c80bb009a 0x235c33882ab0512 0x23340a9870f097a)) (q (w 0x236c000815711b2 0x47400288d10036 0x14040a988cc800f 0x1600280070a06) (w 0x1c4c49d8a6f00d1 0x19c6dc82e10e1e 0x4e400a85550786 0x9346d980ab1a7a))))) (q (q (q (q (w 0x6c1db8009023a 0xa8c02687350002 0x1e28080050942 0x24ba014c3d70855) (w 0x36cc00a8db90e1e 0x1c08e824d134e 0x140425082a3009a 0x241a003c0050e6a)) (q (w 0x4143d1801d00d2 0x242c00280010012 0x1c009801b076e 0x383c08185528057) (w 0x193c1718ecb1026 0xd4c2af85590ee6 0xac239800f03a6 0x176426980091222))) (q (q (w 0x242c0008085000a 0xedc003808d0026 0x14c49240138036 0x10a015c083125a) (w 0x20c015892d0f46 0x4c00380050002 0x25543d380b28057 0x1439a802b125e)) (q (w 0xae00380130306 0x269425b81890365 0x124c37b8e6301e6 0x15d44d3818d0dca) (w 0x7c497824d0052 0x60c00287350e0a 0xa608e80070026 0x3840ba80491405)))) (q (q (q (w 0x134c253857f007e 0xc608e801b076e 0x12dc36984970945 0x198c2a985d50742) (w 0x1c3438280090826 0xd7407181728067 0xf5c76180a109fa 0xc40198061002a)) (q (w 0x1c340de818910c6 0xcf419d89a50b66 0x17c35a80f3124a 0x47401580290106) (w 0xb40c18085004a 0x400d83b709a6 0x4c00380050e6a 0x23340228152800f))) (q (q (w 0x1c002815711b2 0x34dc2aa806a800b 0x12c1a5852d069a 0xbc0a68d9f03c2) (w 0x7c561824f020a 0x269c28081310e36 0x2b426987391c9a 0xd8c09184dd059e)) (q (w 0x51c4314007800a 0xd2c296834d00c6 0xbc4938d9f0096 0x1c6c0038b4b0306) (w 0x2b4280801f0262 0x137472682cf134e 0x1ce4269800106c6 0x431280050246)))))) (q (q (q (q (q (w 0x116c548841e800b 0x30cc04a807f0b12 0x1403b8001097e 0x168c06c80f4800f) (w 0x5602889228027 0x199c2ae85db0025 0x140cf80090e0a 0x4e00080850576)) (q (w 0x10947448681136d 0x14b41a8873b1076 0x216c1c48b1b0fda 0x21419c833d0676) (w 0x6e15a87a30002 0xd4c3fa802700f1 0x4546408e89008e 0x3bc0c4818b0b96))) (q (q (w 0x6c4458a2f01d2 0x2448f806903d6 0x24843878085033e 0x1400087050026) (w 0x1b40fa80a48037 0x383c07c841d177a 0x1dcc15582e31d96 0x74c1a9855f0ab2)) (q (w 0x4c00d8473001e 0x67c0008009010a 0x1c08a400f800a 0x463789550416) (w 0x2564002892100ee 0xcec45180d8800f 0xaaa00dc001171a 0x3a24413868503de)))) (q (q (q (w 0x7e000847309b6 0x64c65d83a10201 0x1c142ec83cb093a 0x372012c6a10002) (w 0x6041ac86dd083a 0x20f400f809d004a 0x222c07487b10f6e 0x156c2ab80d50036)) (q (w 0x1c23981d309b6 0x24ec0c5818f0e26 0x2484333800b0072 0x67c00087050012) (w 0x389403b800f0576 0xc00a4007800a 0x3894000800f000e 0x39d2003c00500ee))) (q (q (w 0x3c340f782c50ee6 0x42c6d388a30b46 0x62c0c7844709ae 0x41c4aa800b0072) (w 0x68c0ff819f0012 0xaec00281670cce 0x192005c0010e0a 0x28142b785431b8a)) (q (w 0x1e7c4cb810706d6 0x59c282800b024e 0x389403b800703fe 0xd440104007800a) (w 0xad400e81151d12 0x240c15980010f46 0x76c0f5400b800a 0x4481891f0016))))) (q (q (q (q (w 0x1c00282b302d2 0x5c159809b0026 0x1400381ff02d2 0x2e002800703be) (w 0x36c20a87730d49 0xcf44d6808b0832 0x3cc52685370abe 0x389400480eb0d6a)) (q (w 0x7fc00581690e0a 0x5c49189031236 0x244a004c005000e 0x7fc00480370026) (w 0x1c0b480170002 0x944004c00b000a 0x62007c005000e 0x2c004800f006e))) (q (q (w 0x2b0c003c001000e 0x26002891f1242 0x217404c834d0309 0xd8c0008b5502f2) (w 0x452005c24f0236 0x34dc33a852d0096 0x218408d800b0aaa 0x4490870f0332)) (q (w 0x2182005c007000a 0xa4c033838301da 0x6ec5228a8b0512 0x7ac1b1811b049e) (w 0x1c00087690016 0x5400281ff1242 0x240c49080010012 0x260028125000a)))) (q (q (q (w 0x367c324860b0229 0x247c144835f0baa 0x46c56183831cf2 0xce41d0818906c6) (w 0x9dc4d68a610e1a 0x76c079853703d6 0x24840d0800703fe 0x40028009095a)) (q (w 0x1400484ad04a2 0x40cc886c8013 0x2e38980090006 0x2d9443683791275) (w 0x31bc5a6400f8002 0xc2aa855d12b2 0x1c00281ff0012 0x4dc54a807a8027))) (q (q (w 0x794026811b14e6 0x1cdc31385b30ea2 0x25540038023022a 0x1c7c009867710da) (w 0x24001800503fe 0x31bc47240158e26 0x27ca00cc95512b2 0x1cdc08d8367014e)) (q (w 0x8c00a81151276 0x4c33b886d0032 0x7fc001800112aa 0x4e00280070012) (w 0xc005c00b001d 0x3e00986a10012 0x45406882291b3d 0x32c3d483630236))))))))) (q (q (q (q (w 0x140ff80090ed2 0x2e0a00ac6a1000e 0x56c0b082db0572 0x7fc3828d371a0e) (w 0x544ac8007000a 0x240018013001e 0x4dc0f2804c8033 0x155408d824f001a)) (q (w 0x1cc0b6807b0032 0x1a84007801512b2 0xc17b80010026 0x2daa006c0070012) (w 0x4ec05680e706a2 0x1382007c0070e0a 0x4e08482010256 0x2bf4007805512b1))) (q (q (w 0x1c0e480090006 0x24ea007c00d0a0a 0x4c4b987131762 0x155419c800f0212) (w 0x4f46d581c90fa2 0x1c17b89550f4e 0x141400180010e3e 0x2a007c009001a)) (q (w 0x1c6d581c900f6 0x2400685050006 0x243a001c00f0d42 0xc48880071586) (w 0x12a005c009012e 0x21c35f8eaf0a5a 0x244c0c1855d0016 0xc4888007002e)))) (w 0x18940028009012e 0x110002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h60 h62 h64 h76 h79 h81 h92 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3608,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,(R u101 Z1890 101),(R u60 Z2649 60)⟩,⟨⟨(R u76 Z184 76),Z4001,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),Z2051,Z2829⟩,⟨⟨(R u76 Z500 76),Z4102,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1364 u28 28) u155 155),(R u76 Z2253 76),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1647 96),(R u79 Z2424 79),Z3246⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u37 Z1913 37),(R u60 Z2665 60)⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1217 96),(R u121 Z2093 121),Z2859⟩,⟨⟨(R u76 Z547 76),(R Z4131 u62 62),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1462 21),(R u101 Z2311 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z921,Z1712,Z2482,Z3304⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z404 u80 80),(R Z4048 u62 62),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1248 57),Z2156,(R u57 Z2914 57)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4149,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,(R u96 Z1527 96),Z2361,(R u57 Z3124 57)⟩,⟨Z943,(R Z1762 u100 100),(R Z2563 u178 178),Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z2795⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1314 u28 28) u154 154),(R (R Z2193 u44 44) u171 171),(R u121 Z2931 121)⟩,⟨(R u14 Z687 14),(R u96 Z1584 96),Z2394,Z3207⟩,⟨Z980,(R Z1814 u100 100),(R Z2616 u179 179),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1028,(R u101 Z1895 101),(R u36 Z2653 36)⟩,⟨⟨Z285,Z4009,Z285,Z285⟩,Z1182,(R Z2058 u100 100),Z2838⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R Z1388 u92 92),Z2276,(R u57 Z2955 57)⟩,⟨Z883,(R u96 (R Z1656 u80 80) 96),(R u79 Z2428 79),Z3258⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z2677⟩,⟨⟨(R u79 Z346 79),Z4033,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1221,(R u121 Z2106 121),(R Z2882 u184 184)⟩,⟨⟨Z554,Z4135,Z554,Z554⟩,(R u85 Z1478 85),(R u101 Z2322 101),(R u57 Z3013 57)⟩,⟨Z925,(R u36 Z1726 36),(R Z2486 u80 80),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u37 Z1972 37),Z2753⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),Z2165,(R u57 Z2918 57)⟩,⟨⟨(R u79 Z656 79),Z4154,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u96 Z1539 96),Z2372,(R u121 Z3138 121)⟩,⟨Z953,(R u36 Z1772 36),Z2580,Z3424⟩⟩,⟨⟨⟨Z147,Z3913,Z147,Z147⟩,(R u21 Z1141 21),(R u36 Z2017 36),Z2801⟩,⟨⟨(R u14 Z465 14),Z4087,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1334,Z2198,(R u121 Z2935 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u96 Z1588 96),(R Z2408 u15 15),Z3211⟩,⟨(R Z985 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2629,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u101 (R Z1904 u69 69) 101),(R u36 Z2657 36)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4018,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1195,(R Z2063 u100 100),Z2842⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4122 u62 62),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1392 u92 92),(R u37 Z2287 37),(R u121 Z2979 121)⟩,⟨Z898,(R u37 (R u1 Z1666 1) 37),Z2439,Z3262⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R Z375 u136 136),Z4039,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1226 96),Z2135,Z2890⟩,⟨⟨Z558,Z4140,Z558,Z558⟩,(R u85 Z1488 85),(R u14 Z2333 14),(R u121 Z3037 121)⟩,⟨Z929,Z1732,Z2511,Z3321⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3872,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R Z2774 u62 62)⟩,⟨⟨(R Z429 u137 137),Z4058,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1282 u81 81),Z2169,(R u57 Z2923 57)⟩,⟨⟨(R u14 Z672 14),Z4160,(R u14 Z672 14),(R u14 Z672 14)⟩,Z1553,(R Z2380 u78 78),Z3193⟩,⟨Z959,Z1782,Z2590,Z3445⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3981,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1154 u151 151),Z2025,Z2811⟩,⟨⟨(R u14 Z477 14),Z4092,(R u14 Z477 14),(R u14 Z477 14)⟩,(R Z1338 u92 92),Z2213,(R u121 Z2939 121)⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1595 79),Z2413,Z3228⟩,⟨Z992,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2641,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),(R u37 Z1908 37),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨(R u79 Z331 79),Z4024,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u96 Z1213 96),(R u57 Z2074 57),Z2852⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4126,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u21 Z1452 21),(R Z2299 u173 173),Z2999⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),Z1957,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z398,Z4043,Z398,Z398⟩,Z1235,(R (R Z2143 u44 44) u170 170),Z2908⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4144,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1500,(R u14 Z2344 14),(R u121 Z3041 121)⟩,⟨(R Z934 u81 81),Z1757,Z2548,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2791⟩,⟨⟨(R u65 Z441 65),(R Z4063 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1310 u28 28) u154 154),Z2185,(R u57 Z2927 57)⟩,⟨⟨(R u14 Z683 14),(R Z4167 u62 62),(R u14 Z683 14),(R u14 Z683 14)⟩,(R (R Z1577 u15 15) u32 32),Z2385,Z3200⟩,⟨Z969,Z1809,Z2594,Z3488⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3990,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1159 85),Z2031,Z2815⟩,⟨⟨(R u76 Z488 76),Z4096,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1355,Z2220,(R u121 Z2943 121)⟩,⟨(R (R u79 Z775 79) u80 80),(R u79 Z1599 79),(R u79 Z2417 79),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1878 37),Z2645,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1021,(R u101 Z1891 101),(R u36 Z2650 36)⟩,⟨⟨(R Z190 u100 100),Z4003,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1170 85),Z2052,Z2830⟩,⟨⟨(R u76 Z501 76),Z4114,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1365 u28 28) u155 155),(R u76 Z2256 76),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2425,Z3247⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R Z1931 u166 166),(R u36 Z2666 36)⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,Z1218,(R u121 Z2096 121),Z2862⟩,⟨⟨(R u76 Z548 76),Z4132,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1467 21),(R u101 Z2316 101),(R u57 Z3010 57)⟩,⟨Z922,(R u36 Z1723 36),(R Z2483 u80 80),(R u96 Z3305 96)⟩⟩,⟨⟨⟨Z87,Z3824,Z87,Z87⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z405 u80 80),Z4049,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1251 57),Z2158,(R u57 Z2915 57)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,(R u96 Z1530 96),Z2366,(R Z3129 u62 62)⟩,⟨Z944,Z1765,(R Z2565 u178 178),Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2009,Z2796⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1319,(R (R Z2194 u44 44) u171 171),(R u121 Z2932 121)⟩,⟨(R u14 Z688 14),(R u96 (R u79 Z1585 79) 96),Z2399,Z3208⟩,⟨Z981,(R u36 Z1819 36),(R Z2618 u179 179),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1031,(R u101 Z1896 101),Z2654⟩,⟨⟨Z289,(R Z4013 u62 62),Z289,Z289⟩,Z1188,(R Z2059 u100 100),Z2839⟩,⟨⟨Z528,Z4118,Z528,Z528⟩,(R Z1389 u92 92),(R u37 Z2278 37),(R u57 Z2956 57)⟩,⟨Z894,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2429,Z3259⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 Z1935 101),Z2680⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1222 96),Z2112,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u79 Z555 79),Z4136,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1481 85),Z2325,(R u57 Z3014 57)⟩,⟨Z926,(R u36 Z1727 36),(R Z2487 u80 80),Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u37 Z1974 37),Z2765⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),Z2166,(R u57 Z2919 57)⟩,⟨⟨(R u79 Z657 79),Z4155,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u96 Z1541 96),(R Z2377 u78 78),(R u121 Z3143 121)⟩,⟨Z954,(R u36 Z1773 36),Z2586,Z3425⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3914,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1142 21),Z2019,Z2802⟩,⟨⟨(R u14 Z466 14),Z4088,(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1335 u92 92),Z2201,(R u121 Z2936 121)⟩,⟨(R (R u14 Z696 14) u142 142),(R u96 (R u79 Z1589 79) 96),Z2409,Z3225⟩,⟨(R Z988 u81 81),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2630,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,Z1905,(R u60 Z2658 60)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4020,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1201,Z2064,Z2849⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4123,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1393,(R u37 Z2290 37),(R u121 Z2980 121)⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),Z2444,Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1939 101),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨(R Z376 u136 136),Z4040,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1227,(R (R Z2138 u44 44) u170 170),Z2903⟩,⟨⟨(R u76 Z600 76),Z4141,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u85 Z1490 85),(R u14 Z2336 14),(R u121 Z3038 121)⟩,⟨(R Z930 u81 81),Z1737,(R u121 Z2516 121),Z3322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3898,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R Z2777 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2170,(R u57 Z2924 57)⟩,⟨⟨(R u14 Z674 14),Z4161,(R u14 Z674 14),(R u14 Z674 14)⟩,Z1566,(R Z2381 u78 78),Z3197⟩,⟨Z962,Z1785,Z2591,Z3446⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3983,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),(R u36 Z2028 36),Z2812⟩,⟨⟨(R u14 Z478 14),Z4093,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1339,Z2217,(R u121 Z2940 121)⟩,⟨(R (R u79 Z772 79) u80 80),(R u79 Z1596 79),Z2414,Z3231⟩,⟨Z995,(R u37 Z1873 37),Z2642,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u60 Z2662 60)⟩,⟨⟨Z332,Z4025,Z332,Z332⟩,Z1214,(R u57 Z2076 57),Z2855⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4127,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u21 Z1456 21),(R u101 Z2304 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3298⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),Z1958,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z400 u80 80),Z4044,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1239 57),Z2147,Z2909⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z4146 u62 62),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,(R u14 Z1506 14),(R u14 Z2347 14),Z3105⟩,⟨Z936,Z1758,Z2551,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2792⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u154 154),Z2188,(R u57 Z2928 57)⟩,⟨(R u14 Z684 14),(R u96 Z1580 96),Z2387,Z3204⟩,⟨Z970,Z1810,Z2610,Z3489⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3995,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1166 85),Z2045,Z2823⟩,⟨⟨(R u76 Z489 76),(R Z4099 u62 62),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1358,Z2221,(R u121 Z2944 121)⟩,⟨(R u79 Z776 79),(R u96 Z1634 96),(R u79 Z2418 79),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1885 37),Z2646,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1022,(R u101 Z1892 101),Z2651⟩,⟨⟨Z247,Z4005,Z247,Z247⟩,(R u85 Z1171 85),Z2053,Z2832⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,(R (R Z1366 u28 28) u155 155),(R u76 Z2262 76),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 (R Z1654 u92 92) 96),(R u79 Z2426 79),Z3252⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u60 (R u36 Z2667 36) 60)⟩,⟨⟨(R u79 Z343 79),Z4030,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1219 96),(R u121 Z2100 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u79 Z550 79),Z4133,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1470 u157 157),(R u101 Z2317 101),(R u57 Z3011 57)⟩,⟨Z923,(R u36 Z1724 36),(R Z2484 u80 80),(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1256,Z2161,(R u57 Z2916 57)⟩,⟨⟨(R u14 Z624 14),(R Z4152 u62 62),(R u14 Z624 14),(R u14 Z624 14)⟩,Z1533,Z2367,(R u121 Z3132 121)⟩,⟨Z945,(R u36 Z1770 36),(R Z2567 u178 178),Z3385⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,(R u21 Z1133 21),Z2011,Z2797⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,Z1322,(R (R Z2195 u44 44) u171 171),(R u121 Z2933 121)⟩,⟨(R u14 Z690 14),(R u96 Z1586 96),(R Z2404 u15 15),Z3209⟩,⟨Z982,(R u36 Z1822 36),(R Z2619 u179 179),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,(R u101 Z1898 101),(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4015,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1189,(R Z2060 u100 100),Z2840⟩,⟨⟨Z532,Z4119,Z532,Z532⟩,(R Z1390 u92 92),(R u37 Z2281 37),(R u121 Z2977 121)⟩,⟨Z896,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2435,Z3260⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3769,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2686⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R u96 Z1223 96),Z2117,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u79 Z556 79),Z4137,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1482 85),Z2329,(R u57 Z3015 57)⟩,⟨Z927,(R u36 Z1728 36),Z2488,Z3318⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3870,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1105 85),(R Z1983 u167 167),Z2766⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),Z2167,(R u57 Z2921 57)⟩,⟨⟨(R u79 Z660 79),(R Z4158 u62 62),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1544,(R Z2378 u78 78),(R u121 Z3144 121)⟩,⟨Z956,(R u36 Z1774 36),Z2588,Z3427⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z3916 u62 62),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1143 21),(R u36 Z2022 36),Z2803⟩,⟨⟨Z469,Z4089,Z469,Z469⟩,(R Z1336 u92 92),Z2202,(R u121 Z2937 121)⟩,⟨(R u79 Z768 79),(R u79 Z1591 79),Z2411,Z3226⟩,⟨Z989,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2632,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1039 u92 92),(R u37 Z1906 37),(R u36 Z2659 36)⟩,⟨⟨Z300,Z4021,Z300,Z300⟩,(R Z1203 u32 32),(R u57 Z2067 57),Z2850⟩,⟨⟨(R u76 Z541 76),Z4124,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1447,(R u37 Z2291 37),(R u121 Z2981 121)⟩,⟨Z901,(R u37 (R u1 Z1677 1) 37),Z2450,Z3292⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u101 Z1940 101),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R Z378 u136 136),Z4041,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u96 Z1228 96),(R (R Z2140 u44 44) u170 170),Z2906⟩,⟨⟨(R u76 Z606 76),Z4142,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u85 Z1493 85),Z2340,(R u121 Z3039 121)⟩,⟨(R Z932 u81 81),Z1755,(R Z2537 u81 81),Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3900,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R Z2778 u62 62)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,Z2181,(R u57 Z2925 57)⟩,⟨⟨(R u14 Z677 14),(R Z4163 u62 62),(R u14 Z677 14),(R u14 Z677 14)⟩,Z1571,Z2382,Z3198⟩,⟨Z967,Z1791,Z2592,Z3470⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3985,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1157 85),(R u36 Z2029 36),Z2813⟩,⟨⟨Z479,Z4094,Z479,Z479⟩,(R Z1340 u92 92),Z2218,(R u121 Z2941 121)⟩,⟨(R (R u79 Z773 79) u80 80),Z1597,(R u79 Z2415 79),(R (R Z3232 u64 64) u191 191)⟩,⟨Z1001,(R u37 Z1874 37),Z2643,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3666,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u36 Z2663 36)⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,Z1215,(R u57 Z2080 57),Z2856⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4128,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u21 Z1458 21),(R u101 Z2307 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z401 u80 80),Z4045,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1242 57),Z2152,Z2910⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4147,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R u14 Z1517 14),Z2356,(R u57 Z3117 57)⟩,⟨Z941,(R Z1760 u100 100),Z2560,Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u101 Z1998 101),Z2793⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1312 u28 28) u154 154),(R (R Z2191 u44 44) u171 171),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u14 Z685 14),(R u96 (R u79 Z1582 79) 96),Z2388,Z3205⟩,⟨Z971,Z1811,Z2613,Z3491⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,(R u85 Z1167 85),Z2046,Z2824⟩,⟨⟨Z495,(R Z4100 u62 62),Z495,Z495⟩,(R (R Z1362 u28 28) u155 155),Z2222,(R u121 Z2945 121)⟩,⟨(R u14 Z792 14),(R u96 Z1636 96),Z2420,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2647,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3612,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u101 Z1894 101),(R u60 Z2652 60)⟩,⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1180,Z2057,Z2837⟩,⟨⟨(R Z510 u78 78),Z4116,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1381,(R (R Z2270 u100 100) u124 124),(R u57 Z2954 57)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u79 Z2427 79),Z3257⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z2674⟩,⟨⟨(R u79 Z344 79),(R Z4032 u62 62),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,(R u121 Z2102 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u79 Z551 79),Z4134,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1475 85),(R u101 Z2320 101),(R u57 Z3012 57)⟩,⟨Z924,(R u36 Z1725 36),(R Z2485 u80 80),(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1086 21),(R u37 Z1971 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),Z2164,(R u57 Z2917 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4153,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u96 Z1537 96),Z2369,(R u121 Z3137 121)⟩,⟨Z946,(R u36 Z1771 36),Z2574,Z3412⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R u21 Z1140 21),(R u36 Z2016 36),Z2798⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,Z1331,Z2197,(R u121 Z2934 121)⟩,⟨(R (R u14 Z692 14) u142 142),(R u96 (R u79 Z1587 79) 96),(R Z2406 u15 15),Z3210⟩,⟨(R Z983 u81 81),(R u36 Z1831 36),Z2627,Z3503⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1036 u92 92),(R u101 Z1901 101),(R u60 Z2656 60)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4017,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1194,(R Z2062 u100 100),Z2841⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4120,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1391 u92 92),(R u37 Z2284 37),(R u121 Z2978 121)⟩,⟨Z897,Z1659,Z2437,Z3261⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z370,Z4037,Z370,Z370⟩,(R u96 Z1225 96),Z2124,Z2889⟩,⟨⟨(R u79 Z557 79),(R Z4139 u62 62),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1487 85),Z2330,(R u121 Z3036 121)⟩,⟨Z928,Z1729,(R u57 Z2490 57),Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3871,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z2769⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),Z2168,(R u57 Z2922 57)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4159 u62 62),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R Z1551 u78 78),(R Z2379 u78 78),(R u121 Z3150 121)⟩,⟨Z957,(R u36 Z1775 36),Z2589,Z3430⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3917,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1144 21),(R u36 Z2023 36),Z2806⟩,⟨⟨(R u14 Z476 14),Z4090,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1337 u92 92),Z2203,(R u121 Z2938 121)⟩,⟨(R u79 Z769 79),Z1592,(R u79 Z2412 79),Z3227⟩,⟨Z990,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2639,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u92 92),(R u37 Z1907 37),Z2660⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4023,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1206 u32 32),(R u57 Z2070 57),Z2851⟩,⟨⟨(R u76 Z542 76),Z4125,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1449 21),(R u37 Z2296 37),(R u121 Z2982 121)⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3293⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z2700⟩,⟨⟨Z385,Z4042,Z385,Z385⟩,Z1231,(R (R Z2141 u44 44) u170 170),Z2907⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4143,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1496,(R u14 Z2342 14),(R u121 Z3040 121)⟩,⟨(R Z933 u81 81),Z1756,Z2541,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u101 Z1995 101),Z2790⟩,⟨⟨(R u65 Z440 65),Z4061,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1309 u28 28) u154 154),Z2183,(R u57 Z2926 57)⟩,⟨⟨(R u14 Z681 14),Z4164,(R u14 Z681 14),(R u14 Z681 14)⟩,(R (R Z1574 u15 15) u32 32),Z2383,Z3199⟩,⟨Z968,Z1808,Z2593,Z3471⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3989,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1158 85),(R u36 Z2030 36),Z2814⟩,⟨⟨(R Z483 u12 12),Z4095,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1341,Z2219,(R u121 Z2942 121)⟩,⟨(R (R u79 Z774 79) u80 80),(R u79 Z1598 79),Z2416,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1875 37),Z2644,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z35,Z35⟩,(R u21 Z1048 21),(R u37 Z1912 37),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨(R u79 Z334 79),Z4027,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1216 96),Z2086,Z2858⟩,⟨⟨(R u76 Z546 76),Z4129,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1461 21),(R u101 Z2310 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2463,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z403 u80 80),Z4046,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1245 57),Z2154,Z2911⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4148,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,(R (R Z1522 u32 32) u62 62),Z2358,(R u57 Z3118 57)⟩,⟨Z942,(R Z1761 u100 100),(R Z2562 u178 178),Z3353⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u101 Z1999 101),Z2794⟩,⟨⟨(R u65 Z447 65),Z4082,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1313 u154 154),(R (R Z2192 u44 44) u171 171),(R u121 Z2930 121)⟩,⟨(R u14 Z686 14),(R u96 Z1583 96),Z2390,Z3206⟩,⟨Z972,(R Z1813 u100 100),(R Z2615 u179 179),Z3495⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3999,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),Z2047,Z2826⟩,⟨⟨(R u76 Z499 76),Z4101,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1363 u28 28) u155 155),Z2250,Z2946⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R u96 Z1641 96),(R u79 Z2421 79),Z3245⟩,⟨Z1016,(R u101 Z1889 101),Z2648,Z3602⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
