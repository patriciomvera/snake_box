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
private def s1865165 : Store4 := (node (node (node (node (node (lf 57349) (lf 135804653068487) (lf 3227973) (lf 57349)) (node (lf 122058542629006) (lf 53332488618016) (lf 122058542629006) (lf 122058542629006)) (node (lf 16376103093) (lf 13503584177088541343790) (lf 16376103093) (lf 16376103093)) (node (lf 14631420108) (lf 1702429936633724986) (lf 14631420108) (lf 14631420108))) (node (node (lf 2751537159) (lf 8255168603) (lf 3309933) (lf 2751537159)) (node (lf 56627600613383) (lf 134156258156740) (lf 56627600613383) (lf 56627600613383)) (node (lf 8254890043) (lf 958563) (lf 8254890043) (lf 8254890043)) (node (lf 7449731143) (lf 572024230268092478) (lf 7449731143) (lf 7449731143))) (node (node (lf 3556941843) (lf 123709890928845) (lf 1736788) (lf 3556941843)) (node (lf 3288702989) (lf 860263) (lf 3288702989) (lf 3288702989)) (node (lf 17181425840) (lf 2056403) (lf 17181425840) (lf 17181425840)) (node (lf 62128917192781) (lf 3162371) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14429905047) (lf 123710025162959) (lf 125356405981236) (lf 14429905047)) (node (lf 62125695672361) (lf 62129722662989) (lf 62125695672361) (lf 62125695672361)) (node (lf 6912860231) (lf 8523800679) (lf 6912860231) (lf 6912860231)) (node (lf 522468140014780484) (lf 3195173) (lf 522468140014780484) (lf 522468140014780484)))) (node (node (node (lf 1409359877) (lf 9076770979996205891734) (lf 3195211) (lf 1409359877)) (node (lf 29140078370853) (lf 1153045214430691536) (lf 29140078370853) (lf 29140078370853)) (node (lf 30239992635415) (lf 139654084813006) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315497029) (lf 1153058959936815324) (lf 7315497029) (lf 7315497029))) (node (node (lf 11342585993) (lf 14967087323) (lf 3309935) (lf 11342585993)) (node (lf 10847144912193109417990) (lf 4353927054535982596134) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4094124085) (lf 974931) (lf 4094124085) (lf 4094124085)) (node (lf 4058707078566841466894) (lf 9445881521099733975230) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 5704425477) (lf 1826911) (lf 1884262) (lf 5704425477)) (node (lf 7315234853) (lf 7047258153) (lf 7315234853) (lf 7315234853)) (node (lf 6778626117) (lf 958517) (lf 6778626117) (lf 6778626117)) (node (lf 1728595) (lf 3252619) (lf 1728595) (lf 1728595))) (node (node (lf 14496743572) (lf 140202699612375) (lf 123157516910646) (lf 14496743572)) (node (lf 3691421747) (lf 16175177957) (lf 3691421747) (lf 3691421747)) (node (lf 12027736550504854511622) (lf 7986798647) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003002018649834406084) (lf 3211559) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 4630814725) (lf 14564384981) (lf 3342667) (lf 4630814725)) (node (lf 55528894341157) (lf 55531981545509) (lf 55528894341157) (lf 55528894341157)) (node (lf 531458844581576726) (lf 508967238281003056) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15906513101) (lf 1153055660864929980) (lf 15906513101) (lf 15906513101))) (node (node (lf 1187857) (lf 6241869909) (lf 3277179) (lf 1187857)) (node (lf 468400752277372936) (lf 130857454854342) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 69823216705591) (lf 1007667) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040714439) (lf 17249067249) (lf 16040714439) (lf 16040714439))) (node (node (lf 14228553877) (lf 69825498701911) (lf 100066832859176) (lf 14228553877)) (node (lf 7449485359) (lf 7584161833) (lf 7449485359) (lf 7449485359)) (node (lf 55531042021381) (lf 2007269) (lf 55531042021381) (lf 55531042021381)) (node (lf 6107619411) (lf 3350935) (lf 6107619411) (lf 6107619411))) (node (node (lf 2214813717) (lf 17114587351) (lf 139650191573046) (lf 2214813717)) (node (lf 3691405331) (lf 1957999) (lf 3691405331) (lf 3691405331)) (node (lf 5436399685) (lf 17114783927) (lf 5436399685) (lf 5436399685)) (node (lf 1761367) (lf 3162411) (lf 1761367) (lf 1761367)))) (node (node (node (lf 2617434119) (lf 1794139) (lf 3309923) (lf 2617434119)) (node (lf 30239724216359) (lf 4280131071041755185188) (lf 30239724216359) (lf 30239724216359)) (node (lf 16510337207) (lf 132507192107241) (lf 16510337207) (lf 16510337207)) (node (lf 5436465223) (lf 69826438225983) (lf 5436465223) (lf 5436465223))) (node (node (lf 1543675923) (lf 6241820749) (lf 139647641436176) (lf 1543675923)) (node (lf 385069) (lf 62129454243941) (lf 385069) (lf 385069)) (node (lf 17114325175) (lf 4501537042519412064306) (lf 17114325175) (lf 17114325175)) (node (lf 6510223439) (lf 17248952545) (lf 6510223439) (lf 6510223439))) (node (node (lf 1252030384766599174) (lf 12913288357932669026382) (lf 131952670539816) (lf 1252030384766599174)) (node (lf 1450033) (lf 132506789404841) (lf 1450033) (lf 1450033)) (node (lf 15302492357) (lf 16443416757) (lf 15302492357) (lf 15302492357)) (node (lf 14698602707) (lf 3244315) (lf 14698602707) (lf 14698602707))) (node (node (lf 6241624085) (lf 53332555735073) (lf 139653278580836) (lf 6241624085)) (node (lf 522450545680990244) (lf 69826572574799) (lf 522450545680990244) (lf 522450545680990244)) (node (lf 57179973926920) (lf 2056315) (lf 57179973926920) (lf 57179973926920)) (node (lf 423386199232135190) (lf 3309867) (lf 423386199232135190) (lf 423386199232135190))))) (node (node (node (node (lf 155653) (lf 9076798002144061571270) (lf 3211591) (lf 155653)) (node (lf 122058542596238) (lf 1153045214564942040) (lf 122058542596238) (lf 122058542596238)) (node (lf 134153036538004) (lf 13503584176538181550126) (lf 134153036538004) (lf 134153036538004)) (node (lf 1679437) (lf 2089211) (lf 1679437) (lf 1679437))) (node (node (lf 2751537157) (lf 6376087579) (lf 3211631) (lf 2751537157)) (node (lf 56628540203047) (lf 1892455) (lf 56628540203047) (lf 56628540203047)) (node (lf 8254906427) (lf 958547) (lf 8254906427) (lf 8254906427)) (node (lf 5302181903) (lf 572022031244836926) (lf 5302181903) (lf 5302181903))) (node (node (lf 5704425491) (lf 15101305045) (lf 1753174) (lf 5704425491)) (node (lf 7315267629) (lf 7584161893) (lf 7315267629) (lf 7315267629)) (node (lf 17181409456) (lf 137455464251602) (lf 17181409456) (lf 17181409456)) (node (lf 7584096337) (lf 3187075) (lf 7584096337) (lf 7584096337))) (node (node (lf 14429905047) (lf 15101321431) (lf 126455917625396) (lf 14429905047)) (node (lf 11879653521) (lf 62129722662957) (lf 11879653521) (lf 11879653521)) (node (lf 6912925767) (lf 8523800663) (lf 6912925767) (lf 6912925767)) (node (lf 522468140014780436) (lf 3227941) (lf 522468140014780436) (lf 522468140014780436)))) (node (node (node (lf 4630585349) (lf 9076798002144061472918) (lf 3244363) (lf 4630585349)) (node (lf 55528357437477) (lf 6913040483) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638307581975) (lf 1974385) (lf 34638307581975) (lf 34638307581975)) (node (lf 7315628109) (lf 1153058959936815292) (lf 7315628109) (lf 7315628109))) (node (node (lf 1671309) (lf 1810525) (lf 3252619) (lf 1671309)) (node (lf 1384489) (lf 4353900032388126785574) (lf 1384489) (lf 1384489)) (node (lf 4094074925) (lf 974899) (lf 4094074925) (lf 4094074925)) (node (lf 14027448519) (lf 9445881521099197104318) (lf 14027448519) (lf 14027448519))) (node (node (lf 5704687637) (lf 53332690034775) (lf 1966192) (lf 5704687637)) (node (lf 7315365933) (lf 7047258153) (lf 7315365933) (lf 7315365933)) (node (lf 6778691653) (lf 7852564565) (lf 6778691653) (lf 6778691653)) (node (lf 5839167571) (lf 3260675) (lf 5839167571) (lf 5839167571))) (node (node (lf 14496743560) (lf 14967070935) (lf 125356540198966) (lf 14496743560)) (node (lf 3959857203) (lf 16175177933) (lf 3959857203) (lf 3959857203)) (node (lf 127008023109831) (lf 7986667575) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003002018649834406036) (lf 3227943) (lf 9003002018649834406036) (lf 9003002018649834406036)))) (node (node (node (lf 1543577607) (lf 15101272279) (lf 3211615) (lf 1543577607)) (node (lf 55528894275589) (lf 4280131071041755430980) (lf 55528894275589) (lf 55528894275589)) (node (lf 531454995955236886) (lf 4169459615997977296944) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14832738501) (lf 2089087) (lf 14832738501) (lf 14832738501))) (node (node (lf 26940249612297) (lf 53332555767885) (lf 3309947) (lf 26940249612297)) (node (lf 468400752277356552) (lf 135255501365446) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 69823216672815) (lf 811091) (lf 69823216672815) (lf 69823216672815)) (node (lf 13893165199) (lf 17249067233) (lf 13893165199) (lf 13893165199))) (node (node (lf 1237015) (lf 69825498701903) (lf 117659019165736) (lf 1237015)) (node (lf 4228243495) (lf 860201) (lf 4228243495) (lf 4228243495)) (node (lf 11953940565911115702276) (lf 2007253) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 5839151123) (lf 3211529) (lf 5839151123) (lf 5839151123))) (node (node (lf 6241624091) (lf 17114587343) (lf 139652204838996) (lf 6241624091)) (node (lf 1482805) (lf 69826572574823) (lf 1482805) (lf 1482805)) (node (lf 4765294601) (lf 16577781975) (lf 4765294601) (lf 4765294601)) (node (lf 47834326425623) (lf 3195179) (lf 47834326425623) (lf 47834326425623)))) (node (node (node (lf 4764917767) (lf 6376104027) (lf 3342691) (lf 4764917767)) (node (lf 56628003282983) (lf 1099008067021611204) (lf 56628003282983) (lf 56628003282983)) (node (lf 16510279830) (lf 132507192107217) (lf 16510279830) (lf 16510279830)) (node (lf 6376005711) (lf 572024230805094494) (lf 6376005711) (lf 6376005711))) (node (node (lf 3422724115) (lf 123709890978005) (lf 1376296) (lf 3422724115)) (node (lf 163831125229612) (lf 7047274597) (lf 163831125229612) (lf 163831125229612)) (node (lf 2089151) (lf 2056437) (lf 2089151) (lf 2089151)) (node (lf 7583965263) (lf 2105585) (lf 7583965263) (lf 7583965263))) (node (node (lf 1252047976952643590) (lf 12913288357382577635406) (lf 139649252048936) (lf 1252047976952643590)) (node (lf 26941189333009) (lf 132506789388457) (lf 26941189333009) (lf 26941189333009)) (node (lf 15302557893) (lf 1040503) (lf 15302557893) (lf 15302557893)) (node (lf 1744981) (lf 3211553) (lf 1744981) (lf 1744981))) (node (node (lf 414364153214615564) (lf 53332622934096) (lf 139653412798566) (lf 414364153214615564)) (node (lf 522450545680990228) (lf 69826572574767) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 57179973910536) (lf 8523833435) (lf 57179973910536) (lf 57179973910536)) (node (lf 531476438915366934) (lf 3277119) (lf 531476438915366934) (lf 531476438915366934))))) (node (node (node (node (lf 155655) (lf 8191327264458147414166) (lf 3227975) (lf 155655)) (node (lf 6509830161) (lf 1153045214564942032) (lf 6509830161) (lf 6509830161)) (node (lf 16376045716) (lf 140203907735783) (lf 16376045716) (lf 16376045716)) (node (lf 6241787981) (lf 2056411) (lf 6241787981) (lf 6241787981))) (node (node (lf 2751602697) (lf 8255135771) (lf 3244399) (lf 2751602697)) (node (lf 56628540137479) (lf 56631493189671) (lf 56628540137479) (lf 56628540137479)) (node (lf 8254873627) (lf 958515) (lf 8254873627) (lf 8254873627)) (node (lf 7449862223) (lf 9445881521099734106334) (lf 7449862223) (lf 7449862223))) (node (node (lf 46732801122323) (lf 15101305037) (lf 1835104) (lf 46732801122323)) (node (lf 4094009381) (lf 7584161893) (lf 4094009381) (lf 4094009381)) (node (lf 1613893) (lf 958565) (lf 1613893) (lf 1613893)) (node (lf 6510223377) (lf 3195139) (lf 6510223377) (lf 6510223377))) (node (node (lf 10067542152) (lf 15101321423) (lf 131953475846196) (lf 10067542152)) (node (lf 16174686377) (lf 1639371844329504812) (lf 16174686377) (lf 16174686377)) (node (lf 5839052807) (lf 8523800631) (lf 5839052807) (lf 5839052807)) (node (lf 522464291522641940) (lf 3309861) (lf 522464291522641940) (lf 522464291522641940)))) (node (node (node (lf 2483200005) (lf 9076798001593970114710) (lf 3260747) (lf 2483200005)) (node (lf 29139809902597) (lf 194620404039779) (lf 29139809902597) (lf 29139809902597)) (node (lf 279253416822489110) (lf 62129856946257) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14027432133) (lf 1153058959936684220) (lf 14027432133) (lf 14027432133))) (node (node (lf 1216014783430647814) (lf 53332555817045) (lf 3187075) (lf 1216014783430647814)) (node (lf 468400752277372964) (lf 4353927054535982366758) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 1548469) (lf 1007715) (lf 1548469) (lf 1548469)) (node (lf 16040730831) (lf 9445881518900173848766) (lf 16040730831) (lf 16040730831))) (node (node (lf 46732801122309) (lf 69825498701915) (lf 2080894) (lf 46732801122309)) (node (lf 3288719399) (lf 925801) (lf 3288719399) (lf 3288719399)) (node (lf 5704818693) (lf 7852564533) (lf 5704818693) (lf 5704818693)) (node (lf 6107603027) (lf 3293443) (lf 6107603027) (lf 6107603027))) (node (node (lf 1270064576834265106) (lf 17114587355) (lf 126456051843126) (lf 1270064576834265106)) (node (lf 3557187603) (lf 15906676941) (lf 3557187603) (lf 3557187603)) (node (lf 14362984647) (lf 17114783975) (lf 14362984647) (lf 14362984647)) (node (lf 9002984002601856041108) (lf 3309863) (lf 9002984002601856041108) (lf 9002984002601856041108)))) (node (node (node (lf 2617319431) (lf 15101272277) (lf 3318163) (lf 2617319431)) (node (lf 10773348923201055662084) (lf 4280131071041755430948) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 531458844581478422) (lf 508967238012370992) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 15906480325) (lf 69827243663455) (lf 15906480325) (lf 15906480325))) (node (node (lf 2951695233922430500872) (lf 6510321749) (lf 3342715) (lf 2951695233922430500872)) (node (lf 11812544648) (lf 135255904018630) (lf 11812544648) (lf 11812544648)) (node (lf 1432213954964701230) (lf 811059) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 16040845519) (lf 2105599) (lf 16040845519) (lf 16040845519))) (node (node (lf 47832446984211) (lf 69825364451415) (lf 125355600674856) (lf 47832446984211)) (node (lf 7449468967) (lf 132506789404901) (lf 7449468967) (lf 7449468967)) (node (lf 125908377247941) (lf 2007221) (lf 125908377247941) (lf 125908377247941)) (node (lf 14430150867) (lf 3244303) (lf 14430150867) (lf 14430150867))) (node (node (lf 6241394709) (lf 1843297) (lf 139653010145376) (lf 6241394709)) (node (lf 33538661720085) (lf 62129856897103) (lf 33538661720085) (lf 33538661720085)) (node (lf 57179973926980) (lf 16577781943) (lf 57179973926980) (lf 57179973926980)) (node (lf 52232641372183) (lf 3244331) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 4765048839) (lf 8255152219) (lf 3178861) (lf 4765048839)) (node (lf 30239321546759) (lf 134156258181349) (lf 30239321546759) (lf 30239321546759)) (node (lf 135252682399894) (lf 9445818464107210014896) (lf 135252682399894) (lf 135252682399894)) (node (lf 7449747535) (lf 572024230805094462) (lf 7449747535) (lf 7449747535))) (node (node (lf 3025491222364862709779) (lf 15101305051) (lf 1474612) (lf 3025491222364862709779)) (node (lf 3288703013) (lf 7047274597) (lf 3288703013) (lf 3288703013)) (node (lf 17181425852) (lf 2056439) (lf 17181425852) (lf 17181425852)) (node (lf 62128917192783) (lf 2105569) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 1499287) (lf 123710025195735) (lf 100067638165556) (lf 1499287)) (node (lf 62125695688745) (lf 131957033566376) (lf 62125695688745) (lf 62125695688745)) (node (lf 1630279) (lf 974951) (lf 1630279) (lf 1630279)) (node (lf 51132995624981) (lf 3244321) (lf 51132995624981) (lf 51132995624981))) (node (node (lf 122056126677134) (lf 53332622934048) (lf 139654083887216) (lf 122056126677134)) (node (lf 522446697188851732) (lf 69826438291535) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 181425459019852) (lf 8523833403) (lf 181425459019852) (lf 181425459019852)) (node (lf 531472590289027094) (lf 3350935) (lf 531472590289027094) (lf 531472590289027094))))) (node (node (node (node (lf 141838207991812) (lf 9076798002144061571222) (lf 3162443) (lf 141838207991812)) (node (lf 158336117121040) (lf 1153045214564909264) (lf 158336117121040) (lf 158336117121040)) (node (lf 1499191) (lf 140203907735759) (lf 1499191) (lf 1499191)) (node (lf 6241755205) (lf 15906611389) (lf 6241755205) (lf 6241755205))) (node (node (lf 9740061023700435124228) (lf 4501428942933745877018) (lf 3285391) (lf 9740061023700435124228)) (node (lf 10847144907794660253702) (lf 4353927054535982596166) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1548349) (lf 1007735) (lf 1548349) (lf 1548349)) (node (lf 7449731087) (lf 9445881521099734106302) (lf 7449731087) (lf 7449731087))) (node (node (lf 3556941829) (lf 14832804045) (lf 1867876) (lf 3556941829)) (node (lf 3020201997) (lf 860261) (lf 3020201997) (lf 3020201997)) (node (lf 5704884293) (lf 958549) (lf 5704884293) (lf 5704884293)) (node (lf 132505178579089) (lf 3227907) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 118757323341960) (lf 17114603743) (lf 139650057355316) (lf 118757323341960)) (node (lf 16174686353) (lf 1639370194458083372) (lf 16174686353) (lf 16174686353)) (node (lf 56630687883271) (lf 7986798679) (lf 56630687883271) (lf 56630687883271)) (node (lf 522468140014665748) (lf 3326245) (lf 522468140014665748) (lf 522468140014665748)))) (node (node (node (lf 4630683653) (lf 123709622509781) (lf 3293515) (lf 4630683653)) (node (lf 55528894308389) (lf 1876069) (lf 55528894308389) (lf 55528894308389)) (node (lf 531458844581576742) (lf 508967238281003088) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832771277) (lf 1153058959399813308) (lf 14832771277) (lf 14832771277))) (node (node (lf 13892722831) (lf 6510321755) (lf 3219847) (lf 13892722831)) (node (lf 468396903785332744) (lf 135255904026855) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 1564735) (lf 1007699) (lf 1564735) (lf 1564735)) (node (lf 14966972615) (lf 9408965512754617893054) (lf 14966972615) (lf 14966972615))) (node (node (lf 14295670933) (lf 53332690001999) (lf 98967321215016) (lf 14295670933)) (node (lf 4228259887) (lf 7584161833) (lf 4228259887) (lf 4228259887)) (node (lf 6778560517) (lf 7852433461) (lf 6778560517) (lf 6778560517)) (node (lf 5704933395) (lf 3326211) (lf 5704933395) (lf 5704933395))) (node (node (lf 1786011) (lf 14967038159) (lf 131953610063926) (lf 1786011)) (node (lf 3959873587) (lf 131957302001868) (lf 3959873587) (lf 3959873587)) (node (lf 15436726471) (lf 17114783959) (lf 15436726471) (lf 15436726471)) (node (lf 9003002017000365523092) (lf 3326247) (lf 9003002017000365523092) (lf 9003002017000365523092)))) (node (node (node (lf 4764803079) (lf 123159866687700) (lf 3228003) (lf 4764803079)) (node (lf 10773348927599370608644) (lf 4280113054993776934948) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12752183446) (lf 508966138500743216) (lf 12752183446) (lf 12752183446)) (node (lf 1695823) (lf 69827243532351) (lf 1695823) (lf 1695823))) (node (node (lf 936845489248256140) (lf 6510321741) (lf 1179664) (lf 936845489248256140)) (node (lf 15570698409) (lf 1908841) (lf 15570698409) (lf 15570698409)) (node (lf 1564855) (lf 679987) (lf 1564855) (lf 1564855)) (node (lf 1712209) (lf 17249067249) (lf 1712209) (lf 1712209))) (node (node (lf 47832446984199) (lf 69825364418639) (lf 126455112319016) (lf 47832446984199)) (node (lf 7449600047) (lf 128108608659625) (lf 7449600047) (lf 7449600047)) (node (lf 14228750533) (lf 16443547861) (lf 14228750533) (lf 14228750533)) (node (lf 14698586323) (lf 3277079) (lf 14698586323) (lf 14698586323))) (node (node (lf 6241624097) (lf 53332689952801) (lf 131956697071716) (lf 6241624097)) (node (lf 270245118056103956) (lf 62129856897071) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 57179302821896) (lf 16577650871) (lf 57179302821896) (lf 57179302821896)) (node (lf 531476438915366982) (lf 3260715) (lf 531476438915366982) (lf 531476438915366982)))) (node (node (node (lf 1122313) (lf 6376087635) (lf 3244397) (lf 1122313)) (node (lf 56628540153895) (lf 134155989721284) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228358203) (lf 9445818463007429755056) (lf 4228358203) (lf 4228358203)) (node (lf 6375989319) (lf 572024230804963390) (lf 6375989319) (lf 6375989319))) (node (node (lf 1220629) (lf 14832853205) (lf 1490998) (lf 1220629)) (node (lf 4094042157) (lf 7584161895) (lf 4094042157) (lf 4094042157)) (node (lf 140750240579760) (lf 2023635) (lf 140750240579760) (lf 140750240579760)) (node (lf 6510223437) (lf 17248952545) (lf 6510223437) (lf 6510223437))) (node (node (lf 1761431) (lf 15101321435) (lf 123157382692916) (lf 1761431)) (node (lf 26941055115281) (lf 1941613) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839118407) (lf 974935) (lf 5839118407) (lf 5839118407)) (node (lf 51132995510293) (lf 3178789) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 122058542629014) (lf 53332622835744) (lf 122058542629014) (lf 122058542629014)) (node (lf 522450545680875540) (lf 13503521126143398363182) (lf 522450545680875540) (lf 522450545680875540)) (node (lf 1794255) (lf 8255135803) (lf 1794255) (lf 1794255)) (node (lf 531476438915268630) (lf 3178821) (lf 531476438915268630) (lf 531476438915268630))))))
set_option maxRecDepth 65536 in
private def p1865165 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ea23fc16303ed 0xcbc1cf44818396 0xca40fc44838652 0xcec1c741f983fe) (w 0x58c0fc41ff8722 0x4cc04c810e8653 0xf7c1fa80950176 0xf041e383c30792)) (q (w 0x60219dc365000e 0x7ea12fc26504be 0xe22132c32b066e 0x81a1c7c3530706) (w 0x82a1c8c05f06de 0xe32102c205067e 0x1022105c383076a 0xd54105433f885e))) (q (q (w 0xafc18a4485825a 0x121e1998296857f 0x1b214dc2e90535 0x3f2036c225024a) (w 0xcbc1cd412581d2 0x79a244c1f7044b 0xe0c1c541e7868e 0x4961a481248917)) (q (w 0x3de07f832501ed 0x11ca07fc2e903fd 0xe7a192c467009e 0x1054207447386f2) (w 0x123605d817d07f2 0x68e0d181a70911 0x7aa0d3c13b0281 0x72c0f241eb83aa)))) (q (q (q (w 0x123e19a82968913 0x7fa1c8c2710721 0xd1c244449185be 0x124e1bd839e8913) (w 0xe8a1fcc3f90175 0x64c0c0449585e6 0xa1c14481af0452 0xa2c17982a68453)) (q (w 0x126624181fa892f 0x46a24dc05f0885 0x108a24ec43f06ee 0x5d219fc17d067e) (w 0xe0c1d2449f828a 0x128e21583c68943 0x102a252c00707ea 0x128e0be80070946))) (q (q (w 0x129e1b1825103ed 0xf3a254c0e9021d 0xc341cd43cf87a2 0xf460978472861b) (w 0x78a239c3850685 0xd3c11a84ab8096 0x23c1658296895b 0x72c1b581f68597)) (q (w 0x12c60a581e0895f 0xf1e1e483c7000d 0xb460e182d102f1 0x2ea1e4c4a50175) (w 0x102c0be43f587ea 0x52c16281748817 0x12ce198839e894b 0xf061e183c1000d))))) (q (q (q (q (w 0x4321e1c23503c5 0x116a086c1150656 0x3ea08ac45304a2 0x7c03244538096) (w 0x12de17d839a896b 0xa520f6c1d503d9 0x12ee07e84b9866a 0xea225ec2f30735)) (q (w 0x6c4184426784ce 0xc2619982aa8363 0x127225fc263050d 0x58c155406180c2) (w 0xc240fe449d8516 0xdc409c81188983 0x58c18481f68987 0x12561ad84948613))) (q (q (w 0x1202262c16303f9 0xdcc15a448186be 0x13260c88288898f 0xaba1e7c3cf000d) (w 0xdcc15944cb86da 0x940bd44cd85aa 0xb3c1648476899f 0x134e097811689a3)) (q (w 0x127226ac28b0555 0x41c030449d86ce 0x41e09b811680c3 0xeae1d5833d0759) (w 0x11fa1d6c2bd0939 0xd34165449d86ce 0x135e1a882a08597 0x13120d1c2570345)))) (q (q (q (w 0xf3400344c586ce 0xf161e28006879b 0x2ea003c3cb000d 0xfcc05d43cb87e2) (w 0x2ee1fb80ba87e3 0x5f21f9c40702f9 0x10340be43f78812 0x1026207817c880f)) (q (w 0xa320bec41102f9 0x106c146440d882e 0xa3620c828c881f 0xe02208c4310701) (w 0x10cc1c04417886a 0xf2e21683ca8703 0xf821f9c42d07e5 0x10bc1e243e1885e))) (q (q (w 0xfc621783f0878b 0xf8a1fbc42f07ed 0x10ac1f543e38856 0x1006215840087d7) (w 0x1032202c42b0809 0x109c003440d8856 0x2ee21380ba800f 0xf32203c427080d)) (q (w 0x105420443cd882a 0xf9e1fe83e68813 0x68a1f7c3fd07dd 0xcd407e41a386c6) (w 0x105604784ba87fb 0x3e220cc08f0531 0xf2220dc08f091e 0x3ec04680ed01d6)))))) (q (q (q (q (q (w 0xd3420d442781ee 0x10ae07480fa8837 0xf1a216c16308c5 0x7ec0fc81d302ca) (w 0xd141a48460885f 0x23c1a680f88863 0x7be0a281ee8867 0x10d60e781cd0945)) (q (w 0xf22230c1c302f5 0xea204dc09b0142 0x7040be44bb8706 0xdec11341bd837a) (w 0x1366170830e844f 0xb9e204842105cd 0x78226dc0f10221 0x93413e422d845a))) (q (q (w 0x137e1b784ba89bb 0x11c2270c22b0921 0x137a271c1370276 0x9c61da82710276) (w 0xeaa26ec22f09b9 0x27408944df8276 0x139e1da84ba89cb 0x13a61da813b0975)) (q (w 0x47c09a80bb07f5 0x4d6097813e8177 0x122a1fdc0ef0671 0x107417244eb876a) (w 0x6c155441d87e6 0xd14145829489db 0x67c0d282a6868b 0xd54096810289df)))) (q (q (q (w 0x13b600c84ec89e3 0x102a279c12f021d 0x4b408044f58372 0xa621aac3550203) (w 0x47227bc1870316 0x11f2031c37700c6 0x135208ec3b50776 0x6741cd437786ba)) (q (w 0xbfa0cec25304fe 0xdf41ce42ff884a 0xe8c19383a088fb 0x94c1268408864f) (w 0x8b60e6822c8743 0x5a21d1c1c504fd 0x11cc0c044038806 0xbac123838e88e7))) (q (q (w 0x1c1eb805889ab 0xae015803689f3 0x116201bc2e90711 0x9fa161c4550586) (w 0x6bc0b744fb8386 0x115a104c209040e 0xdf424644fd8582 0xc9c1cf81a105f6)) (q (w 0xb3422c44ff83ee 0x140e0e1827a8a03 0xc42258c34b0961 0xbe41cd431181b2) (w 0x57c0d181a88a0b 0xd8425e41a385f2 0xbe60a581e68353 0x87e10d821f03c5))))) (q (q (q (q (w 0xe92244c04b0911 0xfea1d2c36d060a 0x8441c843fb8242 0x9cc1d5439183aa) (w 0xd3c2294273860e 0x114e174829c860f 0x7fa01bc351006d 0xef414144bd8992)) (q (w 0x141e072831e8993 0xe22284c3bf0511 0x6340c881e90682 0x3a4183419186a6) (w 0x13c10881ea860f 0xa6e1a8829a83d7 0xe221dcc3b901fd 0xd441c182e90762))) (q (q (w 0x90c1a981e88763 0x13c1ac810483d3 0x142e1ba8118820b 0xabc158837302d9) (w 0x62c10d817c8a1b 0x4c4099848c8317 0xdac13281108a1f 0x45e02e81168a23)) (q (w 0x3a4076801109f1 0x144e0ef80fb01ee 0xf8c02b84e50129 0xf8e1fc83f5079a) (w 0x15c089801d03f9 0x89611281fa8a2b 0x143615881ab0a19 0xc0228bc17104f5)))) (q (q (q (w 0xbc4187433f867e 0x124609384908a33 0x6740cc832f094d 0x67615d83768333) (w 0x12f21bbc12709c1 0xfc09244bd848a 0x146e025812489c3 0x6420f5c35903d5)) (q (w 0xae424b4191831e 0xd661a684188573 0x14521a2c2bb0689 0xd3420a441986d6) (w 0x68e12b81a2882b 0xae2112c3630449 0xd2421542b986c2 0x68e0dd81a28857))) (q (q (w 0xa2c047834d052d 0xa5e16984fc8377 0xd620ddc2bb0375 0xb1c20d84b106ee) (w 0xe427683c88577 0x3f407c80cf023e 0x3a42548113015a 0x3e2067c09f06d2)) (q (w 0x3a406780ad017e 0x2407e40cf813e 0x33e05780e9019e 0x10941fa82e30601) (w 0xdde04980fc8603 0x7fa1d9c3b30941 0x58c1534195832a 0x7ba212c28b0793))))))) (q (q (q (q (q (q (w 0x125e0fb81750392 0x962190c32107f9 0xa021fec3f70826 0xb8414944a18456) (w 0xa4e19983230292 0x8361b781d90419 0xdbe02a80f10225 0x5e2276c0d50605)) (q (w 0x13f60af84af0336 0x99a05ec0bd012d 0x30c17342678276 0x16a061c30f062a) (w 0x16e088810f0032 0xc5612a82570919 0x145613f818504f9 0x2d2195c32b0965))) (q (q (w 0xf341f244b38052 0x64c0ca451d812a 0x147e1098288832b 0xb1c0f280f50531) (w 0x7da14cc3490296 0xd6e1ad825702be 0x2461a4809101f1 0x1486127824b0815)) (q (w 0x46a291c1470945 0xb54157452586ea 0x3a404f810e8a4f 0x72c255410f86ba) (w 0x924281435d8692 0x14ae1cb83388a53 0x7f2296c05503f5 0x8e4205452f89f2)))) (q (q (q (w 0x79a298c3c70462 0x32c14a40f581ea 0xd5c14e4533818a 0x59c02b84c08a6b) (w 0x17e02f82048983 0x14de0e1825104f5 0xb8617182e10919 0xb8e12982fd0735)) (q (w 0x28605081670339 0x7040b3c2370501 0x66c0cf8174833b 0x1f6037807c8737) (w 0x10aa29cc14d079d 0x15c1e3453b80ea 0x14fe05284c08a7b 0x150606980d70551))) (q (q (w 0x16e02d800707ad 0x23c0a583210595 0xc8611a827a8597 0x33e047828b019d) (w 0xf3a243c14b090d 0x87419c454380ae 0x72c0a581e48a8b 0x3340544547868e)) (q (w 0x2ba2a4c0af0166 0x2e4054454b803a 0x152405e80970162 0xe061c083388a9b) (w 0xf341f483e50a99 0x51c0be454f878a 0x2bc05e80b08aa3 0x2f628c83aa8163))))) (q (q (q (q (w 0xfbc1e780550a99 0x58c118817d07ce 0x6c0c3815f02e6 0x72c1af81f70902) (w 0x57c25143e7829a 0xf9c0f24519829a 0x151c0e5834703c6 0x1256269849487cf)) (q (w 0xf461c683d10279 0x57c269c0490a61 0xe402484f88a63 0x72c1af81f70036) (w 0x6c27c45478902 0x72c1af81f70a9b 0x36c1fa45538902 0x1464085849281b7))) (q (q (w 0xf940a581470162 0xd7c0fb801b079a 0x5f22aac4810396 0xc9c1cf81a106f6) (w 0x1464098849286f7 0x49404780890676 0x7dc00d80e900aa 0x7940c3848106be)) (q (w 0x124e0e5834703c6 0x153e007814b0a9d 0x153c2abc4d303c1 0x19400f815f02c6) (w 0x7dc00d8053068e 0xe401f81cb06be 0x5cc2aa454f8902 0x3c0e5835f03ee)))) (q (q (q (w 0xf9c2a784810072 0x7dc00d85308a9f 0x120401c81cb06be 0xd1c1f3854f03c2) (w 0x32c17245318396 0x32e047841501ee 0xb96092808d0925 0xe34237833d0235)) (q (w 0xef422383510772 0x11ac09b813c8237 0x103408f83f48773 0xde419c84b7073e) (w 0x58c1dc8351071a 0x23c04481270236 0x154c07680fd01f6 0xef40fb848100a6))) (q (q (w 0x72c1a381e30456 0x6a405443b986be 0x3341f8811b07d2 0xcc40758127017e) (w 0x3f407b80b3015e 0xee404681510016 0xd7c0fb801b00a6 0x78c11581e50902)) (q (w 0x2a617281cb068e 0xcea066c14b0575 0x2a208dc0e90112 0x41a054c5310096) (w 0xb94234848100a6 0x46e047811a820f 0x14c4054804b020d 0xdf408f839e8153)))))) (q (q (q (q (q (w 0x72c2568530820f 0x8c428c40a98152 0xd1c0f181e5030e 0x72c1af81f70036) (w 0x102414642bb8902 0xe02172c15f02c6 0xcee0af82e50812 0x3ec04782310252)) (q (w 0x61c15d80ed01fa 0x7dc1a381e303ca 0x2a41f381cb06be 0x38406e83f48153) (w 0x36e06f80da8463 0x7dc00d803909f1 0x2a62a380a881bf 0x61c28c828d0a89))) (q (q (w 0x4940f181e5011e 0xd1c1af81cb01d2 0x48420b42bb82c6 0xe1c1504121843a) (w 0x234092421d86a2 0xf3415d437d809a 0x15c02a804b06fa 0x2cc0b985568703)) (q (w 0xee626984b0870f 0x11be23a848508bd 0x1ea091c1230671 0x42419c808700da) (w 0x5cc0b880b1006a 0x2e401684d303c2 0xe1c04b80c5018e 0xf1c1ee83d907aa)))) (q (q (q (w 0x1ea016c3cd07ca 0x36c05f80c1010e 0xce4036837f07ea 0x146405880990212) (w 0x134c0f08173028e 0x57c0b1828d005a 0x7dc1c083e7068e 0xf741ec81cb06be)) (q (w 0x1541e683e5078e 0xb6054848100ae 0xb40e5815f0771 0xe041f3805700aa) (w 0x12040e5835f03ee 0xe041f380490152 0xd7c054848103ee 0xd611a802d8396))) (q (q (w 0xd1c0f0851703ed 0xd401681cb06be 0xd617484d6805b 0x1462024c01302f1) (w 0x152a036c14702ca 0x4c05740a9802e 0x4e05481fd0032 0x5142258035088d)) (q (w 0x2a60e5804b03ca 0x3b406583c7083d 0x79407e84f702a2 0x4c025808f03c6) (w 0x72c1af80a9011e 0x4e427340a9868e 0x30623580bf86e2 0xe0c06083510719))))) (q (q (q (q (w 0x3ac04d82a88183 0x234044833501da 0xbc407b80fb08da 0xeac093837106da) (w 0x138c22680c109ce 0x11d204dc22b0492 0x26c060c3b5077a 0x12b402581cb03c6)) (q (w 0xb40e5835f068e 0x1b401081788137 0x103419c80ed079e 0x534061839505e6) (w 0x45a06dc285036e 0x36c2344285826e 0x72c0be840b050a 0x95c12a82510492))) (q (q (w 0x22409580f681b7 0x36c1de844486ff 0x78c0f2822b030e 0x9440e5835f068e) (w 0x12c054809b005a 0x62c07683ce8137 0x79420a80fd02a2 0x14ba054c08f03c6)) (q (w 0x2a40a880ed033e 0x23c0e581e501fa 0x26c04780130096 0xb40e5835f068e) (w 0xf602a803c8137 0xce40d282ad0519 0x104415d817d0132 0xf341e7811b07c6)))) (q (q (q (w 0x4a4039803d000e 0x87c20c835f06fa 0x7940c380e901f6 0x2240e5834703c6) (w 0x1540fe4007824a 0xb402580068113 0x23c28d40078136 0x149a003c09b000e)) (q (w 0xea204dc36d060a 0x5da054c3710272 0xab206dc1650042 0x3240594151813e) (w 0x66c02481fc8193 0x640fe4049833e 0xf940b280210162 0x600080490812))) (q (q (w 0x36c00cc04309a5 0xd54142845c8043 0x8d40f04049800e 0x10b4178815081b7) (w 0x4ec1b683ab08c6 0x66e1de838304ce 0x7f408882e50a55 0x5f41e7805501e2)) (q (w 0x5340cd846704ae 0x9241af845f0002 0x78c0f28187043e 0x136a0d2c1cb068e) (w 0x1214226426780aa 0x3c42958266855b 0x72c146853901e3 0x4400580ae8577)))))))) (q (q (q (q (q (q (q (w 0xaea057c36f079e 0x10240be80af013e 0xab412b81cb0002 0x8ac10f835f034a) (w 0xd1c0f181e5030e 0x5c05840018396 0xf1402b809d03fa 0x13cc1d541a587c2)) (q (w 0x54415582f1066a 0x85c033421f813e 0x85e11c83fc80cf 0x111c224809b0895) (w 0x324189409b889a 0x13b41fa809b0462 0xce405880ef0132 0xf1c1e0840f07be))) (q (q (w 0x5940b88173079e 0x104c21182590442 0x3c02181cb034a 0x10e0e581f5098a) (w 0xdb41d983050895 0x31403d409b8892 0x8c40568097018e 0x9403380870136)) (q (w 0x3bc08480b1003e 0x96411082230672 0xf6c209840f07be 0x6941e783c70782) (w 0x87c029803900ae 0x7c40ed804303fa 0x3c0ef82490396 0x10e01f844d0182)))) (q (q (q (w 0x121411e82450301 0x13f400f80670336 0x65c0cf81fd00a6 0x7c40ed844d0086) (w 0x10e01f82490396 0x3c414681470811 0x95c12a81cb00da 0xd1c1af80010086)) (q (w 0x78410d821680cf 0xd7c01680010086 0x1c1a381cb0092 0x1c00080430736) (w 0xd1c024835f005a 0x10c12b80208087 0x41a381cb03c2 0x8601680070092))) (q (q (w 0x15c00780390a45 0x72c010806703fa 0x1c024800106be 0xb4021825704aa) (w 0x95c12a85508043 0xd7c26080af0086 0x1240168021013e 0x19c00c81e080cf)) (q (w 0x95c010809f0982 0xd1c0e580010086 0x124003802d06be 0x92c12785228003) (w 0x86007802d0002 0x8402b806d03f9 0x92c024835f0396 0xcea010c02d0002))))) (q (q (q (q (w 0x7f40a382e50246 0x8402a803b04ce 0x1241af83470396 0xb4000824b04a2) (w 0x41a381cb01b6 0x41a381cb0786 0xc0c06e83168003 0x130c21f4021861e)) (q (w 0x72c25880008087 0x22c099831480cf 0x27400980ef021a 0x19a036c0570832) (w 0x66c233407b846a 0xb4124835f06aa 0x8ac03d846f0092 0x62003c00700ce))) (q (q (w 0x52c000401980da 0x19c1af801880db 0x794016800704ae 0x402481cb00da) (w 0x60338239068e 0x10f2003c0e90831 0xa7a00cc35506ba 0xa94053402d85ae)) (q (w 0x6411584848093 0x2fc21f4067887a 0xce203dc24900db 0xa4404a40498092) (w 0xf0420b83df0672 0x1cc095803d079e 0x3ec0f280110252 0x1c074804b024a)))) (q (q (q (w 0xd1c0e5806700f6 0x6410d800106be 0x48419c4019889a 0x3ec1bb83cf0522) (w 0x19a01ec1e501fa 0xf428e40738096 0x78c0f28011018a 0x120402a812501f6)) (q (w 0x1cc02180e9000e 0x41af83470396 0x6622680670032 0xdbc13380d3014d) (w 0xe5c0998048807b 0x10f2024c1110226 0x240bb406786aa 0x148a039c14d03ca))) (q (q (w 0xa1421f407b829a 0x22e16d829a810f 0xce420782990121 0xe5c09883f10316) (w 0x4441f483ef01a6 0x7d40b180490226 0x3a41af83470396 0x6140ba404984ae)) (q (w 0x1541e7807b02fa 0xd7c02481fd00e6 0x21c0e580070002 0x95c12a8067068e) (w 0x4cc1bd40018032 0x3141e783c707ea 0x144c07e81070022 0x15424481df030e)))))) (q (q (q (q (q (w 0xd7c00084af0902 0xd1c0e5800701d2 0x12ac04380670032 0x603383470396) (w 0x1e17482db0539 0x6617b80a30551 0x128a024c2f10561 0x574024407382ca)) (q (w 0x1ee1b1847e8093 0x46a003c0070895 0x14c24a4091811a 0x133a04bc36303f6) (w 0x6d425d409b838a 0x105204ec383074e 0xf22056c0f70922 0xb5414e40b186ce))) (q (q (w 0x3061a882e9017f 0xb24223835108a5 0xb0a063c2b70876 0x30422a40c989a2) (w 0x2da06dc29708b2 0x3be15b80dd81ca 0xb3416380db0896 0x206dc00105a6)) (q (w 0x31c22540f18582 0xc7a063c2cf0156 0x24407c410785d6 0x426134820c8123) (w 0xdda086c2c50525 0xd9c212411b869a 0x48e1b481508243 0x620a8c36105c5)))) (q (q (q (w 0xd9c184401986d2 0x5ce1b5853e82e3 0x13fa002c0050079 0xd44003403d86c6) (w 0x48615e8120800f 0x43a002c36b0009 0xb4c2804177825e 0x31e063843a830b)) (q (w 0x9442538049064d 0x55e0c681568093 0x61e22683050995 0x2b20c5c2c7088d) (w 0x64412f40ad811e 0x27609c809c832f 0xa8209cc01309f1 0x66e1a982ed02aa))) (q (q (w 0x69612a81d1044d 0x4a6094812b07f1 0x24c08d814f091d 0x57417882b48127) (w 0x46e1ba81f9044a 0x94429b807709f5 0x94424180488397 0x44c00e81f88093)) (q (w 0xc3a00ec36b00ae 0x14c08d41df859a 0x5560aa81808237 0x5ec0bc814900e5) (w 0x10bc0d082fe80e7 0x6861b181f9044a 0x8940fd80d70905 0x126206bc3630342))))) (q (q (q (q (w 0x37c06b41a186c6 0x35e1b1825503a2 0x13d206fc1d30a59 0x78e28a827f09ba) (w 0x26609980990951 0xa2202ec05d0a49 0x90c1de84c9032e 0x15c2724197842a)) (q (w 0x65e0cb844480af 0x79604784b90865 0x106c0f7c03f03dd 0x128a0fcc353015a) (w 0x52406b835b0026 0x3dc19b80ed001e 0xb4c04784330836 0x10402383cc8027))) (q (q (w 0x10ca06bc0570252 0xdc404e412981d2 0x2ee09580ba813b 0xe9415a81af02d9) (w 0x5b61b68383060a 0x6be223812703f1 0x8fc0eb83b10416 0xd4c21d80c70302)) (q (w 0x31e09d827309aa 0xe3c1d58319016d 0x3940c0823f04da 0x4ec26a8273018e) (w 0x31e0f78358816f 0x10f20ebc4f10879 0x8fc0c041ef825a 0x135413981ef0416)))) (q (q (q (w 0x112c0fcc13b06a6 0x55210bc44d041b 0x22e01b808b070a 0x3a404c80d70249) (w 0x13c081409986c6 0x524299841c81af 0x23c0dd8433068a 0x33a081c28b058e)) (q (w 0x5b4224409f813e 0x13bc18040cf83e2 0x4841d6849d01aa 0xec075800f078e) (w 0x49c21980f7066e 0x6ec14a82df09d6 0xe4c145808f0142 0x33c223834906be))) (q (q (w 0xd4c0b682970876 0x3e185820d03e2 0xca424e810b0905 0x6e40be403b82e2) (w 0x1d40d2827b037e 0xf3c1e381e300e2 0x37c21580f9001a 0xd7c1a480e9003a)) (q (w 0x10cc04c844c80e3 0x266074843b011e 0xcdc0e882fd0205 0x2861a4849d0242) (w 0xc2c21d844d04a2 0x10fc02e8448819f 0x3c04c8445019e 0xc2c10b400f888e))))))) (q (q (q (q (q (q (w 0x3e00780668133 0x7e2067c1bf02cd 0xbc01540d581e6 0x662015c43701ce) (w 0x2dc22640eb86be 0x40c10684668207 0x35422641038616 0x4c404840d58206)) (q (w 0x246074805701be 0xd240488119087d 0x4bc07f8127067a 0xd7c01b8379073e) (w 0x3fa01bc0d504a2 0xaa01bc03703de 0x91c11f8181010a 0x8ac13e827b036e))) (q (q (w 0x10ec06a8251006e 0x111a007c445001e 0xb7c064812703ca 0xae218843b087a) (w 0xd0421d81af0879 0x3241a9802b0712 0x10fa015c00f025a 0x274223843d0252)) (q (w 0x6042268037824e 0x11c09c409184a2 0xcdc07480ed04ca 0x119c047843301ee) (w 0xd7c0c0803708f2 0xcc41864037824e 0x112c21e843303ca 0x24413d8037088e)))) (q (q (q (w 0x4b4093835f0862 0x8ac11f82470876 0xae00780c90056 0xde1a980c70159) (w 0xd0401b80d708cd 0x7fc1c6847905be 0x122a01bc3530416 0x91c1a9844d05de)) (q (w 0xde064843b006e 0xd4c128835f07a1 0x246007802b006e 0xe7c1bc82ef0715) (w 0x4bc09e409d84a2 0x244123835f013a 0x3c015803706a6 0xde007844a8057))) (q (q (w 0xb3c18782f109bd 0x1041e781bc8123 0x3a42158057008e 0x24421f809d86be) (w 0xe0c054824b024e 0xb7c096843d0492 0xdc27d844d071e 0x49c04e40918876)) (q (w 0x7bc13e824b0502 0x113413e824900da 0x10ec01b80910456 0x10ac03a850280db) (w 0xc0c0bb83aa8123 0xc3c18b82f101a2 0x92412782770852 0x10ac0208091079a))))) (q (q (q (q (w 0x3e4046835f00ae 0x49c167834901d2 0x7da02bc38f05be 0xcdc13284270036) (w 0xc5c07d837f01a2 0x23613c8075061e 0x49c1c782df0a06 0x9dc27180bc8123)) (q (w 0xe3c16f80910492 0xb3c1af834900ae 0x87202bc44d03de 0x202048c23f02aa) (w 0x1bc21b813b005e 0x2440e1827b0492 0xac11f822b010a 0xdc0368057089a))) (q (q (w 0xc4409f402f8876 0xde09d83ab05e2 0xb7c01b822b0a51 0xd4c1c1838d0916) (w 0x3c21d844b059e 0x112a017c44d005e 0x15e128803789f6 0x3ec17383310a09)) (q (w 0x1d4046822f06fe 0x14dc036c251046e 0x112c167844b024e 0xa3c21e835f0692) (w 0xbc02b812d0876 0x1ea015c00f0056 0x119202bc1a9065e 0x36409a407b820a)))) (q (q (q (w 0xb7c1bc8317073e 0x14dc11581ff071a 0x10ec16782510386 0x3c225835f06a6) (w 0x3e222802b005e 0x45422d81cb00e1 0x7cc112402b83e2 0xbe17982b9012e)) (q (w 0x1144017805d08ad 0x45422d84550056 0xeec22c83b503e2 0x113a015c275001e) (w 0x4a015c02b020a 0xd7c12880710142 0x9d41dd800e8027 0x32c03c8012805f))) (q (q (w 0x3ac204842100f6 0x13ec1178477023a 0x14540158275001e 0xbc064827f04fa) (w 0x176017844a8027 0x140c03b807501ed 0x13c21e4071811e 0x1c403cc1d7009f)) (q (w 0x111c015801300ba 0xae1da844c8027 0x9d4007801304a2 0x17606f85428027) (w 0xf3c02e82650039 0x9ea00ec35f01be 0x7f202ec1c1046e 0x45427d407183a6)))))) (q (q (q (q (q (w 0xeec22c81f1076a 0x54a03dc275001e 0x70c16881750046 0xc0c05c82e68103) (w 0x108c04081630042 0x30c1f983f707fe 0x94408e80218386 0x93c12580db051e)) (q (w 0x9d4007802f006e 0x472017c07b0026 0xbc28a8251033a 0x1ec1698275001e) (w 0x1ee1dd844a805f 0xcdc19180fb0649 0x840af81f7092e 0x174117807700ea))) (q (q (w 0x70c13d822b06be 0x86147835301b6 0x2cc2a480e10a1d 0xf3c01184610022) (w 0x5f402b81d30906 0xf2046c40907da 0x2bc059810b01c2 0x7401184610022)) (q (w 0x68c04681fb02fa 0xd24036401186be 0x19200ec07706be 0x118400f801d009e) (w 0x4402c800302a6 0x59404681fb00a6 0x101c1ff83d70102 0x36c02e822f07e6)))) (q (q (q (w 0x68c0e1827b06be 0x4c147807b0042 0x3c1da843b005e 0x944226400384ea) (w 0x9d400783b50006 0x3c1dd81848007 0x2c2001c00304ea 0x28c19981d1067e)) (q (w 0x11ea007c171093a 0x61a008c3bb016e 0x44231401385b2 0x14540dc800f0026) (w 0x3e185800304fe 0xa404280b70871 0x49c215803f00ca 0xc07283bb0286))) (q (q (w 0x4bc28880530132 0xeec082800f0282 0x502007c00301ca 0x112416c8049025e) (w 0x3941dd800f0076 0xeec05b400f8006 0x69a009c44d0023 0x1134042843701c6)) (q (w 0x8603b853a803b 0x112c27d81c304f6 0x3e082843d001e 0x1532011c0470125) (w 0x3e40fb8039001a 0xcac24181a101f6 0x50c0a08127025e 0x414218835f0026))))) (q (q (q (q (w 0xc07283bb001e 0x72006c105087a 0x7600180370056 0x10fc224811b0a49) (w 0x3400e844b00ae 0x6c02c400d801e 0x3b413283d703ee 0x8bc07d8407066e)) (q (w 0x6e02e807700ea 0x1a00ec3bb0a0d 0x57c00d402b89f6 0xd2407d833703ee) (w 0x9ec03b807506be 0xac00380790386 0x1e007800d0006 0x10da006c1050861))) (q (q (w 0x1284045400f8966 0x7418e81b7035a 0xba416d83bb01ca 0x7602a853c8037) (w 0x1cc015c015078d 0x34c05d842b0082 0x148400e81130222 0x93c128835f019e)) (q (w 0x111c01180e90496 0x944009844b0386 0x3603c800d000e 0x4e006801b0005) (w 0x5e40ba800b02a5 0x58c27681128037 0x108c061801b03ea 0x94429083f70802)))) (q (q (q (w 0x6e0e1824b049e 0x112c0e18281046e 0x3a4009828f01b6 0x1e41af8007001a) (w 0x11c42718116801b 0x4e00382510086 0x74038400d801a 0x53c0a48521078e)) (q (w 0x8e0b1817302ea 0xfa417884d907ed 0x34c09780a7075e 0x7d40b281130222) (w 0xac089402f8492 0x14841f5801d000a 0x5d40bc814f0292 0x8c224836d005e))) (q (q (w 0x92c12780ab0896 0x9dc001835f0706 0x440748007001a 0x222002c079088e) (w 0x9c1e983c503a6 0x6c0c483170066 0x5e400580110896 0x36c0b1817302ea)) (q (w 0x9dc00180ab06be 0x141478007001a 0x574159400b81d2 0x5d40a2802c8023) (w 0x112416b836d0022 0x9dc00183530016 0x1e40028007001a 0x4c0038251089a))))))))) (q (q (q (q (q (q (w 0x112c00180ef000b 0x7a2001c005059a 0x5d424e81450392 0xa2414181b70492) (w 0x160b18243042a 0x10f2003c0030889 0xef4002400b8202 0x65a002c2c1000e)) (q (w 0x8f414140038006 0x3606d8440800f 0x4e22180118006 0x1102003c25d000d) (w 0x64421f843d060e 0x91425e851f024e 0xd541de8213050a 0x84c1de80070302))) (q (q (w 0xa1c0d5805e800f 0xef4109800704c2 0x6e1288056800f 0x60200ec26f0301) (w 0x13402d402383b2 0x422013c0e9008a 0x5ea015c18102de 0x1fa016c1c5096a)) (q (w 0x4bc0bf826f00de 0x4ac0a3848c805f 0x12c11a842b03ce 0x86422681310266) (w 0xa8c01781810056 0x7342a0848c8057 0x47c06284ad0666 0xd3c074842b01fa)))) (q (q (q (w 0x60c160804b06d2 0xae221849b0056 0x20c10281b302dd 0x1112017c21304c6) (w 0xa8c097802f0056 0x5e2015c49b0886 0x76c028402f8582 0xfec1e5403381e6)) (q (w 0x52c04a843507be 0xb4062814d028e 0xbc152842b01fa 0x7c22282c1038a) (w 0xcc03480650426 0xd3c0748369086e 0x126c22180a3014a 0xc4071800e805b))) (q (q (w 0x10ec0528027005a 0xda4015810f0952 0x5fc0d9807c801f 0x72013c20102de) (w 0x9c103401d84d6 0x7540cd801d040a 0xe8a00ec2a30422 0x9241318445010a)) (q (w 0x9c0148205086e 0x27c21d806b0412 0x8440ea801d088e 0x11041a482a30582) (w 0x3e221849b001e 0x3c42204005800a 0x19c043800f000a 0x3e12484e8800b))))) (q (q (q (q (w 0x39422582f5057d 0x50200ec0b501b2 0xbd422583b701ce 0x43c0918437025e) (w 0x7c00e843b004a 0x5840dc82c1005e 0x760338043000a 0xb04153832d02a1)) (q (w 0x113417e836102c2 0x110a002c005003a 0x142228011000e 0x5ac0118472800b) (w 0x6c226401d856a 0x110c28584c30892 0x6e21f813700c6 0x8ac0f580210879))) (q (q (w 0x6c0e184fb04f6 0x7e00884430882 0xbb40ae849f0541 0x70c190801e8043) (w 0x8e0028448803f 0x740d882110405 0xd4c124830b06e6 0x94422181d50336)) (q (w 0x96011801f089a 0xe1c880030885 0x77c170813108f9 0x112414582f30032) (w 0x93400d83650386 0x111c162844d04a6 0x6600f8003004a 0x77c098813305c1)))) (q (q (q (w 0x29a013c365073a 0x2c1f684a9002a 0xb741d081790156 0xad4157818302ba) (w 0xbc417d8399003a 0x6c1b281c3004e 0x111c1628253049a 0xd0c1bc82a3004a)) (q (w 0x110c0ea801906e6 0xc2c001844d04a2 0x128a001c353003e 0xbe40e7810d0012) (w 0xe6c1a5822d0962 0x5ec2528017003e 0x1104223814b058a 0x5a2005c1c30006))) (q (q (w 0x8cc2058405000a 0xe6c0bd80170016 0x52c000822d094a 0x70c22382c50696) (w 0x2e0018441003e 0x5615a80210039 0x6600182350881 0x96a00ac3510029)) (q (w 0x104c00a844905e6 0x70c06183f705e2 0x110c005828f003e 0xf140028402802b) (w 0x79c00b81cf0012 0x540a3817503c2 0xd1c0e180190002 0x160018441059a)))))) (q (q (q (q (w 0x26129800f0899 0x3e12682710899 0x110c00780090009 0xc22082cd0002) (w 0xdcc0114005803e 0xb340008443000a 0x2002c0030882 0x60018441059a)) (q (w 0x30c17884c70045 0x51c0ae819f001e 0x70c166817b02f2 0xa3c0018441003e) (w 0x422180050016 0xe0c782828003 0x16120823b0301 0x110c00080070889))) (q (q (w 0x121c0f040018022 0x71c08340078696 0x4060844a8013 0x6000844a8017) (w 0x374000400f806a 0x1e0a580068023 0xe1318003097d 0xac200ac357017d)) (q (w 0x3d40034017836a 0x52c16581dd0836 0x1e21d82c9019a 0x8a40ab831b0029) (w 0xefc1b984cd055e 0x5600080230426 0x5400cc2d50045 0xefc00140158002)))) (q (q (q (w 0x56c0ac820f0002 0x8542844003802a 0x56000818d0326 0x14d418d850d0045) (w 0x64000801502b2 0x6e00a800102b2 0x1200cc0190001 0xa241438229002e)) (q (w 0xefc00c8023042a 0x540ac801b0002 0xe0018443001a 0x7bc16c841b0875) (w 0x39c0ca8009024e 0x42002c1450776 0x10da004c02305b2 0x2421d809b000a))) (q (q (w 0x401181590316 0x111c0018445028a 0xc00580228007 0x1600480008007) (w 0x84421f84e103d9 0x1e4047801300c2 0xd4c001800f088e 0x1600284410876)) (w 0x111c0338009000d 0x41dd8003001e 0xa 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1865165 : (runProg 5 (evenMask 217) (s1865165,get4 s1865165 0) p1865165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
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
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u78 := (R u14 Z671 14)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1865165 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2213,Z3635,(R u1 Z3 1)⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R Z2830 u53 53),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3129 u53 53) u62 62),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u36 Z151 36),(R u37 Z2290 37),Z3816,(R u36 Z151 36)⟩,⟨Z946,(R (R Z2592 u82 82) u113 113),Z946,Z946⟩,⟨(R u21 Z1456 21),(R u57 Z2916 57),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1970 37),(R (R Z3235 u64 64) u191 191),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u14 Z465 14),Z2366,(R u81 Z3996 81),(R u14 Z465 14)⟩,⟨(R u21 Z1079 21),(R u60 (R u36 Z2655 36) 60),(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u121 Z2940 121),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨Z2025,Z3317,Z2025,Z2025⟩⟩,⟨⟨(R u76 Z548 76),Z2413,Z4042,(R u76 Z548 76)⟩,⟨Z1195,Z2765,Z1195,Z1195⟩,⟨(R u36 Z1771 36),(R u57 Z3010 57),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2138 u44 44) u170 170),Z3489,(R (R Z2138 u44 44) u170 170),(R (R Z2138 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2220,Z3663,(R u1 Z37 1)⟩,⟨Z894,(R Z2487 u80 80),Z894,Z894⟩,⟨Z1355,(R (R Z2856 u87 87) u117 117),Z1355,Z1355⟩,⟨(R u37 Z1911 37),(R u126 Z3205 126),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u76 Z184 76),(R u101 Z2304 101),Z3824,(R u76 Z184 76)⟩,⟨(R Z962 u17 17),(R Z2616 u179 179),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u14 Z1506 14),(R u57 Z2921 57),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z1983 u167 167),Z3260,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R u14 Z477 14),Z2382,(R u81 Z4004 81),(R u14 Z477 14)⟩,⟨(R u21 Z1083 21),(R u60 Z2662 60),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u36 Z1724 36),(R u60 (R u57 Z2950 57) 60),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2064,Z3322,Z2064,Z2064⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z2420,Z4056,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u57 Z1239 57),(R u126 Z2790 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1791 u33 33),(R u57 Z3014 57),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2164,Z3500,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u76 Z2253 76),Z3670,(R u1 Z45 1)⟩,⟨Z901,Z2551,Z901,Z901⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z2881 u64 64) u184 184),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u101 Z1934 101),(R u126 Z3210 126),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z353,(R u14 Z2336 14),Z3870,Z353⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2643 u83 83) u113 113),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1566,(R u57 Z2925 57),Z1566,Z1566⟩,⟨(R u101 Z1996 101),(R u126 Z3292 126),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z2388,Z4018,(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u21 Z1133 21),(R u36 Z2666 36),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1732,(R u126 (R u121 Z2977 121) 126),Z1732,Z1732⟩,⟨(R u57 Z2076 57),Z3328,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R u14 Z672 14),(R u79 Z2427 79),Z4064,(R u14 Z672 14)⟩,⟨(R u57 Z1251 57),Z2806,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z1819 36),(R u121 Z3038 121),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2170,Z3517,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2276,Z3773,(R u1 Z102 1)⟩,⟨Z941,(R Z2567 u178 178),Z941,Z941⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z2886,(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1959 37),Z3231,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u1 Z408 1),(R u14 Z2347 14),Z3917,(R u1 Z408 1)⟩,⟨(R u21 Z1044 21),Z2648,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u96 Z1586 96),(R (R u57 Z2929 57) u185 185),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u36 Z2016 36),(R u126 Z3304 126),(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z2406 u15 15),Z4030,(R (R Z533 u12 12) u15 15)⟩,⟨Z1182,Z2680,Z1182,Z1182⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R u121 Z2982 121),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2102 121),Z3445,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u14 Z690 14),Z2450,Z4147,(R u14 Z690 14)⟩,⟨(R (R Z1310 u28 28) u154 154),Z2814,(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3105,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩,⟨(R (R Z2192 u44 44) u171 171),Z3524,(R (R Z2192 u44 44) u171 171),(R (R Z2192 u44 44) u171 171)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2217,Z3644,(R u1 Z5 1)⟩,⟨(R (R u79 Z775 79) u80 80),(R Z2484 u80 80),(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R (R Z1337 u89 89) u92 92),(R Z2832 u53 53),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z1905,(R u126 (R u121 Z3132 121) 126),Z1905,Z1905⟩⟩,⟨⟨(R u36 Z157 36),(R u37 Z2291 37),Z3820,(R u36 Z157 36)⟩,⟨Z954,Z2594,Z954,Z954⟩,⟨(R u21 Z1462 21),(R u57 Z2917 57),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u37 Z1971 37),(R (R Z3236 u64 64) u191 191),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u14 Z466 14),(R u126 Z2367 126),(R u81 Z3998 81),(R u14 Z466 14)⟩,⟨(R u21 Z1080 21),(R u60 Z2658 60),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R u36 Z2028 36),Z3318,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨(R u79 Z557 79),(R u79 Z2415 79),Z4043,(R u79 Z557 79)⟩,⟨(R u96 Z1225 96),Z2766,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u36 Z1773 36),(R u57 Z3011 57),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2140 u44 44) u170 170),Z3491,(R (R Z2140 u44 44) u170 170),(R (R Z2140 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2221,Z3665,(R u1 Z39 1)⟩,⟨Z896,(R u57 Z2490 57),Z896,Z896⟩,⟨Z1358,Z2859,Z1358,Z1358⟩,⟨(R u37 Z1913 37),(R u126 Z3206 126),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),Z2329,Z3854,(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,⟨Z989,(R Z2618 u179 179),Z989,Z989⟩,⟨(R u14 Z1517 14),(R u57 Z2922 57),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u101 Z1985 101),Z3261,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u14 Z478 14),Z2383,(R u81 Z4010 81),(R u14 Z478 14)⟩,⟨(R u21 Z1085 21),(R u36 Z2663 36),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u36 Z1726 36),(R u57 Z2954 57),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2067 57),Z3323,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u79 Z2421 79),Z4057,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u57 Z1242 57),(R u126 Z2793 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1808,(R u57 Z3015 57),Z1808,Z1808⟩,⟨Z2166,Z3501,Z2166,Z2166⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u76 Z2256 76),Z3752,(R u1 Z90 1)⟩,⟨Z903,(R Z2562 u178 178),Z903,Z903⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z2882 u184 184),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u101 Z1936 101),Z3211,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z370,Z2340,Z3871,Z370⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2644 u83 83) u113 113),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1571,(R u57 Z2926 57),Z1571,Z1571⟩,⟨(R u101 Z1997 101),(R u126 Z3293 126),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z512,Z2390,Z4024,Z512⟩,⟨(R u21 Z1140 21),(R u60 (R u36 Z2667 36) 60),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1737 u33 33),(R u126 (R u121 Z2978 121) 126),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u57 Z2080 57),Z3352,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u14 Z681 14),(R u79 Z2428 79),Z4123,(R u14 Z681 14)⟩,⟨Z1288,Z2811,Z1288,Z1288⟩,⟨(R u36 Z1822 36),(R u121 Z3039 121),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2185,Z3519,Z2185,Z2185⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u37 Z2278 37),Z3774,(R u1 Z103 1)⟩,⟨Z943,(R Z2588 u113 113),Z943,Z943⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2888,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1960 37),(R (R Z3232 u64 64) u191 191),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u1 Z414 1),Z2356,(R u81 Z3982 81),(R u1 Z414 1)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u60 Z2649 60),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R u121 Z2931 121),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u36 Z2017 36),(R u126 (R u96 Z3305 96) 126),(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z2408 u15 15),Z4033,(R (R Z534 u12 12) u15 15)⟩,⟨Z1188,Z2686,Z1188,Z1188⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R u60 (R u57 Z3000 57) 60),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2117,Z3470,Z2117,Z2117⟩⟩,⟨⟨(R (R u14 Z695 14) u142 142),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4153,(R (R u14 Z695 14) u142 142)⟩,⟨(R (R Z1311 u28 28) u154 154),Z2815,(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z3117 57),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩,⟨(R (R Z2193 u44 44) u171 171),Z3610,(R (R Z2193 u44 44) u171 171),(R (R Z2193 u44 44) u171 171)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2218,Z3645,(R u1 Z9 1)⟩,⟨(R u14 Z792 14),(R Z2485 u80 80),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2837,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u37 Z1907 37),(R u126 (R u121 Z3137 121) 126),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z2296 37),Z3821,(R u36 Z160 36)⟩,⟨Z956,Z2610,Z956,Z956⟩,⟨(R u21 Z1467 21),(R u57 Z2918 57),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z1972 37),Z3258,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z469,(R u126 Z2369 126),(R u81 Z4000 81),Z469⟩,⟨(R u21 Z1081 21),(R u36 Z2659 36),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1712,(R u60 (R u57 Z2948 57) 60),Z1712,Z1712⟩,⟨(R u36 Z2029 36),Z3319,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u79 Z2417 79),Z4046,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u96 Z1226 96),(R (R Z2777 u53 53) u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z1774 36),(R u57 Z3012 57),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2141 u44 44) u170 170),Z3495,(R (R Z2141 u44 44) u170 170),(R (R Z2141 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2222,Z3666,(R u1 Z43 1)⟩,⟨Z897,(R (R (R Z2511 u17 17) u33 33) u53 53),Z897,Z897⟩,⟨(R (R Z1362 u28 28) u155 155),Z2862,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u101 Z1932 101),(R u126 Z3207 126),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z2330,Z3866,(R (R Z326 u5 5) u15 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2619 u179 179),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R u57 Z2923 57),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u101 Z1987 101),Z3262,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨Z479,Z2385,(R u81 Z4016 81),Z479⟩,⟨(R u21 Z1130 21),(R u60 (R u36 Z2664 36) 60),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u36 Z1727 36),(R u57 Z2955 57),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u57 Z2070 57),Z3325,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R u79 Z2424 79),Z4058,(R (R Z644 u5 5) u15 15)⟩,⟨(R u57 Z1245 57),(R u126 Z2796 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R u121 Z3036 121),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2167,Z3505,Z2167,Z2167⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u76 Z2262 76),Z3756,(R u1 Z91 1)⟩,⟨(R Z906 u17 17),(R Z2563 u178 178),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z2884 u64 64) u184 184),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u101 Z1937 101),Z3225,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z376 u136 136),(R u14 Z2342 14),Z3872,(R Z376 u136 136)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R Z2646 u83 83) u113 113),(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u57 Z2927 57),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u101 Z1998 101),(R u126 (R u96 Z3294 96) 126),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨Z528,Z2394,Z4026,Z528⟩,⟨(R u21 Z1142 21),Z2674,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1755,(R u126 (R u121 Z2979 121) 126),Z1755,Z1755⟩,⟨(R u121 Z2093 121),Z3385,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u14 Z684 14),Z2435,Z4140,(R u14 Z684 14)⟩,⟨Z1305,Z2812,Z1305,Z1305⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z3040 121),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,⟨Z2188,Z3521,Z2188,Z2188⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u37 Z2284 37),Z3810,(R u1 Z104 1)⟩,⟨Z944,(R (R Z2589 u82 82) u113 113),Z944,Z944⟩,⟨(R (R Z1393 u83 83) u89 89),Z2907,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u37 Z1961 37),(R (R Z3233 u64 64) u191 191),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R Z429 u137 137),(R u126 Z2358 126),(R u81 Z3984 81),(R Z429 u137 137)⟩,⟨(R u21 Z1077 21),(R u36 Z2650 36),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u121 Z2935 121),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨Z2019,(R u126 (R u96 Z3306 96) 126),Z2019,Z2019⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z2409,Z4034,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1189,(R (R Z2699 u100 100) u124 124),Z1189,Z1189⟩,⟨Z1765,(R u60 (R u57 Z3001 57) 60),Z1765,Z1765⟩,⟨Z2124,Z3471,Z2124,Z2124⟩⟩,⟨⟨(R (R u79 Z772 79) u80 80),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4164,(R (R u79 Z772 79) u80 80)⟩,⟨(R (R Z1312 u28 28) u154 154),Z2823,(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3118 57),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R (R Z2194 u44 44) u171 171),Z3613,(R (R Z2194 u44 44) u171 171),(R (R Z2194 u44 44) u171 171)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2219,Z3661,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R Z2486 u80 80),(R (R (R Z802 u12 12) u15 15) u32 32),(R (R (R Z802 u12 12) u15 15) u32 32)⟩,⟨Z1341,Z2840,Z1341,Z1341⟩,⟨(R u37 Z1910 37),(R u126 Z3204 126),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R Z162 u12 12),(R Z2299 u173 173),Z3823,(R Z162 u12 12)⟩,⟨(R Z959 u17 17),(R Z2615 u179 179),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1500,(R u57 Z2919 57),Z1500,Z1500⟩,⟨(R u37 Z1974 37),Z3259,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u14 Z476 14),(R u126 Z2372 126),(R u81 Z4002 81),(R u14 Z476 14)⟩,⟨(R u21 Z1082 21),(R u60 (R u36 Z2661 36) 60),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u36 Z1723 36),(R u60 (R u57 Z2949 57) 60),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2053,Z3321,Z2053,Z2053⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R u79 Z2418 79),Z4049,(R (R u76 Z613 76) u80 80)⟩,⟨(R u96 Z1228 96),(R (R Z2778 u53 53) u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1785,(R u57 Z3013 57),Z1785,Z1785⟩,⟨(R (R Z2143 u44 44) u170 170),Z3496,(R (R Z2143 u44 44) u170 170),(R (R Z2143 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2250,Z3668,(R u1 Z44 1)⟩,⟨Z898,Z2541,Z898,Z898⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z2880 u64 64) u184 184),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u101 Z1933 101),(R u126 Z3208 126),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z2333 14),Z3868,(R u79 Z335 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2642 u83 83) u113 113),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1553,(R u57 Z2924 57),Z1553,Z1553⟩,⟨(R u101 Z1995 101),Z3263,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u76 Z501 76),Z2387,Z4017,(R u76 Z501 76)⟩,⟨(R u21 Z1131 21),(R u60 Z2665 60),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u36 Z1728 36),(R u57 Z2956 57),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z2074 57),Z3327,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93),(R u79 Z2426 79),Z4061,(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93)⟩,⟨(R u57 Z1248 57),(R (R Z2802 u86 86) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R u121 Z3037 121),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨Z2168,Z3506,Z2168,Z2168⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2270 u100 100) u124 124),Z3769,(R u1 Z92 1)⟩,⟨(R Z908 u17 17),(R Z2565 u178 178),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R Z2885 u64 64) u184 184),(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨Z1958,Z3227,Z1958,Z1958⟩⟩,⟨⟨(R Z403 u80 80),(R u14 Z2344 14),(R u81 Z3899 81),(R Z403 u80 80)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2647,(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R u57 Z2928 57),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2011,(R u96 Z3299 96),Z2011,Z2011⟩⟩,⟨⟨Z532,Z2399,Z4027,Z532⟩,⟨(R u21 Z1144 21),Z2677,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R u121 Z2980 121),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2096 121),Z3427,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R u14 Z687 14),Z2444,Z4144,(R u14 Z687 14)⟩,⟨(R (R Z1309 u28 28) u154 154),Z2813,(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z3041 121),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,⟨(R (R Z2191 u44 44) u171 171),Z3522,(R (R Z2191 u44 44) u171 171),(R (R Z2191 u44 44) u171 171)⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z2287 37),Z3813,Z141⟩,⟨Z945,(R (R Z2591 u82 82) u113 113),Z945,Z945⟩,⟨(R u21 Z1449 21),Z2911,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1969 37),(R (R Z3234 u64 64) u191 191),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z459,(R u126 Z2361 126),(R u81 Z3986 81),Z459⟩,⟨(R u21 Z1078 21),(R u60 Z2652 60),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R u121 Z2937 121),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u36 Z2022 36),(R u96 Z3310 96),(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u79 Z2412 79),Z4041,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1194,Z2753,Z1194,Z1194⟩,⟨(R u36 Z1770 36),(R u60 (R u57 Z3002 57) 60),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2135,Z3488,Z2135,Z2135⟩⟩,⟨⟨(R (R u79 Z773 79) u80 80),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨(R (R Z1314 u28 28) u154 154),(R Z2829 u53 53),(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩,⟨(R u101 Z1895 101),(R u57 Z3124 57),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2195 u44 44) u171 171),Z3632,(R (R Z2195 u44 44) u171 171),(R (R Z2195 u44 44) u171 171)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1865165 ok1865165)
