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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (lf 128104447385737) (lf 1695949) (lf 128108608413863)) (node (node (lf 11342520453) (lf 16107462768) (lf 11342520453) (lf 11342520453)) (lf 26941055115281) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 105015642841239) (lf 9076798002144061571222) (lf 2056439)) (node (lf 1351717) (lf 12752224432) (lf 15101321431) (lf 140204578824383))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 7315628109) (lf 860263)) (node (node (lf 13892968591) (lf 100067638165556) (lf 13892968591) (lf 13892968591)) (lf 11879653521) (lf 5704933395) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 15772450916) (lf 118209782145171) (lf 118209782145171)) (lf 4501284810151336230938) (lf 14967087323) (lf 974951)) (node (lf 125906229502117) (lf 5704884293) (lf 53332622934096) (lf 3227907))) (node (node (node (lf 13221666949) (lf 116557896908816) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 6376005711) (lf 132506789388457)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 50583239688212) (lf 508966138500743216)) (node (lf 14698111123) (lf 499765) (lf 6510321749) (lf 1040507)) (node (lf 88859811084653856798556166) (lf 5839118407) (lf 15504023779) (lf 3195173))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 16040845519) (lf 7584194661)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 1098981675319574692) (lf 47834326425623) (lf 9445818463007429755056)) (node (lf 104463940632718) (lf 1564855) (lf 53332690034775) (lf 67077457805372)) (node (lf 22542605918217) (lf 5436399685) (lf 9003056068993060733092) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3227987) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 1695939) (lf 9076870068535266394278)) (node (node (lf 95117487743109) (lf 100066832859176) (lf 95117487743109) (lf 95117487743109)) (lf 11215841098488869093392) (lf 132506252353741) (lf 69826572574799)) (node (node (lf 1252047976952643590) (lf 14362173526) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1107989974220161190) (lf 123709622509781) (lf 2056419)) (node (lf 55528088969221) (lf 17181425840) (lf 140202699612375) (lf 9445881521099733975230))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (lf 1925295) (lf 14832771277) (lf 7584161893)) (node (node (lf 44533509529617) (lf 117659824472116) (lf 44533509529617) (lf 44533509529617)) (lf 8855234388183685070992) (lf 14430150867) (lf 140203773255855)) (node (node (lf 118209782145159) (lf 15772467302) (lf 118209782145159) (lf 118209782145159)) (lf 16845873339) (lf 16846151899) (lf 8523800663)) (node (lf 8412490009117514285188) (lf 5704818693) (lf 141302345490649) (lf 3318163))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 5302181903) (lf 131957033582760)) (node (node (lf 3422740499) (lf 15772074038) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 121510599237829) (lf 141303419363561)) (node (lf 4093861909) (lf 103916332548268) (lf 6241820749) (lf 8523833403)) (node (lf 127005338443943) (lf 5839052807) (lf 59930162520101) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 1712209) (lf 7584194605)) (node (node (lf 3556941829) (lf 1925315) (lf 3556941829) (lf 3556941829)) (lf 1098981675319459988) (lf 531476438915366934) (lf 1007715)) (node (lf 122058542596238) (lf 2089151) (lf 69825498701903) (lf 69827243663423)) (node (lf 3837138962656239321096) (lf 5436383241) (lf 61029808365639) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 385069) (lf 1925339) (lf 9076870067985174806694)) (node (node (lf 1171471) (lf 117659019165736) (lf 1171471) (lf 1171471)) (lf 11879702673) (lf 1080987069898670284) (lf 110621361578709332567834702)) (node (node (lf 1237127) (lf 125359358771296) (lf 1237127) (lf 1237127)) (lf 9076653868811560468630) (lf 123159866687700) (lf 1859763)) (node (lf 88255274414894044026257412) (lf 581699) (lf 14967038159) (lf 141304358904033))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 15906480325) (lf 7047258153)) (node (node (lf 792713258540826760) (lf 12080472116) (lf 792713258540826760) (lf 792713258540826760)) (lf 3557187603) (lf 14430134419) (lf 62129856946281)) (node (node (lf 118757323341960) (lf 16108052592) (lf 118757323341960) (lf 118757323341960)) (lf 16845856923) (lf 1810525) (lf 7986667575)) (node (lf 30239724216359) (lf 125908377247941) (lf 1013431976714764496) (lf 3326221))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 4058707078566841466894) (lf 909419)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 29140413874196) (lf 8117540287063797563540) (lf 141303419314385)) (node (lf 4093911053) (lf 1432179320012849198) (lf 123709890978005) (lf 1144052309766652090)) (node (lf 127005875364007) (lf 98531217821735768159698950) (lf 486445941139456036) (lf 3326247))) (node (node (node (lf 2751537159) (lf 15301640227) (lf 2751537159) (lf 2751537159)) (lf 16040452263) (lf 6510223437) (lf 110016382146554406048989228)) (node (node (lf 12147925139) (lf 17047249022) (lf 12147925139) (lf 12147925139)) (lf 30239992635415) (lf 122610110881991) (lf 811059)) (node (lf 303139) (lf 12819292335) (lf 12913153249393756520526) (lf 572024230805094494)) (node (lf 97318121824421) (lf 57179973926920) (lf 4353927054535982596166) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (lf 876603) (lf 6241787981) (lf 57731273498665)) (node (node (lf 13892722831) (lf 11275165736) (lf 13892722831) (lf 13892722831)) (lf 97318390276241) (lf 1080987069898653840) (lf 140203907735783)) (node (node (lf 14429642887) (lf 131956428636256) (lf 14429642887) (lf 14429642887)) (lf 8254890043) (lf 6376087635) (lf 16443547829)) (node (lf 99517145063557) (lf 1630403) (lf 1843297) (lf 141304291786976))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 15906480269) (lf 860201)) (node (node (lf 936845489248256136) (lf 12214362166) (lf 936845489248256136) (lf 936845489248256136)) (lf 12282405043) (lf 51132995510293) (lf 62129722499121)) (node (lf 14496727176) (lf 4094124085) (lf 6241869909) (lf 16577781975)) (node (lf 56627600613383) (lf 954875284410613892) (lf 1153045214430691536) (lf 3293463))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14027448463) (lf 1958123)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (lf 99517816152213) (lf 9003002018649834291348) (lf 9445818464107210014896)) (node (lf 414364153214566412) (lf 12819325111) (lf 123160135155916) (lf 7315628093)) (node (lf 8486285992611741450374) (lf 127008023044231) (lf 128108474179749) (lf 3260715))) (node (node (node (lf 9740061023700435124228) (lf 1925155) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8781505959783715618958) (lf 7584096337) (lf 130307497500845)) (node (node (lf 14295408773) (lf 126458065109076) (lf 14295408773) (lf 14295408773)) (lf 531458844581576726) (lf 118211661586583) (lf 2056437)) (node (lf 1351843) (lf 12819341489) (lf 140202833862875) (lf 572022031244836926)) (node (lf 128104984289447) (lf 647235) (lf 4353927053985891008550) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (lf 128104984289417) (lf 1679555) (lf 131407143526599)) (node (node (lf 11342585993) (lf 17046683683) (lf 11342585993) (lf 11342585993)) (lf 62125695672361) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 9076770979996205891734) (lf 2023651)) (node (lf 29140078370853) (lf 140750240579760) (lf 140202833862863) (lf 140203773386943))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 7315496973) (lf 7047274537)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686377) (lf 6107619411) (lf 140203773452495)) (node (node (lf 12282159239) (lf 131956697071716) (lf 12282159239) (lf 12282159239)) (lf 12819341499) (lf 14832853203) (lf 974935)) (node (lf 125905692565637) (lf 6778626117) (lf 53332622934048) (lf 3252619))) (node (node (node (lf 13221798021) (lf 117657408552976) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 7449747535) (lf 131957033582820)) (node (node (lf 3422724115) (lf 125356540198966) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 121510599237843) (lf 132507192107241)) (node (lf 119859250946194) (lf 499757) (lf 6510321741) (lf 1007707)) (node (lf 88859811120685952352403462) (lf 6912860231) (lf 8634112179769926238370) (lf 3227941))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 14966972559) (lf 62129722662989)) (node (node (lf 3556941843) (lf 876611) (lf 3556941843) (lf 3556941843)) (lf 1098981675319574676) (lf 52232641372183) (lf 1007735)) (node (lf 122056126677134) (lf 17114325175) (lf 69825498701915) (lf 7248511036)) (node (lf 26940786663433) (lf 7047012421) (lf 9003074083391570215076) (lf 3277107)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 1794255) (lf 8781695141208057757862)) (node (node (lf 112711552868493) (lf 11274838056) (lf 112711552868493) (lf 112711552868493)) (lf 11216124826914795126800) (lf 123709085556881) (lf 69826572574767)) (node (node (lf 1237139) (lf 15772336214) (lf 1237139) (lf 1237139)) (lf 1107989974220161174) (lf 14564384981) (lf 2056403)) (node (lf 55528894341157) (lf 17181409456) (lf 14967070935) (lf 9445881521099197104318))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 15906513101) (lf 62129454227497)) (node (node (lf 97316511015049) (lf 123157382692916) (lf 97316511015049) (lf 97316511015049)) (lf 1466419) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 14563860617) (lf 131956831289446) (lf 14563860617) (lf 14563860617)) (lf 12819325083) (lf 14698569883) (lf 8523800631)) (node (lf 8412526037914533249156) (lf 6778560517) (lf 123709890961617) (lf 3326211))) (node (node (node (lf 2617319431) (lf 15771762704) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 7449862223) (lf 131957033566376)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 134705007239381) (lf 141303419363537)) (node (lf 6241345557) (lf 1564735) (lf 6241820749) (lf 17114816731)) (node (lf 100616656707719) (lf 6912794631) (lf 59930430971941) (lf 3211559))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 6510223439) (lf 62129722466349)) (node (node (lf 5704425477) (lf 16107044931) (lf 5704425477) (lf 5704425477)) (lf 1499191) (lf 531472590289027094) (lf 1007699)) (node (lf 999903581216882830) (lf 12819325111) (lf 69825364451415) (lf 69827243532351)) (node (lf 468396903785332744) (lf 57179973926980) (lf 61029808365607) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (lf 483373) (lf 1053962173398220994) (lf 1908841)) (node (node (lf 9731956871) (lf 123156577386536) (lf 9731956871) (lf 9731956871)) (lf 16174686383) (lf 1008921229322190992) (lf 110620845065368920025317422)) (node (node (lf 1499287) (lf 126458870415456) (lf 1499287) (lf 1499287)) (lf 1531963) (lf 1794139) (lf 1728691)) (node (lf 99517413531813) (lf 680003) (lf 17114587351) (lf 17249067249))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 13758931085) (lf 925801)) (node (node (lf 936828446616682632) (lf 15772057652) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959873587) (lf 8043744303020015894674) (lf 62129856946257)) (node (node (lf 14496743572) (lf 17046683755) (lf 14496743572) (lf 14496743572)) (lf 9224227824150620029082) (lf 53332555817045) (lf 17114783975)) (node (lf 56628003282983) (lf 117111747289221) (lf 1153045214564942040) (lf 3211543))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14027448519) (lf 876643)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 270245118056103956) (lf 9003002018649834406036) (lf 141303419314353)) (node (lf 6241624097) (lf 1432213954964701238) (lf 123709890928845) (lf 8255283293)) (node (lf 127005338427527) (lf 127008023109831) (lf 468429893160960036) (lf 3162411))) (node (node (node (lf 1140924421) (lf 15302156388) (lf 1140924421) (lf 1140924421)) (lf 12819226767) (lf 7583965261) (lf 132507057823949)) (node (node (lf 14295408787) (lf 117661971955796) (lf 14295408787) (lf 14295408787)) (lf 34638307581975) (lf 122610110881943) (lf 679987)) (node (lf 319523) (lf 140200551833775) (lf 12913288357932669026382) (lf 572024230805094462)) (node (lf 92919941079177) (lf 57179973910536) (lf 4353927054535982596134) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 7315529805) (lf 7584161895)) (node (node (lf 113811198713999) (lf 15771959336) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833321) (lf 1728595) (lf 132507192058063)) (node (node (lf 14429905047) (lf 139653010145376) (lf 14429905047) (lf 14429905047)) (lf 4228341811) (lf 8255168603) (lf 16443416757)) (node (lf 125906229469349) (lf 1728707) (lf 53332690051153) (lf 3162371))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 8707854109071898083468) (lf 132506789404901)) (node (node (lf 936845489248239752) (lf 13087719478) (lf 936845489248239752) (lf 936845489248239752)) (lf 12550840499) (lf 50583239802948) (lf 508967238281003088)) (node (lf 1269787) (lf 499771) (lf 761947) (lf 16577781943)) (node (lf 56628540203047) (lf 1026932878448541828) (lf 1859683) (lf 3326231))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 14966972615) (lf 1925347)) (node (node (lf 14161207443) (lf 15301640259) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 1761367) (lf 8892402629997261095088)) (node (lf 14966546575) (lf 1564859) (lf 121510666338508) (lf 8188166236)) (node (lf 8486322024707295297670) (lf 963883583311200390) (lf 9003074085041039229124) (lf 3309867))) (node (node (node (lf 9731907719) (lf 1335403) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 6510223377) (lf 1080994218402152620)) (node (node (lf 14295670933) (lf 14227955796) (lf 14295670933) (lf 14295670933)) (lf 531454995955236886) (lf 122609976533143) (lf 2007267)) (node (lf 1368227) (lf 17248542909) (lf 15101321435) (lf 141304358985951)) (node (lf 128104447402121) (lf 745551) (lf 131407277777095) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 1794253) (lf 131407143297191)) (node (node (lf 756683911430455428) (lf 17046986878) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695672337) (lf 123709085573265) (lf 62129856897103)) (node (node (lf 47832446984199) (lf 125358687682646) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 9076798002144061472918) (lf 2023635)) (node (lf 29139809902597) (lf 17181425852) (lf 15101321423) (lf 9445881521099734106334))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 1433763) (lf 3984911095072614285324) (lf 7047274537)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 5839151123) (lf 140203773452463)) (node (node (lf 14429642887) (lf 139653278580836) (lf 14429642887) (lf 14429642887)) (lf 12685107379) (lf 16846135515) (lf 974903)) (node (lf 125906229436549) (lf 5167947781) (lf 53332622835744) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 6375989319) (lf 1080992019110461608)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 6863008549520194945170) (lf 119311307530389) (lf 132507192107217)) (node (lf 2214813717) (lf 12685107381) (lf 6510321741) (lf 1007675)) (node (lf 100617059377319) (lf 5302181895) (lf 1876069) (lf 3260709))) (node (node (node (lf 13355901063) (lf 14227767331) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 16040714383) (lf 62129722662957)) (node (node (lf 5704425491) (lf 1925187) (lf 5704425491) (lf 5704425491)) (lf 1098977826827436180) (lf 531476438915366982) (lf 974931)) (node (lf 122058542629014) (lf 1564847) (lf 53332690001999) (lf 2089087)) (node (lf 26940786647049) (lf 4765294601) (lf 9003074085041038983332) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 1925327) (lf 9076843046387410583718)) (node (node (lf 94567664820356) (lf 13087604776) (lf 94567664820356) (lf 94567664820356)) (lf 11879702697) (lf 132505178579089) (lf 69826438291535)) (node (node (lf 12282159251) (lf 131955757547606) (lf 12282159251) (lf 12282159251)) (lf 1107986125593821334) (lf 15101272279) (lf 2056371)) (node (lf 55528894275589) (lf 1597507) (lf 17114587355) (lf 9445881518900173848766))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 14027432077) (lf 860261)) (node (node (lf 114908697059465) (lf 125356405981236) (lf 114908697059465) (lf 114908697059465)) (lf 3691421747) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 14563844233) (lf 139653412798566) (lf 14563844233) (lf 14563844233)) (lf 16845889723) (lf 16846119067) (lf 7986798679)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 141302345474257) (lf 3350935))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 6375989263) (lf 1925227)) (node (node (lf 3025491222364862709779) (lf 139650191573046) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988906012708) (lf 119311307415701) (lf 132507191877809)) (node (lf 4093911061) (lf 69823216705591) (lf 761941) (lf 17114816699)) (node (lf 127005875314855) (lf 56630687948871) (lf 59930162274341) (lf 3227943))) (node (node (node (lf 22541129293831) (lf 15033172003) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 7583965263) (lf 7315693645)) (node (node (lf 5704687637) (lf 16107724912) (lf 5704687637) (lf 5704687637)) (lf 34638307680295) (lf 531476438915268630) (lf 1007667)) (node (lf 6509830161) (lf 140200551866551) (lf 69825364418639) (lf 69826975227999)) (node (lf 468400752277372936) (lf 43985163288584) (lf 56631493189671) (lf 3326271)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (lf 483375) (lf 1679437) (lf 7047274597)) (node (node (lf 113809185431687) (lf 125355600674856) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 1080978823360118928) (lf 110621361578709332567638062)) (node (node (lf 1761431) (lf 15033262176) (lf 1761431) (lf 1761431)) (lf 4228358203) (lf 6376104027) (lf 9224480056518695862450)) (node (lf 95119098552453) (lf 811075) (lf 17114587343) (lf 17249067233))) (node (node (node (lf 11074084997) (lf 10939924496) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 15906611405) (lf 7584161833)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 1744981) (lf 62129856946225)) (node (node (lf 118757323341960) (lf 17047576702) (lf 118757323341960) (lf 118757323341960)) (lf 1548349) (lf 6510321755) (lf 17114783959)) (node (lf 30239321546759) (lf 125907840311429) (lf 1153045214564942032) (lf 3227927))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 14966989007) (lf 1007723)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 32988905898004) (lf 9002984002601856041108) (lf 132506789224625)) (node (lf 414364153214615564) (lf 1432213954964701230) (lf 1008927827197329612) (lf 8255283261)) (node (lf 127005875298439) (lf 118211393151111) (lf 486445941139210276) (lf 3195179))) (node (node (node (lf 2751537157) (lf 15435874339) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 279253416822489110) (lf 135804250415303) (lf 549504032302579762)) (node (lf 417827) (lf 17114325175) (lf 12913288357382577635406) (lf 572024230804963390)) (node (lf 128104447402149) (lf 647245) (lf 4353900032388126785574) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 6241755205) (lf 7584161895)) (node (node (lf 11745222791) (lf 131952670539816) (lf 11745222791) (lf 11745222791)) (lf 11879686289) (lf 5839167571) (lf 132507192058031)) (node (node (lf 12282159251) (lf 126459138850916) (lf 12282159251) (lf 12282159251)) (lf 4228341787) (lf 6376087579) (lf 2023543)) (node (lf 125905424130181) (lf 1859779) (lf 53332690051105) (lf 3187075))) (node (node (node (lf 13221601413) (lf 9664225296) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 1695823) (lf 128108608659625)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 50583239802900) (lf 508967238281003056)) (node (lf 1270064576834265106) (lf 4094074925) (lf 53332555767885) (lf 16577650871)) (node (lf 56628540137479) (lf 1026937276495052932) (lf 6913040483) (lf 3326235))) (node (node (node (lf 10134610055) (lf 548899) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 16040714439) (lf 2056427)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 134702322458773) (lf 52232641470535) (lf 9445818464107209818288)) (node (lf 14966513807) (lf 17114325179) (lf 123160135106764) (lf 8188166204)) (node (lf 1384489) (lf 1035941177349128326) (lf 9003074085041039229092) (lf 3326251))) (node (node (node (lf 11342520455) (lf 1925283) (lf 11342520455) (lf 11342520455)) (lf 62125695688745) (lf 7583965201) (lf 1080994218401956012)) (node (node (lf 117110136283269) (lf 15772319828) (lf 117110136283269) (lf 117110136283269)) (lf 531458844581478422) (lf 9076798002144061571270) (lf 2007251)) (node (lf 1466531) (lf 17248542897) (lf 123710025162959) (lf 141304358887647)) (node (lf 97318121808009) (lf 876635) (lf 131407277777063) (lf 3162443))))) (node (node (node (node (node (lf 548871) (lf 3178833) (lf 548871) (lf 548871)) (lf 1044931881915957412) (lf 1925325) (lf 9076870068535266394310)) (node (node (lf 9887797121270329483268) (lf 98967321215016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695639569) (lf 132505178595473) (lf 62129856897071)) (node (node (lf 1252030384766599174) (lf 126458199326806) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 855784546461073558) (lf 9076798001593970114710) (lf 2023603)) (node (lf 55528894308389) (lf 140750240579760) (lf 17114603743) (lf 9445881521099734106302))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14027432133) (lf 7584161893)) (node (node (lf 26940249612297) (lf 116560312827956) (lf 26940249612297) (lf 26940249612297)) (lf 16174686353) (lf 102157552558725185994768402) (lf 131407143362735)) (node (node (lf 14429905047) (lf 15435915366) (lf 14429905047) (lf 14429905047)) (lf 12685107355) (lf 14832853147) (lf 8523800679)) (node (lf 6641602578041397330052) (lf 6778691653) (lf 53332488618016) (lf 3293443))) (node (node (node (lf 1105927) (lf 125353990062096) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 7449731143) (lf 128108541542568)) (node (node (lf 1812127763) (lf 12214689846) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 117112149942421) (lf 132507192107185)) (node (lf 4093911067) (lf 12685058221) (lf 794717) (lf 8523833435)) (node (lf 96218610196615) (lf 6912925767) (lf 59930162520133) (lf 3309861))) (node (node (node (lf 13356032135) (lf 14228414548) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 8781650092566125265038) (lf 7584194637)) (node (node (lf 46732801122323) (lf 1597547) (lf 46732801122323) (lf 46732801122323)) (lf 9002857884217955877012) (lf 423386199232135190) (lf 974899)) (node (lf 122058542629006) (lf 17114325167) (lf 69825498701911) (lf 69827243663455)) (node (lf 468400752277372964) (lf 5436399625) (lf 1892455) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 1794243) (lf 9076870068535266164902)) (node (node (lf 112161729912964) (lf 116559507521576) (lf 112161729912964) (lf 112161729912964)) (lf 132503030849705) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (lf 1107989974220062870) (lf 15101272277) (lf 1859795)) (node (lf 88255274378863047984037892) (lf 565315) (lf 140202699579599) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 14832738501) (lf 7047258153)) (node (node (lf 114910844559497) (lf 126455917625396) (lf 114910844559497) (lf 114910844559497)) (lf 3959857203) (lf 14698602707) (lf 1974385)) (node (node (lf 10067542152) (lf 16107044971) (lf 10067542152) (lf 10067542152)) (lf 12550824091) (lf 9224371956933029675162) (lf 7986798647)) (node (lf 1368103) (lf 97926681115943859833552900) (lf 141302345441489) (lf 3211529))) (node (node (node (lf 2617434119) (lf 139647641436176) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 7449731087) (lf 893035)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (lf 32988906012692) (lf 9003002018649834406084) (lf 141303419347177)) (node (lf 6241394709) (lf 69823216672815) (lf 761933) (lf 16846119099)) (node (lf 127004935774343) (lf 56630687883271) (lf 486445941139456068) (lf 3309863))) (node (node (node (lf 1140924423) (lf 15033720928) (lf 1140924423) (lf 1140924423)) (lf 11745419407) (lf 62128917192783) (lf 7315693613)) (node (node (lf 46732801122309) (lf 17046683715) (lf 46732801122309) (lf 46732801122309)) (lf 34638307680279) (lf 119311441748167) (lf 811091)) (node (lf 1335331) (lf 17114325179) (lf 105785658228184424664186958) (lf 69826438225983)) (node (lf 468400752277356552) (lf 57179302821896) (lf 61029808136231) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1335431) (lf 1335431)) (lf 876591) (lf 5436448837) (lf 7047274597)) (node (node (lf 11745239183) (lf 126455112319016) (lf 11745239183) (lf 11745239183)) (lf 11879686313) (lf 1080987069898670224) (lf 110621361574202983892762670)) (node (node (lf 12282159239) (lf 15772418144) (lf 12282159239) (lf 12282159239)) (lf 4094124083) (lf 6241869907) (lf 16443547861)) (node (lf 125905692598437) (lf 1614019) (lf 9371954918371161194702) (lf 17248952545))) (node (node (node (lf 13221568645) (lf 92368640737296) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 14832738445) (lf 7584161833)) (node (node (lf 936845489248256140) (lf 139650057355316) (lf 936845489248256140) (lf 936845489248256140)) (lf 92484965266054652776169490) (lf 51132995624981) (lf 62129722695729)) (node (node (lf 14496743560) (lf 139654083887216) (lf 14496743560) (lf 14496743560)) (lf 4094124085) (lf 6241869909) (lf 17114783927)) (node (lf 56628540153895) (lf 125908377182341) (lf 1153045214564909264) (lf 3277079))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 16040730831) (lf 1941739)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 9003002017000365523092) (lf 9445818464107210014928)) (node (lf 414364152811913228) (lf 1432213954964668462) (lf 123160135155924) (lf 8255152189)) (node (lf 6715398561535624495238) (lf 127007486173319) (lf 128108474425509) (lf 3244331))) (node (node (node (lf 2751602697) (lf 15436374118) (lf 2751602697) (lf 2751602697)) (lf 16040452239) (lf 53331750395921) (lf 132507057627309)) (node (node (lf 12147925125) (lf 125358553464916) (lf 12147925125) (lf 12147925125)) (lf 531458844581576742) (lf 119311441649815) (lf 2023669)) (node (lf 811043) (lf 17114325167) (lf 123710025195735) (lf 572024230268092478)) (node (lf 97318121824393) (lf 745549) (lf 4353927054535982366758) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 7315497029) (lf 62129454243881)) (node (node (lf 13892706439) (lf 139649252048936) (lf 13892706439) (lf 13892706439)) (lf 16174686381) (lf 6107603027) (lf 140203907735759)) (node (node (lf 14429642899) (lf 15301697636) (lf 14429642899) (lf 14429642899)) (lf 8254906427) (lf 4501428942933745877018) (lf 1040503)) (node (lf 99517413499013) (lf 1613893) (lf 53332689952801) (lf 3195139))) (node (node (node (lf 11074183301) (lf 13087408144) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 5436465223) (lf 132506789404841)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 46734747664404) (lf 508967238012370992)) (node (lf 12550627475) (lf 4094074925) (lf 6510321749) (lf 2056315)) (node (lf 88858040197222780681601030) (lf 1630279) (lf 106993846205060452603936802) (lf 3178789))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 13893165199) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 52232641470487) (lf 9445818464106941382832)) (node (lf 14966841495) (lf 12819292335) (lf 1826911) (lf 8188035132)) (node (lf 26940786663461) (lf 1035945575395639430) (lf 8707908163813707907236) (lf 3178801))) (node (node (node (lf 9731907717) (lf 16107044899) (lf 9731907717) (lf 9731907717)) (lf 62125695688721) (lf 62128917192721) (lf 1067481769849749676)) (node (node (lf 954862087049461892) (lf 131955623329876) (lf 954862087049461892) (lf 954862087049461892)) (lf 4353710854812276670486) (lf 8191327264458147414166) (lf 2007219)) (node (lf 1859747) (lf 17248526513) (lf 140202833862871) (lf 141304358756543)) (node (lf 128104984289445) (lf 12175328519692063703106) (lf 135805324288167) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139249cc3c709c9 0x24f61e6893b8aca 0xc1e1838707061d 0xb7e16f86ff05d1) (w 0x1dd2174c2b90615 0x1274274430f8e82 0x1d6c37584ba927f 0x250e1b3822e9283)) (q (w 0x1bac3ba435d86ba 0x1e542dc49458dca 0x13b437284e6928f 0x1cd42c784fc89cf) (w 0x25261e384e689db 0x177e2ef86fb0bc9 0xd3c2f2c1b105ed 0x1efc3eb818f0436))) (q (q (w 0x1e6c3d0879d0f46 0xe024a5c72b0016 0x1c44304494d83ee 0x1c2c3c2494f8e0e) (w 0x1bb417c49518e0a 0x16142bd841292a7 0x1b9c37984e892ab 0x136437e84d092af)) (q (w 0x136615682f889a3 0x14024acc49d0979 0x257608a895b8e6a 0x7a4afc7410ebd) (w 0x14124b0c10b0222 0xb8a27fc4ff0e0a 0xafc0a145058dee 0xd9411749638582)))) (q (q (q (w 0x16f42f8435b86b6 0x259e07d84d292cb 0x5824b4c8330ffd 0x143c449496b86d2) (w 0x1e542d9496d911e 0x256a4b8c58712df 0x229c45b84a90b26 0x186c35f49739152)) (q (w 0x25de1b4878892eb 0x174a4bcc375060d 0xdd4185497b8dde 0xc2a4bfc73712fb) (w 0x1d043b849818e7a 0x261615682d09307 0x1dc24c3c5810a01 0x262e27289898dd6))) (q (q (w 0x8ba4b3c71b12cd 0x5e40c9819b1242 0x263e30a8910931b 0x41a4c8c71f0ee5) (w 0x1c1c17147b38f66 0x265614b822e9327 0x265e01280231309 0x221a4ccc2a30715)) (q (w 0x1ee24cdc88f01f6 0x3ec48047a98f52 0x3ec47f47b9916e 0x2044401499d916a) (w 0x267e10d83ff0fb6 0x3d44d0c2bd05c5 0x1124227898a9347 0x113e15183828893))))) (q (q (q (q (w 0x1f724c5c3690711 0x134a3eec21b0f5a 0x1cdc18549a58952 0x26a60e58306934f) (w 0x127425f49ab86c2 0x26be160830a935b 0x25724d8c6f10ba5 0x20bc3da495d8b26)) (q (w 0x1eee3d687ba8f6b 0xc1a4d9c241045d 0xdb411749b5838a 0x26e638984d6936f) (w 0x83a4ddc3610615 0x26fe0cd89bd8546 0x82a4e0c5bd0ba5 0x13fa4e1c17902f6))) (q (q (w 0x1d1c3ba49c58b02 0x1c14389830c938f 0x1f6e3ed821a9393 0x16da4e5c5310b71) (w 0x10bc20949cd8b0e 0x16dc2dc845b0a42 0xa5c0c9820e939f 0x21ac46a896093a3)) (q (w 0x219c4b049d3822a 0x1cf4186496191a2 0x5ec0be885b13ab 0x27661a0875e93af) (w 0x19843b149db8a8e 0x277e1db84d493bb 0x278613682650701 0xb323a7c74f0e29)))) (q (q (q (w 0x25a441249e38682 0xfaa4f2c69307fe 0x20bc3d049e7873e 0x27ae00587d713d3) (w 0x176c2f0824d0cf9 0x91c126820e93db 0x14c426b49ef8cfa 0x2c4f4880093e3)) (q (w 0x1c343c749e987fe 0x27d61db89ec93e7 0x20024fbc2ad0599 0x1ba42e849f9905e) (w 0x27f619a875c93f7 0x27fe394856709c9 0xbda500c33505c5 0x1eb43d54a03855a))) (q (q (w 0x1eb615e80de8f57 0x12ec502c6ef0b9d 0xdac124822e940f 0xae417482e505c6) (w 0x282e15f87149413 0x18ac506c18703cd 0x284615f822e941f 0x284e24e872909c9)) (q (w 0x12f250ac7410eb5 0x28662a08a1781da 0x286e0c386310ba5 0xe1a50ec73109c9) (w 0x19844654a1f866a 0x127450e4a219186 0x288e23c85a6943b 0x1b6422986770825)))))) (q (q (q (q (q (w 0x1b5a33bc3990dbe 0x19fc123c6df048e 0x1d341174a258dae 0x28a61d384ba944f) (w 0x1d6a515c4690b4d 0x1e840054a2d8cbe 0x9941c147a18f46 0x1bcc25e47a384da)) (q (w 0x10ac33f4a2f85a2 0x1d3a33fc6d90dbe 0xe9c456474f895e 0x28ce3ee882c9463) (w 0xc2a51ac41f0eb5 0x28de0bd81d11422 0x8ba51cc2b905c1 0xd2c3b94a3b8392))) (q (q (w 0xfc251fc381147b 0x86a520c4790c6e 0x11ec2d349eb93d6 0x29161cf85e09487) (w 0xb0e3a682c30e29 0x86a523c47907d5 0x1bc417b47d78fae 0x12f4375875a9493)) (q (w 0x293637485ce9497 0x8ba400c80107fd 0x1bac3af4a4f868a 0xfaa529c4bb14a3) (w 0xb8a52ac3a70c52 0xe7c25f4a578492 0x296e29e84ba94b3 0x1e6e3ce879b0015)))) (q (q (q (w 0x12f23cec3610701 0xcd41c04a5d8a82 0x29862a085a294bf 0x289a509c5671425) (w 0x16343c74a278cba 0x29961cf84ba94c7 0xbd617e86e705e9 0x134a17ec2ad05f5)) (q (w 0xbea373c0e10a62 0x1782533c4eb0de6 0x1bcc2754a69876e 0x29b6330875a94d7) (w 0xb3c537c6ed0ebd 0x29ce1db84d094e3 0x1c5253ac0e109ad 0x256253bc4ad0582))) (q (q (w 0x4040974a798a82 0x29f604180b894f7 0xb3a53fc73109d5 0x2a0e1a08a8181da) (w 0x1402542c0e10979 0x14c43ad4a878952 0xcc419787149513 0x19a419f875c865f)) (q (w 0x2a2e035812e8663 0x25a44074a8d8202 0x15d62ba896987fe 0x13aa547c26f0145) (w 0x1bac2724a918202 0xdd44f9897e9527 0x293a54ac11313e7 0x7441718a4f868e))))) (q (q (q (q (w 0x29f61528a7c952f 0x2a662f084310bb9 0x135254dc39f09a1 0x15343af4a9d8952) (w 0x1742550c341153f 0x2562551c2d10de2 0x2a9e0768aa58a9a 0x2aa636f842b0db1)) (q (w 0x13ac555c6ef0be1 0xe141488a4e955b 0xa741ae4aaf8712 0xfc2558c3850716) (w 0xfc2824ab388fa 0x141637b82b91472 0x1dc255ac0970171 0x153425e4ab78d06))) (q (q (w 0x2aee352822e9573 0xe1413582430551 0x15f427e4abd8712 0x2b0634186be957f) (w 0x1cf409084b10a05 0xe9c4bd84be9587 0xe2c12082de958b 0x2b262c38788958f)) (q (w 0x2a7a565c5bd0be5 0x6a41704a9f8e82 0xc32566c2210576 0xb7a567c06500ce) (w 0x11743564ad18302 0x1a34347899e95a7 0x2b5e37785f495ab 0x4da56cc5c10c11)))) (q (q (q (w 0x1a0c2f94adb80b2 0x4e401a82e495bb 0xa4c1c44adf81ee 0x2b8e2af85b695c3) (w 0x255645288b312a9 0xe141c5829f06b5 0x2b9e24185b695cb 0x275a574c5810b6d)) (q (w 0x15f42db49d78236 0x11a44e54aeb8906 0x99408b81d89397 0x2bb6184830b02f6) (w 0x1d72577c341153d 0xefc3084af18cc2 0x16e257ac68115e7 0xd2c1874af788d2))) (q (q (w 0x1e1c2fe830895f3 0x19842ea4afb86c6 0x4dc019813295fb 0x2c0629884d095ff) (w 0xe22581c47d07e5 0x293c1ad8b0584ca 0xa741ad4b07868e 0x9e2584c3850716)) (q (w 0x2c1c1ad8291012e 0x2c1e5848347149e 0xd641af829f045d 0xc22585c3850716) (w 0xf1c2fa4b0d83a2 0x17c2588c5bd161f 0x2b5c2754b138d02 0x1b6258bc3c7162b))))))) (q (q (q (q (q (q (w 0x14c44af4b198f2e 0x2c7638f830e9637 0x2c7e39b83630611 0xce019803505bd) (w 0x1392590c0e115a1 0x2c8e1e38ad795ae 0x9b4182806303ad 0x23fc34188f8860b)) (q (w 0x2c9e1e384ea964b 0x26ca594ca9f11f1 0x16c30649b384ce 0x24fe391893e9657) (w 0x2c72596c0fb09a9 0x1a0c4c14b2f8abe 0x2cce30886489663 0xb8255ac37f1569))) (q (q (w 0xb9259ac6fb0e22 0x2cb259bc6fb0e22 0x23a59cc71b0952 0x1eac0054b3b8872) (w 0x2cf62bb84fe8f57 0x170431d87390c19 0x2d0603b83f2967f 0x1b025a1c293149d)) (q (w 0x2c141844b4588fa 0x18bc4914b0586be 0x7541864b478c6a 0xe241af8a4e9693) (w 0xf1c2fb4b4b8716 0x26de1b989b6969b 0x2d3e38c81a505c9 0xc325a8c2710611)))) (q (q (q (w 0x2d4e15c82e904da 0x1b725aac47d1581 0x1cec1744b578cbe 0x2d6e19a8a9e96b3) (w 0x256a52bca5705c9 0x1a0c35e4b5d8afe 0x2b4619a8ad096bf 0x1c525b0c6810f1d)) (q (w 0x9bc0b44b638652 0x17d25b2c371060e 0x6841704b678b7a 0x28265a98a0896d3) (w 0xba2588c72d1621 0x1e1a5b5c3630e6e 0xa1c47f4b6d944e 0xd6c1c44b6f9082))) (q (q (w 0xf1c34185f696e3 0x275e17589d696e7 0xd225bac26b144d 0x1e1a5bbc21d044e) (w 0x17043034b798e1a 0x2df601b84d496f7 0x1c1437b80f90272 0x2e061b0830696ff)) (q (w 0x1e343c486a1144d 0xffc4fc87f29707 0xae4089897e93f3 0x2d2c5a18b0a970b) (w 0xd1c14f838a9687 0x2e1e38485e29697 0x289c117836f0f11 0x1e2c380878c9713))))) (q (q (q (q (w 0x1e3602f8a8e8f17 0xb12182c17b0609 0x19743a842c582fa 0x1aae32c86aa8ea3) (w 0x170a1eec39907b9 0xe641ed45c3873a 0x12ce1cd84b287b7 0xeea1dcc3970771)) (q (w 0xe5c1de43bb872e 0x75e0bd81d6877b 0x7620edc17b03b5 0xe641ef41d982f6) (w 0x1ab632c86ac87bf 0x19ea33ec6570cf9 0x5e40d4467b8cae 0x69e0bc81a68353))) (q (q (w 0x6b20d5c1790355 0x142c59c41ad82f2 0x26ce0bc89b2951f 0x19c2569c65915a5) (w 0x5cc0df46718c9e 0x70e0b981c2837f 0xada0e0c1730381 0xe4c25342b782ea)) (q (w 0xebe1c783ae894f 0x1a521e8c39107a1 0x194434b46958ca2 0x1a4632886908d2f) (w 0x16fa349c6510d25 0x5c40c745bf8ca6 0x6460b88190831f 0x29a24d5c1231355)))) (q (q (q (w 0x1c6c5964a698e2e 0x2c4630b8b10965b 0x24f259cc72d1271 0xe5c4e7493d8e5a) (w 0x28de39d8a36939f 0x27ba33bc2230ced 0x8ac56649ef8cae 0x11262b68448959b)) (q (w 0x2bea4fac71713e9 0x194456a4afb8e6e 0x2d5630e8b5495ab 0x252a593c72d164d) (w 0x1e9c005494b82e2 0x1e7e3cf800a8f4f 0x86a005c7a50015 0x1f5410d47a58fa6))) (q (q (w 0x86e3ec821a8fa7 0xada3eac7e3056d 0x1ff41ff42b78fca 0x1f8e3ff83fe8fb3) (w 0xffa3f2c80307fd 0x203425343ff900a 0x1ffe40484a68ffb 0x16fa253c80b094d)) (q (w 0x206c2df4803902e 0x202640a85be900b 0x16fa405c8190b7d 0x20c441145bf9026) (w 0x1e9641887a4901b 0x16fa3ecc8310fb1 0x20cc3e045bf9062 0x1e7e419879e8f83)))))) (q (q (q (q (q (w 0x1f8a3e9c8330fa5 0x20cc40447e39066 0x1f0e41787c29013 0x1fca3e6c82f0f99) (w 0x20bc3fc47f3905e 0x1ffe41787fe8ff3 0x1f12401c82f1005 0x20a441347c59052)) (q (w 0x2e414800a9027 0x1fd210dc8290435 0x20443d347f59022 0x1f9640887e48f4f) (w 0x1fb23fec8110ff9 0x1fbc3e447ed8fde 0x1ef63f787bc8f93 0x1ec23e8c7ef0fa1))) (q (q (w 0x23a400f47b18fde 0x1026204801e8fdf 0x7a1cdc39b003d 0x217c00f4397872e) (w 0x2056473801e9023 0x7a1c6c38d003d 0xe7400f43998732 0x100e201801e873b)) (q (w 0x7a207c40f003d 0x237400f4817911a 0x206e468801e9033 0x7a411c8f1003d) (w 0x235400f482791da 0x20be45d801e9053 0x7a418c8e1003d 0x229400f483391b2)))) (q (q (q (w 0x7e41f801e90bf 0x104a00ec01d0825 0x4c209483f90c6 0x6600c84128027) (w 0x1fba209c87d107d 0x5fc2e147ef90fa 0x20460b788108b87 0xe3240ac87b1029)) (q (w 0x5fc1ce438d90c2 0x20160bb8804873b 0x16fa405c1771015 0x5dc40445bf82ee) (w 0x200e0bb88029013 0x206240bc853102d 0x219c40d481990e6 0x208e44288229037))) (q (q (w 0x20a2413c881104d 0x216c417482990d6 0x20c643b8830905f 0x217a419c86f1065) (w 0x20d400f483f90ae 0x20d651b8306803f 0x2a8a224c7290891 0x197c2f1485f830e)) (q (w 0x1c3c446c76310c7 0x1c5c26884d50a62 0x22ee0c385d4914b 0x23460c389b10599) (w 0xb9452b80350351 0x45c086839691ab 0x237639d860c91b3 0x122436b48e1839a))))) (q (q (q (q (w 0xab416748e78ce6 0x66c15e82e491d3 0x23c64db89a691db 0x26c607980f9102d) (w 0x1e8251bc3c7115d 0x13a427384a50792 0x22d434188ae9547 0x2e361d389249717)) (q (w 0x24925c7c19905c9 0x18b44614b918c5a 0x2e5631688f69727 0x13444b384ad072d) (w 0x2e6631688ac972f 0x82c184836d1365 0x1a6431f894f041a 0x205a5cdc1cd0e6e))) (q (q (w 0x20fa5cec117021a 0x2e8608b8b9f821a 0x18225a2c6331689 0x2e9634c8ba3839a) (w 0x2e9e39b86410b82 0x2dd63c5824316e9 0x135a5d4c1870599 0x1bb45d44bab873e)) (q (w 0xfc1704bad95e2 0x2b3656682bb175f 0x2ec62e886e90eb5 0x27a6250849f13d1) (w 0x174a5d9c47907e5 0x1bbc16f8bb58302 0x2ede26084bb01c2 0x27aa5dcc55f0a0d)))) (q (q (q (w 0x79a5ddc1b30372 0xb8a5dec181035e 0x8ba566c2bb159a 0xe0214ec29d0522) (w 0x6dc2f94bbf8696 0x271a5e0c5bd0d06 0x11d41ff49c78ac6 0x1d1c28f447588de)) (q (w 0x2f160db8aca9787 0x2f1e340855f0f09 0x2f2632786510d79 0xbe25e5c5410b4d) (w 0x49c4dd4bcd856a 0x1bd25e7c73d0572 0x38425f45c78b8e 0x2f4e29984ba97a3))) (q (q (w 0xd4e1a9821506ad 0xd5e1b083691199 0x1e3a5eac6f305f1 0x9040d44bd78b26) (w 0x2f6e219808e97b3 0x2f025eec1b70be9 0x1bb417b4bc18e56 0x2f861d383f297bf)) (q (w 0x208a5f1c1b505f5 0x2f9649a80130032 0x1aea5f3c369070d 0x21c25f4c64f0ca2) (w 0x2fae0b881770ba2 0x173a4f8c0e113e1 0xe5446d8bed8cc2 0x19543ae4bef871e)))))))) (q (q (q (q (q (q (q (w 0xd841c44bf18c9e 0x23dc3a08af097e7 0x198429f8bb097eb 0x2ec25fbc17110e2) (w 0x1d0c23a4bf98a8e 0xd5410d87e888eb 0xd2c1c34bfb862a 0x2ffe32a875a97fb)) (q (w 0x1d7a600c2b30de9 0x301619d8c038e8a 0x1dca603c7350f1d 0x12ea604c25904b6) (w 0x3022605c393071e 0x2f7e12c825717be 0x1f7a606c79317cd 0x201a607c28b0f4a))) (q (q (w 0xae41714c118fb2 0x305632985d09827 0x305e12c825705e9 0x2ffa60cc25905ed) (w 0x5c40f54bff8c9e 0x8d43b14c1b82e6 0x105c526875a983b 0x1442fa4c1f8cda)) (q (w 0x96c12b8aca9843 0x30962de85d09847 0x309e222844b0be1 0x1e22610c04f1841) (w 0xb42e94c298b26 0x30b61a582f69857 0xc42617c5bd0b9d 0x1dc2618c73d024e)))) (q (q (q (w 0x1e2a619c6550ca2 0x16f46104c358d32 0x1c845b34c378e42 0x30563278c1496cf) (w 0x30e633782350eb9 0x1d722e4c5c90de9 0x11ac1f84c3b949a 0x30fe0218396987b)) (q (w 0x30e2620c7590ba9 0x1bd261cc66f13f6 0xac0f54c43896e 0x7400c8818988b) (w 0x8dc60e4c478026 0x31263908aca983b 0x7b2625c73d05d1 0xd2c3ba4c4d835e))) (q (q (w 0x30fe0bc8c3e989f 0x4041df855f09fd 0x213c153893698a3 0x193c32985ce98a7) (w 0x315e3a4877298ab 0x316626a842f0ab1 0x316e20b841b1281 0x31763f2881f0ce1)) (q (w 0x20b43494c5f847a 0x318e3a1875e98c3 0x319634e81d10c11 0x20a25e2c7251789) (w 0x242c00e80130032 0x31a6254850698cf 0x12ea635c1490a3d 0x1b8c3bb4c6d893e))))) (q (q (q (q (w 0xd745c147778ef2 0xd745b647798f26 0x31be3c9829f0526 0x1a4a638c1b703d5) (w 0xefc27f4c739056 0x135421783ba98eb 0x3c07a8c7789a6 0x31ee205855898f3)) (q (w 0x168a63ec4b10a0d 0x158c3f24c7f8a8e 0x158c4004c818ad2 0x127c5e94c838ad2) (w 0x24d400e8be497a7 0x32162c9890097cb 0x2f72643c59311dd 0x49c4bf4bdd8e5e))) (q (q (w 0x322e34b86bc9913 0x293a646c45d0f1d 0x2c245838aaf04ea 0xa7c149822e960f) (w 0x19743c289349613 0x5f40bc82e0991f 0x323e32c8c8e9923 0x1bd2649c70d05c9)) (q (w 0xcd45294c9585de 0x19845034c97976e 0x2c1c4204c998a7e 0x212a64dc86711fa) (w 0x644134c9d854e 0x1d6a64fc931003a 0x9c40eb4ca18e86 0x170a651c60d0c0e)))) (q (q (q (w 0x1dec38a45c38cb6 0x329607a84d48ef7 0x79a5d7cbaf05c5 0x14943a84ca7836e) (w 0x32ae258839a9953 0x1d7a644c2b91911 0x25c05b4cad8e7e 0xdc45864295852a)) (q (w 0x5cc0ba82fa961b 0x6ec5198694995f 0xe8c33685ce9467 0x32ce60588ce9963) (w 0xeb633683ad1281 0xbda104c1db0411 0x6f417d4cb58376 0x110c21f85f0996f))) (q (q (w 0x32ee1df83ea9973 0xfaa65ec8250d29 0x1b6a65fc391071e 0xc22660c63f0d32) (w 0x197c3b14cc3838a 0x331e2c484fc998b 0xf725d2c63f1749 0xf6a2fdc5fb08ba)) (q (w 0x13ee032845b09f6 0x155a664c0db0965 0x19c22abc55d080a 0xc4047455d903a) (w 0xc1a018c0b70172 0x9cc051408f8202 0x2cc2665c16502c6 0xd1c5634b318e4e)))))) (q (q (q (q (q (w 0x205a563c79506ba 0x1392666c10b0222 0xe9c64b4ccf8abe 0x2d2639d8b48992f) (w 0x33461d386611875 0x31ba669c11b0265 0x50a637c7330d32 0xe9c1f74cd5864e)) (q (w 0x336602d83dc99af 0x336e28085030afa 0x33762868115130d 0x2caa66fc65f0bbd) (w 0x1643084b2b80b2 0x338e08d850099c3 0x339644a86271139 0x19c138860503b1))) (q (q (w 0x33a623c85a499cf 0x140a675c07f0271 0x205a676c11b1392 0x44409b4cef80fe) (w 0x17c2679c07b19e3 0xaa267ac6850786 0xd741c24cf784d6 0xcd46624cf99696)) (q (w 0x1c4416f85dd19f7 0x33f638c8b4f034a 0x33f267fc621112d 0x17640d44cfd81ee) (w 0xf1c1f54d018086 0x4cc02b81389a07 0x341e3c9898a9a0b 0x6a2684c72309d1)))) (q (q (q (w 0x34361728d0b94ae 0x343e137873b03b1 0x33a25afc61b16bd 0x151c2d04d1182da) (w 0x345638d82e29a27 0x40418381af15ad 0x1c8c58e89490696 0x257a56bc3c70c42)) (q (w 0x6842ee4d17866a 0xe9c5db4d198cea 0x3476319889c9a37 0x168268fc5471a2d) (w 0x17042ee4d2188f2 0x34963168c969a47 0xc3a693c07f025d 0x9d45a84d298e52))) (q (q (w 0x34ae254850296a3 0x34b607e80f5102d 0x1a945bccb79163d 0x18c0ec4d2f83a2) (w 0x34ce23c86c09a63 0x114269ac6890ee1 0x1a241e084498892 0x2ade3938ab688a3)) (q (w 0x174a69bc7c31001 0xa741c04d39874e 0x5ae0a1816a9a77 0x76269ec3591365) (w 0x4a46954d3f84ca 0x281650284be9a57 0x26426a0c3a70981 0x146425e49918e82))))) (q (q (q (q (w 0x5d417b4d438a2a 0x189c5f74d4582e6 0x153425d4bef91b6 0xe1419589b29a8f) (w 0x1d044774d498716 0x16cc6a6c7951a97 0xab439282f89a9f 0x354e2e087149aa3)) (q (w 0x302a6aac7410de9 0xaf461f4d578a7e 0x135c6acc2df05c6 0x346068838c9ab7) (w 0xe4c6aec2ad0de9 0x1a843c54d5f872a 0x358e13b81689ac3 0x3426b2c3670f16))) (q (q (w 0x27fc47740d181f2 0xe3c1c984be9acf 0x355c4674d6981da 0x237c30a85f09ad7) (w 0x23bc3c286810d32 0x2fbc47586f50e82 0x236c1ca83930722 0x236c4df88ea97df)) (q (w 0x18b4319806b1116 0xfac1f686130c72 0x259a4dfc38f0722 0xd0447449678a1e) (w 0xe443198a469adb 0x189c2e74d6f871e 0x16c26b8c395071e 0x19846b84d738a1a)))) (q (q (q (w 0xe4c1c88a909ae3 0x35de0cd82de9aeb 0x35e639986990f09 0x257218cc3191801) (w 0x16c26bdc4a90a16 0x18e44454d7d88d2 0x1ac0408d7f87de 0x18226c0c38f0722)) (q (w 0x160c3c54d8383e2 0xe326c3c69f1b0b 0x120c6c4c01d0026 0x233c2988c0a9b17) (w 0x363638c88ec9817 0x4bc03580831afd 0xe444df847b107a 0x20c41e49bf871e))) (q (q (w 0xfb431c847b1116 0x1ac28788d707de 0xe3c1c8812f0266 0x36040974d7f81ae) (w 0x22e43928d749b1f 0x3446bf838d1b1e 0x45457f4d759816 0xe346ba88d30a16)) (q (w 0x35d660580d11afe 0xe3c1c8863907dd 0x363e39c85029aff 0x1a0434c85f111bd) (w 0x23bc1b487930f16 0x23ac27289ff0abe 0x235c46986391ade 0xe4c1c8850f0a16))))))) (q (q (q (q (q (q (w 0x13aa6c8c725072a 0x1c941c888d314f6 0xe3c46784bf01c2 0x150446b4d938726) (w 0x1ac6c98d958a1a 0xe3c1c8863907de 0x36466c88cb3119e 0x11a447587970b69)) (q (w 0x1ac1f783ed0c66 0x1394080855f025e 0xe44469851109d6 0x3846ca838f0726) (w 0xe4c4678cb3097e 0x262a1f6c725071e 0x36563c98d938546 0x27fc6b788ef11d6))) (q (q (w 0x143c28588d711a6 0xe446c8888b07da 0x40409943ed8726 0xe4c1c884eb1b23) (w 0x4e26cbc0d10e4a 0x236c31683ef00d6 0x234c25484d30e2e 0x3441c783911b2e)) (q (w 0x36041c640d187da 0x35e099813901ae 0x35a6a7c57f1a9d 0x2f4445c8d7507da) (w 0xe3c1c980d1119e 0x362a068cd751172 0x352416f40d78912 0x35262c3878a97a3)))) (q (q (q (w 0x35d634f85950f15 0xb3a6c0cd6f11ad 0x4044c34d8b8682 0x116c2814d9785f2) (w 0xe4453f4d998a02 0x20c0974a7f8726 0x134c21784d49b37 0x316662c84d29b3b)) (q (w 0x134206bc8e501ad 0x1942804d9f8aa6 0xf5427f4da189fa 0x1d542e74da3824a) (w 0x49609285068eab 0x22926d2c3b90bc1 0xb34167818101c2 0x369e07082ce914b))) (q (q (w 0x2e4122832b1285 0x20f404980b302d2 0xfbc234847b00d6 0x23944308391197e) (w 0x73c56c40b3871e 0x237c46d87330d32 0x18e4310862d1116 0x4042af80b30c26)) (q (w 0x35bc4758a7f09ca 0x2ce39283930722 0x359a122c07d0419 0x3441c983910166) (w 0x1c944a940b39172 0x250e3928d5e907b 0x254e28580fb0265 0x35aa6afc35b0701))))) (q (q (q (q (w 0x1d044a188a312a6 0x254e47788d30232 0x234c4a98d7b1ad5 0x2ce45c80d10166) (w 0x254e295852709a5 0x16ca643cc8711a5 0xe4c1c883ed199e 0x18cc4754ccf8e4a)) (q (w 0x29fc4694cbf997e 0x222a6b3c1010232 0x35ae035807d1afe 0x302e2878c0b07d9) (w 0x359e6b58d67026e 0xe1a6b5c6831321 0x359c46b4d7f8d9a 0x2ce45c80d10166))) (q (q (w 0x22e2068c5870b69 0x66c1724c0b9816 0x36a63cb85b89acf 0x15ec06bc01901ad) (w 0x16e42d984890906 0x36ae605879711ca 0x3c415e84b101bd 0x646c44dad821e)) (q (w 0x81c13683889b13 0x120c47280d69b5f 0x2bac6c440d78852 0x16dc2af84e511a6) (w 0x32cc2a8855301ae 0xe4c47283910f2e 0x14c460588b90e4a 0x23946c44cb39b56)))) (q (q (q (w 0x36ae129867c9b13 0x4c26d8c5c10bc1 0xe441f74db380d6 0x4e40358db5871e) (w 0x32cc47586331816 0x3ec25f88ce9967 0xe3c1c98cb301c2 0x233c6b488a29967)) (q (w 0x115c3c54db79966 0x353c4694db988aa 0x333e4a18d4b199e 0x15422c80ad1995) (w 0x333a056c1630262 0x228c4a18c0b1a9a 0x32fa665c8b91966 0x36d206bc46901ae))) (q (q (w 0x29fc31981011b66 0x1e444758d7b11a6 0x3842c180d70b6e 0xd043a082cf11de) (w 0x332c2a885531b12 0xab46058db71286 0x35e65988a31172 0x302e1ca83931aa9)) (q (w 0x3682659c0e11ad9 0x7743234cbf895e 0x464087838c9997 0x17c40c58a32999f) (w 0x1bd42e9874516ce 0xfe41c886151816 0xe3c471885d0726 0xab43928d71072a)))))) (q (q (q (q (q (w 0x1e4c5f7485d9172 0x171439f82ad0abe 0x23ac42e88df0e66 0x1d0447787251ae2) (w 0x234a42ec8b91286 0x28ce27288e39af6 0x1c941c9839110ba 0x22e44a1874111de)) (q (w 0xe4c1c88a3290bb 0x277a519c8b90e4a 0x1cd42808ccf01f2 0x277e38b850b0952) (w 0x2fbe2af87930f11 0x4046a5c36902c9 0x277c4698a7f1a9b 0x23bc0598a330abe))) (q (q (w 0x236c45c89430e82 0x333c4df485d90ba 0x3ec06b88d7076e 0x45409849df951e) (w 0x28cc01b83ba9467 0x12a45478d9d13be 0x1394469850b13bf 0x22e439283930722)) (q (w 0x277a667c71b01f6 0x23ba4efc0fb0e36 0x234c4ff8a7f1a9a 0x2cc1c9839113be) (w 0x333c2af80d711ae 0x4044df49df9172 0x277c28588d314fe 0x235c42e88a301f6)))) (q (q (q (w 0xe3242ec8b901ae 0x13f24dfc07d0102 0x1564205852107ba 0x12ec4674ccf9b3a) (w 0xe3c1c9853110ba 0x353629f84ba90bb 0x353e06b8d5711ad 0x22e442e83ed13bd)) (q (w 0x228a1f6cd4f119e 0x217645c83ed1966 0x4c40808a7f11c5 0x355c4678db500d6) (w 0x235c1568c0b11de 0xfb4451872501ae 0x352a42ec85d1172 0x29fc27281010abe))) (q (q (w 0x23bc42e850b11a6 0x2cc1c983911816 0x228c6ab88cf055a 0x235c45c872507da) (w 0x139464340b381ae 0x280c1a58bef0f1e 0x1ccc34c8609035e 0x1cfc3a085c111de)) (q (w 0x250c47588df11b6 0xe446b786210c5a 0x1c941f688a30726 0x184c06b88d71172) (w 0x40417d40b38166 0x3ec28589a481af 0x2176257850087db 0x22e6257858b0a01))))) (q (q (q (q (w 0xc3418382bf1365 0x222c0e6820b041a 0x2394310863911be 0xb0418648e38166) (w 0x237c44581cd137e 0x250e05986210c72 0x4da4d2c73b11bd 0x13aa4dfcdb500d6)) (q (w 0x40408d88d30e46 0x29fe1c9839113bf 0x157c5f7c4690b69 0x321e070812e9817) (w 0xe4c6da806b097e 0x250c4714d4b871e 0x250e6a588ce91c7 0x1a526a5c6211a95))) (q (q (w 0x204c2fa85f104be 0x13ac08387b71ade 0x1c1c983f90722 0x2cc17583950012) (w 0x235c46989ff0c42 0x352c467850f0a16 0x2a52003c3930722 0x157c2b388ef0d32)) (q (w 0x237c27280b30e76 0xfe6389830a8013 0xb92409c1cd0619 0x4d254ac0fb0e36) (w 0x33b26a5c0370082 0x33b639e805900b6 0x26fa6a7c50f1b01 0x2a1a6a7cd4f0c66)))) (q (q (q (w 0x1c0044a878e7a 0x142c46b88d30e46 0x23ac1c983910a1e 0x269447140079a9e) (w 0x2605986130c42 0x1e0048007137d 0x4da471c72309c9 0x29fc00348eb99da)) (q (w 0x277c00489430166 0x1e05983930722 0xae4004c71905c9 0x66c07882e49287) (w 0x92c0d349a58e32 0x277e0d785f8937f 0xbea53fc19b1285 0x7440d4d4f92ae))) (q (q (w 0x355647e80190026 0x355e07880f71035 0x13fc28083d91955 0x9ac3564cab8e72) (w 0x66c15d82e09adf 0x265614689949ae3 0x13aa6c0c73b0611 0x1ccc3034d89893a)) (q (w 0x182c39c83da9b67 0x14541ff4db58c12 0x1cec5054db78842 0xd341a7899e9417) (w 0x36f602181a69b77 0x17c42fa825f037d 0x37062e088e09b7f 0x1eaa67ac61d19e9))))))))) (q (q (q (q (q (q (q (q (w 0x294a6e1c0e701de 0x3d43d64dc58a7e 0xcac0a147ad895a 0x1884319892a9b8f) (w 0x372e191822e9b93 0x327e4988013193d 0x1d7401587ab1b6d 0x3736166875f059e)) (q (w 0x1e346e7c113060d 0x1cd42578cc68f1b 0x371e6e38162998f 0x276a6e8c0f309a9) (w 0xcfc3af4dd38e82 0xf4c23185069bab 0x144409944638146 0x46c28684fe9baf))) (q (q (w 0x376e33c85e29bb3 0x18f46e04ddd876a 0x4145f1818e9b83 0x1f6c3eb87a70f86) (w 0x378611d87629bbf 0x378e13b84650d55 0x378619f8de10599 0x13aa6f2c70d1609)) (q (w 0x379e08282fb00a6 0x20426f4c2bd1021 0x23b603e808111da 0xae438d8a970611) (w 0x2a5e39d887902de 0x18544288a7f10e1 0x12745934deb8c46 0xb8c06788109bdb)))) (q (q (q (w 0x37c607b8b4e9bdf 0xae408b810d1022 0x330e1af8cc29be7 0x5dc0b9872d161d) (w 0x2fae3308bea9beb 0x2da41174df790e2 0xba45a98359149e 0x21e40b78df71be6)) (q (w 0x159c56b4b698572 0x37de08d850295af 0x18ec3208acf03b1 0x2da42af887f0a0e) (w 0x2d4c186834b163a 0x1274434873d05d2 0x184c37a849b0572 0x5d438f81770e82))) (q (q (w 0x135a5b4cdf30e32 0x17646fcc3351636 0x219407d8a9505c6 0x126c15c871916d2) (w 0x1c7c0bb87410dea 0x37e417145d982ea 0x21925b4c71b01f6 0xe7c5b48df9874e)) (q (w 0x126c2ec88710ba6 0x5dc0b881750dea 0x1d0438f86130572 0x1c6c07e8b8e8bb3) (w 0x7d44db83089bf7 0x21e40b782e514ae 0xc326fec7370572 0x20440e58dff8246))))) (q (q (q (q (w 0x1cdc15c8dfd01ea 0x380638d85d91106 0x25fa6ffc7371bfd 0xae46ffcdff00c6) (w 0x14c465687149c07 0x34040d484d70bae 0xb8c1728a57066a 0x380c40880f5095a)) (q (w 0x176444187370572 0x175e4328e010e36 0x2d3c4db8a970c8d 0xae443c816f14ae) (w 0x1c6c2eb80fd1bfa 0x175e2ec888310ca 0x204252bc57f1bb1 0x269418680f70396))) (q (q (w 0x2a5e15c8df314fe 0x32b60bb81711a71 0x17644418df316d5 0x34e65d78dee9a03) (w 0x74432287931685 0x2c7c43c816f149e 0x34042ec88830572 0x1e8c57d81d88c8b)) (q (w 0x2fdc43f4dd9963e 0x2fde3ca879310da 0x191469c86f91bb2 0x2c7c03185d70c26) (w 0x17644418b6b0572 0x2fdc1c146459a02 0x19140e281f9149e 0x175c1b18b1f1a02)))) (q (q (q (w 0x21e40b785d91106 0xc322ebc6130572 0x1cec58645d9824e 0x45c08688108c8b) (w 0x83469e820a961b 0x20440e5807d060e 0x175c43c80f101ee 0x1cf46fa886897ef)) (q (w 0x2fdc39d88751bd6 0x2c3407b8b8e97ef 0x2c3615c86f717ee 0xb7c10782431b95) (w 0x21e40b781990102 0x21942a68c96971f 0x73443a8615152a 0x21c415c8113061a))) (q (q (w 0x37a54bcb0d152e 0x8bc1958a090dfa 0x2e3c4088a970326 0x2d4c2eb887902de) (w 0x44c18681cb05d2 0x2042195cb0d0572 0xcac2ebc0f101ee 0x2c34089830d0396)) (q (w 0x19845d8432b8572 0x1e3c2af84e8952f 0x74456c4b0d8e46 0x2d4e31c885095b3) (w 0xf94260432b8656 0x2fde1b082e8971f 0x1cec4348df510e9 0x44c1958bf70e7a)))))) (q (q (q (q (q (w 0x26264c484e88657 0x4da5fbc71305c9 0x175c0994c978202 0x1c5430185069a03) (w 0x34e620f83ea8c07 0x1e2a69ec193040d 0xee26e5c6810abe 0x1c2c2834dd98862)) (q (w 0x2b726f7c78f1bd7 0x1dc256ec17702e6 0x21926f9c7410ace 0x37f607080fb154a) (w 0x4bc040807d1021 0x38162a68a289c03 0x2042703c6230be5 0x4cc09c810f0102))) (q (q (w 0x20409c4e098a1a 0x43c27b88111c17 0x293a706c3d90bae 0x66c476820b0392) (w 0x21c438c863d1aee 0x142c432853f1a4a 0x38244368e0d1a02 0xf642eb887902de)) (q (w 0xbec5468c1a9a03 0x2164392817502e6 0x21445a98e098656 0x2d4e1ec85d71a02) (w 0x14341f485a110d9 0x140c2a684c10abe 0x3ec08088650a0e 0x382417d8c1b01c2)))) (q (q (q (w 0x1c940ba81730c72 0xee2680c32b10b2 0x17742f0887f0ce6 0x17040cd8cfd08f2) (w 0x21c42d087190c7a 0x38364328cad0a7e 0xfb46ce85210ab1 0x383438d80fb0a16)) (q (w 0x2d4c68088510abe 0x33f2706c5990e72 0x32b429f88710c7a 0x43c285881110ca) (w 0x383428384fd0232 0x1ce45a98d0110a2 0x204639c8cdd10da 0x73c67ec5d711d9))) (q (q (w 0x2cfc38c819b041e 0x18b443f88710546 0x214440886130c66 0x20465a987391a02) (w 0xb94704819b10a1 0x34944388ab901c2 0x73c2eb4b538a9a 0xa8c0cd820705ca)) (q (w 0x18cc31c887f10a2 0x34944388b530c26 0x126c25488650a9a 0x204640886fd0e26) (w 0x2d4e5278d71045d 0x81c2ee81c90cea 0xa8c38c85c10336 0x18e443f887110a2))))) (q (q (q (q (w 0x5bc30986330c5a 0x7245a94d0190f2 0x5bc1518675040e 0x1c640cd85dd10f2) (w 0x37a25a9c63d0b82 0x72452782e10066 0x5bc103820f039e 0x4042834de990f2)) (q (w 0x21c43138bea9c1b 0xb5c2568b6897d7 0x1e4c6f48e011106 0xe241c0871b01f6) (w 0x174c1a58865073e 0x32bc0808d45195a 0x18fc5a988711a02 0x1c940bb81710546))) (q (q (w 0x382216bc32b10b2 0x20444348d011bfa 0xb5e16b885116a7 0x1784476843113dd) (w 0x18f40cd8dfd0bba 0x1c642e08b5310a2 0x21a416b887f17d6 0x114c6da42d79022)) (q (w 0xd146b848118c16 0x11e468948ed8e32 0x1e3c436855f13df 0x2b74434888319ba) (w 0xcac42c87251bea 0x1c4c16b88750c36 0x175c17287070e1a 0x66c38c81c704e2)))) (q (q (q (w 0x1c6403e8cfc8baf 0x81413685d69107 0x23b44ca819b1106 0x16822ebc87902de) (w 0x21b42af8add87c2 0x337428384c10bea 0x2194552854d10d2 0x38407d87070e26)) (q (w 0x35dc170806300ce 0x8142eb8a4f03b6 0x1c940bb81731106 0x66c38c832b10b2) (w 0x21e40b788ed132a 0x175e16b88750c36 0x21fc3208883041d 0x66c47689950bae))) (q (q (w 0x38220b7c87902de 0x175e16b88750c46 0x3ec432854d171d 0x306c2fa85d701c2) (w 0x2164392817702e6 0x5bc42886230656 0x2b820b7c2d710ea 0x33e45a58a4f06ba)) (q (w 0x214624f86f48baf 0x174c1cf8a8f1bf1 0x21c430a817702e2 0x219616b887502de) (w 0x17d443283c710d1 0x21d40b788710c2a 0xcac42c872505ae 0x21520b7c17702e6))))))) (q (q (q (q (q (q (w 0x5d4166816f0682 0x5be0b7885502e2 0x5c6304845d07b5 0x8320b9c07d025d) (w 0x1e620bac2a30c7e 0x1a0435d41778d5e 0xcae0b888e085af 0x2a6a42ac113025d)) (q (w 0xcd41c2485981c2 0x21a639d8ad890cb 0x1c442738af51311 0x1cec18383090202) (w 0x7341ee486d8ace 0x21d630a8b6690e3 0x280a43cc72505f5 0x10c1dc487f8e4a))) (q (q (w 0x2a6e24785b69107 0x261256cc4350cf9 0x3b44c24ae181c2 0x202e1ca880a96a7) (w 0x2012401c3951005 0xe542df4805872a 0x20261ca88088b7f 0x355a21cc4391b55)) (q (w 0x1c6c1f64b6781f6 0x2e3e30a8c4887db 0x30325f5c615186d 0x1ccc5d24c0d854e) (w 0x306e39e8d2a974b 0x2f0261bc64f1b6d 0x1c6c63c4bc18c3e 0xeb62a483ac9893)))) (q (q (q (w 0x2f7a5cbc0fb172d 0x1e4c2eb4bdf8e56 0x31e638d8d5a8baf 0x34ba656c28d1b5d) (w 0x1cb45564caf8e76 0x2fb63138bec955b 0x379a67cc7231b11 0x1ce42314cfd8e62)) (q (w 0x30e61198c3888c7 0x114263dc40118f5 0x1cc46a744518ada 0x262639489889a03) (w 0x21b2301c7390c05 0x100424b486d8e46 0x1c0c30744978932 0xaf44d244998c16))) (q (q (w 0x183e30c8bc48c17 0x37ca4d2c4ad1891 0xdcc6574bc58e52 0x307e20c8c1e9893) (w 0x114262dc54918b5 0x18bc48e445188da 0x18544244caf8c46 0x61c4c24d2b908e)) (q (w 0x14cc29e83fe9a5f 0x16f40c385d29a8b 0x33fe31c8cfe9a9f 0xc5405f8c2113d5) (w 0x79c16882cd04b2 0x1cbc1568a0305f6 0xb324f5c16f036e 0xab44f581e7046a))))) (q (q (q (q (w 0x8c16849eb836e 0xbac05982ad13d6 0x6dc30c89eb83d6 0x183c32881870b7a) (w 0x356e40286f49aaf 0xf1c08182ef0f56 0x13942748d290792 0x5bc39582eb0166)) (q (w 0x12741d383a91ae3 0xb426c4c49d0976 0x6dc17d4dab831a 0xc5418b82f69b5f) (w 0x96452485f29b6f 0x1f41cd4a4984b6 0x5e4389803511aa 0x37a61e385f09bcf))) (q (q (w 0x126c5d54df38b7a 0x311a5d5c4e507d6 0x1bbc25e4c479242 0x1f40e5820a9beb) (w 0x46408788229bf3 0x3806317889e9bfb 0x382600a800d01fd 0x383e3f1880f0ae5)) (q (w 0x1bbc1d186630b9d 0x1cd425785069c23 0x40c15a82fa9c27 0x152451a84ba9c2b) (w 0x287422083f09c2f 0x8cc0c84e198782 0xa0c14084809c37 0x33ae07b8cea8503)))) (q (q (q (w 0x387608780f10265 0x3ec38d8d0b1529 0x387e58889029a17 0x1c6c1f6850b199d) (w 0x7244898e1f01f6 0x293c4ca8205035e 0x20400889171222 0x66416f82bb0e0e)) (q (w 0x333e6fd871301f6 0x382a70fc50f0271 0x159c6884e2181f6 0x24d4485884b1262) (w 0x1e1c15089950546 0x151c4af4e238712 0x389e0b685a69c4b 0x213c714c54708f6))) (q (q (w 0xa54716ce251c57 0x1e6431f86d103b6 0x2dc688884a852b 0x57464f84910026) (w 0x1e4c2af85950b1a 0x81410782950f1e 0x340088e2306fe 0x24d20aec3350332)) (q (w 0xcd41b4835b1c4a 0x16361388204852b 0x327e32c8a4f132a 0x1c1c02283b302b9) (w 0xa5415d8c9f0e1a 0xb7c1a38dfb0572 0x59a0aec0110332 0x14842938a4f04de)))))) (q (q (q (q (q (w 0x135c21b85590822 0xdfc102815d007a 0x1c34383871b1c46 0xa5415d8c9f0e26) (w 0x66416f83471bf6 0x190421c415d8022 0xedc53485e3008a 0x333c0ae812e852b)) (q (w 0x2cdc710850b052a 0x1c6c00680810332 0x156426b415d81f6 0x100c2078397052b) (w 0x82c1518642999f 0x18c0328611040a 0x1c4c15e8c9f199e 0xb9459b870702fa))) (q (q (w 0x233264fc3450e36 0x248a688c71f0e4a 0x333a6fdc6330c5a 0x5e438d81110216) (w 0x3ec0ae812b193e 0x12b4088839a9c43 0x3ec64f81791c42 0x333a64fc12b02ba)) (q (w 0xb940be87130222 0x1c6c64f860b0336 0x333a64fc15d01f6 0x5f4389817382e6) (w 0x1c6c305819b05ca 0x388664f815d01f6 0x5f438982bd02e5 0x57407d871b05ca)))) (q (q (q (w 0x12b46f3812e82e7 0x10441dd855909ae 0x388e07d871b080e 0x327c712c0fb025d) (w 0x1c6c6f38cce9c5f 0xa526f3c17901f6 0x1a9424c42958776 0x11e423d884c9c63)) (q (w 0x1c9445f4e338b4e 0x2a5c4264e358e46 0x38cc0b688471a56 0x358a695c7991c62) (w 0x165e3c986db0b2e 0x14c421a84291a56 0x34aa6b1c4010712 0x10c421385970a8e))) (q (q (w 0x10041ed8d6309ae 0x5041ad8389052a 0x1f46f384ad0f5a 0x38bc10081f30106) (w 0x6047118a4f132a 0x327c710817302f2 0x3ec38d8347068a 0x1e3a0b9c50b02ba)) (q (w 0xa346af44318d4a 0x64c38d8c910452 0x327e07d817305be 0x34ae03e8111025d) (w 0x57464f822f0fde 0xb8c15d82bd1922 0x3ec0b982df0326 0x19845a241738e36))))) (q (q (q (q (w 0x357a6b1c931193f 0xb7c15d8193132a 0x245c07d871b05c6 0x812710c17310de) (w 0x4344194e23838e 0x27ee4fd8af09c5f 0x42c54a81f3025d 0x3ec0e38833057a)) (q (w 0x197c2cb89189c67 0xfc42e8846908fa 0x165e48183c70b7a 0x1264718869d0f31) (w 0x10041ed85971226 0x604100862d052a 0x1eb454a89110282 0x20cc15e84ad0c16))) (q (q (w 0x4ac041807d108a 0x142c07d871b00d6 0x26541a3835b0712 0x38845278e33068a) (w 0x5740b9891710de 0x165e0858832852b 0xa5409787ad8222 0x5ce0ae80fb02e6)) (q (w 0x57410682451bcd 0x7f409c42458336 0x66c4d28244852b 0x91607d8173052a) (w 0x1f44ca8e23045d 0xaf462c8ccf0822 0xd1c1a2817d0e26 0x3ec38d82df05ca)))) (q (q (q (w 0x4e20aec17302ba 0x5740b980fb03e6 0x9141008138852b 0x3ec0b9815d052a) (w 0x184432c8aba82bb 0x2b642ed42018e66 0x7400f42458992 0xa5642580190026)) (q (w 0x27a255dc53f0b41 0x199c25e84c10752 0x168256cc16f0eb2 0x1afa667c5170a32) (w 0x2b226f3c25704be 0x73458f4ac986d2 0x217c25c88ba9c43 0x61c31786611762))) (q (q (w 0x129e28c84a69c47 0xbe417b804f0211 0x3d46c689a49c67 0x15c02d84fe9c6f) (w 0x38ee08f8caa9c73 0x38f600d800f0b02 0x174420f8665133d 0x1dc271fc16f0ba6)) (q (w 0x1dca3a3c7470ad6 0x15b44cf4e41907a 0x168a721c16f0ad6 0x2b52722c5a50832) (w 0x5bc5dd4ad582de 0x1e6e0b7879a9777 0x1e7a005c16f0015 0x5bc4f4479f82de)))))))) (q (q (q (q (q (q (q (w 0x1eae0b787aa93d3 0x1e9a3d0c16f0f41 0x5bc3ed47a782de 0x1f760b787dc8fb7) (w 0x1e923ebc16f0fad 0x5bc3e947a582de 0x86e0b7821a8fa7 0x267a551c16f1545)) (q (w 0x5bc607499f82de 0x2fee0b78bfa981f 0x37326ddc16f1b75 0x5bc6e14dcd82de) (w 0x5be0b78dde9b87 0x377e3d387cf0381 0xc32723c7a70fb5 0x18f43044e49929e))) (q (q (w 0x812725c5c1039a 0x90436d4e4d8106 0x1e9c3e34e4f849a 0x1f340df4e51831e) (w 0x11e435f41bf8fae 0x4c00c88329ca7 0xffa72ac917003a 0xf041f54e578f56)) (q (w 0x6dc5884e5988d6 0xbec37885f29cb7 0x1cf409085009cbb 0x61c1684e5f8962) (w 0x1d0c336899e9cc3 0x398e3af87630e8a 0x399638f87211259 0x28ea733c50d0b71)))) (q (q (q (w 0x14ac0a14a3b82f6 0x38e409840dd81ba 0x46c185452b8232 0x2a1a734c7130e0a) (w 0xf7427f4a878236 0xac7284e6b9956 0x22da728c2cd059e 0x1d7c3768741059e)) (q (w 0x1dc422086ba9cdb 0xb2c2ea4e6f8d12 0x39c61d3862d097e 0x39ce2b683c109c9) (w 0x1e7c3d94e758e3e 0x73c1ec860c8f67 0x15844004e778e72 0x7145084e798aca))) (q (q (w 0x29c2508c30711e2 0x39f62a68e7b81da 0x323a73fc9b70f1d 0xe8472b4e818e6a) (w 0x12ec07580e51d07 0xf241e0849d154a 0xdc02081389d0b 0x1cec4094e878772)) (q (w 0x14c407684c09027 0xa9c71189309d13 0x9ec0f780771096 0x1842711c1870c5a) (w 0x3a242dc4e8b839a 0x226c15082a3092a 0x103420383a71c46 0x75c3084e2386fa))))) (q (q (q (q (w 0x24c4151889a9d13 0x3a3e313862f1d1b 0x2c74748c3691269 0x24fc0708d909d27) (w 0x15fc6334d9192b2 0x157c58e89351b22 0x36462dc85b70a62 0x10442068407092a)) (q (w 0x196462686089d2b 0x220c2ee4c4d8cb6 0x313437b88838bb6 0xa8c44d863900ee) (w 0x9ec14a8e950c76 0x195c208840d080e 0x248425a834b0cb6 0x220a711c37d1c46))) (q (q (w 0x220e32d8657080e 0x18440328cdd07b5 0x103432c8137060a 0x13e43084e958cb6) (w 0x4dc74a83051992 0x12d432d84110cb2 0xab464b82f8860b 0xc1438e873b1192)) (q (w 0xa846c8834b015e 0x104420684071c46 0x267a057c37d0696 0x1a2c4af85630672) (w 0xc1622588e50c9a 0xc1449a8733191d 0x199c33485a10abe 0x6bc30443058a7e)))) (q (q (q (w 0x394c18286c089f3 0x9ec4988479060b 0x2f846234c9786fa 0x11ec03b86d70c76) (w 0x325c15382950926 0xdf432b86591136 0x1044203840d1caa 0x24c423d830497c3)) (q (w 0x2f8415082a3052a 0x103472a837d04f6 0x3a32182c411080e 0xc145f0c6390c66) (w 0x325e39d8e4a860b 0x34a2057c0af0609 0xda449a8cc98ace 0xa9c4984d918696))) (q (q (w 0x388e23d84791096 0x404280855f0b42 0x1ce4156872505f2 0xd8446485470952) (w 0x23f41a58d9118ce 0x101c2068e55015e 0x1c946cb4e958822 0x1bdc1a588c9055a)) (q (w 0xf6a6cbc3610dfa 0x4dc3088e9780b6 0x280c17c81af0202 0x1c8c1b088c9055a) (w 0x196437b8d971216 0x365e1a5865b081a 0xbe40808cb30265 0x1c8c1b088c9055a)))))) (q (q (q (q (q (w 0x38f41624e998696 0x2cbc28042c5845a 0xb141b18301126a 0x319c39c84a90e2a) (w 0x101c32e8d971d32 0xd2c32d8411081a 0x2bc47e8e95058e 0xb161b088c8815f)) (q (w 0x392c0d7887f1191 0x18f444186f70c12 0x12d436086611242 0xc061a5865b0cb2) (w 0x176c24c839f1975 0x248417b8717035e 0xab43928b450cc2 0x11f432d86570cb2))) (q (q (w 0x2e8e39d8ba2965f 0x196c32c8b2f1192 0x18f464f8c46965f 0x9ec18088fd165e) (w 0xa5423e8be10696 0x101c208840d0542 0x2bf2180c2a31262 0x1dc0f74b2f874e)) (q (w 0x365e15382951977 0x9ec0c38b2f1262 0x2cbe208840d080e 0x220c03b86f71899) (w 0x9ec153863b052a 0x220e208840d080e 0x13c44648a1d1215 0x24d464783630abe)))) (q (q (q (w 0x2a242da4c4d877e 0x2c744c8855f0d66 0xfc42348c4d0e82 0x196c32c8611077e) (w 0x29ec17c4c4d8696 0xee401b8041055a 0x1c7439d85e31192 0x6040d78c4d0dee)) (q (w 0x195c20381ef03da 0x313625a834b0cb6 0x4040f08ae1025d 0x1ac15682f91406) (w 0x14344858723058a 0x24844418931189a 0x9ec25a8305165e 0xdf40578be10696))) (q (q (w 0x3952180c3011136 0x142c287890b1b22 0xc16208840d080e 0x7ba441c63b0c11) (w 0xc1447e4ae1830e 0x1c52057c0af0602 0xae4609873b098a 0xc0638d865b0cba)) (q (w 0xbe2182c63d0bb9 0x60415581ef151a 0x5cc16f82e31136 0x143c38d827b01f6) (w 0xc0446487250696 0x2f841bc80af1166 0x35643898b2c8603 0x1c6c07d8d0505c6))))) (q (q (q (q (w 0x19640ff8d82898b 0x19c3034b2f8cb6 0x196c32c8c4d8c12 0xde418084c4991f) (w 0x1842180c0af1166 0x196c32c81d5159e 0x36460708ab89b07 0x79c379818105be)) (q (w 0x6bc0fc889b05ee 0x1c9430988b304f6 0x3845524e3d9192 0x194485812f1d2b) (w 0x38f430883d900b6 0x196c32c8c8f1b06 0xfaa6c1c8fd0696 0x14c429f891717de))) (q (q (w 0x1c6462383a71a4a 0xf6c27884ef0e2a 0x104420684070cba 0x2fbe1df86130cb6) (w 0x14fc48b8af707d5 0x311c1d38d250a62 0x103420384110e32 0x38f63098af7877e)) (q (w 0xb8c38a80d50fdd 0x3a6632d865d175e 0x38f430881f903ad 0xbac32d82290cb2) (w 0x38f457b86069c7b 0x23f41be865b0cb2 0x1c646238e8f0602 0x101c20880af1166)))) (q (q (q (w 0x358c14a4af7881a 0x101c13d82a10546 0x18426b1c411081a 0x196c32c860917de) (w 0x2fbc6b181d697df 0x23f411482eb15ee 0x360c74c8719188e 0x22cc1bc837d0602)) (q (w 0x10342038411015e 0x3a544854af7858a 0x2bdc37b873905c6 0x23f405788b306f2) (w 0x2cbc0d44af78602 0x3a5416f4bef8446 0x200440185c517de 0x12742b586f51c2e))) (q (q (w 0x342f388e50c9a 0x1d0439287730896 0xf640924bef963a 0x2c742af8bef18ce) (w 0xd2c208840d080e 0xc0447e8e911192 0x22cc15c87130556 0x2bdc3838379015e)) (q (w 0x2cbc27b8e88824b 0x3dc16f812f0272 0xcc32d82290cb2 0x1fbc1bc82b90e0e) (w 0x22cc57b82bd024a 0xf6c3084301815e 0xb7c59781d717df 0x4943f7830101ee))))))) (q (q (q (q (q (q (w 0x2bdc38382bd0572 0x8a432c80af1166 0x2be1bc865b081a 0x1c6c6098e5b1191) (w 0x69462381991136 0xb7c20684070822 0x1c1c5d7412581ee 0x37b447e43018dee)) (q (w 0x4546334125824a 0x3dc0978101024a 0x104420684070066 0x226c6cb8648824b) (w 0x178c0cd85db0302 0x9ec69289210e32 0x195c208840d080e 0x24a4310853f0cb6))) (q (q (w 0x23f472a83b9015e 0x1034203850b0a1a 0x2bc49481250822 0x3a5447e4af786f2) (w 0x17ac17b4d6381f6 0x1d0437a87731b07 0x1274396834b1d22 0x304c46482e30556)) (q (w 0x242c05789291ac6 0xbda6cbc37915ee 0x5cc44d8e3d836e 0x23246cb88fd0a1e) (w 0x358c1718c130556 0x2bdc485872d0696 0x5ce057892906f2 0x6a46f681fd14f5)))) (q (q (q (w 0x1c6447e8d6305be 0x2bdc48581730e36 0x2bc49481250446 0x7f40d4417386f2) (w 0x88c6b182df0272 0x5cc0578929024a 0x3643f74a7b86f2 0x358c682813305c6)) (q (w 0x5cc0928a7b0e32 0x29ee057892906f2 0x33fc57bc1b703d9 0x33b403e88c91136) (w 0x1fbc08c813700d6 0x5cc53d8c671c3a 0x1034203827b024a 0x2bc49483790822))) (q (q (w 0x5ce1568e3c824b 0xd2c16283798e42 0x285e24e8a16858b 0x4e253dc0e11b15) (w 0x1fba6c5c137019e 0x24a26cbc10d022e 0xb16459889b058a 0x11f41b48ac11269)) (q (w 0xa8415182951262 0x1034203827b058a 0x49405789290822 0x186c3118e8c824b) (w 0x2bc4948125058b 0xf1c0938c66815f 0x23241cf830707de 0x6040d781b70bc6))))) (q (q (q (q (w 0x103420381ef03da 0x1dc32d86570822 0xa5444d80af04f6 0x101c208840d054e) (w 0x329c4644125858a 0x329e0c08cba9583 0x6bc0db83091191 0x1bfc03b81ed1bdb)) (q (w 0xa5416281250dee 0x1034203827b054e 0x49644d80af0822 0x14fc3c7855f1a41) (w 0x17da71ece550f32 0x24d434186bf07ce 0x196432e8e3d0f2a 0x24c4208840d080e))) (q (q (w 0x37b447e81ed0e42 0x9ec37b86ff0e2e 0x226c498861f015e 0x19226f6c921024a) (w 0x79c0c085dd0bce 0x24c430f865b0cae 0x10c6cb4e899136 0x196c32b86490bba)) (q (w 0x6dc46483070bce 0x176a746c1af1136 0x196c32b8e8d0c92 0x9ec6f68e890bce) (w 0x37b64908125015e 0x375a744c86512bd 0x24fc4ac810101c2 0x1e2c39a855f1216)))) (q (q (q (w 0x14fc74489350f0e 0x23f42cc86590cba 0x3a3632c8d489d13 0x3a3e20884070ab5) (w 0x1d0435f8c0b0ee1 0x3a3c74689350d06 0x1c8430f8e89122e 0x187c3418e529817)) (q (w 0x2bc13d8c0a9d13 0x226c49081251262 0x19242ee4c0b9bda 0x3a3e38b865b0cae) (w 0x19743c387371581 0x912748c61f0cb2 0x11a42db85b50c92 0x88c3b886bf0abe))) (q (q (w 0x1d0449887170cb6 0x9147448e54848b 0x60474889350d06 0x9ec3908c0b1d1e) (w 0x2bc208840d080e 0x494498861f0bce 0x4966f6889b1242 0xb92122c669133d)) (q (w 0x61c4598c0b9ac6 0x37b613d81e70302 0x37b2744c0f30fdd 0x1cdc48588c9036e) (w 0x1e1c37b87070e6a 0x1964057889b0c32 0x34ca6f6c1250cba 0x1e4c49886610c32)))))) (q (q (q (q (q (w 0x101c20687951caa 0x226c0928ded0822 0x33b40ec4ded84f6 0x1ac57b88c9060e) (w 0x4dc44d85e70452 0x186408a80af04f6 0x3272747c89b024a 0x2f0457b893100ee)) (q (w 0x286c4598c4b1192 0x3a3c28588fd074e 0x16f4057827b022a 0x24d4092889b0c32) (w 0x10342088c671bda 0x34c41854a1b880e 0xae46054bc18612 0x2a7c5b488fc9817))) (q (q (w 0x6a40218301066a 0x2bb437b87051816 0x88c72d88c90572 0x4942e285e7015e) (w 0x286c6f689351136 0x79c0d78dce8353 0x61c30c80af04f6 0x6a4459889b024a)) (q (w 0x2a7e07c8e1e9437 0x22cc0c38a1b1581 0x49430c827b0352 0x11f44ba41259136) (w 0x245c3ca8d488353 0x196433086c108fe 0x1034150829504f6 0xa8c49884070822)))) (q (q (q (w 0x286e05782c5024a 0x178c02080fb0771 0x195c203819b05ca 0x19a43604ac18cb6) (w 0xcd472a8e5108fe 0x40c08283850b0e 0x2b0445982ad1292 0x1cdc2af890b1192)) (q (w 0x1e2c37b87070e6a 0x104420684070f0e 0x196449081dd11ca 0x39444594ac18cba) (w 0x23f44cf815d0566 0x41429f85350eb2 0x19344a485a10206 0x103472a81dd11ca))) (q (q (w 0x50a605c411080e 0x5940b480a3002a 0x1044206822d0452 0x22cc19c82cc993b) (w 0x1fbc0108301031e 0xacc64e810b0222 0x39e43c7899f0f86 0x1a14605855f0ac2)) (q (w 0x25d433386690d0e 0x774472864d0d82 0x395423f865d0cb2 0x103414a8ac10f2a) (w 0x2f5a180c4070822 0x196432e8bd78e6a 0x258e4b1830a9817 0x1cdc3c6811312d6))))) (q (q (q (q (w 0x302c48583011192 0x2b041bf8411081a 0x1034150829504f6 0xa8c49884070822) (w 0x286c05782c5024a 0xa5413d81a8858b 0x101c208840d0542 0x49415189310d06)) (q (w 0x1e1a092c2c5126a 0x199c63041a98e66 0x1041dc42c58fba 0x101c38c82df0bc6) (w 0x2cba180c65b0cae 0x195c2ef85db0dee 0x1dc570478d8cb6 0x101c309863b188e))) (q (q (w 0x177250dc411081a 0x18244908ac18dee 0x7bc0d78181030e 0x2f8403b8ae183da) (w 0xa9c14a865704f6 0x49449482a31136 0x101c20684110cb6 0x19645704b2f8cb2)) (q (w 0x176a570c65b0cae 0x88c605c5dd1b7a 0x2b0264ec65b0cae 0xefc24c860703e2) (w 0x1e341cf847d07d6 0x24a432d86570cb2 0x10341508295024a 0x1b023c6c4070822)))) (q (q (q (w 0xa8414a847d0cc2 0x1e34623827b1583 0x1044597893117c2 0x242a3c6c40d080e) (w 0xc2c080811b19f2 0x323c47e83bf03ae 0x1bdc37f87170c0e 0x283c0c089210bba)) (q (w 0x195c11481af03ce 0x34c632c865b1136 0x103409780651b69 0x196432d849900d6) (w 0x23246238d2f01c2 0x182437b873b193a 0x1e3444d8ae11a62 0x9ec597893117c2))) (q (q (w 0x104420684070cb2 0x49449480af0cb6 0x1714325478d858e 0x2cbe25286f495c3) (w 0x1f743ed88050f4e 0x1d4166833f0672 0xd347214be183c2 0x129405f8d7105f2)) (q (w 0x32763a088e50c9a 0x3734698c34d061d 0x1d742108c9d02de 0x239432682cb12be) (w 0x32763a082ad0e4a 0x1f5c06588030de9 0x1c41a7834d1296 0xbec17b8183030a)))))))))) (q (q (w 0x32e15681e703da 0x11a448b850d15d1 0xa526dec3f11482 0x101c13d82a71436) (w 0x4944948411081a 0x1ce45798dbc852b 0x327250dc65b0cb2 0x61c50d890b08a2)) (q (w 0x6d40d881850306 0x23a414a893103c2 0xab419a82cd0c26 0x286e3c681251252) (w 0x286c0f68a8d05f5 0xe1419a88e901c2 0x1e3430980af04f6 0x50dc72b055a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,67),(4,1031423832416878740),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,7674764365755724210318),(25,103366240837765),(71,104465886920727),(86,8191327261155854041236),(87,15772147889),(89,1491011),(101,11602029752402043848503655701897568147086508367910),(104,1153061707440685264),(107,680108418610380838),(110,14161494171),(146,15772033127),(174,123159597981865),(181,67103426624814250410000526),(183,10779756650938334606390874889960962898313741484036),(184,609136625549358436973200851078),(185,4353895506245625225257),(186,1085494515132055688),(187,141304291655793),(199,10773348923201055662084),(200,10773348927599370608644),(211,810742502202318980),(212,9445881521099197178046),(213,1026919682362613892),(214,1026919682631049348),(223,262460819745340580137078677510),(224,10847144907794660253702),(225,10847144912193109417990),(235,819750800968704134),(236,1035923583082487942),(237,1035927981531652230),(256,631419243840446821342454792354),(260,4706088535477877643381044008779910),(269,1806001728584532012),(290,2292182188181057955849465059819566),(291,9445818464106941382829),(320,831924723608170158329017245737),(330,8892389117545419284521),(334,1053944579265675409),(347,14905230450026009223186),(353,77078097897519442973646995),(354,2251617368974197336859888805330988),(363,1076422440597127248),(367,103366241058964),(372,1107989974220185750),(378,34088551759894),(382,531454996156563478),(384,8671001155519007596708),(386,73753182900152593737392292),(387,104465886920854),(391,69826907979838),(396,4353872999243007352887),(405,4990047236500344315675665480597638),(407,9076897086833086128283),(408,67077793030189),(425,174830805049398),(427,12818825270),(429,128655679652002),(430,1148546560659128482),(444,463904850171043881),(454,80273342496835),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(470,6778691661),(471,11953940565911115702276),(476,116561924366468),(477,125358017388676),(478,125358554259588),(488,12027736550504854511622),(493,117661570228358),(494,126457663250566),(495,126458200121478),(502,120960709206197),(508,1108001519562055830),(511,15053020595190753755202),(513,923326993851793540),(516,932334193106534532),(519,986377388634980484),(521,119860593524899),(536,77078245480481981489201327),(540,16108069005),(548,38387453479846891496267846),(551,1153054008510218409),(552,69826572378191),(561,571993285661066193087746924678),(570,123314972008699346889089090),(587,131956429430928),(588,1071984270166769830),(595,14757823148216879308818),(601,981902380739747986),(610,118761551528117),(616,990910679573102740),(620,531458844581601302),(627,51682885550102),(630,9408812373322977894598),(636,9076870068535266394151),(637,14966907031),(639,999917878962077846),(642,1112492474335928453),(661,999917878961668231),(683,15034196180),(686,14315177864286972772396),(698,311992929939422362203222278210),(710,8818336396986193051784),(715,1008889338652557408),(735,213861857525859),(737,15436906723),(739,36876591420795475506798642),(740,36876591420795475506642981),(747,1148550411835580578),(748,1108003718115508390),(751,1062977070777794724),(754,4353710854812276744233),(765,131407277514886),(769,5071206587893929989214439466221718),(773,125906229469331),(775,495452590638030889),(802,127005875388591),(824,13429734148748914294828),(827,633898146676441616215547707565),(829,131957302001836),(830,131957301805228),(831,633898146676450631113330000044),(840,13503584177088541540430),(841,13503521126143398363182),(842,13503584177088541343790),(843,13503584176538181550126),(853,1080995317645164718),(854,1144046262788145326),(883,9002984002601855197205),(931,572022031244812375),(935,74357940935341591244529842),(936,139654822838458),(938,4538367472025710657597),(955,69826371108926),(956,77078097884013042943230114),(957,636378258290582980741996101810),(965,1153061708313116862),(966,129208186970165),(973,1751936540138848260),(974,12617965744),(975,1769950938648330244),(976,1787965337157812228),(977,140750106255527),(978,1751958533056086060),(979,1823994134176776196),(980,3318039),(981,1842008532686258180),(982,123155436830816),(984,3350797),(985,2435213424755130548228),(986,3252503),(988,1143996227424780340),(989,3350807),(990,3350811),(992,3219749),(993,3252517),(994,3285285),(996,3350821),(998,3252519),(1000,3350823),(1001,1769972931565568044),(1002,14757656497436332810258),(1003,1783483730447679532),(1004,14352044320389790793794),(1005,1819512527466643500),(1006,1842030525603495980),(1009,14499618272979467206722),(1010,14942340130748496445506),(1014,3350847),(1015,129202415255684),(1017,3252549),(1018,3318085),(1020,3252551),(1022,14942268070955837972498),(1023,14647120165776485146642),(1024,14610298737421724516418),(1025,218259904036963),(1026,224307217989731),(1028,216060880781411),(1029,222108194734179),(1030,3187055),(1032,71939646596776409890603142),(1033,1040432131183288470),(1034,80273342496875),(1035,756685010740740136),(1036,1026900988382969956),(1037,954843394345042004),(1041,1143994578694602878),(1043,1080944183911415920),(1044,963850593599782998),(1047,819735405523927094),(1048,1035908187637710950),(1049,1008886589873487968),(1050,8634116662475879710870),(1054,67624126308374),(1055,810728206269186100),(1064,4501537032623337676850),(1066,12282134664),(1068,990910679572062229),(1070,9076798003793396162710),(1071,3984965149811403989012),(1073,9003042556542897651821),(1074,17181425725),(1076,8781695141208258961583),(1078,69822476669742844266422359),(1080,7600954875310838702214),(1082,56631627399206),(1084,30239925518358),(1087,34088551882790),(1089,74357830308926942525276326),(1094,73752924623199417563578428),(1106,69218973125751839574630450),(1116,1108005919353659542),(1117,3984965149812410720297),(1128,3837377668281373466665),(1130,73752887527039391577047177),(1132,887309742778802308),(1134,8560329705973257527462),(1136,8560329705973257527465),(1137,51682885648454),(1139,77380144857964065217847501),(1140,32989040254996),(1141,972895729294164103),(1142,125906632220841),(1144,77077654900915705845399702),(1180,531481387187494994),(1181,4353868498393568501830),(1182,463924093772251215),(1183,51682885672982),(1184,59379802611780),(1185,1031424932129833108),(1186,69825297276990),(1187,1148541614803321040),(1188,56631157776406),(1189,1416241616446957777358985134688689933623803908),(1190,855787294636171401),(1191,1071984270166614182),(1192,1153061708313116883),(1193,9002997515050206584980),(1194,1013432525396541492),(1195,51682885394454),(1196,50583374045204),(1197,9408839395470833500310),(1198,140202229817554),(1199,8523579452),(1200,116558367064148),(1201,9076779973449752993942),(1202,4353927054535982620742),(1203,1013430876733325493),(1204,12950091770787864870978),(1205,140198068535438),(1206,977373484559269928),(1207,1148541614937571544),(1208,140202833838296),(1209,65288635762665729982890036),(1210,508967237945262128),(1211,1153061709118619870),(1212,140200014823574),(1213,468429892154327076),(1214,1148553157192073366),(1215,140200014921878),(1216,968378385771675798),(1217,69826908110942),(1218,30240126828564),(1219,9076811512942943682710),(1220,572017632124526614),(1221,17181958320),(1222,6863004042621361627236),(1223,1026943867390058592),(1224,8523726910),(1225,1112523260997050516),(1226,1053944579265732770),(1227,30240126607365),(1228,140753663131817),(1229,756686656652083240),(1230,1080945831702069300),(1231,262470492037476332793191841836),(1232,1098981675319328915),(1233,1098995419684708499),(1234,1026939476591943827),(1235,1148522370866495638),(1236,855784545856962695),(1237,12282306695),(1238,47834460618772),(1239,1107989974219931795),(1240,959359089606967336),(1241,1053947328648847525),(1242,855784546259771542),(1243,9408893424920318804130),(1244,9003002016999425859732),(1245,135252212596886),(1246,1085495064887853192),(1247,810740302977540228),(1248,468430992873914404),(1249,127554691555464),(1250,1013428677844189334),(1251,572022030372397118),(1252,116010759012502),(1253,1153045214161248337),(1254,1153061707440652496),(1255,77379886544991440625787077),(1256,1044934630963486856),(1257,10134519894),(1258,968374537145335958),(1259,14429905059),(1260,8188035125),(1261,8188076085),(1262,62129185718332),(1263,6161744005855072501830),(1264,12617900199),(1265,3557179428),(1266,2271904730338006202848682145497134),(1267,108308875313222),(1268,262468981064678267941168398340),(1269,2150192940648704088677855290245156),(1270,604187283354563639420124758212),(1271,7584096350),(1272,9002970490152766119957),(1273,9408947493956987838614),(1274,594281949577750686533309530245),(1275,32989040255012),(1276,11990861078954968186946),(1277,4169450606599497809956),(1278,12684574828),(1279,572010484829143110),(1280,1098977826827305021),(1281,531458844581601318),(1282,3984965149813551693844),(1283,3984965149814021595204),(1284,609140252437304072374580330644),(1285,75566866777478066511241399),(1286,3837377660034230853670),(1287,4169419053361002782758),(1288,631420149206578397316054794390),(1289,572010484829167686),(1290,8523710556),(1291,50583374045237),(1292,53332018872373),(1293,633896331036912129666370150441),(1294,423386199433461815),(1295,140750240481341),(1296,1080989267109191734),(1297,62128917282848),(1298,633898146676450631113330262220),(1299,1148555905367113890),(1300,55531511914578),(1301,114905475416096),(1302,15905800284),(1303,414377898519330836),(1304,1026919676791791668),(1305,118761685418120),(1306,67076383940677),(1307,1035926876180766772),(1308,1098981675453816996),(1309,8634116660276118233255),(1310,860257356004376686),(1311,6936768475076385226862),(1312,508960088904769544),(1313,53332488224785),(1314,9003056068993060470853),(1315,508963939007643716),(1316,35667149065299893718212646),(1317,59379802611732),(1318,554002134774620228),(1319,1053946228801650850),(1320,6174695484),(1321,50583239688252),(1322,508962288934977606),(1323,1148541614467629239),(1324,108307600261140),(1325,436895898602676292),(1326,53332018872340),(1327,12752126013),(1328,53332622876704),(1329,9408965512754617868478),(1330,108308070047826),(1331,4353823453049633685526),(1332,8560320698775009263749),(1333,531472589483565078),(1334,67077793423452),(1335,6174507059),(1336,50581561843732),(1337,8449599696438547349637),(1338,9003002017000365522965),(1339,75566940623001156706558099),(1340,53332153114644),(1341,9999654962),(1342,1085481870748164238),(1343,1031424932129874068),(1344,46733271146546),(1345,5704687666),(1346,81919790981202),(1347,999917878962200759),(1348,14832058476),(1349,10067542025),(1351,118211795779765),(1352,680108420758126662),(1353,554007631661555782),(1354,117110136520868),(1355,508963939276259364),(1356,9003056068993060806820),(1357,9445818456959444779153),(1358,9002984003701568995476),(1359,123709353427077),(1360,8187977781),(1361,119990241451739539201769476),(1362,5839167508),(1363,5839167541),(1364,9445818464106941358256),(1365,4353927054535982473286),(1366,4058752127208035762198),(1367,9445786912517847793809),(1368,9445881512299748147345),(1369,508963937195270152),(1370,9482563306524796657800),(1371,572024230469492830),(1372,5704925204),(1373,53332622876752),(1374,9445813961054250926224),(1375,74357239914028594649227462),(1376,4422075386553997438012406723551280),(1377,972895730301067411),(1378,468429892288282644),(1379,77077655090074037624520852),(1380,1153061709118619873),(1381,4353927054535982620710),(1382,9003038032051945513128),(1383,1107994922022486151),(1384,99515734925349),(1385,1144046262788087982),(1386,314470321470415540720478142508),(1387,824228557710172247),(1388,2292182188180873488403230070308870),(1389,118758464209031),(1390,436900847076040773),(1391,1098997068482363525),(1392,131957033074789),(1393,1153045214162190431),(1394,1153054011463008418),(1395,9445818456959444779215),(1396,1153045214162247888),(1397,9445818456959042117839),(1398,74357424264358147099336872),(1399,8523522101),(1400,67077793423420),(1402,9076838540034976899143),(1403,3837386668332997222408),(1404,105011884245086),(1405,77380661420841874503426226),(1406,508963939276062756),(1407,14496743557),(1408,972894630654935133),(1409,508963937061052424),(1410,1153056756819443887),(1411,1153050159615328401),(1412,1085496165540438178),(1413,9445818461904965132450),(1414,631424986976139899957829845014),(1415,4353900032388126924838),(1416,56631627538470),(1417,8818075149170713051206),(1418,35667149065317487313469462),(1419,4353900032387388325910),(1420,8892402629997261234352),(1421,14832099388),(1422,8523595838),(1423,140200014921894),(1424,103366240018453),(1425,4353900032387858489382),(1426,8855473099851636269140),(1427,56630687973398),(1428,1035944471051419708),(1429,9076843046387410083975),(1430,972894631594852533),(1431,4501537032623068954643),(1432,69826572509278),(1433,609139043659283615057878253734),(1434,124807187701924),(1435,124806717800596),(1436,56631157776466),(1437,130303671771268),(1438,8302021240249378193558),(1439,8892371100950437871782),(1440,468418346275381265),(1441,9445818461904629571746),(1442,62129655119889),(1443,131956697014313),(1444,1040432131183132807),(1445,140753663074477),(1446,4353927054535982506022),(1447,1031423832416747653),(1448,1108016912255041711),(1449,46732935602212),(1450,572019281995628561),(1451,9445818464105330507885),(1452,1040435979809628310),(1453,12684615765),(1454,9408852906269715611798),(1455,572019282331623472),(1456,9408965512753543889007),(1457,74357940935336641697374386),(1458,122058073038998),(1459,99515802632276),(1460,7859258839086304477311),(1461,140200014946454),(1462,633902378211985178799935684770),(1463,8855391997672062066729),(1464,1153050159279866018),(1465,38387748713329811161538598),(1466,633902378396380561943999946914),(1467,12685050031),(1468,77380661402830222021550246),(1469,9076870068535266418886),(1470,73752444949314401467441285),(1471,135804183289989),(1472,12282282134),(1473,633902378211998707192077582498),(1474,17114259637),(1475,9261364533069014925476),(1476,633902378211967181993612247202),(1477,8855473082259450224692),(1478,1144039658134085701),(1479,60480052568102),(1480,139653278580841),(1481,125356540239926),(1482,125358553505876),(1483,66498890031610684440100996),(1484,125356406022196),(1485,77077913385045456571408520),(1486,824251100920053800),(1487,6752319061932744146996),(1488,824257697989820468),(1489,8781695141208057634985),(1490,9408924972110828724393),(1491,9408924972111030050985),(1492,454896551270432809),(1493,40545916528959928835857149559910826054),(1494,508962287257034793),(1495,1098981675319574661),(1496,486445941139406884),(1497,508963939007627272),(1498,743151119899574340),(1499,56826191711672146827321412),(1500,9076766473646993752159),(1501,2150190453584585897409895756611588),(1502,752191854459879465),(1503,12617908287),(1504,74357424264358147099312296),(1505,4685896383670841393178),(1506,69826371133527),(1507,9445881521099733065823),(1508,62129588469808),(1509,53332018855968),(1510,531458844581347347),(1511,14429905077),(1512,9445786911418336108692),(1513,53332421550148),(1514,531470389923471382),(1515,1148555359906619582),(1516,1026918033095172228),(1517,108313439215748),(1518,3837386691973973729321),(1519,69822679752751),(1520,91302018030891182636638171331988714703410738149531654),(1521,4353679326865501896711),(1522,1144034165945630846),(1523,140754602655920),(1524,62129588469840),(1525,56631627014151),(1526,62129185767492),(1527,609138438938087858917432672390),(1528,876604),(1529,17181368496),(1530,8412670130559130435644),(1531,1098994319703179412),(1532,486445941139447844),(1533,4649056922774018572332),(1534,140750106263615),(1535,876636),(1536,4501537032622733484087),(1537,6174507067),(1538,753723),(1539,9408965508355497582782),(1540,572024230804594735),(1541,604186074354943536044875022504),(1542,140203907317905),(1543,33853833920188962826453008),(1544,12433582936723997425730),(1545,1098981675453816980),(1546,58830852235300),(1547,30239858483222),(1548,4353679326866038972454),(1549,7969961830873688367239),(1550,6174416941),(1551,57181383303245),(1552,4353900032388126400519),(1553,4353900032388327940143),(1554,486445941273698340),(1555,4353900032388126990415),(1556,9445881521099733917886),(1557,3837377684772437008389),(1558,860252403705200678),(1559,486445941273698372),(1560,968378385771675814),(1561,69826908086366),(1562,9445881516150925017278),(1563,15053034108739421585474),(1564,57181383041069),(1565,486445941139210300),(1566,468427692862652424),(1567,108312969494662),(1568,3837377682025805750308),(1569,36876591371251481760382997),(1570,3837107435808439205893),(1571,1026940575633997924),(1572,1153061707843035311),(1573,968378385771700374),(1574,9076870068535266394247),(1575,860257356004376670),(1576,972895723387936791),(1577,1144011620587798544),(1578,58830852235332),(1579,572022031244574779),(1580,73752740119740881854677140),(1581,5704917069),(1582,2271899778577775274351287710793772),(1583,2271899778577775274351287710793789),(1584,15053047628335000698926),(1585,6174761020),(1586,74357830281905344559374511),(1587,981902380337037398),(1588,9076798001594171441302),(1589,36875705900513246224818197),(1590,50583642480708),(1591,9408924973760431661218),(1592,3837386668332527419400),(1593,14905473675745324285998),(1594,999917878961684551),(1595,73752887684684622807072900),(1596,66498779337639292866560134),(1597,15034196175),(1598,9076798001593164415123),(1599,6510329888),(1600,122408425186410819356295234),(1601,119688342092277903713206338),(1602,1004420928631717972),(1603,10067443733),(1604,140202162446517),(1605,7423673909982550660257605573017646),(1606,77078245480477032680317118),(1607,1108014716520554631),(1608,134153036538019),(1609,1130537659036631188),(1610,36876591371245432970076183),(1611,1071983720276615337),(1612,4169432590551452655684),(1613,1153038064986783760),(1615,62129185357841),(1616,7248511067),(1617,609136625549358428175966994566),(1618,73752444949314404689027219),(1619,743151116342337553),(1620,139654822863034),(1621,69823657410009289765077124),(1622,1153049059701104804),(1623,126459138875433),(1624,57181383442509),(1625,9999671349),(1626,4353895506245625200687),(1627,4353895502396998729735),(1628,4353900032388126875727),(1629,468400752277356561),(1630,14462814868921438027822),(1631,9076798003793396162695),(1632,77077913394052657503928489),(1633,1107986125593895081),(1634,15905554492),(1635,1148538315999994054),(1636,69825498636350),(1637,128108541542441),(1638,92369111253032),(1639,53332421533776),(1640,508963939276202044),(1641,118761685704852),(1642,119859452272786),(1643,468429892288561160),(1644,126457663250569),(1645,609136020865042665328319053961),(1646,135255031472338),(1647,1044961020786016365),(1648,74357719596934552016199815),(1649,9076798002144061571255),(1650,1080989266169634856),(1651,131404995559591),(1652,62128917299232),(1653,118759403692165),(1654,972895729294057607),(1655,6198763614035793461288),(1656,14496628871),(1657,14496702599),(1658,531486885349703759),(1659,8855513613009849483408),(1660,47834460635158),(1661,15906349148),(1662,391858251249369095),(1663,15436415081),(1664,423386197419933718),(1665,468430991934488644),(1666,14496727175),(1667,17114734768),(1668,51682885648406),(1669,8412674663849934520452),(1670,73752887527039391577047172),(1671,9113515823514512384134),(1672,17047142519),(1673,6510329936),(1674,959370086871089300),(1675,12684615772),(1676,73753367372096930460377261),(1677,6936790980428728860757),(1678,131952670482472),(1679,12684615777),(1680,62128917299292),(1681,9003074085041173471396),(1682,99512581062741),(1683,82473305383045),(1684,69825297309758),(1685,11342610567),(1686,7859128219301800099880),(1687,454893802491289620),(1688,572022030170808375),(1689,508966138500882480),(1690,4686022498755535421519),(1691,10810269458237556883522),(1692,490949539357368390),(1693,8633932013791847137425),(1694,8560104498502420471974),(1695,1035925232349929606),(1696,55531511914516),(1697,52232909922324),(1698,123314344747336099095494722),(1699,5704925252),(1700,1153061708313141438),(1701,118760477474949),(1702,53332018872388),(1703,3837386693623106936873),(1704,34088551882774),(1705,75566940623003906559590578),(1706,981901280825409620),(1707,463926290647785513),(1708,9002898420463094104198),(1709,123314935137726998784917554),(1710,4501537032622733451317),(1711,1053945678710276258),(1712,9445881516150320775343),(1713,129204764188759),(1714,1153061707238989974),(1715,9003042531802678108308),(1716,5704802357),(1717,69826572509246),(1718,3691421716),(1719,1144046262788145329),(1720,314473645905757036955348426756),(1721,1013431976714756304),(1722,1153061708514320574),(1723,1031427680908943508),(1724,9445881521099398504670),(1725,17114521813),(1726,1013431976714764369),(1727,9445818464655153545404),(1728,1040435979809603750),(1729,35667407319741115780227122),(1730,9445881514501254799550),(1731,9445881516150522241214),(1732,38387896201707409774387255),(1733,14496718984),(1734,1031423831812767891),(1735,8523368657784919343254),(1736,9999917138),(1737,140754603090089),(1738,17114734761),(1739,129204898422916),(1740,9076770979996205965462),(1741,92918800089233),(1742,9002984002601856114836),(1743,8302007727800557535380),(1744,9076798002144061571207),(1745,999917878962151559),(1746,604184865318429938479590047876),(1747,81917643235378),(1748,1085491220020134096),(1749,454892702778163205),(1750,118209647952019),(1751,4353895502396998885398),(1752,9003056070092773687460),(1753,9408911461862038323398),(1754,71939646596776409689276550),(1755,531458295094239270),(1756,1153061706366836926),(1757,2576128490155799620174094440783916),(1759,5963320608758734235036160794886150),(1760,1040457421293019305),(1761,15089819494550180372486),(1762,53332018757692),(1763,8191336258459235664014),(1764,16108011625),(1765,1153061705090981983),(1766,20272877106370138091793196425368715270),(1767,12752183462),(1768,9002984002601856041107),(1769,8523620405),(1770,67076383744045),(1771,1008923978503471252),(1772,130306356584580),(1773,73752924623204367514050724),(1774,73752924623204365970473093),(1775,252559716987521837668862312452),(1776,50581092057133),(1777,131957436235919),(1778,1153059509826412719),(1779,508963937866604583),(1780,4353927054535982596183),(1781,9261373532570748764310),(1783,631423777755100336306609701014),(1784,125906229543045),(1785,4353927054535982620759),(1786,54432000286740),(1787,9076770979996205891767),(1788,1044935730206638215),(1789,16107995241),(1790,1144032512986611838),(1791,140200014921863),(1792,1144006672785416293),(1793,140200014946439),(1794,6778691666),(1795,4353927053985890770982),(1796,116560313360519),(1797,118758598410373),(1798,9076798001593970114583),(1799,311992929976338370547801489474),(1800,508963939276185677),(1801,9408839397120100843670),(1802,531472588476825619),(1803,67075914219597),(1804,3837314627233714200584),(1805,10773348927599706152964),(1806,118761685688467),(1807,123709353525384),(1808,1148544910854865065),(1809,129204495327313),(1810,117110136291464),(1811,53332488618001),(1812,794641),(1813,139647641436257),(1814,139647641198652),(1815,8264965586775809491040),(1816,9408884439712303276198),(1817,84024698282161779601981458),(1818,14362787959),(1819,972894629648474259),(1820,999917878961578119),(1821,69823657410009289765052548),(1822,2865986081256735250169009254784260574966325333),(1823,153825244228829027910474014717492913881124),(1824,4686004479955556556822),(1825,2576128491667288936085707345477676),(1826,53332622811168),(1827,262463237744553761983627837444),(1828,74357719601440899416244374),(1829,9076870067985376010409),(1830,792726454291169425),(1831,8892402627796626940069),(1832,2028404386586195586886435954900998),(1833,508967238012510256),(1834,1008926177124515936),(1835,262470492037476332790507159556),(1836,468427693399597124),(1837,463926292795285545),(1838,35667370430758766541848598),(1839,999917878961954963),(1840,454892702778335252),(1841,262473817099998114286678687788),(1842,17047535735),(1843,1153045214430683344),(1844,118211661512887),(1845,549710667369995814319500083332),(1846,1144013267573112852),(1847,38387896309805347112812623),(1848,3984951630218375176245),(1849,572022029701234767),(1850,69824827506767),(1851,8560329705974398263431),(1852,119687567288493311217205314),(1853,50583239622709),(1854,5704745013),(1855,5172633493308538258687149508755618),(1856,9445881512851786096766),(1857,2150158272886700103058918511525892),(1858,32039928826069036611199042),(1859,118761484550341),(1860,1058463020420743300),(1861,74357719596934552016576681),(1862,1153061708111814846),(1865,129205434826814),(1866,9999933525),(1867,117661570228361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da42868e531ca9 0x252c70a80cb18ce 0x404024834d026e 0xbdc0c1818500d6) (w 0x79c0f68a0f05f6 0x1934208840d080e 0x1cac156861311ca 0x1da63b287988197)) (q (w 0x192c2e2874117c1 0x6c415688e50c9a 0x4bc08a890b036a 0x32c0f0898501c2) (w 0x1ac13d81251262 0x1e3444d82950e56 0x23f470f8768941f 0x1bd23b4c0e101ce))) (q (q (w 0x242c25284e90ed6 0xd343eb8803022a 0x1cac326810105f2 0x157c09d8164951b) (w 0x40c25284e9019a 0xefc520413b8e56 0x14343088e5515e7 0x1da409d8c670e72)) (q (w 0x104420684070cb2 0x24a450d80af0cb6 0x7bc0c38183151a 0x24c406581b10c26) (w 0xab413d878d052a 0xab45468137024a 0xa5449880cb0362 0x7bc0c18187024a)))) (q (q (q (w 0x4ee3c6861304f6 0xf4440083a107dd 0x1bd426f8519094e 0x1d2417c87750d12) (w 0x202c3fd834d18ae 0x1e9c3d5800b1296 0x1fba28cc72b0f42 0x2f409d807b00fe)) (q (w 0x61c0c181850a32 0x32c0da8a0f03de 0x494472864d04f6 0xaa449882ad0c26) (w 0x88c3c6889b052a 0x38447440cb8452 0x1ac3ac812f0277 0x388c52086c10b42))) (q (q (w 0x157c1df8e5509f6 0x1e1c3c782010f2a 0x24c406589350e66 0x1974111827b052a) (w 0x101c116887d0cb2 0x2bc32d8411081a 0x1e3430981251252 0x373c46440cb9136)) (q (w 0x1fba065c0af0196 0x1c5c53b85e3076e 0x24840c08e3d11fa 0x1e544988ae103ce) (w 0x196432e87870f26 0x195c208840d080e 0xa5644d86130cb6 0x1d0454f8aa111f9))))) (q (q (q (q (w 0x1fbc6cb89ae8a33 0x14646e98e548ed3 0x24d4208840d080e 0x226c30981ed00d6) (w 0x1da413d81af052a 0x24a406585ff03aa 0xa56057878d024a 0x1da61568a7b025d)) (q (w 0x23240eb806300b2 0x32e11480cb052a 0x2b0214ac10309d1 0xa8c498827b0c26) (w 0x1e34065863d188e 0x24a420684070822 0x45c1ed40cb824a 0x1cec08982e88f1b))) (q (q (w 0x22cc0928929015e 0x3dc3f747fb8196 0x1840b549af81e2 0x50a507c01500ca) (w 0x28c055812f01e2 0x8b4114816502d2 0x2ae0578411081a 0x13c457f8e1d0731)) (q (w 0xf6c43e81150156 0x32c45940ab881a 0x6a449a40ab8156 0x28742af8a0e9437) (w 0x104411687fb1192 0xf6448583bf015e 0x283e09289290156 0x16c0658e251165)))) (q (q (q (w 0x283c47e80ab00ca 0x18c02c812e8157 0x184430381f903ae 0x24a432d82290cb2) (w 0x3ec3fd80ab024a 0x245a507c0cb1166 0x1d7c298854712ce 0xb8c49a83350e82)) (q (w 0x283c38287070e66 0x32c459871b01f6 0xb8a507c1251252 0x24d44858b5b1d2a) (w 0x1bdc38387330e72 0x2a361d38920943b 0x6042a684c10602 0x226c13d861303ce))) (q (q (w 0x18440d7860703f2 0x24a450788fd143a 0x2ac32d8659024a 0x2b0606588b301c2) (w 0x2b041bf8b5b1435 0x24a432c80af0cba 0x4bc50788fd024a 0x7e40eb806300b2)) (q (w 0x22cc50e86110c0e 0x8a432c80cb0ff6 0x2ac09289290cb6 0x2b6a055ca0f11fa) (w 0x3cc09a40af80c6 0x46c09b40cb821e 0x7e615c8d0a824b 0x1e8429c854b1001)))))) (q (q (q (q (q (w 0x24844c685dc8ff7 0x196c32b822d0452 0x196c32c8ba2941f 0x27264e485009437) (w 0x196c32c873b1d15 0x2b6e07c8e889583 0xc22570c3c71559 0x1c645074ba38572)) (q (w 0x128c2724a0f9242 0x8e411e85d097c3 0x342e08a812e993b 0xc1a6dec59b0d81) (w 0x1c5c2ee4ded824e 0x353e1d38d4e9c47 0x38961a581010621 0x2c561e781051629))) (q (q (w 0x242c46481b71645 0x1e2c39a87370abe 0x38f632c865d0f0e 0x1d6a744c7c30fad) (w 0x3412745c7430a6e 0x45427f4e8f8a1e 0x1bdc38382e09d23 0x3a6e07387b29d33)) (q (w 0x762047c34b011d 0x20b20fbc05903ee 0x19c1ee4e9d8fba 0x3a860c082cc9d3f) (w 0x1d72751c687133d 0xeec2674ea58e82 0x88c1a483829d4f 0x212a754c0ab045a)))) (q (q (q (w 0x159c2d04eab850e 0x32aa757c4791d5b 0x1fba758c11515fe 0x3ace09b8aff19da) (w 0xf7275ac07b026d 0x3ae60b48eb780c2 0x242a75dc1810bc5 0x283c44d4ebd979e)) (q (w 0x3afe29f8d24941f 0x1dc2760c2af0599 0xeba761c5690d1a 0x31b2762c7ab0fee) (w 0x1e9440e4c6d8a6e 0x3b265dd85f49d8f 0x1bd2240cc110901 0x52425e4c11856a))) (q (q (w 0x3b2e12e81ec8293 0x3b363eb81b50f41 0x3a363ca83691d19 0x3b3e3a185150eb5) (w 0x3b463a283390eb9 0x267a769c68b0fad 0x1941ed4ed5846a 0x73456083071daf)) (q (w 0x8dc35d4ac1881a 0x2f5c49a4ed98d7e 0x3b6e1e487a097af 0xe022a2c5450b4d) (w 0x106435d4edd8692 0xfaa76fc6670eb6 0xe7c770c441088a 0x2dce5b989289dc7))))) (q (q (q (q (w 0xba4183873b035e 0x127470b4ee58e3e 0x3b943cb89309c2f 0x2482772c0ab0712) (w 0x365c4988af11be2 0xe047728797066a 0x1d0405583610712 0x38747594d978572)) (q (w 0x365c485850d0236 0x36ec7218d349b2f 0x1d7429d86670cd2 0x1e5c19a89310ebe) (w 0xd341a783890702 0x2ac472864d0696 0x184269ac7410e3e 0x143c1ed88fd143a))) (q (q (w 0x19644d781d70266 0x3ace32d840d0452 0x2874097805b19c1 0x196428788fd1d2a) (w 0x7ec3034ce18cb6 0x287475983db0c22 0x196c206865919c2 0x143c47e812f09b6)) (q (w 0x1eaa50ecd630266 0xfbc08281030752 0x287449483c7164e 0x23f424e8e1707fe) (w 0x4cc097850f00d6 0x358c46488e50c9a 0x38fc5688af0943b 0x267a670c8e50c9a)))) (q (q (q (w 0xcd43ae8cb10cde 0x338449887970716 0xacc12f8b4f1242 0xbd43f782ab0de2) (w 0x404085811105f2 0x112c2b58d63143a 0x193469a8b1d0ee6 0x23243a080ab11ca)) (q (w 0x1fba50ec71f1b2e 0x45409b8aff1c72 0x242c2868e1d0b02 0xf1c4944a1d943a) (w 0x11f46f34ce187e2 0x3cc73e88fc9a6b 0x38fe01b84d09b2f 0xc2a759cd970fdd))) (q (q (w 0x178c32485ff0dfe 0x88c1dc81a70bbe 0xc1c32d8657080e 0x1fc75581ec8bff) (w 0x226c2ff851900d6 0x1e5c4988af11242 0x2ac1c083351d52 0x6bc50e88b30e82)) (q (w 0x14662878113060e 0x6bc28c8ac116e5 0x24c426d8113060e 0x1c7c1b08ea90f2e) (w 0x2bc7594519943a 0x44c1838aff0266 0xd841c083350a32 0x146650e88b30156))))))) (q (q (q (q (q (q (w 0x33b43f783411b2d 0x46c09b8aff0266 0x22cc28c890b0a1a 0x33f472b4519943a) (w 0x127429b80e71cea 0x2394326850f11fa 0xd340b945ff855a 0x33f43d3894b1016)) (q (w 0x193424e80e70dea 0xac156871f11ca 0x5cc4014ac1830e 0x39d428a8dbb1002) (w 0x134c24d86f51ae2 0x248456088fd0e2e 0x1c7c472864d030e 0x38429882ad0e82))) (q (q (w 0x2043f74ac18056 0x4cc68281390216 0xac2ff8ac11136 0xb34070823b0842) (w 0x1d043af88e90eba 0x232450e88b3055a 0x287445983410a32 0x125403f8e6a8bff)) (q (w 0x16c429587970262 0x23a429880e10b66 0x1034203887d0ebe 0x160408a83410a1a) (w 0x146446485ff1216 0x245c50e88b30e82 0x4dc03e89ae8a33 0x20f43af45ff8266)))) (q (q (q (w 0x28763ca898a907b 0x146449a8e8d122d 0x18e43168a0e8a33 0x2c644984a0f8c26) (w 0x2ac32b86590c66 0x146628c8613122e 0x2ac58e8d1f177d 0x146449a85670a32)) (q (w 0x2b0637485f2922f 0x258a58cc683156e 0xc1c02f81d90e76 0xd84089816902ca) (w 0x23a24b1c4110452 0x1bdc308414f829e 0x181c64783da96e7 0xd8c5c28edc991f))) (q (q (w 0x245c055822d0446 0x81431f81da9ae3 0x27bc28c4d97841e 0x3aa613086be9d1b) (w 0x267c6f3827d05ee 0x193474685650b3e 0x199c60288c911ca 0x1d0c37687630cd2)) (q (w 0x146439185470ebe 0xda41c083351ae2 0x24a2746c9170156 0x267c39981b10be6) (w 0x157c2b286b30f1e 0x1d0c74685a30b4e 0x1d7c33386690dd2 0xcd42a38763180a))))) (q (q (q (q (w 0x196432e83690702 0x232405588e50c9a 0x35c428c89170e46 0x3a343c989309d1b) (w 0x3a3648b80ab1316 0x13ac755c7431d09 0x375c19a81010ebe 0x239432683690702)) (q (w 0x127439184db0156 0x16640ae88fd0a7e 0x358c746889b0a32 0x1e826b1c9171166) (w 0x394c28c4e8d820a 0x3b762a385189d67 0x3b742d084750ebd 0x385468081050f56))) (q (q (w 0x146439188e50c9a 0x1ccc579861088eb 0x6bc0db81e11252 0x1964166818508ea) (w 0x232415689170cb6 0x2bce28c8d631ae2 0x2fec13e82611d65 0x3ace48b87650c9a)) (q (w 0x3b766b1834115e5 0x984772cbfb1b99 0x138c2fa85f70dd2 0x6dc58a8e1505f6) (w 0x3784399892902e6 0x157c2b2859d0f1e 0x193432c865d1dba 0xab43b2872311ca)))) (q (q (q (w 0x245c6b888c91ac6 0x17943ee4edd8a32 0xffc19c833f1d66 0x3914579853508de) (w 0x239432685a30b4a 0x35c446482ad0e46 0x3b922f2c5191ac6 0x17dc37482610662)) (q (w 0x385417d84e30bea 0x24a40b981b7162a 0x157c2b2878f0e66 0x24c41b48edd0bca) (w 0x239432686590cba 0x226c15687650e46 0x35c446485191ac6 0x38f44944173922e))) (q (q (w 0x19741b487930352 0x245c44d87230cb2 0x1ccc647417382e6 0x196c20686590c7e) (w 0x80423f8ce08bcb 0x1ac0418e971096 0x88c23a81af040a 0x196c206822d10fa)) (q (w 0x5cc48b84db0156 0xb3c166802b0302 0x35c446482ad0a32 0x2ac4c542239ac6) (w 0x24c41a0822288eb 0x358c48b84750f26 0x11d60de8b148447 0x150c3e18e63031d)))))) (q (q (q (q (q (w 0x2394326899f0fae 0x1f2461b464d8a32 0x2bc43ae875f031e 0x9842f9487d91ca) (w 0x1d143268af384ba 0x774391887d0dd2 0x1e4c49885610aca 0x1e3c39989290f16)) (q (w 0xac32c865d0abe 0xe0419a82cf059a 0x245c1b480ab0446 0x2324156851902e6) (w 0x378261bcd631ae2 0x323e11d82331b7a 0x1d1417b81bb0c99 0xac647887d186e))) (q (q (w 0x24c449482cf059a 0xe043c98733066a 0x15841b4878b0f1e 0x774111855f0aca) (w 0x23246b182ad02e6 0x197439189171ae2 0x5ce28c80ab0cb2 0x1eda09ac0f90269)) (q (w 0x2f5a111ce330016 0x196432e83811a3e 0x5cc48585190156 0x24c431d89208c9b) (w 0xefc1f78a41074e 0x24a439c86110c12 0x196c32c81af036e 0x21f60b9890b0a32)))) (q (q (q (w 0x263248bc53f0ebd 0x4b410285411a82 0x2ac116822901c2 0x2a341f942298a32) (w 0x212c3f7847b0c16 0x1ac040808300fa 0x604102484b8a32 0x19341a58e92931b)) (q (w 0x2a3623c8aba8c9b 0x22cc5ebc2ad1505 0x61c2de89ea986f 0x25ee1d3897a93d7) (w 0x141a43ec87d03d5 0x5cc75e4c8f8e26 0x196432e8c0699c3 0x19342af81731216))) (q (q (w 0x24d45ad83808cbb 0x1fba32ec0ab0cba 0x88a3f7c9af1342 0x130437984a10752) (w 0x15040b988e5097a 0x21f2472c5190e4a 0x2394070812f00d6 0x6040d287ef008e)) (q (w 0x3afc49087190602 0x232432e834b096a 0x24d2180c51919c2 0xc045ad837b1d02) (w 0x157c0b9890b0cba 0x258a180c89b0c9a 0x2f5c464465d8abe 0x193418088b30cba))))) (q (q (q (q (w 0x103429583dc8603 0x142c27f85010e72 0x157c18088fd0952 0x197632681731216) (w 0x2b6c0a1806102c5 0x142c27f865d01e6 0x1044116830111fa 0x19342af81731216)) (q (w 0xc06425812e80c3 0x17fc114805f02c5 0x26bc030864d0abe 0x104411680f10286) (w 0x141a114c0610602 0x126c1b08dcf10e2 0x242c206873d1432 0x1464326855f02e6))) (q (q (w 0x8b611488b300c2 0x8b2114c229186d 0x18411488c91356 0x8b620683dc8453) (w 0x8b4180c07d026d 0x142c27f85010e72 0x18411488fd0952 0x19342af81731216)) (q (w 0x1860b9890b022a 0x1820b9c0ef0f41 0xd0473d42298c72 0x1842a08a0f1166) (w 0x404680422d8a32 0x83407081af025e 0x60404189850ace 0x17942ee8493126a)))) (q (q (q (w 0x248449887170db6 0x574459862d0c66 0x103420386591216 0x1664055865b0cae) (w 0x226c50d88c90a32 0x23f431089290452 0x2ae0308613045a 0x177461f81f30195)) (q (w 0x18b449087170bb6 0x2ac73b850b1b6a 0x188449482291136 0x184309822d11fa) (w 0x196420686570cb6 0x112c22086be80c3 0x32e22284ea8157 0x318a114c3a7097d))) (q (q (w 0x95c0e1422d8a6e 0x7aa203c1eb03de 0x1c8c3a3405380a6 0x10463a2875c881b) (w 0x6440f682110385 0x24ba108c4071c36 0x1f1c10844078d76 0x14663cf87a70f96)) (q (w 0x7b211ac2350d81 0x24b22f2c1eb1c36 0x17fe186873b0e6e 0xffa15bc7a7056d) (w 0x15ac2b687411c2e 0xffc3f683508c9b 0x17a437a465784c2 0x1efc3e882108cb3)))))))) (q (q (q (q (q (q (q (w 0x395a32dc5bf100a 0x183232ec3a90782 0x313c185474783aa 0x8ba3f6c7010e7e) (w 0xc341ac835f02f6 0x1fea3f7c0610616 0x8c62247fb81d6 0x8c01581ee9097)) (q (w 0x195432986f490e3 0x10fc22386ba90fb 0x22ce54581ee9137 0x232600380ef1d35) (w 0x1eca472c23703dd 0xe9c28c48fd800e 0x60c4a54519805a 0x1a2485c187055a))) (q (q (w 0xc543ba49218126 0x17046d949298e92 0x202a498c63b0d32 0xf041e389358fca) (w 0x268640586f492c7 0x1f5a4d7c7370621 0x3b02507c28304fa 0xf9428c4a1b8672)) (q (w 0x2fc47e4519878e 0xffc3e881c295b7 0x26120e1c3c1078e 0x1fea61bc0ef030a) (w 0x31161d38a2918aa 0x313e3ca87331591 0x1274116874318d5 0x15345ff8e850a9a)))) (q (q (q (w 0x127439184e5154a 0xf046224c6b800e 0x1bb43ad4c45893a 0x12ec56e84e499c3) (w 0x76256ec49d0e46 0x1a8434c89af00be 0x1cdc3c4878b0e1a 0x358e02483f0935f)) (q (w 0x19761d083c90cb9 0x44c1ba89af02d1 0x14e0268052935f 0x13ac027804903d5) (w 0xec4df405380a6 0x1c344be49bf8bc6 0x25f639b81131592 0x35c60be817b0611))) (q (q (w 0xb526dec06b03d9 0x13aa70dc183067a 0x1dac6ad4e3d8206 0x356e17d82f9036e) (w 0x1ccc2e086991105 0x1cdc1b187889107 0xf2403883ee9c8b 0x39ee0db85f69cc7)) (q (w 0x13ac59383e50421 0x1d9c34189a08423 0x11046b184ea8ecf 0x13c27549a1888a) (w 0x1f1c1e480710bca 0x358e00089a10fca 0x842687c05f1a1d 0x84605f87c70f9e))))) (q (q (q (q (w 0x12743d9851909d5 0x84428cc02d000e 0xb41d08d630fca 0x14a108c007093a) (w 0x30c15b89430302 0x1c10c887d123e 0x3943fd421981c2 0x1ece31d85da856f)) (q (w 0xe123fdc1031799 0x17924a1c061158e 0x4140da84eb009a 0x1eca5e6c7c10f3e) (w 0x1841ae47b38b82 0x8be030822e86bb 0xd6a4e7c061139d 0x1844fa435b80c2))) (q (q (w 0x20d6030883493eb 0x19fa504c0611411 0x1844f6467f80c2 0x293e0308a4e93db) (w 0x2b92512c0611449 0x1845a14ae580c2 0x26ce03089b29687 0x2c2a4dbc061136d)) (q (w 0x1845b84b0b80c2 0x2e260308b8896e3 0x23c2557c061155d 0x1845cd48f180c2) (w 0x4e03080129737 0xa72558c0611561 0x18400c429d80c2 0x76030801c8033)))) (q (q (q (w 0x2b1a3bcc0610ef1 0x1845834ac780c2 0x2c260308b08960f 0x31ba2ebc0610bad) (w 0x18469d4c6f80c2 0x2f460308bd09a77 0x357a4cac0611329 0x18473f4d5f80c2)) (q (w 0x28ee0308a3a9ac7 0xbda030c0611421 0x17d434a86f104c2 0x169a34ac1b71cf6) (w 0x105c20f8763029a 0x39fe42a88cc9423 0x1f520c8c23b0321 0x1f142df86f5062e))) (q (q (w 0x3b3c11681910f7e 0x12e45ff82110a36 0x26840298005005a 0x1c8c24e8c6b154e) (w 0x1bd41f2865a80a7 0x146405f80c309d6 0xb45538723093a 0x31ac39182110a36)) (q (w 0x231a061c053154e 0x32a10cc8b10432 0x31ac02980c315b6 0x1c8c553802d0432) (w 0x1242f24053893a 0x220444188768187 0x8660bd8873110a 0x1aec34b827d0d81)))))) (q (q (q (q (q (w 0x12740298d468b7f 0x4141e484ea80a7 0x1f16391849d0cb7 0x8b43eac23d0ce1) (w 0x6440f34e818eb6 0xfa47408a0f0b7e 0x146c55382f10bca 0x23920c8c2b318d6)) (q (w 0x1f6c1a187610476 0x13ac1f285e50362 0x146c37a82b30322 0x193440283ff0f7e) (w 0x1e843cd87a71042 0x209463587c50f56 0x12740038aa7179a 0x2a2c70c41918e46))) (q (q (w 0x64422284eb0202 0x31ac391849d01ca 0xb425c805301c2 0x14e1d084b917fe) (w 0x250c1c4826b149d 0x1c6450041918f2a 0x21f448f87610556 0xbc632786551162)) (q (w 0x14e24e80531a8d 0x1d7a3b0c7451801 0x2904374875b0faa 0xf1c038881d1842) (w 0xffc3ec87ab164e 0x159400380e51422 0xb429f8c6b0ac2 0x1f16391849d1a9a)))) (q (q (q (w 0xe040c0827b03cd 0xbc43e247d585be 0x2a9c391849d0a7e 0x8b23e2c05301c2) (w 0x8b61ab87d5066a 0x383c11681b90a31 0x1c5538c6b0e46 0x153425d80e501c2)) (q (w 0x30c275422d893a 0x1f043cf83cf0372 0x15cc1fb822c8187 0x3ac061880f18d6) (w 0x1c8c553800701ca 0x2b6c27540c3893a 0x14a116c4451342 0x3ac11687c50186))) (q (q (w 0x30e24e872318d6 0x1e2c0b489af1bc5 0x22dc08983750f2a 0x2a9c06188ab1142) (w 0x179c0ee8c6b0abe 0x2f02061c7c500a6 0xae439b8363160a 0x15ac2b68210845b)) (q (w 0x12742a684bb0186 0x30e5538c6b0e46 0x2d0a108c1910f15 0x1a1c1aa45198f2e) (w 0x1bc434a8c0505ee 0x6dc73d85f50896 0x2f3441287e7078e 0x153463587ab0c9a))))) (q (q (q (q (w 0x2c5455380071096 0x30c02981b71c2a 0xbc2029c49d0e46 0x1c8c24e80530a9a) (w 0x14e55280e1154e 0x5a2061c013107d 0xd84183830b1a1e 0xc1a178c2b90226)) (q (w 0x1a646d941238246 0x1f1658f882e8d2b 0x19845d88ad10ec5 0x127451480528fab) (w 0x97c12e899080a7 0x171e3a985c69343 0x383a029c54d00a5 0x15343b149af9b76))) (q (q (w 0x284607284bc9403 0x12fa568c49d1451 0x293c1c24b05856e 0x2d0e1518bf2962b) (w 0xe241c283451329 0x24625e6c3690f2a 0x842600c7950f26 0x224c108cac70f2a)) (q (w 0x3b44434ac790a6 0x343e1568cfc98d7 0x22d26a6c0ed1169 0x2d2c5b84d939b26) (w 0x2b1a70cc7970546 0x2a16029849d150a 0xe2c563c34706b9 0xd741c24e818712)))) (q (q (q (w 0x3a041468297149e 0x2a461df8a909d03 0x30a749c1c5149d 0xd72061c01d0032) (w 0x3a6e1c2838b052e 0x3ace0cb86750bb9 0x4cc0808e8509d5 0x2a142cc85610a22)) (q (w 0x157c39184db096a 0x127425e80e1000e 0x1be03783f0950b 0x227c25e8a8518d5) (w 0x21ca542c053093a 0x260be81790012 0x40427580071d09 0x15846eb849d0e46))) (q (q (w 0x38426d84b50b32 0x12ec1cf888c98d7 0x1c646bb8b37066a 0x127463589110336) (w 0x157c07080090422 0x8446ca8d4c8423 0x20fa635cad1150a 0x4e4682810b0102)) (q (w 0x38425a85110266 0x84426d859901da 0x2aa6a6cad1150a 0x1c707898b04f6) (w 0xe8428d88ab0f2a 0x3a6c19a8a530ebe 0x3b442b88ab0f2a 0x2b441088c6b1a9a))))))) (q (q (q (q (q (q (w 0x19d42ef4211950a 0x22da635c641032e 0x32b45274d4d81da 0xcd44464e858336) (w 0x66c38c8d77166e 0x249425d839f1a9a 0x2b4424e80e10422 0x5ec3e24211950a)) (q (w 0x6c0be8011002e 0x84610889588f8b 0x1e22030c37500c1 0x44c1ba897f0e1a) (w 0x7440b488d8e6e 0x371c0b44a858026 0x264a04fc111013e 0x30846df49938dee))) (q (q (w 0x353637682cc95a3 0x1d7a6d8c63d1b61 0x5e41724dbf9a9a 0x378c0b44dc782fa) (w 0x8bc399836f0f16 0xddc218436f9712 0x3b445043778e66 0x2e26340878a8863)) (q (w 0x8421b7cd6506dd 0x66c6d842118a9a 0x6044e04db18e32 0x26a608b89a89d7b) (w 0x3b06147829b045d 0x28e276ecc23133d 0x8ba773c7190336 0x2b721b5c37106d6)))) (q (q (q (w 0x23221b8c5410422 0x359458a48c980a2 0x1e54080858706d2 0x214c4498887127e) (w 0xe9c0044add80a6 0x3846eb84bb179a 0x127426d84b512b2 0x2b742a6893f0202)) (q (w 0x139258ac21106e2 0x1c8c24e875f1d56 0x3a6c19a854d000e 0x2c5442b88ab0f2a) (w 0xdc61b8821115ba 0x7a56ec7430a3d 0x20c04088470c16 0x19745824b1580fa))) (q (q (w 0x2c1629c849d0782 0x204a1b8caa706e1 0x645424d658582 0x39c67388c3a950b) (w 0x208c3058c451249 0x144097808100fa 0x24fc08080bf09ca 0x23bc1088723093a)) (q (w 0x3840298371113e 0x2e346d8892c988b 0x12fc272839f078e 0x227c1088723093a) (w 0x846622805306e2 0x2e36409871111c1 0xdc41088aa7116d 0xdc612e81c08423))))) (q (q (q (q (w 0x1eaa622ce150ff6 0x196c5938c4501d6 0x1c8c2af82f11112 0x84432687d1093a) (w 0xfba3e8c0531116 0x4bc3d5806b0752 0x1f4408084e3017e 0x196c070888b0c9a)) (q (w 0x157c10882f11112 0x1f4624e872300a6 0x2d6444482b71b11 0x40402883c7112e) (w 0x1dd449f84e50696 0x222c39187410fa2 0x844029849d1cea 0x40c5938c44856f))) (q (q (w 0x1f3c444865b0f56 0x15ac3f283ff05e2 0x2d623e7c88b0abe 0x1f461e3889706c2) (w 0x1f4444481031609 0x24fc272810100a2 0x12f420e83a90f9e 0x221c73a82b7097e)) (q (w 0x14c391849d1116 0x7346c040518422 0x1bd42f4880a856f 0x24a4208831b0b8e) (w 0x195a2e3c7410ee2 0x13943b88447071e 0x19722f4c49d0e46 0x1f942e385e90206)))) (q (q (q (w 0x13943b8838f088e 0x24fc2a48537097e 0x12743a08b1d12b2 0x375a2e3c2110e46) (w 0x327c00f45e98f5a 0x42c0888819104e 0x9ec15081fd025e 0x64c6bb8e191abe)) (q (w 0x6642f482df0332 0x2d6c26d84b505be 0xb7a2f4c2110ace 0x8442f4817916b6) (w 0x4da2f4caa501c2 0x17a402846578a22 0x7140e681f68bd3 0x44c6e78381025e))) (q (q (w 0x38144b1465d86c2 0x843d582b50dea 0x40408584eb107e 0x228432d8d2b000e) (w 0x1f3e24e87230cba 0x1f461d480eb097d 0x20441f80bd0f42 0x228432d87cf025e)) (q (w 0x1c391849d0cba 0x385c4008b5b1a56 0x15ac00387410c9a 0x17a410880510ada) (w 0xe2c14b835a8bd3 0x26545b8464d870a 0x17a674a85e88cbb 0x1f3e16f81fd0701)))))) (q (q (q (q (q (w 0x25663f28b0318e5 0x4040978b5b0f9d 0x84458e893f0696 0x8123e7c0510bd2) (w 0x171a0e3c1c700fa 0x17a43e78b0581c2 0x253410184988f9f 0x260c1a586810702)) (q (w 0x25624a6c723163a 0x385c13085370972 0x2c742e3898312be 0x84473a80070e82) (w 0x127439184e5078e 0x20e44a683350bd2 0x1ac04183bf146e 0x24fc080812f09ca))) (q (q (w 0x1442f48723093a 0x17a458287cf0422 0xe3c1d48e8280a3 0x12e634587728423) (w 0xf24275804907dd 0x37045698e4a8b8f 0x8ec16645e98e76 0x153450b80508f9f)) (q (w 0x253634586bc80a3 0x2d0a4acc63f1719 0x1f9c1a84a178f2e 0x10641f54b058fa6) (w 0x249c1a582b68833 0x19543918de90ee6 0x249a5a1c6530ca2 0x19440d781cd0be6)))) (q (q (q (w 0xe9c2e74b8d8ca6 0x37a44938dc1123e 0x194c328864f0e46 0x173e02980511132) (w 0x249c1d38db1123d 0x194c32887231bd2 0xe7c02980511132 0x247c0708d6698e7)) (q (w 0x247a6b3cc55097e 0x31cc62a8d670e32 0x194c32a86f50556 0x1c8c24e80531132) (w 0x17fa62ac0511162 0x2d0c6f485cf1522 0x231c5c682ab0ca2 0x127432a86f5055a))) (q (q (w 0x14c44c8c550ca6 0x4ca028c72300a2 0x5c430640538226 0x173e52283ee82e3) (w 0x1122ffcad30c11 0x330c52744398872 0x2a462af8b60948b 0x59a522c2b91489)) (q (w 0x3a5c1064b439bc6 0x2e3634e860896c3 0xfaa62ac097149d 0x42c4174c738836) (w 0x33c603e8cf09987 0x208a526ca4d14d9 0x37642ee4d6780fa 0x39e26e7c5e11b13))))) (q (q (q (q (w 0x30244a64e058f42 0x17740208dd8929b 0x6ec2f940418bc2 0x91633382449bb3) (w 0xe2a70cc10b107d 0x27b2725cb710492 0x2cd40204e838772 0x3b045b04e959aee)) (q (w 0x256415f894f08ba 0x1262409c1cd1026 0xe7c66f49598d02 0x3a5e35183da96c3) (w 0x3aae0b48de30f1d 0x3ba637b87030bc1 0x208a661c1111985 0x267a775c1110216))) (q (q (w 0x2efa776c5490a6e 0x9745fd4bbf866a 0x19c2778c2fb1ddf 0x12242dc4ec79d8e) (w 0x5e40bd82069de7 0x3bde19f8bfa9deb 0xf3e1e783cd1cad 0x63a4acc3bf12b1)) (q (w 0x1ca449c4e899d12 0x242e0c2890a9273 0x2d0277cc27b03dd 0x1e8c5e04efb88f6) (w 0x9c418347a38612 0x37a63968de89dfb 0x3bfe449862f1221 0x832672cb4719c9)))) (q (q (q (w 0x24924e1c9c3132a 0x18d449b4e019c02 0x1a943044f01913e 0x22b431788869e07) (w 0x22d431a88869e0b 0x29660708a589e0f 0x1832784c62100a1 0x35744584f0b8bfe)) (q (w 0x3a560cd8e949e1b 0x1ccc1178a3b1e05 0x3c3e31680509e07 0x2f92788c63900a1) (w 0x3922789c6990d36 0x18646124e498e76 0x302c12085dc8c33 0x3c560d78958984b))) (q (q (w 0x1bc415882af1d91 0x3c5e31d8d229d93 0x4da78cc36b1069 0xf2456d4f1b8226) (w 0x3a8e3428ea29e3b 0x7b278fc1830599 0x9dc5f74f2180e2 0x2f6a5f7c0a1013a)) (q (w 0x9940fb4bdb807a 0x384e2c48e1283ef 0x37c2543c50b150d 0x44c6614df18572) (w 0x38463148e109987 0x3852564c7951591 0x1c7c4c14e158e62 0x1fee39887fa9e47))))))))) (q (q (q (q (q (q (q (q (w 0x27a2632c73b18c9 0x1cb46f949e98726 0x2bde3118af69be7 0x353a6b1c7371ac5) (w 0x1cf44e44d4f8c62 0x39ee3978e7a9393 0x196a761c7271d85 0x5e4725465b8e62)) (q (w 0x371e6e38a089c97 0x11d2792c72d1645 0x160475844758e62 0x250e3ca89429d63) (w 0x27a1cac39512c5 0x193c122409f802a 0xf3e1c883ce848b 0x3a524b1c7271631))) (q (q (w 0x19447514b198e32 0x2fbe1378bee9d2b 0x1fb2524c1bb1491 0x1462247ed8e1a) (w 0x204e31f8812988b 0x70a720c71f1c81 0x1db43b341c38792 0x5be398816e8ecf)) (q (w 0x39f230bc6171be5 0x1434758476d8682 0xe5632983949be7 0x292204fc40b013d) (w 0x1cc46224a498e5e 0x70e1c881c2988b 0x2b621c8c6270fa9 0x1d472b47d58c9e)))) (q (q (q (w 0x18944954ad988e6 0xee42ef4ea38c6e 0x204c22e8ed69d63 0xfba76bcc971b82) (w 0x2b6631b83eb15b2 0x220a793ce9d0d2d 0x2840eb426d84da 0x225430a88968143)) (q (w 0x188c4894caf995e 0x18b444a4f299126 0x188c4964f2b8c72 0x18e468e4f2d913e) (w 0x3cbe21383b89a3b 0x3cc638187110615 0x3b0676086771e05 0x185649286151259))) (q (q (w 0x24724c7c98f1225 0x18844574f338c42 0x3cde31689109e6b 0x21ca799c62d1e65) (w 0xafc7814f398c5a 0x7344db8d810e22 0x220431388729e77 0x17a613a85e89e7b)) (q (w 0x3cfe45a861b115d 0x38627a0c6331169 0x12142d84e198222 0x3d1601f84d09e87) (w 0xe1a7a3c3b714d2 0x5ec1864f498526 0xaac1884f4b82fa 0x3d3e0e8822e9e9b))))) (q (q (q (q (w 0x3d4639d8f4b1e31 0xc127a9c09902d1 0x1cec19543058b82 0x11cc35d432b839a) (w 0x17040ce8a689eab 0x3d66595832a9eaf 0x23861ce839911c1 0xb3a2f4c5e9192d)) (q (w 0x128c5e14f5b8562 0xcf43ed4bc38ad6 0xabc1674f5d866e 0x18443888d809ebf) (w 0x25141df86810696 0x1cec27484e71312 0x3d8e31f88b49ec3 0x98a4c4cf151311))) (q (q (w 0xefc1f74f159bce 0x3d9e22b86109ecb 0xe5a7b4c6330d75 0xec42098019003a) (w 0x1fc41d74f6b876e 0x61c0c1816e9edb 0x3dbe17580b3055a 0x13a2037c47d00dd)) (q (w 0x3c742744f718946 0x19ac7694f1d89ca 0x283c23986c10d7e 0x129414a466b9002) (w 0xd3c0d88a02852b 0x2bd657a84e49da7 0x1a26b2c10d1ac9 0xf5e1eb861108ca)))) (q (q (q (w 0x1dde4a28af50eed 0x2bd607980f91065 0xa546ad825d0fb9 0x12940818e150ff6) (w 0x8e41568d2f1216 0x2f8a697c98511d2 0xab46978be3820a 0x356e3d387669a5f)) (q (w 0xbe43ba84df0ecd 0x1e9c1a6874918ae 0x1d9e1568be31216 0x61c468885905a9) (w 0x31863ee8c6090b3 0x3dce07180e90f4d 0x178a7bac5a902d1 0x3dcc7ae4f77806e))) (q (q (w 0x3dce1568ba89ebb 0x25e27bcc0e91b55 0x2e245564f7b8226 0x36be1568dae9efb) (w 0x3dfe38287130611 0xb827c0c1b71e49 0x18847924f838326 0x12ac38a4f85836e)) (q (w 0x3e1e0be817f0826 0x22ea7c4c1af04f1 0x15e46bc48bb873e 0x35d61b48d749f17) (w 0x37a27c6c3671b09 0x3e327c7cb390dde 0x1dc4224f8d8d52 0x36f613d8dbc9f23)))))) (q (q (q (q (q (w 0x20da7c9c3351b4d 0x104c1cd40b5816a 0x227430e88969f2b 0x16142db4ea39d46) (w 0x6dc4f54f978906 0x3e661a687da93d7 0x27ae0c38c1513d5 0x2e3a2a2c4710a89)) (q (w 0xc230cc61903be 0x1aea127c0b7049e 0x1a0c30c4f9b88f2 0x26c018461996be) (w 0x2d7e1a583848063 0x24e27cec1131701 0x2ff249ccab70dd6 0x6dc4b14f9f84f6))) (q (q (w 0x324664888569f43 0x28227d1c0fb09ad 0x34ea504c0fb0226 0x1ec09742218442) (w 0x3e9e61989329f4b 0x1a4a7d4c4a509d5 0x25147d5c77104c2 0x88441a49458dd6)) (q (w 0x1704324422186c2 0x6047d6c5e30bbe 0x1b040f7839f0cbe 0x3ebe14380771682) (w 0x20940f185f50b7d 0x1c420f879f0d82 0x137452083eb00ea 0x15942b386ef094a)))) (q (q (q (w 0x16fe3cd87f083c7 0x53a7d8c3771255 0x10320a7c5a102a6 0x3e441f41538d06) (w 0x5ec726801e9f67 0x6c008801702f2 0x3a360818e8c9c9b 0x3ed63288617124d)) (q (w 0x101e3278651080d 0x2c443f1825f1979 0xeba30bcfb50c2e 0x32f61f883eb004e) (w 0x3ed665e87f31cf1 0x39e43d08e8d1f51 0x11d41f583ab0746 0x129471e4fa9878e))) (q (q (w 0x9c03c87af0f3e 0xf1c23a83eb07e2 0x24c4114079800e 0x9401385d48f5f) (w 0x3ede31088c49c7b 0x16c27dcc6211259 0x2f545934fbb8a1e 0x359e0798d6697ab)) (q (w 0x3ef655682f30bed 0xf6a7dfc2a10701 0x3f06303860900ce 0x2e8e0e6873b1745) (w 0x2d3a7e1c07d1065 0x1aaa4dcc3b71372 0xe9c64c4fc588ba 0x19dc1174c998c52))))) (q (q (q (q (w 0x1d2c3a68c650c0e 0x1a6463781a90e12 0x24ba33bc3630f26 0x184c33b8fc78c66) (w 0x2fc27e4c73d10f6 0x24543ca8387066a 0x101c13d836308f2 0x249c7e4892f1792)) (q (w 0x2f2646389091266 0x3f1c5d386391131 0x247c0c38c14974f 0x2f2433b863b182b) (w 0x24cc493873d10f6 0x101a7e3c8c71212 0x24ca203c92f08f2 0x3f264848c899912))) (q (q (w 0x3f1c44c8ba51791 0x17045d38fc91162 0x231c4998927123e 0x2f2431f8676974b) (w 0x2424499873d10f6 0x3f1c44c8927118e 0x2e963168ba4974f 0x2e945d38c891161)) (q (w 0x17e25d2c909118e 0x19444e481af0e42 0x15fc52b83bf0ca6 0x3f607e8b4e8bf3) (w 0x295e254850909f9 0x17e608d850d0bf1 0x13fc4e483bf13bd 0x1c8408d86530ca2)))) (q (q (q (w 0x14fc5ff49c98b26 0x24544e4850b11f6 0x231c4998ba50bf2 0x28f417445f99212) (w 0x19545f883411162 0x1c7c08d873d0ca2 0x102c22f816a85d3 0xba617488c682d7)) (q (w 0x272632986511c0d 0x2dea4efc4b119b5 0xba42fc4a3d8d36 0x9143ae42e99212) (w 0x2dee0d88ecc8bf3 0x1b8c3a28ba59406 0x1e8429d8800974f 0x15442d84bc9800e))) (q (q (w 0x16147a14c898af6 0x108e21180869c0f 0x1392766c41f0ce1 0x3d0e65c84410dde) (w 0x3f1e281859107b9 0x3f26330862b0d79 0x1824303806703ad 0x2dc41a28b089f97)) (q (w 0x2b225a5cb4b15ca 0x5fc38a4fcd8e6a 0x15e47224fcf82fa 0x30be1d38c2e9c8b) (w 0x2cca7e8c71f121d 0x3d3a599c3bf0d02 0x3d3e2e0861102f6 0x3f4e448862f1209))))))) (q (q (q (q (q (q (w 0xf726fbc73d1bed 0x4da7eac4530032 0xab443c4fd7822a 0x3f66146820490f3) (w 0x340a7edc34317f5 0x13dc1ef4d038c3a 0x1a8c1e98db287bf 0x19a43308e5089ef)) (q (w 0x260c4ac84e49fbb 0x1e0e3c186ac92b3 0x134426a85230ab1 0xd844c04fdf8e36) (w 0x24c403388829303 0x3dac2a984ce9fc3 0x3c7e19f8f1e9fc7 0x3f9637f87131b39))) (q (q (w 0x33ea63fc16d18fd 0x2cdc16f85e30a62 0x1c6c0d283b71372 0x200c64a84e89373) (w 0x98412287d70a2e 0xc3c55b8d310d12 0x19a43a0871f1e46 0x1d8426f82f88a2f)) (q (w 0x35ac40187db0566 0x36ec40087e50972 0x1c7c28b856d0a2a 0x145e33484210e82) (w 0x3eba64ac53507fd 0x159c49c4cfb88fa 0x289c1928afa9273 0xe241c28243045e)))) (q (q (q (w 0x392257dc3631892 0x8740e8883504ea 0x312615f8b08906b 0x9127f3c29f0711) (w 0x30143af8fe98e86 0x1d147f44feb8a8e 0x2ab45e384e69fd3 0x3fb6658899e978f)) (q (w 0x3fbe251856b1671 0x82c6fc808111c1 0x3f0a6b2cd65039a 0x23b43214df98102) (w 0x81410582a3132a 0x5ec0bf860c9f87 0x163c2c480c29fe3 0x3fd61518ef49fe7))) (q (q (w 0x21ca7fbc50d0b6d 0x326435d83eb16c2 0x5c25b0c17908f2 0x5c60bf817b002e) (w 0x32f220cc41d0831 0x15c27fcc6610d72 0x10a4209496992d2 0x3e1a7fdc5b70b66)) (q (w 0x3dac1d88f878e96 0x1d8a7fec65f0bc6 0x388a7ffc4d10a62 0x2522711c17f02f2) (w 0x1d0c30b42f385e6 0x2a52800c5e70e82 0x2a1a801c17902fa 0x12a439e811b1f8e))))) (q (q (q (q (w 0x17347ff4a878a16 0xf0c1f54fc7873e 0x15346924cb99972 0x39c07782229fff) (w 0x11144cf4223855a 0x6f45f582faa00b 0x1f5c3e187a1031e 0x401e390887b10c2)) (q (w 0x1cd422f84651bdd 0x104c1ee8e129bdf 0x37bc0b45009802e 0x402e2508e329bdf) (w 0xfca0b9c0e702e5 0x17da806c47b1516 0x403e39781bd0796 0x102c2c8814302c9))) (q (q (w 0x40461a5822b0036 0x130419e83a1133d 0xd3c076854111d2 0x40242898885069a) (w 0x21ec43090110826 0x2bcc4cf50098bce 0x21ec43086ef093e 0xb4418a82391432)) (q (w 0x3b439782ad11d2 0x274c80484150c42 0x5c00d80111052 0x13fc22f83dc9433) (w 0x5c286858102d2 0x402450c886ea013 0x6c41485e70696 0x286600889d3002e)))) (q (q (q (w 0x2062804c62107e1 0x12d407f5011874e 0x404e16380110036 0x27a43df83190f49) (w 0xea41d083a7031e 0x23a4168900d0472 0x188423d90090bda 0x4bc286806b10de)) (q (w 0x21ec00f90130266 0x6ec0de82ad0e5e 0x5c00889d31052 0xa8472642398036) (w 0x6f41118239014a 0x28641bc8a0310a6 0x4ca11cc72f10c2 0x17b6285831994f6))) (q (q (w 0x17b250cc45f02d1 0x274c11c881b055a 0x5c008801b1052 0x301407190068473) (w 0x151c47489f71bc2 0x6ec1568f790682 0xc64287886f1622 0xc6631082ad13d6)) (q (w 0x1f6c3748af3174d 0x3784602875f1ca2 0x1e9c156887b0a8e 0xd0447480e301d2) (w 0x4ca2f6c8610e5e 0x29ec2f6886f0a1e 0x11d418c82ad0c42 0x3bdc6e643198c42)))))) (q (q (q (q (q (w 0x139c37584a50ede 0x6ec1e38b27155a 0x218417c82fb08ea 0x404156872f10f6) (w 0x17b630982390632 0x1ac4408ab3003d 0x270c7fa83c70542 0xbec0db8853040e)) (q (w 0x5c008801b0c42 0x1cbc115817b02f2 0xab418c81010bda 0x3c2443345ed8472) (w 0x295a11cc2390bda 0x114c1ee45ed87ba 0x295e070813893d7 0x1a0c6b5808f1559))) (q (q (w 0xd846618306811f 0x4400d8239105e 0x274a11cc17b002e 0x5e454a88671e12) (w 0x324253dc01102fa 0x257c43983350e32 0x2ace42b853f1d7e 0x2d6c24d8e9919b5)) (q (w 0x4dc09980e11572 0x29ec559886f0a1a 0x219c78488290bce 0x215c0be8179152a) (w 0x29ee00d80170022 0x10a44f58cc70ab5 0x1e542bf85b70b66 0x5e454a80170a1a)))) (q (q (q (w 0xcd4528455b82fa 0x2ace0708c91097a 0x3afc43980090e32 0x219c2ad886f0a7e) (w 0x5f40bc8857152a 0x5f455982e48013 0x208a2adc85702f2 0x20a42f38a7b0012)) (q (w 0x215c54a88671e12 0x440be81790472 0x25d211cc0170036 0x9ec15188810d0a) (w 0x29ee0bd8179040a 0x209c3c982a70711 0x39ec00f834b0d0a 0x29ec40b807706f2))) (q (q (w 0x6c310900900d6 0xf0c23580170022 0x21aa53dc7c50472 0x219c2f380091e12) (w 0x5f453d8857152a 0x1ba4761400982f2 0x1c9c1e186210be2 0x8e400488850d1a)) (q (w 0x20a44e984fe8013 0x4400d855f0ada 0x331c7fd4a7b802e 0x3df2559c50d0afe) (w 0xc6408083690b0e 0x3c2440d8a95107e 0x1f143ca8ab310d6 0x24437817902fa))))) (q (q (q (q (w 0x6c00886210786 0x5c11c843d07ba 0x15b479143198bce 0x143453d8f228f8b) (w 0x221434687c51052 0x2443783dd0632 0x179c00b80110036 0x3fda004c239087a)) (q (w 0x2a6211cc7950afe 0x19f418cc17f02f2 0x5f461847c58bba 0x24e44424a7b82f6) (w 0x6c6c08b1f1062 0x5ec00b801102fa 0x20bc1b08a7b10d6 0x24e600b80110036))) (q (q (w 0x5fc0bc821f0f89 0xefc4f385e28f8b 0x1cfc2a18a6c93cf 0x1ccc412878f0fc6) (w 0x3ea443b869706d2 0x157c49c887b10c2 0x27bc22586811d9e 0x18a436086bb04b6)) (q (w 0x29ee3b2866108f2 0x29ec54cc50b1051 0x1c9400b80110036 0x159c54c4ab39272) (w 0x4400d8ab3110a 0x285254cc9ef002e 0x20643308ab38a8e 0x2e9e00b80110036)))) (q (q (q (w 0xefc1f583a30ae9 0x20a4254873509fa 0x2a645d3888514f6 0x1c9476786bb0896) (w 0x6c40c86290cc2 0x21ec43080170022 0x27bc2af893908f2 0x446bd882894f7)) (q (w 0xf6a54cc0170036 0x136c2af80171432 0x197c7b585e29433 0x1aea5d3c6bb0d46) (w 0x184423286811ffa 0x5ec0bc8a1902d2 0x1c5c2af847902fe 0x102c2028f8688cb))) (q (q (w 0x5e43408ba69433 0x38125d3c71702fe 0x1d403884a503c6 0x18441df83f109d6) (w 0x11940808a19174e 0x2443b863d102e 0x5ec00b80110036 0x11e443d886102fe)) (q (w 0x29ec38b87c50c26 0x1cc44f783690d5e 0x20c20f1c9391532 0x78c39984658012) (w 0x78e00b80110036 0xd341a782451ed1 0x6c41886831322 0x221443080170022)))))))) (q (q (q (q (q (q (q (w 0x19f44f386109533 0x1d4420584050d5a 0x12a454c87391f9e 0x158c2b385691052) (w 0x1f1430981e3110a 0x87c3578a7b0e2e 0x5e400b80110036 0x8ac112817f02f6)) (q (w 0x78e4f7893908f2 0x315a4f3c50b09f9 0x8c72b4a7b869a 0x28a46a084a11c22) (w 0x3b845e9887b10c2 0xfcc52a804d13de 0x6c40c83a70c52 0x78c43380170022))) (q (q (w 0x241e84a9988f2 0x2a6429e88010ff2 0x295477083f3009a 0x18a41d3805117a6) (w 0x5c008801b1032 0x27bc23c887b10c2 0x219a52ac1e310ce 0x91254cc1e30a82)) (q (w 0x15a450a834d069e 0x20c44428d6b0ac6 0x4400d87390e6a 0xfaa618c861002e) (w 0xefc25080710422 0x18f43088761102e 0x200c34082450c12 0x35ac3b984b910ee)))) (q (q (q (w 0x19a433388011b76 0x4400d8a150e82 0x21840bf817b002e 0x1c9431985c510f6) (w 0xe8433389409c23 0x218470885749c9b 0x18cc726805110f6 0x3df64e985069c23)) (q (w 0x1be437e878f0bf6 0x197c1b485e30bf7 0x1aec5b08885073e 0x112c22285691dc2) (w 0x157c23c817f02f2 0x1444148a5513de 0x440f188670c66 0x177a5b0c0170036))) (q (q (w 0xe7c1b485e30bf6 0x3b3c5e988850cbe 0x30c45b08e110ac6 0x6c31980511052) (w 0x5fc0bc80170022 0x27bc2af893908f2 0x2a6452a81e310ce 0x219c31980508bf7)) (q (w 0x15d25b0c1e31533 0x21ec4308a151d9e 0x178c37e8f7c9c23 0x14fc6188e110cbe) (w 0x29542af817f02f2 0xe841cf8b611052 0xfc422283bf07e6 0x17ec49c81e310ce))))) (q (q (q (q (w 0x5c00d80110c66 0x20fa0f1c9ef08f2 0x151c3b145fb8682 0x295629a8ca09273) (w 0x2ba2431c8630eb5 0x16ca5b0c4fd13d6 0x109c05d4c318852 0x3cf2650c3b90866)) (q (w 0x156a3e2c6130f8a 0x156e433854d058e 0x156c38c89dd1031 0x6c00888670a9a) (w 0xfb22adc335002e 0x1cfc19a875f0a62 0x12a438d87391f9e 0x15442d94e118ab6))) (q (q (w 0x102c2bb85ec9f0f 0x1e542bf8b608bdb 0x8ac38085ed0ea2 0x12a40f1886f0a12) (w 0x3b8c26745ed802e 0xd34298853b048a 0x2cc43af875d069e 0x20bc44287411ad6)) (q (w 0xcd4430873d0e6a 0x384441884a90a12 0x1c6c3e281e310de 0x6c00886af0ab6) (w 0x17b47e74701802e 0x1c6c2548e110e02 0x1c643e2455b8ab6 0x400c40d45ed9e7a)))) (q (q (q (w 0x6c00885ed00a2 0x13022f6c6af002e 0x38438c854d2022 0x400c16f8c9110ce) (w 0x20a42ad82c702f2 0x5c00d80110bda 0x17b632f8a148ab7 0x1534380ca511571)) (q (w 0x1bdc2ff8ff096c3 0x184c30d87c510ee 0x8940bf817b0d5e 0x5ec0be8d80844b) (w 0x6c008882f06c2 0xf1c047417d802e 0x145c417817d1062 0x5ec578875f0eba))) (q (q (w 0x22143a0887b10c2 0x5c00d8011044a 0x442ad883f0682 0x2e9a0bec0170036) (w 0x198443987171432 0x154420942258d76 0x1e5406845ff8aa6 0x3cf438b87c481a3)) (q (w 0x130c39f8fce8f8b 0x160c2db875f0996 0x1e5406885310bfe 0x114c7b344c38682) (w 0x892430c17f02f6 0x21841ed86110d02 0x21dc39984c308d2 0x5ec35787c50012)))))) (q (q (q (q (q (w 0x20fc0f1886f02fe 0x6c00884db0ab6 0x5f654c817d002e 0x219a0bfc4a919b9) (w 0x20a439c817f0eda 0x21dc00d8011002e 0x20fc0f1886f0012 0x6c008817d0ab6)) (q (w 0x1844418417d802e 0xbd43408683035e 0x404093882f1c82 0xe6c1cc839d0a0e) (w 0x4544e241e382fa 0x1ce441842258a1a 0x141a0f1c1e31ad6 0x156e4e984c38b26))) (q (q (w 0x156a3e2c6670eb5 0x1cd426d839b0732 0x1524726455b82fa 0xe6c1cc8f7c90c3) (w 0x33d44cf487389b6 0x1ba418f823710f7 0x25d455b86bb04ba 0x18cc38f868312c6)) (q (w 0x3954546881a863f 0x103c204850d0a16 0x258e2af817d0806 0x206c29e8533063d) (w 0xe3440a8531099e 0x11e40be839b072e 0x89472a84790b42 0x140c37b87391062)))) (q (q (q (w 0x103c204839b0732 0x258c08a817d0806 0x33d46a2431f8abe 0x11e455b85a10dd2) (w 0xfcc0708a8a8a67 0x32046a283a10982 0x1f6c3ee85330ad2 0x1a0c72986bb046e)) (q (w 0x20c423c834d069e 0x395440d8dc9105e 0x142c38e873d0e72 0xc7c27f85070a1a) (w 0xe3440a86af022a 0x103c204839b0732 0x1ab218fc17d0806 0x14ce306860704e2))) (q (q (w 0x3c8a29ecbcf107d 0x1d04536471d8abe 0x187e30f8fa092c7 0x27161c289b30715) (w 0x78a50cc71b099d 0x78e18f8b1d0abe 0x21ca18fc50b09fd 0x156c41148738abe)) (q (w 0x38458041e383c6 0x14d42b2899e8ab7 0x169c2d2825b0a86 0x35322d2c6bb0d82) (w 0x2a66198833f0316 0x39c2580c3691f7d 0x25344cf4ba7874e 0x153c29d833b0686))))) (q (q (q (q (w 0x3b3c272494d95e2 0x2cb42fd4c918946 0x15842d045fb8a1e 0x17ec72a8d4d88f2) (w 0xe5c3a1853b0ebe 0x18cc028881b0736 0x100c20481e318ce 0x79a2fdc17d081e)) (q (w 0x205c122827d1bce 0x20c437a863d062e 0x32f41e384dd072a 0x27b42f187f30302) (w 0x199c2b28e790e2e 0x1d6c2d08c470cbe 0xe743578a6d0ebe 0x206c1cb838d102a))) (q (q (w 0x319c391863300a2 0x103c201840903c6 0x151c23c85fb02fa 0x20641a08af09c23) (w 0x2cb441f84cf0e2e 0xe6c7088e550a1e 0x319c31980511036 0x103c201840903c6)) (q (w 0x2762578c17d072e 0x20fc57889d98a62 0x384472a850f165a 0x14440d839b072e) (w 0x10240f18c670c66 0x2bc60be840f0806 0x311c38b8ea10bc5 0xd043b1865f0cc2)))) (q (q (q (w 0x14440d8397073a 0x10240f18c670c66 0x1bb40be840f0806 0x143c2ac4e1195e2) (w 0x1c6c59680fb09ae 0xe6c1cb8e11107e 0x319c31980511036 0x103c201840903c6)) (q (w 0x1c6c7d14b2d82fa 0x16741e088e29c23 0x62c12d85a5133e 0x150c2e886bb0d82) (w 0x1c5c72a881908f2 0x205426884d70a1e 0x1bac37485fb071a 0x20fc57887530e8a))) (q (q (w 0x206c59685311c22 0x78c633863300a2 0xe6c20784030812 0x20fc6d3817d072e) (w 0x2cb429887571c22 0x14440d8af10dda 0xe6c0f18c670c66 0x103c1cb84090806)) (q (w 0x3b046d945a582fa 0x18fc384874b0e9a 0x17ee3c88d790d32 0x1d4e37186eb09d5) (w 0x2bc605586891e45 0x1f7412283430eb9 0x369e3758a28965b 0x1d0450a8e6f1299))))))) (q (q (q (q (w 0x369c3ad494d8cc2 0x3c407b88289b4f 0x43408b88289c83 0x345607d8d149ce3) (w 0x3a8603f807b1051 0x3b0603e80811051 0x2ea2169ca6f05a5 0x122c5f24a6f94de)) (q (w 0x11ec2114ee3890a 0x1ef43d8813d02aa 0x24cc2d3841b07fe 0x1d7c3a18c0511de) (w 0x3a43b18dbf0476 0xb1c1a08e6d01c6 0x1a4279ec5650a8e 0x98c0f685e70d62))) (q (q (w 0x24444f81d900d6 0x5a46cd8e7f035e 0xd4c1ab8113060e 0x1e840238d0f119a) (w 0x39e43f3882504aa 0x23bc49987e3133e 0x2c3a048c5650abe 0x227c131cf2d1776)) (q (w 0x24b439188ef1266 0x20c320820e8d23 0x314c38b8f170d22 0x19b43338925126e) (w 0x1bac3748c050122 0x8ec0c0875f0e86 0x3a43b1865f1b7e 0xb1c1a08e6d01c6)))) (w 0x3cf40b6884f0a8e 0x123 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,67),(4,1335399),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,62871780490838325591376017),(25,103366240837765),(32,73753035317191154599231637),(40,6980034645),(41,14497013908),(48,9408663730893022838934),(55,508963937195270151),(60,292185285143080861570640969744),(71,453136229485945146385466318918),(72,5152259446519164201828959620866096),(79,14899863687),(80,7637771794018120884358),(85,508963938873499696),(86,8191327261155854041236),(87,14496882823),(89,1491011),(90,515036255277526834930159779856),(97,981897982156111924),(101,4353859491194313760790),(104,140202833838288),(107,680108418610380838),(110,14161494171),(126,1031441424804364421),(145,104465886920839),(146,118761685704840),(154,972894627567829125),(157,81917643251765),(164,414377900465692699),(167,3579091732648782372897),(169,572019281995980887),(174,123159597981865),(181,67103020836979226885406866),(183,1182075622925584638699248678375628351238979588),(184,1108013067185864867),(185,14647097636781151133702),(186,1085494515132055688),(187,141304291655793),(190,1335409),(191,135255031472341),(199,10773348923201055662084),(200,77077839557514224964223124),(211,810742502202318980),(212,9445881521099197178046),(213,1026919682362613892),(214,1026919682631049348),(223,262460819745340580137078677510),(224,10847144907794660253702),(225,262470492369517728868474404903),(227,792729753027379335),(235,819750800968704134),(236,1035923583082487942),(237,1035927981531652230),(241,968354193227153521),(251,126455716831369),(252,8412674664949647474820),(256,631419243840446821342454792354),(260,4706088535477877643381044008779910),(264,32039855016569794759639046),(268,734156016010969188),(269,1806001728584532012),(272,8523242539399945306257),(273,2393537284609763111715074948112390),(274,15101255878),(276,55531042127892),(278,9445881510100389503144),(279,102266259734690),(282,4169450606598088532013),(284,140202833797328),(290,34156176199688194714189870),(291,9445818464106941382829),(295,7674764372902818226318),(305,1557187591299727466772607862865178904239768604591995895812),(310,9408924972111030116527),(320,831924723608170158329017245737),(330,531476438915145747),(334,102266460979345),(347,1040435979809603753),(353,77078097897519442973646995),(354,2251617368974197336859888805330988),(361,414364154623983636),(363,1076422440597127248),(367,103366241058964),(372,7181353014),(376,122058073088168),(377,3800452665382124576807),(378,34088551759894),(382,531454996156563478),(384,118758598426759),(386,9003074084491282948260),(387,104465886920854),(391,69826907979838),(396,1099005867796832419),(399,999917329072046230),(405,70126220951341721758015622),(407,9076897086833086128283),(408,67077793030189),(425,174830805049398),(427,12818825270),(429,12819202210),(430,140200551743650),(437,105015642783906),(439,77380661375799826956173462),(440,10847144917140509089798),(443,1148555359436914863),(444,463904850171043881),(454,80273342496835),(456,815232903998644316),(458,3689794720588882346055),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(470,6778691661),(471,11953940565911115702276),(476,116561924366468),(477,125358017388676),(478,125358554259588),(487,262474421489161483201370275844),(488,12027736550504854511622),(491,609136323133350497794323972231),(493,117661570228358),(494,126457663250566),(495,1035947224662728838),(502,120960709206197),(508,1108001519562055830),(511,15053020595190753755202),(513,923326993851793540),(515,131948576833633),(516,932334193106534532),(518,69826371084375),(519,986377388634980484),(520,7248248891),(521,119860593524899),(524,57180846399558),(529,9887945740058032709636),(536,819754093932625941),(540,72544293816364385661157509),(548,38387453479846891496267846),(551,1153054008510218409),(552,69826572378191),(561,571993285661066193087746924678),(562,1035917534291869828),(570,468430991934283783),(576,2271892347914856037619194541916176),(587,131956429430928),(588,1071984270166769830),(595,14757823148216879308818),(601,981902380739747986),(604,4686022498755535159343),(609,9408947481311798935702),(610,118761551528117),(616,990910679573102740),(620,531458844581601302),(627,51682885550102),(630,9408812373322977894598),(635,9408884439714182652111),(636,9076870068535266394151),(637,14966907031),(639,999917878962077846),(642,1112492474335928453),(651,2576145827059780384436795417837623),(652,1085491217536819362),(661,999917878961668231),(665,628947897750361596845895565510),(670,7932924190700258492468),(674,6510190624),(683,15034196180),(685,972894630654484501),(686,14315177864286972772396),(698,311992929939422362203222278210),(710,8818336396986193051784),(715,1008889338652557408),(722,80273342496881),(735,1463706163987136516),(737,15436906723),(739,4353900023590960005127),(740,36876591420795475506642981),(743,604184865318429912084599324680),(747,140203907260578),(748,1108003718115508390),(751,1062977070777794724),(754,722988418703555085364703068164),(756,76775645023141754001875113),(758,15905841244),(764,302091525060802150676136673326),(765,77077913371531361771659426),(767,1013431426489106595),(769,5071206587893929989214439466221718),(773,125906229469331),(775,495452590638030889),(778,1144040764491153513),(779,38217860739756093822885803305158148162),(780,4685981960860659916841),(783,4685981958111276490793),(802,127005875388591),(806,140750106206370),(811,1008923978503471240),(812,36876591429803774273183794),(813,47834259185671),(814,1153023770732339362),(821,65799361937179488720926154768555393065),(824,13429734148748914294828),(827,77078097884011944035672226),(829,131957302001836),(830,131957301805228),(831,77380144857964065150337196),(841,13503521126143398363182),(842,9408924972660920434886),(843,13503584176538181550126),(853,1080995317645164718),(854,1144046262788145326),(883,9002984002601855197205),(896,50583239622676),(910,14966317166),(931,74357498236005667501957255),(935,74357940935341591244529842),(936,139654822838458),(937,67625804152854),(938,4538367472025710657597),(944,531478637602889783),(947,11601985144105999367671816469132983489925495275524),(948,82472499339317),(950,696373),(955,4990044759106894469259077324824638),(956,9408947495606255190178),(957,636378258290582980741996101810),(961,8855513638300898812078),(965,1153061708313116862),(966,963883583311110295),(973,1751936540138848260),(974,12617965744),(975,1769950938648330244),(976,1787965337157812228),(977,633899657538379061644565561512),(978,1751958533056086060),(979,1823994134176776196),(980,3318039),(981,1842008532686258180),(982,123155436830816),(983,9371603594714238976126),(984,3350797),(985,9003096605238333579460),(986,3252503),(988,1143996227424780340),(989,3350807),(990,3350811),(992,3219749),(993,3252517),(994,67077793349709),(996,3350821),(998,3252519),(999,490925348289396781),(1000,5704925189),(1001,1769972931565568044),(1002,279807395243378250361749012486),(1003,1783483730447679532),(1004,14352044320389790793794),(1005,1819512527466643500),(1006,1842030525603495980),(1009,14499618272979467206722),(1010,14942340130748496445506),(1014,9261089766205899587678),(1015,1107986125593870486),(1017,3252549),(1018,3318085),(1020,3252551),(1021,47832917008403),(1022,14942268070955837972498),(1023,14647120165776485146642),(1024,14610298737421724516418),(1025,218259904036963),(1026,224307217989731),(1028,216060880781411),(1029,222108194734179),(1030,3187055),(1032,71939646596776409890603142),(1033,72846303991414398502846614),(1034,80273342496875),(1035,756685010740740136),(1036,1026900988382969956),(1037,954843394345042004),(1041,1143994578694602878),(1043,1080944183911415920),(1044,963850593599782998),(1047,819735405523927094),(1048,1035908187637710950),(1049,1008886589873487968),(1050,1044962119425319062),(1054,414365254605529110),(1055,810728206269186100),(1061,468396903785209861),(1064,4501537032623337676850),(1066,12282134664),(1068,544758907138607916221928480809),(1070,9076798003793396162710),(1071,3984965149811403989012),(1072,7583998029),(1073,73752924623199417563824220),(1074,17181425725),(1076,8781695141208258961583),(1078,69822476669742844266422359),(1080,468400752277233669),(1081,74356870735914802328141919),(1082,56631627399206),(1084,30240126844950),(1085,160632054682313879948590771059100867739692),(1086,64878367359026),(1087,34088551882790),(1089,1148550411634647206),(1094,140754602934455),(1101,508966138500735047),(1106,69218973125751839574630450),(1113,5534689812035542523940),(1116,1108005919353659542),(1117,7268503610982702424105),(1124,3136266277794537988117),(1128,3837377668281373466665),(1130,73752887527039391577047177),(1132,887309742778802308),(1134,8560329705973257527462),(1136,574474000446768720772995268740),(1137,51682885648454),(1138,4021858607171692167176),(1139,77380144857964065217847501),(1140,32989040254996),(1141,972895729294164103),(1142,125906632220841),(1144,9408663734191759048854),(1150,243207025469734916),(1157,21103644531929143198848045331077283846),(1163,67076719550524),(1168,7305658333200229924999),(1172,572022030170824763),(1176,1148550411634647238),(1178,262474119626695511910847709250),(1180,7248551996),(1181,4353868498393568501830),(1182,463924093772251215),(1183,51682885672982),(1184,59379802611780),(1185,9408852890874270728340),(1186,906210496505607186337577459790),(1187,1148541614803321040),(1188,56631157776406),(1189,1416241616446957777358985134688689933623803908),(1190,38387748713330910740389954),(1191,1071984270166614182),(1192,1153061708313116883),(1193,9002997515050206584980),(1194,1013432525396541492),(1195,51682885394454),(1196,574473999819390246889775095890),(1197,9408839395470833500310),(1198,140202229817554),(1199,8523579452),(1200,116558367064148),(1201,69826572492892),(1202,4353927054535982620742),(1203,1013430876733325493),(1204,262472306053458114634320543810),(1205,140198068535438),(1206,977373484559269928),(1207,1148541614937571544),(1208,140202833838296),(1209,65288635762665729982890036),(1210,508967237945262128),(1211,1153061709118619870),(1212,140200014823574),(1213,468429892288667684),(1214,140754602959031),(1215,140200014921878),(1216,118209782366358),(1217,69826908110942),(1218,30240126828564),(1219,9076811512942943682710),(1220,574473998380395573308752715798),(1221,17181958320),(1222,792726454290939941),(1223,1035953273654026336),(1224,8523726910),(1225,135802303979668),(1226,102266461036706),(1227,30240126607365),(1228,140753663131817),(1229,756686656652083240),(1230,1080945831702069300),(1231,262470492037476332793191841836),(1232,8523210791),(1233,1098995419684708499),(1234,1026939476591943827),(1235,1148522370866495638),(1236,104465886945415),(1237,12282306695),(1238,47834460618772),(1239,17614218290707897049534109230584750124),(1240,959359089606967336),(1241,105015844151461),(1242,855784546259771542),(1243,1148522920622260386),(1244,1031441424804118661),(1245,135252212596886),(1246,1085495064887853192),(1247,604186074244249544311061151885),(1248,468430992873914404),(1249,1044937379474096264),(1250,140750106345637),(1251,572022030372397118),(1252,531483586814353446),(1253,1153045214161248337),(1254,1153061707440652496),(1255,9445746394416664862917),(1256,1044934630963486856),(1257,10134519894),(1258,968374537145335958),(1259,14429905059),(1260,14832058421),(1261,8188076085),(1262,62129185718332),(1263,609136020865042665324292497545),(1264,12617900199),(1265,3557179428),(1266,2271904730338006202848682145497134),(1267,9076798001594171539654),(1268,32039670540121858879045636),(1269,126457864577158),(1270,73753330478608783041462468),(1271,7584096350),(1272,9002970490152766119957),(1273,9408947493956987838614),(1274,72544109497576525491961989),(1275,32989040255012),(1276,11990861078954968186946),(1277,4169450606599497809956),(1278,12684574828),(1279,572010484829143110),(1280,7248453692),(1281,531458844581601318),(1282,3984965149813551693844),(1283,3984965149814021595204),(1284,9076897079684448559266),(1285,75566866777478066511241399),(1286,3837377660034230853670),(1287,14610330271413866733609),(1288,50583239802899),(1289,572010484829167686),(1290,8523710556),(1291,132506252140713),(1292,8117540287063797563573),(1293,3959857188),(1294,17114603696),(1295,140750240481341),(1296,1080989267109191734),(1297,62128917282848),(1298,77380144857964065150599372),(1299,1148555905367113890),(1300,55531511914578),(1301,114905475416096),(1302,15905800284),(1303,414377898519330836),(1304,1026919676791791668),(1305,118761685418120),(1306,67076383940677),(1307,1035926876180766772),(1308,1098981675453816996),(1309,1040433780048076967),(1310,74357830281905344760897734),(1311,6936768475076385226862),(1312,508960088904769544),(1313,53332488224785),(1314,9076649365212134449314),(1315,508963939007643716),(1316,468430989786751023),(1317,59379802611732),(1318,4169450606599498072132),(1319,103915996954786),(1320,6174695484),(1321,50583239688252),(1322,7248552027),(1323,14496628757),(1324,108311895253074),(1325,436895898602676292),(1326,53332018872340),(1327,12752126013),(1328,53332622876704),(1329,9408965512754617868478),(1330,108308070047826),(1331,4353823453049633685526),(1332,8560320698775009263749),(1333,531472589483565078),(1334,67077793423452),(1335,454914143926263849),(1336,50581561843732),(1337,8449599696438547349637),(1338,9003002017000365522965),(1339,75566940623001156706558099),(1340,53332153114644),(1341,572022031244550199),(1342,1085481870748164238),(1343,1031424932129874068),(1344,46733271146546),(1345,5704687666),(1346,981897982156013608),(1347,1035946126090887302),(1348,14832058476),(1349,10067542025),(1350,62128917299285),(1351,118211795779765),(1352,9408965512751395758175),(1353,554007631661555782),(1354,117110136520868),(1355,508963939276259364),(1356,62129185398829),(1357,9445818456959444779153),(1358,9002984003701568995476),(1359,123709353427077),(1360,8187977781),(1361,119990241451739539201769476),(1362,5839167508),(1363,5839167541),(1364,9445818464106941358256),(1365,4353927054535982473286),(1366,4058752127208035762198),(1367,1153025970359517329),(1368,1153061704957182097),(1369,8523710561),(1370,9482563306524796657800),(1371,572024230469492830),(1372,5704925204),(1373,53332622876752),(1374,9445813961054250926224),(1375,74357239914028594649227462),(1376,4538430527368699109414),(1377,972895730301067411),(1378,468429892288282644),(1379,1148522921024987298),(1380,140204511772897),(1381,4353927054535982620710),(1382,9003038032051945513128),(1383,1107994922022486151),(1384,5963320608758734235036160794886167),(1385,1144046262788087982),(1386,314470321470415540720478142508),(1387,824228557710172247),(1388,18777495598732707489532599266479063046),(1389,243207025671061508),(1390,423388948615282714),(1391,1098997068482363525),(1392,495453140528324630),(1393,1153045214162190431),(1394,140753663131810),(1395,9445818456959444779215),(1396,1153045214162247888),(1397,9445818456959042117839),(1398,74357424264358147099336872),(1399,8523522101),(1400,572019282062991408),(1401,4353900032388126728239),(1402,1008923424519667808),(1403,463901001410486280),(1404,105011884245086),(1405,9445881511752878186658),(1406,508963939276062756),(1407,14496743557),(1408,140200350392465),(1409,508963937061052424),(1410,3910993502292410744876),(1411,140749636386961),(1412,132503634845858),(1413,1153054008375959714),(1414,631424986976139899957829845014),(1416,56631627538470),(1417,8818075149170713051206),(1418,815244450481340432),(1419,4353900032387388325910),(1420,8560320691076750287017),(1421,14832099388),(1422,8523595838),(1423,140200014921894),(1424,103366240018453),(1425,4353900032387858489382),(1426,8855473099851636269140),(1427,56630687973398),(1428,1035944471051419708),(1429,9076843046387410083975),(1430,8295807619419184355405253619171374),(1431,4501537032623068954643),(1432,69826572509278),(1433,609139043474784617235405987911),(1434,124807187701924),(1435,124806717800596),(1436,56631157776466),(1437,130303671771268),(1438,8302021240249378193558),(1439,8892371100950437871782),(1440,468418346275381265),(1441,8855513642150263242906),(1442,62129655119889),(1443,131956697014313),(1444,1040432131183132807),(1445,140753663074466),(1446,4353927054535982506022),(1447,1031423832416747653),(1448,1108016912255041711),(1449,46732935602212),(1450,572019281995628561),(1451,9445818464105330507885),(1452,1040435979809628310),(1453,12684615765),(1454,9408852906269715611798),(1455,17181409343),(1456,5704744980),(1457,74357940935336641697374386),(1458,122058073038998),(1459,99515802632276),(1460,7859258839086304477311),(1461,140200014946454),(1462,633902378211985178799935684770),(1463,8855391997672062066729),(1464,140749300924578),(1465,9039976579837755703462),(1466,633902378396380561943999946914),(1467,12685050031),(1468,77380661402830222021550246),(1469,2150098843603716459575852614696964),(1470,73752444949314401467441285),(1471,135804183289989),(1472,12282282134),(1473,633902378211998707192077582498),(1474,17114259637),(1475,9261364533069014925476),(1476,1153061707239112815),(1477,8855473082259450224692),(1478,74357830281905344559308966),(1479,60480052568102),(1480,139653278580841),(1481,125356540239926),(1482,125358553505876),(1483,66498890031610684440100996),(1484,125356406022196),(1485,9408924972107942928520),(1486,824251100920053800),(1487,6752319061932744146996),(1488,824257697989820468),(1489,1040435979809628329),(1490,160630890796419660827364190261152728629252),(1491,3984965149813551808565),(1492,454896551270432809),(1493,40545916528959928835857149559910826054),(1494,508962287257034793),(1495,1098981675319574661),(1496,486445941139406884),(1497,508963939007627272),(1498,743151119899574340),(1499,56826191711672146827321412),(1500,9076766473646993752159),(1502,752191854459879465),(1503,11811676221),(1504,74357424264358147099312296),(1505,572007736318550042),(1506,69826371133527),(1507,5192928283521803164900275335512086),(1508,32039965665507936691077124),(1509,53332018855968),(1510,1148541612185690274),(1511,14429905077),(1512,1153024870847832212),(1513,53332421550148),(1514,4353895519989990350870),(1515,5704704053),(1516,1026918033095172228),(1517,13221855373),(1518,3837386691973973729321),(1519,69822679752751),(1520,531476439183843398),(1521,4353823444802960957447),(1522,1144034165945630846),(1523,140754602655920),(1524,62129588469840),(1525,56631627014151),(1526,62129185767492),(1527,9076838540038198648975),(1528,876604),(1529,17181368496),(1530,8412670130559130435644),(1531,1098994319703179412),(1532,486445941139447844),(1533,4649056922774018572332),(1534,140750106263615),(1535,876636),(1536,141304357847136),(1537,6174507067),(1538,753723),(1539,9408965508355497582782),(1540,572024230804594735),(1541,604186074354943536044875022504),(1542,140203907317905),(1543,33853833920188962826453008),(1544,4501537032622733451283),(1545,1098981675453816980),(1546,1026879545892315177),(1547,30239858483222),(1548,4353679326866038972454),(1549,7969961830873688367239),(1550,6174416941),(1551,57181383303245),(1552,4353900032388126400519),(1553,4353900032388327940143),(1554,604186074354943536044875063464),(1555,4353900032388126990415),(1556,9445881521099733917886),(1557,3837377684772437008389),(1558,860252403705200678),(1559,486445941273698389),(1560,9445746397715736699085),(1561,69826908086366),(1562,9445881516150925017278),(1563,382836208453361669),(1564,57181383041069),(1565,486445941139210300),(1566,468427692862652424),(1567,108312969494662),(1568,3837377682025805750308),(1569,36876591371251481760382997),(1570,10847144930335655264275),(1571,1026940575633997924),(1572,1085468127524167842),(1573,968378385771700374),(1574,9076870068535266394247),(1575,140204511650017),(1576,972895723387936791),(1577,1144011620587798544),(1578,851279846248161423),(1579,572022031244574779),(1580,73752740119740881854677140),(1581,5704917069),(1582,2271899778577775274351287710793772),(1583,2271899778577775274351287710793789),(1584,277332120402588641210264829996),(1585,6174761020),(1586,8892375605650314944687),(1587,981902380337037398),(1588,9076798001594171441302),(1589,1085493417432424617),(1590,6107603012),(1591,1148550411634221218),(1592,3837386668332527419400),(1593,490949539155984452),(1594,999917878961684551),(1595,73752887684684622807072900),(1596,66498779337639292866560134),(1597,15034196175),(1598,9076798001593164415123),(1599,6510329873),(1600,122408425186410819356295234),(1601,119688342092277903713206338),(1602,1004420928631717972),(1603,10067443733),(1604,1013430327178862800),(1605,7423673909982550660257605573017646),(1606,77078245480477032680317118),(1607,9076798001593164652694),(1608,531484135765237830),(1609,1130537659036631188),(1610,123314344747336098625716290),(1611,1071983720276615337),(1612,62129185759317),(1613,1153038064986783760),(1614,468429893160902701),(1615,62129185357841),(1616,7822306793146197016708),(1617,609136625549358428175966994566),(1618,73752444949314404689027219),(1619,743151116342337553),(1620,139654822863034),(1621,69823657410009289765077124),(1622,1153049059701104804),(1623,126459139391593),(1624,57181383442509),(1625,9999671349),(1626,4353895506245625200687),(1627,4353895502396998729735),(1628,4353900032388126859332),(1629,468400752277356561),(1630,97926828761958442332684358),(1631,9076798003793396162695),(1632,77077913394052657503928489),(1633,10134519862),(1634,15905554492),(1635,1148538315999994054),(1636,69825498636350),(1637,128108541542441),(1638,92369111253032),(1639,53332421533776),(1640,508963939276202044),(1641,118761685704852),(1642,119859452272786),(1643,468429892288561160),(1644,126457663250569),(1645,609136020865042665328319053961),(1646,135255031472338),(1647,1044961020786016365),(1648,7248511027),(1649,9076798002144061571255),(1650,131956697530473),(1651,131404995559591),(1652,62128917299232),(1653,118759403692165),(1654,972895729294057607),(1655,6198763614035793461288),(1656,14496899207),(1657,14496702599),(1658,531486885349703759),(1659,8855513613009849483408),(1660,47834460635158),(1661,604187283169807904527014502417),(1662,391858251249369095),(1663,15436415081),(1664,423386197419933718),(1665,508963388580823108),(1666,14496727175),(1667,17114734768),(1668,51682885648406),(1669,14429618312),(1670,73752887527039391577047172),(1672,17047142519),(1673,6510329936),(1674,117110606307506),(1675,12684615772),(1676,73753367372096930460377261),(1677,6936790980428728860757),(1678,16107503721),(1679,12684615777),(1680,62128917299292),(1681,9003074085041173471396),(1682,99512581062741),(1683,82473305383045),(1684,69825297309758),(1685,11342610567),(1686,7859128219301800099880),(1687,21103888019888355279766656068941586452),(1688,572022030170808375),(1689,508966138500882480),(1690,508963935651946513),(1691,10810269458237556883522),(1692,490949539357368390),(1693,855787295776981137),(1694,8560104498502420471974),(1695,1035925232349929606),(1696,55531511914516),(1697,52232909922324),(1698,123314344747336099095494722),(1699,5704925252),(1700,1153061708313141438),(1701,118760477474949),(1702,508960090381574231),(1703,463926292661051433),(1704,34088551882774),(1705,75566940623003906559590578),(1706,981901280825409620),(1707,463926290647785513),(1708,9002898420463094104198),(1709,172882219992872284104305339103785099771908),(1710,4501537032622733451317),(1711,103365905580194),(1712,9445881516150320775343),(1713,77078245444448234050519202),(1714,8560329682331811217570),(1715,76774648619694612699709566),(1716,5704802357),(1717,69826572509246),(1718,3691421716),(1719,1144046262788145329),(1720,135252682399907),(1721,1013431976714756304),(1722,140754603090127),(1723,1031427680908943508),(1724,9445881521099398504670),(1725,17114521813),(1726,1013431976714764369),(1727,9445818464655153545404),(1728,1040435979809603750),(1729,35667407319741115780227122),(1730,9445881514501254799550),(1731,9445881516150522241214),(1732,604184865318429938479120285828),(1733,14496718984),(1734,1031423831812767891),(1735,8523368657784919343254),(1736,9999917138),(1737,9445881482611658719284),(1738,17114734761),(1739,596742111554383391329491157126),(1740,9076770979996205965462),(1741,92918800089233),(1742,9002984002601856114836),(1743,8302007727800557535380),(1744,9076798002144061571207),(1745,999917878962151559),(1746,604184865318429938479590047876),(1747,59380406648917),(1748,1085491220020134096),(1749,454892702778163205),(1750,118209647952019),(1751,4353895502397200211990),(1752,1040457421158785193),(1753,9408911461862038323398),(1754,71939646596776409689276550),(1755,531458295094239270),(1756,1153061706366836926),(1757,2576128490155799620174094440783916),(1758,797212457570738214),(1759,50581561843748),(1760,1040457421293019305),(1761,15089819494550180372486),(1762,53332018757692),(1763,9076897063191639670932),(1764,16108011625),(1765,1153061705090981983),(1766,20272877106370138091793196425368715270),(1767,73753035317191154599231620),(1768,9002984002601856041107),(1769,8523620405),(1770,67076383744045),(1771,1008923978503471252),(1772,35667370430758769427669039),(1773,73752924623204367514050724),(1774,73752924623204365970473093),(1775,252559716987521837668862312452),(1776,50581092057133),(1777,131957436235919),(1778,1153059509826412719),(1779,508963937866604583),(1780,495453140528414807),(1781,9261373532570748764310),(1782,118210252169382),(1783,9408839394920540651670),(1784,125906363785349),(1785,127008694263970),(1786,54432000286740),(1787,972895731106496695),(1788,1008899235062554720),(1789,16107995241),(1790,1144032512986611838),(1791,140200014921863),(1792,1144039660952993897),(1793,140200014946439),(1794,2150175607069896720337864199553028),(1795,1013430876934627473),(1796,116560313360519),(1797,118758598410373),(1798,9076798001593970114583),(1799,311992929976338370547801489474),(1800,990909030104334517),(1801,1148538315932745878),(1802,47832447107091),(1803,67076048461901),(1804,98966181019700),(1805,29140078370836),(1806,118761685688467),(1807,123709353525384),(1808,1148544910854865065),(1809,1062977070777933987),(1810,9076622340864583655447),(1811,53332488618001),(1812,794641),(1813,139647641436257),(1814,139647641198652),(1815,8264965586775809491040),(1816,9408884439712303276198),(1817,84024698282161779601981458),(1818,14362787959),(1819,972894629648474259),(1820,999917878961578119),(1821,69823657410009289765052548),(1822,486445941138726917),(1823,8117540287059636330629),(1824,963869836059918422),(1825,2576128491667288936085707345477676),(1826,9445881521098324664503),(1827,262463237744553761983627837444),(1828,8781695141205171814550),(1829,17181311141),(1830,62128581681229),(1831,8892402627796626940069),(1832,2028404386586195586886435954900998),(1833,508967238012510256),(1834,1008926177124515936),(1835,262470492037476332790507159556),(1836,468427693399597124),(1837,463926292795285545),(1838,35667370430758766541848598),(1839,999917878961954963),(1840,454892702778335252),(1841,468422194566078471),(1842,17047535735),(1843,1153045214430683344),(1844,118211661512887),(1845,549710667369995814319500083332),(1846,1144013267573112852),(1847,38387896309805347112812623),(1848,963870935705747542),(1849,572022029701234767),(1850,69824827506767),(1851,8560329705974398263431),(1852,119687567288493311217205314),(1853,4058752127206894788649),(1854,5704745013),(1855,1143995678340399158),(1856,1153061704487477410),(1857,604187283280763150676197474436),(1858,77379812776014699077902498),(1859,118761484550341),(1860,262473513614020486333089488900),(1861,7248502869),(1862,14647106643980540108804),(1863,123709353525383),(1864,122060287959238),(1865,6973693518111164391586),(1866,279808000370424893023302664236),(1867,9408915964910768808070),(1868,135802303979684),(1869,1153061704957239458),(1870,1652879341253935148),(1871,126457663250599),(1872,963850594338021462),(1873,131956831748201),(1874,8523710524),(1875,604183656060523895077528502404),(1876,4169432579004298559535),(1877,631424986976148929156377723030),(1878,572010485164728400),(1879,572019281593335895),(1880,71335183677954199131553924),(1881,73753367372096930460311721),(1882,118757323317383),(1883,126457663250575),(1884,8486502186286723874966),(1885,9003074083391570214949),(1886,743151120033816644),(1887,99512581103701),(1888,963863238788849750),(1889,572024229798355023),(1890,247613398103503846055725809668),(1891,277331515939669825596911108140),(1892,160630891567252740476532354771047632150532),(1893,3837206520499544596488),(1894,13429734148748914237484),(1895,7248535643),(1896,7248240693),(1897,4686004449718382747689),(1898,2150158270771006118243477641109550),(1899,72846304058985436283216034),(1900,508967238012370989),(1901,14647106646730057334788),(1902,1315888263718934526743289963345492793302065196),(1903,549501284328996941),(1904,57180980633668),(1905,9371959419221404950654),(1906,11510685883733480587984882333470128861420972032006),(1907,1031427681043259561),(1908,1112516666678870180),(1909,139648111247486),(1910,262471398990104467996261335084),(1911,4649056922774018555943),(1912,2555875795948240607453007583739926),(1913,9445818456959310561485),(1914,127555161366691),(1915,4649056922774018629678),(1916,797194311400980488),(1917,468427692124217361),(1918,1076464776828543126),(1919,1026943871617933408),(1920,1144046258022760553),(1921,631419546256495266526410383522),(1922,1026919682362122292),(1923,1080962877890568244),(1924,6912925781),(1925,628947897750361596845895303334),(1926,54406163419695884471517239),(1927,6778708053),(1928,5839167529),(1929,8892407130847169839230),(1930,279807698175818433819364941838),(1931,9003096605238333579428),(1932,1040432130780577942),(1933,14497013896),(1934,35666780058375669231558660),(1935,29140413947945),(1936,468400752277372935),(1937,8523726942),(1938,468430992404308006),(1939,311994441502579288907440308268),(1940,1035951070872674400),(1941,15302197353),(1942,1144040760464621673),(1943,116562259910788),(1944,124807321936022),(1945,15436906601),(1946,126455917649972),(1947,125359358812256),(1948,15302156393),(1949,77077581330114941900103842),(1951,1080990366486569012),(1952,131953475788852),(1953,35667149065317488052002886),(1954,8117540287062857785477),(1955,70126147164368727669645445),(1956,1153054008510218415),(1957,135252212474006),(1958,9076653868810755031091),(1959,609138438938101360918879723692),(1960,127005875339414),(1961,999912929481638033),(1962,508967238281003085),(1963,8560329707623531487365),(1964,609136625549358436972127133833),(1965,32988905766931),(1966,32038969464754120205443078),(1967,32989308690452),(1968,571983612630984110789880373270),(1969,8597223168829962453044),(1970,109408386842632),(1972,62129789829200),(1973,1031444175731146949),(1974,14315123807345938309124),(1975,17614035657403322253988199937570127876),(1976,531476439183843350),(1977,454896551404675113),(1978,9482639883112631419022),(1979,73753182891143741054197893),(1980,55528894382085),(1981,17114259622),(1983,116011228913830),(1984,3837386689776091324457),(1985,9002857884217955950761),(1986,463922444504588329),(1987,9445746397715938083029),(1988,8781505959783715422247),(1989,77380661420846272550281435),(1990,1153061707440578735),(1991,495453140528382039),(1992,1008885487810977801),(1993,103913848479794),(1994,65894242622850078675615876),(1995,1153054010859258063),(1996,122106193731488467680346156),(1997,508967238281003105),(1998,1499302),(1999,140750105337905),(2002,82473305383047),(2003,139645896450142),(2005,7423676388583081296061343298338879),(2006,73753330496623179537383588),(2007,4949502223727066353885305421242385),(2008,77078245453455432767897702),(2009,7859123705256610938932),(2010,144297005566904261862805316873531551170626),(2011,126456051867702),(2012,139653412798569),(2013,1013431976714739920),(2014,292187098568775833105157578807),(2015,104466222489745),(2016,74357719601440902302318798),(2017,69519913110395467901190280),(2018,1080995317645107374),(2019,65289853238753650522161189),(2020,508967237810782249),(2021,609138438975003871658447847592),(2022,140204511600855),(2024,139652338999382),(2025,1026938374059794518),(2026,1035947775090065607),(2027,14497276040),(2028,788222854663798920),(2029,567511831393312814),(2030,2292182176090692842454464659079174),(2031,67707815851237960280613012),(2032,1148550411634647175),(2033,4949474987839121394242693149343949),(2034,972894631259168916),(2035,140753663148205),(2036,4538408008819061309486),(2037,34156176231213392105799726),(2038,17614380564842425028692158333682303020),(2039,69825901322327),(2040,1108013067185733795),(2041,9408843898519966613556),(2042,132506721788067),(2044,802219301633189160023335944241),(2047,12147531861),(2048,304567103387636947822599307330),(2049,14295670947),(2050,2150170653798176453410861072367660),(2052,56630218113032),(2053,688330328327572896684830023730),(2055,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39447dc8c21164d 0x77439188ef0b8a 0x19b476e4691925a 0x24f434889250c2a) (w 0x1c8c4778933125a 0x1bac37486ed180a 0x36fc11d875f0e86 0xd0473680e30ec6)) (q (w 0x381230ac547058e 0xe7c33385a10b8e 0x178c49b8f0108f2 0x23bc49985c11e2e) (w 0x1ac638b865f0e46 0x249435882631259 0x23bc499889f030e 0x1d7c37586e90e46))) (q (q (w 0x98e3b1823b0302 0x19b41e7809109c9 0x24b43488615124a 0x1ba437687231266) (w 0x8ec3af87430dd6 0x3a407182630ec6 0x36fc1638e6d01c2 0xd04602876d1202)) (q (w 0x396440040918a8e 0x35944668cfd0f42 0x173433689370c7e 0x24cc44285cb0cc2) (w 0xc122e5c18111de 0x2442e589250e2e 0x197c07480e304c6 0x1bb437587430302)))) (q (q (q (w 0x24046df87631cda 0x1db41a08c050ebe 0x12ea048c2c70a8e 0xf4c51e426392f6) (w 0x172e0218f44860b 0x1eba30ac6730bb5 0x1a4609880b101e6 0x3bac09b8d670265)) (q (w 0x3e401a81388d63 0xafc11746b18d62 0x14c46df47af8fde 0x1f9e28781810b96) (w 0x142c60d805b026d 0x15442a98fd491df 0x23324bdc5b30b6e 0x1ee441188ef130a))) (q (q (w 0x38401f80f31bfa 0x4ca477c1811202 0x13540218a3d9bfa 0x1c5c47784a90a16) (w 0x116c7b548ef9202 0x12a465585030a42 0x1c3406f4b0f8e72 0x1ce41e98abe9777)) (q (w 0x306e1a08dbe957f 0x343e0c088b70a62 0x2a3c687850b0b95 0x31da2e5cdfd0086) (w 0xb1c38d87b90a16 0x240447784a90356 0xd428581308357 0x24042e581ab007e))))) (q (q (q (q (w 0x12a437b8986807f 0x6ae02184a918ee 0x31fc42780830d21 0x14040d6855f0482) (w 0xeec37b871b0866 0x12a40d5891b18ee 0x142c0218dfd0086 0x3cc18088228357)) (q (w 0x240447781ab099a 0x10c6fe803f0086 0x6ae38d8ca4807f 0x1ee4070834105a9) (w 0x306c45b43018302 0x134426a85310e36 0xfc25481810602 0x154c779403f9202))) (q (q (w 0x2404285803e8603 0x172e1a584d8807f 0xada348c5c111b9 0x23be0e689c3057e) (w 0x2dea0d5c4ad0355 0x18e444f49878672 0xd0c33487629387 0x38416a87b898ef)) (q (w 0x92c5ed4ca58302 0x240428786b097b7 0x343e77882f88d63 0x246c0ae8091116d) (w 0x240401f890f0d62 0x303c0bb8b068d63 0x301460e8e29109e 0x7bc0f582570a8e)))) (q (q (q (w 0x221404888b70c72 0x1ac44f81811266 0x243c358891b025e 0x2443dc4177807e) (w 0x343a048c03f121e 0x40415689f71e3e 0x24cc77580351cfe 0x1ac444f87230302)) (q (w 0xfe01f890f0122 0x314c0588c551abd 0x151c7148391109e 0x2c243cc4c53910a) (w 0x26e4629892498ab 0x246c01a803b033e 0x240401f88b71dd6 0xfe48d809102ee))) (q (q (w 0x2f9477182910061 0x2e5c2a98551010a 0x34141248a4f006a 0x22dc3dc84c51c3e) (w 0x240428786b1110a 0x3bac0994031807e 0x2461a089f6806b 0x1f9a01ac50f0069)) (q (w 0x329201ac0350682 0xfc01880350682 0x2f2463140319202 0x35c09840359002) (w 0xeba01fc06b03c2 0x15dc42e4131882e 0x105e151820682ef 0x39aa358c6e90ea9)))))) (q (q (q (q (q (w 0x316c2d347558b02 0x32043ed47e78a7e 0x147c0a3875e9373 0x20042d184a30e86) (w 0x2282629c5471cf2 0x41419a88af0442 0x139c528810117d6 0x20e42a3885711c6)) (q (w 0x30325f5c3c91c52 0x8fc0434c5b866a 0x4f462d81550ec6 0xffc45b87bd0f62) (w 0x2fac2b085670b3e 0x301471488390f42 0x314c23c88b50a8e 0x21e45188b108d6))) (q (q (w 0xa43de813d02ad 0x39642e983ff0056 0x35e445740298756 0x157c2b290010f26) (w 0x151c35788a30b42 0xa4043413d8e7e 0x552014c8b11146 0x55a043c1590182)) (q (w 0x2a8c14a80c715b6 0x1421180870b3e 0xffc3d880290006 0x22d409e846b18a6) (w 0x1d0c336866f0cc2 0x30143af87630dd2 0x2e644af8e29116e 0x22b445888a30e46)))) (q (q (q (w 0x10a406140038a8e 0x367a002c52108aa 0x154406140298762 0x122c24280c2810f) (w 0x31e3408d488183 0x20fa09ecabd0f0d 0x18420aac119021e 0x1c41e8415785ae)) (q (w 0x17943e18c8282b3 0x120c24480c2847f 0x4a4090883e85af 0x16e42bb82d687a3) (w 0x28dc43a44238b66 0x37a22e9c8ad115e 0x40223d8c8870c46 0x123c3dec83900ee))) (q (q (w 0x1a042f78a2508d2 0x229c18085d30f62 0x16f4443862300a2 0x229c28788af115a) (w 0x22bc443862300a2 0x22d433086188ba7 0x221c45685d30bdf 0x143c45345d3915e)) (q (w 0x30414388388c33 0x16cc23485510d7e 0x2cc42af86190b6e 0x14445388b51716) (w 0x1ef230cc8af0c46 0x22bc234848f146e 0x16ec3408de88f63 0x1c5c37086d7184a))))) (q (q (q (q (w 0x221c3118051114e 0x14c44aa85b48f7b 0x1ef432f8673142a 0x221c2e986190f62) (w 0x27f41c345d3915e 0x1a043a089910696 0xa8c37086df0cbe 0x2bc41f46198ba6)) (q (w 0x143c6c5820d01f2 0x14403588a71c3e 0x11a479a8a372012 0x174c15188af0c32) (w 0x1ec66b588ae8c33 0x59402e84590145 0xc9c4c1855f02ce 0xe1414682a1132a))) (q (q (w 0x16d202ec8570712 0x17419a871d1636 0x2e2c3d8834b070a 0x22bc3938619116a) (w 0x6bc047405d8ba6 0x28dc051c5f7011f 0x1d743348dbb1142 0x22c4598856d0ee6)) (q (w 0x1c9c76f88a3081a 0x3cfc5c588b5115e 0x2d5441c41678e82 0xcd41c08fbf04f6) (w 0x1c9c3b9834b02ce 0x2e2c45a8741115e 0x22820b3c05d0f2e 0x28dc73d85f7011e)))) (q (q (q (w 0x2e2c79f8167110e 0x1c9c02e8797116a 0xefc112405d915e 0x221c31188a91cf6) (w 0x59e22f8eb6811f 0x22840938169044a 0x26441a588a9011e 0x22bc598855f1716)) (q (w 0x21a047c05d116a 0x14242118aeb0602 0xc9e2228968810f 0x207441c8ecd1681) (w 0x1b5c3d28469091e 0x1abc45886810d1e 0x1dc57b44598cbe 0x264230cc8a10ba7))) (q (q (w 0x221c311845916be 0x301419a83430f2e 0x108c298875f0eb6 0x1e5c2e287410a1a) (w 0x22bc02e88a9011e 0x3c8c1938964811f 0x1b6416b86810a26 0x1d7432f866d0dc2)) (q (w 0x166445888a3066a 0xc9e45787270e82 0x1a0436c865f185d 0xe1c1a589910847) (w 0x229a22cc6230f2e 0x22b41938459010e 0x23c02e88a90f2e 0xc9e45788870c46))))))) (q (q (q (q (q (q (w 0x1cf41b582bf1781 0x2c2441c861910ae 0x9ec1538293053e 0x1744548857064e) (w 0x22b42f788af110e 0x1764578887011e 0x2dea047c2a71315 0x36e42db43278566)) (q (w 0x17be624838288b3 0xa0e31b82830d81 0x260a30cca6d1159 0x14b43a846d78d02) (w 0x22aa197c32f0e2a 0x174c41c47518472 0x9ec63782a7115e 0x12243a847b190ae))) (q (q (w 0x38a441c47bd9156 0x350a246c48d13fb 0x351418e851f017e 0x8cc3d287d90f36) (w 0x7ac3df87c91492 0xea41f285e515ee 0x6dc31c88b11146 0x2fc3d042338786)) (q (w 0x2f4c25f88011096 0x1bbc1e182f70466 0x17dc80786f10dd2 0x22bc0db85f31cba) (w 0x19cc36e86810d32 0x1c9445888a3115a 0x20e2119c4150c72 0x8cc1d38efb011e)))) (q (q (q (w 0x3c4445487bd091a 0x22dc45086390f62 0x191c211860e8467 0xc762e281dd115e) (w 0x14fc2438b571b4d 0x1a646bc874b0186 0xe9c77d8839063a 0x18ec36c43c38c72)) (q (w 0x383417a44238d32 0x1b741a5874b1faa 0x1cd43c5878512a2 0x4041df8e12891b) (w 0x1a7c72e85f70186 0x22bc0db848d0d02 0x18e439286750846 0x1d2c16b44239fe6))) (q (q (w 0xf0c6bc88ab0ea2 0x1de421188ad063a 0x18e43d882331fe6 0x22dc39a88571142) (w 0x30a2119cf111152 0xd8c08d830b0e1a 0x22a445b87350466 0x3f8c06142339e22)) (q (w 0x33c269431d8e2e 0x20fc18e855102ee 0x1c5c4438e771eae 0x18e439c85c1157e) (w 0x12a42848f351732 0x14a438a41778c26 0x34e06780d30a02 0x149458780d90e29))))) (q (q (q (q (w 0x12a406984d309aa 0x34e2e087390e2e 0x1eca06cc7390609 0x3640618f6b0ce6) (w 0x39dc7ab883f01a6 0x18cc2e08887116a 0x184c42b8f350c72 0x14ba069cb990e2e)) (q (w 0x3dac2c581411776 0x50625484cd0992 0x1c5c2ed865f1565 0x20fc08f80d90282) (w 0x221c3098e771eae 0x170431988b50c72 0x34e0698b991e6a 0x22da0a0c2c31e05))) (q (q (w 0x20fc759814101a6 0x221c45a8e771eae 0x18cc39c85c10e2e 0x215c79a8b990c72) (w 0x22aa069c6130952 0xf72069c0d302ee 0x141a0a0ccc7197e 0x229a0bbc1270e7a)) (q (w 0x143c161c8a900a2 0x386409943058a1a 0x14445380f3001e 0x108e25489e68787) (w 0xf6a246c73d19c5 0x2e64266c9311fc2 0xd2228fc4911e6a 0x3a1c1c4832318d6)))) (q (q (q (w 0x14be44382a30716 0x2e6431c8633116a 0x155c2d585ad0852 0x154416b8f408c1f) (w 0x10a42ac469f8c1e 0x3ab445b46d98d3e 0x11a436c840b0a3e 0x1a7c45584290a62)) (q (w 0x147e30780d31152 0xbea307cc7b0921 0x1a7e37984a116f6 0x22a436cc73919b9) (w 0x154429188a700a2 0x1d4628f84290186 0x22b42e08b7319f5 0x2c0c36081af0b9a))) (q (q (w 0xa1c03b81ed03de 0x3fb22e6c8b5110e 0x1d0c3a2827f050a 0x198453686c10dd2) (w 0xf0c7ab8408850b 0x1ce44548051114e 0x18f424c8607039e 0x228c14288ad0b82)) (q (w 0x10f423488571162 0x121441c845308ae 0x114c24288390b9a 0x11a42d5875108ae) (w 0x183c45a851f0a62 0x14bc51842858852 0xefc1f883eb00ee 0x144454873909fa)))))) (q (q (q (q (q (w 0x20e42a88523114e 0x16b42d5848f05ae 0x147c214800508d2 0x1e4c6bc43c3850a) (w 0x13f61e18556891f 0x1ce4285811510b9 0x1422984228a47 0x30a211c4fd0e72)) (q (w 0x1427e84230a46 0x149424744238852 0x16842b388b70ab2 0x14c423484231152) (w 0x22ac1428429000a 0x2d0c3c742858786 0x58a1e1c73506d2 0x13fc4f580650126))) (q (q (w 0x142ab850b022a 0x30c2938599050a 0xc7a0b1c429090e 0x102c2298555022a) (w 0x142cc81630926 0x382405641638852 0x2b6112811513d6 0x2b218fce090a55)) (q (w 0x16ac04382d70a4e 0x58c45585ad000a 0xc7c4f54087850a 0x35ac19a8bfc815b) (w 0x2b466388b712be 0x31dc74a86bf04f6 0x15444538e4d180a 0x14c423488a30a26)))) (q (q (q (w 0x21c45a851f000a 0x2b62d68285115e 0x1afa0b1c95109d9 0x2e2c6b583351f3e) (w 0x115c0b188b712be 0x16b405680c31faa 0x10a4002853108d2 0x22bc04388b50a3e)) (q (w 0x21c214860f050a 0x2b42d5860e815b 0x36e2043c429010e 0x16b42a880c306d2) (w 0x22a402888a70852 0x10a4307851f010e 0x154416b40ad8d5e 0x1e2c366838885af))) (q (q (w 0x2b445a83690f26 0x9fc7214005800a 0x20e455b86670d7e 0x30445a8b8b180a) (w 0x3ab4455855105ae 0x1d044af8a15047a 0x1444538005116e 0xa1445780871152)) (q (w 0x11a445888a30a3e 0x114c0b140058a62 0x1fcc65e408788ae 0x58e2de8bec815b) (w 0x9fe02882251151 0x32da142c55f1d21 0x164406142d79842 0xc0c283431f8b16))))) (q (q (q (q (w 0xacc19043038e26 0x45418f84fe8847 0x124e1d08a5a890f 0x1dd206cc63b01b1) (w 0x111c1f544ed9f56 0x13f62b4846b0ee2 0x147e2b4846b0b41 0x22ac0578f350609)) (q (w 0x11a403c4523839e 0x38a441c82a10172 0x3fc28588a91e6a 0x17c006801503ba) (w 0x228439281cf115e 0x1f409785230396 0x3d02291c0af00c6 0x1f4309820d0546))) (q (q (w 0xa844fe45278a46 0x14be291807d041a 0x151c150898d1761 0x22b471488390cc2) (w 0x5d445a852f0c7a 0x14be293852300fa 0x92c1c586d10175 0x190c00181ad066a)) (q (w 0x26a445045559152 0x11e445b807906ba 0x19040cb88b51d5e 0xa8410682050aaa) (w 0x77442b8e291072 0x151c291807d001a 0x14bc45787210a4e 0x386409b45239152)))) (q (q (q (w 0x4dc28580fe8a5f 0x3400a8119025e 0x16dc00285b28aab 0x22ac182852e8b5b) (w 0x3429385550a46 0x1cd43bc452380fa 0x14be1ec8d8e8a4f 0x1cf416081210619)) (q (w 0x155607c8b7c8243 0x20fc2e6c0f30265 0x140437b85550c1f 0x1b3608a850b0952) (w 0x1b323a8c0f91c7d 0x191c02e46cd8b02 0x14bc59e857d063a 0x46403e805b1c72))) (q (q (w 0x17628584a90d9a 0x17602e8d7b116d 0x15541cf8dd1107d 0x14041df86f707de) (w 0x12a418f84871c72 0x2da18ec06b0a16 0x22d409f815b1612 0x16847f286b301be)) (q (w 0x20fc2af80f31e46 0x20e403d807f1cd6 0xc7420084371c52 0x34c2548857142a) (w 0x4544b980050a62 0x2de28584b509b6 0x1bdc1cf8f650a05 0x37e25484d309a2)))))))) (q (q (q (q (q (q (q (w 0x16c41c828518fd 0x37c079883f19e6 0x17445580b70ea2 0x454035850b01a6) (w 0x2de3ca85ac80bb 0x290c41c40d38afe 0x142c02e813681bf 0x154c061405d822a)) (q (w 0x56e5798772827f 0x260c130892906a1 0x1f943f587410eea 0xc760d78874850b) (w 0xf7218fc7970601 0x73415f82c102d6 0x2e041b089ab1302 0x10de3c98c3482d7))) (q (q (w 0x1e6209fc551027d 0x1e3a243c64d1602 0xee2278c4f109ea 0x281201ec03d0866) (w 0xc22219c3a70cc2 0x13d639b878f0e1a 0x1d8c37482d71fb9 0x186c47480e30ebe)) (q (w 0x191e1a082ad0e4a 0x206a366c43f1e85 0x140a3bac117021a 0x2b623bccd9919b2) (w 0x192a3dec4a3094a 0x26fc21d47bf8b82 0x1fae3918fd08f93 0x3a7230bc5e70c2d)))) (q (q (q (w 0x34a4276892904c2 0x1ca43a0856b081a 0x13943778ad09097 0x116c646485d89ce) (w 0x6846e7495187b6 0xc424b9c7190b82 0x1cec0e8886904ea 0xae419182e2931b)) (q (w 0x26a406d8b589353 0x2d6206dc71901aa 0xca41968c13019e 0x170439d80db0e2a) (w 0x25ca06dc7190572 0x177412882e701ea 0x17040e8822f0342 0x6c00787190572))) (q (q (w 0x33c18640f581b6 0x33e39d80f50572 0x6842ee825105cd 0x4744c640f58e32) (w 0x36c06780f5045e 0x33e15c85c10036 0xb9c11784b316c5 0xf6c02086750816)) (q (w 0x1c6400681a50bba 0xed407a867c81b7 0x36c2f085dd0082 0x5ec0ea8399034a) (w 0x1cec304860710d2 0x33c38c82b90b82 0x68402080f481b7 0x47638c82b90b82))))) (q (q (q (q (w 0x1cec0ea8acf11b9 0x205a194c2b90b82 0x238440d88291e22 0xca66f880cf0652) (w 0xefc4c88e2519f1 0x86443588671fe2 0x1a04194817b02fa 0x1cec2f385c501b6)) (q (w 0x1c6468c40db8572 0x3dac30a80188653 0xc4419687150956 0xae430283db00ca) (w 0x3194194822f0e32 0x1cec06d81710b82 0x29a41cb44b38d36 0x30fc5b446158bc2))) (q (q (w 0xe6c34c84b50062 0x18340ea8615034a 0x1c6415c80cf0966 0x1cec06d81710b82) (w 0xe640d286148967 0x1704304860703aa 0x36c0b880cf0e32 0x169441348e18e76)) (q (w 0x1c6430a81a512e7 0x3d426385e09353 0x1e044db87150342 0x1944c6831115a6) (w 0x17044d481d511ba 0x5c406787190572 0x12cc470873b01b6 0x30fc54740db91c2)))) (q (q (q (w 0x170406d80cf0c2a 0x32a41f640f58e32 0x8ac0be88811106 0x12a438a80f502f6) (w 0x1cec2e082b901b6 0xf643a340f58e32 0x1a6c33e41718e76 0x30fc1da85dd0026)) (q (w 0x8ae38c85c1072e 0x1cfc38f88730ee1 0xe6c41387151e26 0x17840d281e30806) (w 0x474117874f0456 0x181c7f881d10d02 0x1c6415c873b0c1a 0x36c0b880f5019e))) (q (q (w 0x2e3433e41e38b82 0x4c3a7822f03a2 0x6942f085dd076a 0xae439d811d0732) (w 0x5c407a80cf0e32 0x36c0f183d30b82 0x5e418c8da4819f 0x5c407a80cf0022)) (q (w 0x33e38c85c101b6 0x285206dc17d1101 0x4043a940f58a9a 0x293c0d08a38823b) (w 0x2d220f1c71906d6 0x25ca115c2b9022e 0x33c31d822b1be2 0x1cec0868dc6819f)))))) (q (q (q (q (q (w 0x33a115c0cf0e32 0xe02067c22b01e2 0x2484422422b86c6 0xed67b585da8633) (w 0xfb64798a831151 0x12ce47f8aa71219 0x25e21dac7170769 0x131e4b981d500ca)) (q (w 0x2b7230ac3a7140d 0x102233ec49f0a6e 0x2a1234dc0f301f2 0x26ca3a3c5510aa6) (w 0x1c6c504474f857e 0x1340258a668f03 0x4447d2404b8e62 0xb8c15e85a4904f))) (q (q (w 0x220616f8719034a 0x23761d58e3d07e5 0xbe4470c6f30cb5 0x24863fd8e8d0f4e) (w 0x13ac1df83e102ad 0x17542e886ef0b76 0x18b4310821882af 0x1c5c6a945d582fa)) (q (w 0xbe41b882fa931b 0x1ba4589878e86e3 0x12c441f49a98e7e 0x31ca4d9ccdb1357) (w 0x10643d38a15074a 0x26fe3478ad50fb6 0x137c1598d830ec1 0x1fec5ea856b137e)))) (q (q (q (w 0xbac0598651163a 0x279e38f8475078e 0xa5459c84a3137d 0x11d44f3834d0ede) (w 0xbac0598651078e 0xeac1f549e78e3e 0x1f9422884430ce2 0xfd416243ab8ca2)) (q (w 0x1f7441087db0756 0x237465e42c58ca2 0x285420c87e50886 0x1f6c3fa87a7058a) (w 0x137c4df8d29069e 0xbac0598651020a 0x34e2162c4a500a2 0xeae20c8a150836))) (q (q (w 0x237669482611305 0x35d20bec17d0431 0x18f47ab42198f26 0x27f63ca8f8c937f) (w 0x1e0a502cff501b5 0x1941ef478384ea 0x281e08d8e7087bf 0x3e0a4d1c71b1345)) (q (w 0x1cc414a4a09868e 0x28963a58e44852b 0x34c24c0c1271301 0x1cac53d4a438e56) (w 0x21e2c780869493 0x2f8a0f1c35f03c5 0x18b466b435f8e62 0x19de39b867694b7))))) (q (q (q (q (w 0x3d3a533c5951bdd 0x45c4754a7b8e76 0x2a0e3288c6091d7 0x8821b7c0db06dd) (w 0x188c73d42218226 0x272639089c89547 0x1b32559c7971695 0xe9c13146cd8e5a)) (q (w 0x2af63978fbc84c7 0xb5a372c6e51289 0x1cbc5ea42d78e5e 0x2536313894c928b) (w 0x3fe2567c7291ec1 0x18dc33546b78d6e 0x88e00382228cd7 0x1e21c9c3930d3d))) (q (q (w 0x30cc14240798e5a 0x1a7e0ee8cfa850b 0x1d9a31bc6371f5d 0x265469e47678e56) (w 0x7345d1835906d6 0x3c344634359940a 0x105a568c6550ca6 0xca40cd88ed1476)) (q (w 0x3d3437a43298b82 0x264467c834b0202 0x105e24e87230e82 0x24c2569c49d1a8d) (w 0x7400c80130732 0x9947e54adb97ca 0x3e2a580c6db0c12 0x22da587c7910e96)))) (q (q (q (w 0x29642ef4b138eda 0x3a9252cc19b14fe 0x3b9c52c83350cbe 0x1cdc4db8b8294b3) (w 0x2b6c3168c469637 0x2c3c12384830912 0x1e443b286130d32 0xdc107421f843e)) (q (w 0x65c37084890772 0x3ccc14d867518d6 0x1e44309821f19fe 0x17542c38b1a843f) (w 0x14410f87910eca 0x9b45134247896a 0x17ec6bc878b1e56 0x1e443b285d50d32))) (q (q (w 0x17541ae878a84db 0x87c2c387910eca 0xd722fdc051096a 0x12d410f87650baa) (w 0x2d4c79a4adb80a2 0x33fc58dc1810336 0x9b41238fb71e66 0x1442c384b5043e)) (q (w 0x1b1c0068208967b 0x3ba42ee83b9006e 0x2e0c37b8703167a 0x1d942ea861315b6) (w 0x3ccc67f82470f22 0x12d410f858704da 0xde2fd86a100a2 0xdc3c884890b69))))))) (q (q (q (q (q (q (w 0x2c6c2ef42098b0e 0xdc3398209085e 0x9b467f8f331f6e 0x12d410f82470b0e) (w 0x12ca01bc0510c26 0x36c47a084b50c66 0x136c68e8dfb1b92 0x2b4a01bc051006e)) (q (w 0x36c201bc037073e 0x34743b68f4114ca 0x8262a68dc91bf6 0x1bd210fc01312e5) (w 0x142123c87d126a 0x3622104c49d0412 0x170438c8db10336 0xefc340841684db))) (q (q (w 0xee66e08c970e76 0x84420bc0eb1359 0xee445082b50f56 0x1f9412383ff1016) (w 0x385c4ac8e750ad6 0x22c445b88a30e82 0x1c8c0e7826d154e 0x144309849d096a)) (q (w 0x11c00685e7006e 0x2acc44343b98b8a 0x91c1568f110967 0x82430989590ad6) (w 0x385c2e280170bce 0x1c8c24e8e730e82 0x17ee02883b9000e 0x17ec02c8063190d)))) (q (q (q (w 0x18e444c821080c7 0x14dc12382b50bf7 0x1c03189ad097a 0x385c2e280470bce) (w 0x1441dc8e730e82 0x221a031c723093a 0x1b1e31c8889019e 0x14dc12382b10bf5)) (q (w 0x179c4d684bd071e 0x1d0470b85c5008e 0x1b1c391849d1ce6 0x2fc41ff45fb80a2) (w 0x13b437a856b0592 0x35a46e1882d100a 0x39cc03186c70bf6 0x127439187411c2e))) (q (q (w 0x11c2f382090d5e 0x270c02883b90b8a 0x18e01b80510772 0x1e821dcca171e55) (w 0x2e4c15a8211082e 0x236c40082470772 0x179c104862d123e 0x39cc3a08e17008e)) (q (w 0x184c24e89590ad6 0x2e4479581cf0e46 0x18e0318051006e 0x208450a8dd50ce1) (w 0x3bc0738dc31792 0x8f42ae43b98e82 0x39450a875f0f36 0x105e3a0854d01d6))))) (q (q (q (q (w 0x1d0470b82090d5e 0x18b446d80371722 0x324108455d80a2 0xf8c29b8cf9048e) (w 0x127439189ad097a 0xf8e028862d1c2e 0x18b448f88db0aba 0x2e443a0849d1ce6)) (q (w 0x1c8c01b85e700a2 0x2e4c08088128abb 0x15741e4865b19f2 0x14426d8f2b1e72) (w 0x10c22aec209093a 0x384097808104da 0x136c1958aa5096a 0x170403180510c26))) (q (q (w 0x9b62ae8cf90202 0x1d041368aa10d8d 0x2332136c0510aba 0x196c136889f0656) (w 0x127426d86390792 0x18c01b80510c26 0x231a136c55d0b82 0xf8a218c8990656)) (q (w 0x39cc3a089ad071e 0x2c4a1c7c723093a 0x1574309889f0652 0x14431c80370412) (w 0x105e20b838e87c7 0xca445045fb95a2 0xe3c1dc86c70656 0x1abc30984db0862)))) (q (q (q (w 0x1c2e085c50bce 0x127473980510c72 0xcae39187411c2e 0x1abc30983290bf5) (w 0x127400385c50bce 0xbac39187411c2e 0x157413680510656 0x18e1f1820900c6)) (q (w 0x22641c783b90965 0x39cc70b806310a6 0x127431c83e30e82 0x9b42e285e70d5e) (w 0x144104855d000e 0x196c20b40638e46 0x1d0470b88df0c5a 0x18c7dc849d124e))) (q (q (w 0x82435780510c42 0x1db479a4209806e 0x33fc1048fb714b2 0x3ee424e86131e66) (w 0xde0318051006e 0xcfc752823b13ed 0xffc3a08b2c80c7 0x9b61a18ea48413)) (q (w 0xe641cd8df7105d 0x1d0c28a875e8653 0xe3e1b583088657 0x382a1dccc1903cd) (w 0x110c54143e381ee 0x168456a82610d66 0x20ca20bcb1d1e46 0xbe2218c10f0232)))))) (q (q (q (q (q (w 0xb7a259c317062a 0x30c4574451581ee 0x33c43aa455d8b02 0x17ee08a850d15fe) (w 0x2bfc09b805b0ea9 0x1d5608a82250a1a 0x3c8a405c73d1189 0x1f1243ec445088e)) (q (w 0x110479147c5883a 0x9842fb44418886 0x4c41f748db84ba 0x15ec7c3413187e2) (w 0x23b44ca82068af7 0x254410048df8336 0x23ba49ac70d0e22 0xa8c1c445e98bd2))) (q (q (w 0x10040068e8291df 0x25662e085331946 0x90c09e8de50551 0x26b61b18389070a) (w 0x2b7a4e1c1850f55 0x12a2aac5550e26 0x3d744c2404b8092 0x15444b34a5993ee)) (q (w 0x1c6c2aa4a658956 0x2b4637c8c92954b 0x842569c6fd17ed 0x130425e849f0942) (w 0x4dc2c08e388423 0xae44ea4adb8a1a 0x43c2588b5c93ab 0x15341084adf8a1a)))) (q (q (q (w 0x36ec3dd8e3295d3 0x1bcc24f84a107fe 0x2c6e06789069627 0x2552278cce709e1) (w 0x3a92596c5ad063e 0x257a59ec66f193a 0x14d45e185a3028e 0x159c46e4b418ace)) (q (w 0x168454886be9687 0x2d2669988b49523 0x37a25a5c5870b59 0x1ba43a186671d2a) (w 0x22aa5a9c75f0ec6 0x215c6f940b7816e 0x2d5e38f894c96ab 0x253445b4b5d916e))) (q (q (w 0x228c458894c96bf 0x2dce2988a1496c7 0x143c05b85b1116e 0x19842af84791156) (w 0xf844714b7d88d2 0x29b43b186eb0d62 0x2d7a1f0c62b0cc2 0x143c1f08531128e)) (q (w 0x11a45be8b491156 0x136c39182c30d82 0x18ac35788a31162 0x153445343e18cc2) (w 0x18541f088a900ba 0x17445386610c56 0x229a1f0c3e11152 0x2d7230ac05d1932))))) (q (q (q (q (w 0x228c458830501a6 0x34e31584b50586 0xb0c06986151155 0xbea069c62b096a) (w 0x8ac50788a11d1a 0x77c45b8745066a 0x29b467087630312 0x228c4588bb1142a)) (q (w 0xf8413d86610c56 0x229c02e88a90e46 0x18562a3822b81a6 0x251c4b785790181) (w 0x1854455850f16be 0x22a4391822b0a62 0x20e406988a700ba 0x228c45883e1050e))) (q (q (w 0xe8c60f83f28183 0x8ae1e08c3c81a7 0xf863988a6b05f1 0x18621d9c3b309a1) (w 0x19c474546158e82 0x3c5a315c82107fe 0x3d642f446b18e2e 0x17a639d85c10c7a)) (q (w 0x17a44a3c94d1159 0x136c38f88a31162 0xc2a2f4c6af116e 0x32ac160855f15f2) (w 0x215c4758aff107e 0x46c45b871f0e76 0x20fa507c8ab0a1a 0xc1c0798a6b83aa)))) (q (q (q (w 0x44c1b0805315fe 0x22a401b88a70a1e 0x20e2507c8ab141e 0x215c5188efb0442) (w 0x229c29f895f066a 0x77478288b7141e 0x68c12885dc9463 0x118c43986010442)) (q (w 0x1bfc160817703aa 0x2604734830702d2 0x170439d855f06c2 0x215c08d8f19043a) (w 0xa7c36b86da84a3 0x11e445a863b0cea 0x3c641288abb08d2 0x28c436382c30236))) (q (q (w 0x1c7c1758857114e 0x94645b8a0f03ba 0x14c433a8eaf1169 0xedc0d184d70bc6) (w 0x1c4c0ea883f01f2 0xd2c53b830b060e 0x1c7c39d8d290fda 0x22dc50788a90ace)) (q (w 0x94438b85c100ba 0x257c4948a8288c7 0x13f236bc71f0a3e 0x150c26b89e5073e) (w 0x20fc07c86d70a62 0x1bfc38982c103aa 0xc2c1838bc51686 0x3045a08b1d0696))))))))) (q (q (q (q (q (q (q (q (w 0x8c423188ad1e0a 0x228c45888571e32 0x77438f873b0bce 0x1d0450788a90ace) (w 0x44c45b825100ba 0x21b41a58d2884a3 0x18547b144638ace 0x1dcc3408c971c92)) (q (w 0x229c183853f0696 0x118c454805d0236 0x221c0e6871f0e82 0x22aa231c8b704a2) (w 0x22d2231c46316aa 0x221c42b88130bd2 0x44c23188a904a2 0x18f40cb8d6484a3))) (q (q (w 0x7344bc825088c7 0x18f42318f3a8bd3 0xa6464f883888c7 0x2e6c10288b504f6) (w 0x94423188ad039a 0x2045cf461590ae 0x18562f4861500ae 0x55a36bc057173d)) (q (w 0x4a445487230cc2 0x22d471082c1107e 0x6040ca86d71736 0x4040e6873b0c2a) (w 0x17a42318b99115a 0x1e3a094c85704a2 0x8bc10086a509f6 0xadc3868711057e)))) (q (q (q (w 0x1cec42b8129136e 0x4a62f481cd04a2 0x19dc128885715f5 0x215c06088b50f26) (w 0x55e094888704a2 0x30a15bc7951449 0x118e38b8f6b1bb6 0x13ee1178a271415)) (q (w 0x289c33a8e4f0bb9 0x13340e8895108a6 0x220c7f0863b1262 0x23f22f4c5c10e76) (w 0x1ef41f784eb00ea 0x20fc1cf80bd1cc6 0x100421e89f513da 0x18241df81d507b6))) (q (q (w 0x1cec45188b11b66 0x1c5c2e0888704a2 0x4a417586c70586 0x10064548723116a) (w 0x1004300845b09e9 0x1b1c16187170bd2 0x55c456812905d6 0x131a200c25110ae)) (q (w 0x10041ed8015001a 0x1b1c16187170bd2 0x215c128812905d6 0x25fa006c157115a) (w 0x2e8441f80158582 0x18440ea825107b7 0x22b42e0873b001a 0x68c231440182ae))))) (q (q (q (q (w 0x215c3a58a2708c7 0x2c34080897e898f 0x29ec27d82bf0936 0x215c38b88a908c6) (w 0x18440e88401098e 0x1b1c161873b001a 0x22b42e0812905d6 0x135a231c25102ae)) (q (w 0x1e3c23184ab0a42 0x100407c83b7098e 0x1b1c161871704a2 0x18440e8812905d6) (w 0x22b42e0873b001a 0x14c4431440182ae 0x1cfc51384d70346 0xedc2ca878f0e16))) (q (q (w 0x1a6c1ed871710ae 0x18440e881d50802 0x94439d8857001a 0xbac36382c30b82) (w 0x360ab88ad0252 0x1d2c06186790769 0x7542fe883f14ee 0x1a8c38b85c10e76)) (q (w 0x215c27d897904a2 0x1b1c16187170b82 0x55c456812905d6 0x2e84128800d0d4a) (w 0x12b4535831083a3 0x1cec5d081d10e26 0x55c45686c70586 0x22aa0e8c12905d6)))) (q (q (q (w 0x1aec7a38479060a 0x1c5c2ed865f086a 0x17f458f4311876e 0x1c4c25580c30622) (w 0x1a6445a86810b82 0x55c45686c70586 0x1a8c0e8812905d6 0x3e6a188c251001a)) (q (w 0xc142f188ab0cbe 0xc4427d84d50346 0x22d40e880f9076e 0x3434086a50d32) (w 0x170436382c30e2e 0xbac42b8157115a 0x1e3a006c12904a2 0x3fca0abc5070c0a))) (q (q (w 0x1bfc0d181571bba 0x39a44bc8f190e1a 0x94439d885712fe 0x22d406088ad0b82) (w 0x3408d8129110e 0x8ca094c251086e 0x4a20e8c7650f26 0x4a600682510b26)) (q (w 0x25fc4bc82c114d5 0x3409483d104a2 0x41a006c25106ea 0x2ce43dd804f094a) (w 0x11c42cf83ff1e4a 0x4a636683fe820f 0x8ce12b825b0bed 0x1d8a0b1c39f02c5)))))) (q (q (q (q (q (w 0x106c3ad42518a9e 0x13c2188c5430b42 0x25e4283848d0e1a 0x1cf408d8e6912fe) (w 0x1e4c44643d186c6 0x22d42af8567116e 0xf74734817687b7 0x49c0b480990126)) (q (w 0x11e441c83db1152 0x168c2d3855f08f6 0x2661b0800d0a8e 0x141c02f816b03b1) (w 0x1cf4734830716ca 0x34093836102d2 0xa9c68b838080bf 0x11ec23c8839116a))) (q (q (w 0x157c2c985a1116e 0x41a02fc36100be 0x2ce44a486cd0946 0xbac45188b10b42) (w 0x26400688af0c42 0x3ed2083c05f1152 0x1cdc4d48a6d0f8a 0x159c1ed83eb116e)) (q (w 0x28dc083855f0b3e 0x22c402f88a900a2 0x18841b087211146 0x151c04c800d115e) (w 0x188c50b888680bf 0xc1a04cc00d115e 0x44c09b838903ee 0x1e5c083c3610a1e)))) (q (q (q (w 0x1cf400680990586 0xb0a0b5c05f1156 0x1e5c04c84db020e 0x266006805f1156) (w 0x2bfc41f80d50ef1 0x46c4758133026e 0x17c455800d0a1a 0x26604c88a902d6)) (q (w 0x2ddc12186ab16d9 0x2dc1c283890b06 0x215c39b83630f2a 0x17c04c88ab001a) (w 0x22dc5c580a2816f 0x1744548a37016e 0x22ac45787210a1e 0x26479f88b500be))) (q (q (w 0x2bfc4d940b7801a 0xc1408d88eb026e 0xb0c39e805f1156 0x3404c8f3f016e) (w 0x31745898a28801b 0x2c4c0a38adc80bf 0x1c941888a6100be 0x1d043af875b047a)) (q (w 0x130204cc53f0a3e 0x1f9c1d080b7829a 0x17c083c53f01ab 0x22c428f80990ac6) (w 0x136c35787251146 0x1d7c3ad823d1142 0x340e888b70e82 0x221c45388ab0a7e))))) (q (q (q (q (w 0x26431c82c28133 0x1bcc8054099910e 0x6d4038823e82d7 0x130410883a10752) (w 0x3445088a31162 0x6d403885e483a3 0x228445187c30f42 0xd3421141f7801a)) (q (w 0x7dc335823f8e92 0x53407280eb028a 0x147c2d0856303a2 0x228445188b10a82) (w 0x229c23c800d0182 0x22d445588871e0e 0x229c23c8bcb0132 0x5164558099116a))) (q (q (w 0x169c195814d1a85 0x74623c853f0b42 0x168445188b10ae9 0x1e9c2508a1083ef) (w 0xfc40388c050fb6 0x2ac22283a904fa 0x22c40e881f71dc2 0x14fc2d080511146)) (q (w 0x19a414141d188f2 0x218423c81d103ef 0x26445a8f07028a 0x26644388ab114e) (w 0x20ac65e83c70d2d 0x158473c87e50fe6 0x1aec12d8d130aca 0x12d445188b10d82)))) (q (q (q (w 0xa542df414588f2 0x159465e804b00ea 0xbd20e8c3c10456 0x9f40d88e5304c2) (w 0xe542718761048a 0x39e43f98cbd09ba 0x5140e889ef0ac2 0x12d439288a31162)) (q (w 0x11e400688871142 0x10941d28920828b 0x1f5c0a887db1fb6 0x1d8c360874504fa) (w 0x150c33385a70eb6 0x22c423c81f7028a 0x221c45087251146 0x1a045514145801a))) (q (q (w 0x13343c588af146e 0x22842af821906d2 0x5463c988a9001a 0x8ae1df8931146d) (w 0x22bc10cc2190999 0x8ac27286ef17ba 0x1c940a288b502a2 0x22dc00688871142)) (q (w 0x516456805d1152 0x22a45f383350005 0x1ec404c879300ba 0x3444388a11156) (w 0x5142e280c1116a 0x22dc44388ab0132 0x3062a38eac8007 0x11e434481f71b75))))))) (q (q (q (q (q (q (w 0xb1459e81d0828b 0xf0423586ef09ce 0x5147c089e51cea 0x2d046948a430622) (w 0x22a42b38b43178a 0x22c4001805d0e82 0x22ac45087251146 0x26425a800d110e)) (q (w 0x19f2001c8870c72 0x110c1a7899f028e 0x290c791830f0b42 0x228c45885a30622) (w 0x245c29f8a15047a 0x3445087250e82 0x1f9c20f80b68133 0x8f445188b11b76))) (q (q (w 0x1d0448b853f142a 0x15a42b1800d1142 0x22c402f40998132 0x147c45384db1146) (w 0x1d7c02e8a15047a 0x3445087250e82 0x1d7c45386af020e 0x17e455805d0e82)) (q (w 0x170431e84f91b6d 0x186434582450e72 0x1a0402f88b51716 0x1d043af8a151322) (w 0x271c28f80031146 0x3445087251156 0x17445388ab0132 0x22ac02e88a70a82)))) (q (q (q (w 0x36ec11a8ea480bf 0xd3c2288311048a 0x11e458e8b41069a 0x228c45888b51e82) (w 0x3445087410ace 0x2de1798f248133 0x22ac02f80c11151 0x2f1405b89e508d6)) (q (w 0x2c745a0834f0622 0x1d042b388a31162 0x264357800d1142 0x2de455805f1152) (w 0x279436d85351459 0x1d041a78bc50d02 0x11c42358d290d5e 0x159c45188b108d2))) (q (q (w 0x188430980990546 0x34450805f1152 0x30405b80031156 0x17e455805f1152) (w 0x364a04cc79311dd 0x17c45b86af0f26 0x15942d040b78006 0x22ac45a80c188de)) (q (w 0x41e45580b70a8e 0x22aa0a2c3c109cd 0x3cc7d941478a8e 0x138c1f8806b025e) (w 0x3d0423c82c30b42 0x22ac08088b509b6 0xc29180b7028e 0x11e40a38e2682a3))))) (q (q (q (q (w 0x74645580b7116a 0x2a446f3825905fd 0x1d8c376873f1fd2 0x22bc19a87330ebe) (w 0x74441c8079090e 0x11e4319815106d2 0x228439288a310ae 0x22ac02f88b7001a)) (q (w 0x2dc45a8147020e 0x22d2083c00303ba 0xda404c853f1a42 0x17c45b80031156) (w 0x41c454805d114e 0x2544d58506828f 0x17c45b873508be 0x22a40aa81470abe))) (q (q (w 0x94c59d4095820e 0x30c75b8e1282a3 0x41c454805f116e 0x30c04585268187) (w 0x215c04a81511982 0x51c2af805f116e 0x2ec53e81071152 0x22e0018083054a)) (q (w 0x2ec0458039025d 0x37c00182a50106 0x22a402e88a70a82 0x150451588ab020e) (w 0x41c454805d114e 0x6546cb40399156 0x87401c81550102 0x215c29182a30a4e)))) (q (q (q (w 0x17c45b8003001a 0x51c2af81071152 0xe451188b48073 0x17445388ab0a82) (w 0x299a01cc1071152 0x20e2045c11506d2 0x1c0419a816d090e 0x229c08a812f01c2)) (q (w 0x167408388a900ba 0xc01c81471156 0xefc63e409590ae 0x2041f88155107e) (w 0x3d04291809500d6 0x17c45b87350006 0x167c08388a90abe 0x2dc45581470072))) (q (q (w 0x229c01b88a88007 0xe6001850f0a1a 0x17e54182551f95 0x22a204ac74b1f99) (w 0xe459640b78b02 0x2da061c0030f2e 0x16b406188a7006e 0x2de00187970072)) (q (w 0xc45b80391695 0x30e45b80030f2a 0x3d0206fc2250005 0x1c945b14107816e) (w 0x2dc45a800d1142 0x14ec63b41478186 0x1bd40a388050fba 0x82425184e905de)))))) (q (q (q (q (q (w 0x25541878a43082a 0x1c9445188b10abe 0x1a2434585e70e82 0x22a400688a10006) (w 0x30c05b88b501be 0x1a7c679883882a3 0x229c38b8523110e 0xc05b88b5006e)) (q (w 0x183c03f813482ab 0x382c34f8886826b 0x20e42e6883f01f2 0x229c38b8155026a) (w 0xc05b88b5006e 0x119c0508610826b 0x1354002813f0e0a 0x3e470583b709a2))) (q (q (w 0x1a0409a8e190222 0x229c38b800d02a2 0xc06f88a9006e 0xdc453850f0b82) (w 0x251c06f88a90006 0x228439288a31162 0x2dc45a80c3001a 0xa002c0b71e82)) (q (w 0x9b2050c10704fe 0x1744548e430cd2 0x260c05080df914e 0x264476f834d069e) (w 0x228c4588005020e 0x22d400688a10e4a 0x160618741016e 0x28645188b101bd)))) (q (q (q (w 0xd3c1a687411dbe 0x22d479f89831322 0x1c9406180b71716 0x3cfc13f800d1142) (w 0x1605b8003000a 0x137c1598147048d 0x15ac1d583e10412 0xefc45188b11152)) (q (w 0x1a2c3a085e7000a 0x3445087250d12 0x30c58e80b7116a 0x1ac01c8a3281bf) (w 0x350c35980e107e2 0x228c45889691d16 0x22d434480030b32 0xeac26d8b1d016e))) (q (q (w 0xefc061805d114e 0x257a01cc0df000a 0x3bb424f867d0292 0x228c4588669048a) (w 0x22d406186890d16 0x37e06180f5016e 0x82402e8be11151 0x22c41d580df114e)) (q (w 0x1a2c00283bf1146 0x3445087250d12 0xd3405b88b50186 0x3445080390ede) (w 0xe605b8f410186 0x2dc45a80a11305 0x3445087250186 0xb0c5aa80028143))))) (q (q (q (q (w 0xd341a780a1096a 0x41c3a08edf1322 0x22d4061800d1142 0x17ea01cc039016e) (w 0x221c229800310ae 0x1dcc55e88a91546 0xefc39285f10dd2 0x3cfc4578b8b000a)) (q (w 0x228405b80c30072 0x39472340a1801a 0x28546fa823d01d6 0x292445188b112be) (w 0x229c2fb81bb037a 0x1dcc55e88a900ba 0xefc39285f10dd2 0x3cfc4578b8b000a))) (q (q (w 0x3445080b70072 0x10f475c40df8186 0x14dc2d8896907be 0x22c41d580df0a62) (w 0xd2c05085991146 0x229c0018ab70abe 0x1dcc55e88a900ba 0xefc39285f10dd2)) (q (w 0x3cfc4578b8b000a 0x228405b88b50072 0x20a2001c0c3001a 0x293a002cdd701e2) (w 0x274c002400d956a 0x210c2888ceb19e6 0x150425a85a302da 0x115404f40059206)))) (q (q (q (w 0x2e4058842d0922 0x2ba201cc09300f6 0x11c47989090d12 0x1dc40558ae880bb) (w 0x11c070890900ba 0x1d0407880f71052 0x3ec479827b0e3e 0x2864358ab2813f)) (q (w 0x27e050809f1219 0x1d7c02e8335147d 0x1d04479854d0e3e 0x3dc41480e1013e) (w 0x237a02ec0fb01e2 0x22444838905039e 0x184c31a861b0c4e 0x3dc414805d10d6))) (q (q (w 0x284486405d81e2 0x21ac326405d80ba 0xa8c742867e813f 0x269476040a1868e) (w 0x3ec0ae8e1f0a1e 0x19044828fff11e6 0x293c1c482750142 0x27e151886b013e)) (q (w 0x240c0ae8ebf11e5 0x83a04fc09f0f2e 0x182c0cd86411d82 0x27e151809f120a) (w 0x2c6a050c555172d 0xee205bce350e42 0x160c57340c38362 0x41e627890681bf)))))))) (q (q (q (q (q (q (w 0x3f2a09ac5d70005 0x1ccc34c85c10c76 0xe246248aec827f 0x15442bc896e828f) (w 0x54652780028293 0x28d20aac8ed0005 0x160c63341bb883a 0x120c63341d18af2)) (q (w 0xc042d985b70aa2 0x293c0d082de8457 0x1e2211ac36506b6 0xd7a136c7330e96) (w 0x12e462e427f91c2 0xc3c3b9844b133e 0xa962a983b28507 0x1552161c1190a5d))) (q (q (w 0xc9a162c71b0256 0xae454a42b5856a 0xbfe085897285e7 0xc1668680f112e5) (w 0x29ba193c53114dd 0x22ec26843958a8e 0xbfa1d2c5310eb2 0xb7c0cc8dd71a56)) (q (w 0xda451383328767 0x3a4c46f4333845e 0xf6e1588b2e8773 0x3a921efc5ef0f45) (w 0x1c8448343e18682 0x1db447944018e46 0x16dc29085b8883b 0x243c01b89008847)))) (q (q (q (w 0x319c01b8d54884b 0x16402b8306886b 0x104e211841280af 0x108e483803711f1) (w 0x3a9a221cea50849 0x1bdc3818b7f1816 0x117e32f83e088ab 0x13040dd849f18b9)) (q (w 0x28bc11e8187097a 0x118e3a08a4b0ebe 0xa233cbcf0005 0x2bec33b446f8f02) (w 0x1236768899e890f 0xcfc752823b05a9 0xee61dc8ee6898f 0x2d0450a8311082d))) (q (q (w 0x1d044af83430676 0x67c28a44178a8e 0x2c745df895e833f 0x34fa27cc2a709e3) (w 0xe0e1c1844f18de 0x2c72290c18303d5 0x115c2484523960a 0x9b62bc826c88af)) (q (w 0x23644b982c1134d 0x3841d2449181b6 0xe960c38bb110be 0x2162216c42d08ad) (w 0x118424c4327864e 0x43403f85a488af 0x118609981391a0a 0x3dc224cc66113f5))))) (q (q (q (q (w 0x198452645278ac2 0x155617f81328a6f 0x41608283c909cd 0x346a246c3310919) (w 0x13c11145758c52 0x88e15682f905ee 0x14dc21984b7174d 0x25ca29bc6290cc2)) (q (w 0xad417a459d8232 0xad617580b305f2 0xc1217ac6a31b09 0x17a182c833057a) (w 0xc8202fc5e70d02 0x112c54189e50a3a 0x16762ce8caa8b3f 0xbac059833f130d))) (q (q (w 0x167671d859c8b5b 0xa2d8c0f30b49 0x16c409945bf976e 0x12a408a82c315fe) (w 0x2ac45638aae8b63 0x39c07785ac8bcb 0x30ec7e384988b5b 0x33ac2aa45e98cc2)) (q (w 0x198444a455599e6 0x17ee0098f948bdf 0x87e00e8019043d 0x39dc10585bb1769) (w 0xcd45904605839e 0xe9c668843315fa 0x642fd44338c52 0x183e3ec8f6c8bf7)))) (q (q (q (w 0x16cc2458579043d 0x1f3c3ae45798b72 0x15dc5424615867e 0xc7c7cb8a848c33) (w 0x3dac26746298af6 0x32f233cc7470cef 0xa33ec6610cce 0x58c44a467f898a)) (q (w 0x1a8e2c9889e82c7 0x1c6c6968d9d1fbd 0x1e242e580028d67 0x172e39286f90e36) (w 0x14943c4834b1079 0xd044d88c5909a6 0x4042e58da10b32 0x151c39a84a90a02))) (q (q (w 0x134c29289768d8f 0x1b1c0018d2d18b2 0x4046d085990b96 0x172e25487350a02) (w 0xf0a363c37b1ab1 0x1e3c6ac8a4f0d4a 0x134c29289530d8e 0x214c69686b318b2)) (q (w 0x12a439a8da10b32 0x22521e1c5cb0f26 0x167454e83b713ba 0xd0432388971362) (w 0x214c44583c30006 0x1cd42548da10a8e 0xf0e2e58793113a 0xc44a834113b9)))))) (q (q (w 0x22741e1871b0e2e 0x151c35185cb0f26 0x19b440043c3913e 0x3a467e87a11ca2) (w 0x1d8c375874301c6 0xd046f0875f11d2 0x155441b4525855a 0x30429245cb9c52)) (w 0x222c44e85cb0006 0x1a8e07085471132 0x14943af86eb1279 0x359c5470682)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1474612),(2,8265105214854247661653),(3,67),(4,1335399),(5,1805979735667294212),(6,77681158607054433896505480),(9,119860593524869),(10,140200014692499),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,8449622214436684669076),(24,139649050722388),(25,103366240837765),(26,8032096669911247673356424845508612),(27,15100207189),(28,1080987067683577991),(30,14228693133),(31,534834831580289346901387812873),(32,73753035317191154599231637),(37,47832446869511),(40,6980034645),(41,14497013908),(43,104465886683271),(46,8301998703005358088278),(47,334876401347877432961891086872257755562028),(48,9408663730893022838934),(49,69822679785517),(55,508963937195270151),(60,31435871731116694447652880),(67,9445881502405955821775),(69,17114521807),(71,140754603090065),(72,3691421732),(74,140202833830103),(76,140203907334313),(79,1085485170088550486),(80,604181238061297184835212746886),(81,3711995429905715312417530903715910),(85,508963938873499696),(86,119989724969925424771072070),(87,14496882823),(89,1491011),(90,515036255277526834930159779856),(91,1031441974559694934),(96,508960090381541455),(97,35667148849124362691092516),(99,1153061707440439407),(101,4353859491194313760790),(103,127008962437301),(104,140202833838288),(105,57181383270408),(106,436899747094700093),(107,680108418610380838),(108,1085494519158989007),(109,1966243),(110,14161494171),(111,9445881516150522314959),(122,8523710549),(126,1031441424804364421),(130,51682885427207),(131,9408965501208134205526),(142,83021383000134),(144,118209782268051),(145,104465886920839),(146,118761685704840),(148,8275485593014081778220100504617026),(152,97926828761958441661038596),(154,140203907104820),(157,81917643251765),(158,633902378359595187675495465104),(159,77077913371533558110601384),(160,631423777459952433327488295118),(162,51682885623830),(163,633899657944387576350782062754),(164,1148541614736212181),(167,3579091732648782372897),(168,103915527094324),(169,572019281995980887),(170,125906632122420),(171,42374213577181429352227435052864430230),(172,98531217821735768159494153),(173,314473646569911890550188687407),(174,123159597981865),(177,8412602599104708403240),(179,15436669071),(181,84024698282174425864847415),(183,1182075622925584638699248678375628351238979588),(184,8560329705974398378119),(185,14647097636781151133702),(186,1085494515132055688),(187,999917328870719671),(190,89618654216292),(191,135255031472341),(199,10773348923201055662084),(200,77077839557514224964223124),(207,103366241132677),(211,810742502202318980),(212,9445881521099197178046),(213,972894630655205523),(214,1026919682631049348),(221,8187912261),(223,262460819745340580137078677510),(224,10847144907794660253702),(225,262470492369517728868474404903),(227,792729753027379335),(232,9408852910117939150934),(235,819750800968704134),(236,1035923583082487942),(237,1035927981531652230),(241,1031429330310701218),(251,62127776047145),(252,8412674664949647474820),(256,631419243840446821342454792354),(260,2576145826152495624826925770817582),(264,3911124121526621863942),(268,1148550411634647254),(269,1806001728584532012),(271,131956026753228),(272,1040434880297844881),(273,35666484901452295575085077),(274,15101255878),(276,55531042127892),(277,633898146196781233204320968790),(278,9445881510100389503144),(279,102266259734690),(281,4353900032386247565359),(282,1031429330176327828),(284,140202833797328),(287,571990141984759834),(290,34156176199688194714189870),(291,20273120512623192439384296576933969970),(295,7674764372902818226318),(296,7248388156),(305,468429892758446116),(310,9445881510652964200638),(319,47832447131655),(320,831924723608170158329017245737),(321,1416263397510075970405510189276189183468585004),(322,2576158201926111019785787237965878),(330,51682885427219),(334,102266460979345),(338,8302007727800557142149),(346,292185888093213519860820262916),(347,140202833830071),(353,1040450275608510599),(354,959366236566790277),(361,414364154623983636),(363,3837386691972967055367),(367,103366241058964),(372,7181353014),(376,122058073088168),(377,117110270763172),(378,9445881510652964102334),(382,531454996156563478),(383,131951529869444),(384,9445818456959042101453),(385,74357129229051205103542439),(386,4949502223426901240597866255253600),(387,104465886920854),(391,69826907979838),(392,67076719624269),(396,554656985552915934490483490832),(398,91816133959750),(399,1085491219751674061),(403,65289853040595266313822249),(404,65289927088805083517845558),(405,6376087612),(407,76775866442615785679896731),(408,67077793030189),(409,77075957777940727406543002),(425,174830805049398),(427,12818825270),(428,1044962119425368233),(429,12819202210),(430,140200551743650),(431,391843407506776071),(437,105015642783906),(439,9445881515600564813974),(440,727944410174865749708068012038),(443,1148555359436914863),(444,463904850171043881),(449,633902378027301564180744913030),(454,80273342496835),(455,9076622340864987152546),(456,815232903998644316),(457,19608263083720390231737777557818490884),(458,454916892705333289),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(466,534854476256143907571915726889),(469,69825968316486),(470,6778691661),(471,11953940565911115702276),(473,594278926599042281220294910100),(474,71335183677961896652873934),(476,8560320675133361823906),(477,125358017388676),(478,125358554259588),(481,534855084593158214487971913768),(487,262474421489161483201370275844),(488,1148539965200064680),(491,609136323133350497794323972231),(493,4501537032623068979219),(494,126457663250566),(495,5192905997880423025468356443832482),(496,8523710517),(497,118759403888773),(502,963886880570130482),(508,1108001519562055830),(511,15053020595190753755202),(512,15436791927),(513,923326993851793540),(515,131948576833633),(516,932334193106534532),(518,69826371084375),(519,986377388634980484),(520,7248248891),(521,77379554463061319026835619),(523,572010485298946114),(524,57180846399558),(526,117661971955765),(529,1035951623716372582),(530,1144038014773264510),(534,1080995317242536077),(536,1008924524165496928),(537,99513386442837),(538,8302016735550037934284),(539,1148550411634589886),(540,72544293816364385661157509),(544,8523489359),(545,9371959417022582718524),(548,38387453479846891496267846),(551,1153054008510218409),(552,69826572378191),(554,336238195449826643874391398161042894061736),(555,8560329704324594188454),(556,77380661308245835498774718),(559,15905841205),(560,972878134759268465),(561,21103766325432245228084983512726577172),(562,1035917534291869828),(563,14429904948),(567,1108002618603749428),(570,468430991934283783),(576,2271892347914856037619194541916176),(579,9445881516150924697762),(582,20273019115432268041168146584536784942),(583,1148555360108077278),(584,77077876324901582950940804),(585,53332018872397),(587,131956429430928),(588,508963939275997220),(595,14757823148216879308818),(601,531458295094239254),(604,4686022498755535159343),(609,9408947481311798935702),(610,118761551528117),(611,69822545502228),(614,9408924972111030304974),(616,990910679573102740),(620,531458844581601302),(627,51682885550102),(630,906210496653208166023113195598),(632,96765546840156),(634,9408911456361728368806),(635,9408884439714182652111),(636,1085447233312899164),(637,5172618633494152180603390147264674),(638,38387896309800398572085316),(639,999917878962077846),(642,1112492474335928453),(650,103366241058949),(651,2576145827059780384436795417837623),(652,1085491217536819362),(655,69825498677327),(656,3837161482853600772104),(657,38387305905878357156151340),(658,262471096832436540633604595752),(659,531478088451285014),(661,999917878961668231),(663,8523368657784918950023),(665,628947897750361596845895565510),(667,508962288934879285),(670,7932924190700258492468),(674,6510190624),(682,1080982669972635793),(683,15034196180),(685,972894630654484501),(686,1153045214162247885),(698,6936790985376531185749),(700,633902377990565719615758516369),(701,1153045214363582677),(710,8818336396986193051784),(715,1008889338652557408),(718,72544072572557683257000068),(719,11145198977482237719080861914699655123074667626540),(722,80273342496881),(726,262468980252917933260457435157),(728,1040450275608535153),(735,56823350899569048402034740),(737,15436906723),(739,4353900023590960005127),(740,36876591420795475506642981),(741,72543518985561494472368168),(742,118761551216787),(743,604184865318429912084599324680),(745,463901001410486289),(746,10939777129),(747,140203907260578),(748,1108003718115508390),(751,1062977070777794724),(754,1153061704487420049),(756,65289853238760249941073980),(758,15905841244),(759,1026913081601400872),(764,302091525060802150676136673326),(765,981900731069595794),(767,1013431426489106595),(769,5071206587893929989214439466221718),(770,4706091021331335800389771000062020),(773,125906229469331),(775,2150183033198864486649485104529412),(778,67073766473773),(779,2555860939762476901350322098241602),(780,68010305569566948811145256),(783,4685981958111276490793),(788,77380144799408472894799912),(789,8275500448898905409603325349347372),(795,604187283169807904525403889681),(802,127005875388591),(803,34155954847759911646306344),(806,140750106206370),(811,1008923978503471240),(812,36876591429803774273183794),(813,47834259185671),(814,1153023770732339362),(821,8032148673972105493696688343695401),(824,13429734148748914294828),(827,604183958291987807583545737422),(828,40546099100378082461636142279425327144),(829,131957302001836),(830,97927160843895161135693894),(831,118761551527988),(840,8560329707622524969126),(841,13503521126143398363182),(842,9408924972660920434886),(843,13503584176538181550126),(845,959380530956247174),(847,73753330465034204296323089),(849,594276507049784627689725165589),(853,1080995317645164718),(854,1144046262788145326),(856,8892393620049025999012),(857,262474421747415894734672404520),(859,97927160843884165482463281),(876,127008694264018),(882,110621398472192531379150926),(883,9002984002601855197205),(896,50583239622676),(910,14966317166),(931,8302030245798761267240),(935,860288146155643045),(936,990910679572619397),(937,67625804152854),(938,123709488218274),(944,531478637602889783),(947,1416251145350842234205020179713939033307627524),(948,82472499339317),(950,696373),(954,954863736451006548),(955,4990044759106894469259077324824638),(957,636378258290582980741996101810),(961,1080995317175402687),(965,1153061708313116862),(966,963883583311110295),(973,1751936540138848260),(974,12617965744),(975,1769950938648330244),(976,1787965337157812228),(978,1751958533056086060),(979,1823994134176776196),(980,3318039),(981,1842008532686258180),(982,123155436830816),(983,9076622338665963864214),(985,9003096605238333579460),(986,3252503),(988,1143996227424780340),(990,18777495591306578706251749383349805062),(991,1080992019177562280),(992,3219749),(996,40546241087151246336802813209816236200),(998,3252519),(1000,5704925189),(1001,1769972931565568044),(1002,279807395243378250361749012486),(1003,1783483730447679532),(1004,14352044320389790793794),(1005,1819512527466643500),(1006,1842030525603495980),(1009,14499618272979467206722),(1010,14942340130748496445506),(1011,53332018831392),(1013,17047404663),(1015,1107986125593870486),(1017,3252549),(1018,3318085),(1020,3252551),(1021,47832917008403),(1022,14942268070955837972498),(1023,14647120165776485146642),(1024,14610298737421724516418),(1025,218259904036963),(1026,224307217989731),(1028,216060880781411),(1029,1112515566226948150),(1030,3187055),(1032,71939646596776409890603142),(1034,80273342496875),(1035,756685010740740136),(1036,1026900988382969956),(1037,954843394345042004),(1041,1143994578694602878),(1043,9933299847),(1044,963850593599782998),(1047,819735405523927094),(1048,1035908187637710950),(1049,1008886589873487968),(1050,1044962119425319062),(1061,2576143350272859834476988276908076),(1064,4501537032623337676850),(1066,12282134664),(1068,544758907138607916221928480809),(1070,5963320608758734217031109208096808),(1072,7583998029),(1074,17181425725),(1076,8781695141208258961583),(1080,468400752277233669),(1082,56631627399206),(1084,30240126844950),(1085,160632054682313879948590771059100867739692),(1086,8523472967),(1087,34088551882790),(1088,8449455562004655816817),(1089,1148550411634647206),(1094,140754602934455),(1101,508966138500735047),(1106,69218973125751839574630450),(1113,5534689812035542523940),(1116,1108005919353659542),(1124,3136266277794537988117),(1128,3837377668281373466665),(1130,73752887527039391577047177),(1132,887309742778802308),(1133,4353900032386247680047),(1134,572022030171037743),(1135,8560320674033044865186),(1137,51682885648454),(1138,4021858607171692167176),(1139,77380144857964065217847501),(1140,32989040254996),(1143,140753663148201),(1144,9408663734191759048854),(1157,21103644531929143198848045331077283846),(1163,67076719550524),(1176,1148550411634647238),(1178,347128892705994133106923329066187260969094),(1180,7248551996),(1181,4353868498393568501830),(1183,51682885672982),(1184,59379802611780),(1185,9408852890874270728340),(1186,463918594536169494),(1188,56631157776406),(1189,1416241616446957777358985134688689933623803908),(1190,4686004481607777165378),(1191,1071984270166614182),(1193,9002997515050206584980),(1195,51682885394454),(1196,345767763502046089677965924044283152089256),(1197,9408839395470833500310),(1198,140202229817554),(1199,8523579452),(1200,116558367064148),(1201,69826572492892),(1202,4353927054535982620742),(1203,1013430876733325493),(1204,262472306053458114634320543810),(1205,140198068535438),(1206,977373484559269928),(1207,1148541614937571544),(1208,140202833838296),(1209,131951194325124),(1210,508967237945262128),(1212,140200014823574),(1213,77379738971042150021243079),(1214,140754602959031),(1215,140200014921878),(1216,14429905074),(1217,69826908110942),(1218,30240126828564),(1220,574473998380395573308752715798),(1221,17181958320),(1222,75566940564456010818404530),(1223,1035953273654026336),(1224,8523726910),(1225,135802303979668),(1226,102266461036706),(1227,30240126607365),(1228,140753663131817),(1229,756686656652083240),(1230,1080945831702069300),(1231,262470492037476332793191841836),(1232,8523210791),(1233,117110606307475),(1234,1026939476591943827),(1235,1148522370866495638),(1238,77380661402831321063293072),(1239,17614218290707897049534109230584750124),(1240,959359089606967336),(1242,855784546259771542),(1243,1148522920622260386),(1244,2576128492272046993798201285656620),(1245,135252212596886),(1246,1085495064887853192),(1247,1040457422299537541),(1248,468430992873914404),(1249,123615100264526885496700934),(1250,140750106345637),(1251,572022030372397118),(1252,58830784634918),(1253,1153045214161248337),(1254,1153061707440652496),(1255,9445746394416664862917),(1256,1044934630963486856),(1257,10134519894),(1258,968374537346662550),(1259,14429905059),(1260,14832058421),(1261,8188076085),(1263,609136020865042665324292497545),(1264,12617900199),(1265,3557179428),(1266,2271904730338006202848682145497134),(1267,38387490418379831751663660),(1268,32039670540121858879045636),(1269,126457864577158),(1270,73753330478608783041462468),(1271,7584096350),(1272,9002970490152766119957),(1273,9408947493956987838614),(1275,32989040255012),(1276,11990861078954968186946),(1278,140202833731759),(1279,572010484829143110),(1280,7248453692),(1281,531458844581601318),(1282,15570641059),(1283,100615448461398),(1284,1098977826827509929),(1286,3837377660034230853670),(1289,572010484829167686),(1290,8523710556),(1292,8117540287063797563573),(1293,3959857188),(1294,17114603696),(1295,140750240481341),(1296,1080989267109191734),(1297,62128917282848),(1298,1153061707440677047),(1299,1148555905367113890),(1300,55531511914578),(1308,1098981675453816996),(1309,1040433780048076967),(1310,9371918885171397427326),(1312,508960088904769544),(1313,69825297080375),(1314,9076649365212134449314),(1315,508963939007643716),(1316,69826370822199),(1317,59379802611732),(1319,103915996954786),(1320,6174695484),(1321,50583239688252),(1322,7248552027),(1323,14496628757),(1324,32038969437732522441342982),(1325,55531042029576),(1326,53332018872340),(1327,12752126013),(1329,9408965512754617868478),(1330,123709756711093),(1332,8560320698775009263749),(1335,454914143926263849),(1336,50581561843732),(1337,8449599696438547349637),(1338,9003002017000365522965),(1340,53332153114644),(1343,1031424932129874068),(1344,46733271146546),(1345,33854018585804027250196524),(1346,981897982156013608),(1347,1035946126090887302),(1348,14832058476),(1349,10067542025),(1350,62128917299285),(1351,118211795779765),(1352,42374213577169033840686215347518963760),(1353,554007631661555782),(1354,117110136520868),(1355,508963939276259364),(1356,62129185398829),(1357,9445818456959444779153),(1358,9002984003701568995476),(1359,123709353427077),(1360,8187977781),(1361,495452588557656105),(1362,972894629648212101),(1363,5839167541),(1364,9445818464106941358256),(1365,4353927054535982473286),(1366,4058752127208035762198),(1367,1153025970359517329),(1369,132506252124322),(1371,572024230469492830),(1372,5704925204),(1374,33249297426088228964261943),(1375,8523409190731657134287),(1376,4538430527368699109414),(1377,972895730301067411),(1378,468429892288282644),(1380,140204511772897),(1381,4353927054535982620710),(1382,9003038032051945513128),(1383,69822218338743175975985174),(1384,138000857333908),(1385,116010624778388),(1386,314470321470415540720478142508),(1387,824228557710172247),(1388,18777495598732707489532599266479063046),(1389,123709487759495),(1391,140202833797267),(1392,495453140528324630),(1393,1153045214162190431),(1394,140753663131810),(1397,9445818456959042117839),(1398,74357424264358147099336872),(1399,8523522101),(1400,572019282062991408),(1401,4353900032388126728239),(1402,1008923424519667808),(1403,463901001410486280),(1406,508963939276062756),(1407,14496743557),(1408,40878649520431437027892218338399928488),(1409,508963937061052424),(1410,3910993502292410744876),(1411,140749636386961),(1412,132503634845858),(1413,1153054008375959714),(1414,631424986976139899957829845014),(1415,1148550411634614491),(1416,56631627538470),(1417,172883050658922936315089959724831226650668),(1418,815244450481340432),(1419,4353900032387388325910),(1420,8560320691076750287017),(1422,8523595838),(1423,140200014921894),(1425,4353900032387858489382),(1426,8855473099851636269140),(1427,56630687973398),(1428,1035944471051419708),(1429,9076843046387410083975),(1432,69826572509278),(1433,609139043474784617235405987911),(1434,124807187701924),(1435,124806717800596),(1436,56631157776466),(1439,8892371100950437871782),(1441,572022030372364335),(1442,62129655119889),(1443,131956697014313),(1446,4353927054535982506022),(1447,1031423832416747653),(1448,1108016912255041711),(1449,2292169807874044564838937711296556),(1451,572019282197389378),(1452,1040435979809628310),(1453,12684615765),(1456,5704744980),(1458,122058073038998),(1459,99515802632276),(1460,7859258839086304477311),(1461,140200014946454),(1463,8855391997672062066729),(1464,140749300924578),(1465,14832099436),(1466,633902378396380561943999946914),(1467,12685050031),(1468,77380661402830222021550246),(1469,2150098843603716459575852614696964),(1472,12282282134),(1474,17114259637),(1475,9261364533069014925476),(1476,1153061707239112815),(1478,74357830281905344559308966),(1479,60480052568102),(1481,125356540239926),(1482,125358553505876),(1486,824251100920053800),(1490,160630890796419660827364190261152728629252),(1492,454896551270432809),(1493,40545916528959928835857149559910826054),(1494,508962287257034793),(1495,1098981675319574661),(1497,508963939007627272),(1500,9076766473646993752159),(1502,752191854459879465),(1506,69826371133527),(1507,5192928283521803164900275335512086),(1508,32039965665507936691077124),(1510,1148541612185690274),(1512,1153024870847832212),(1515,5704704053),(1516,1026918033095172228),(1517,13221798029),(1518,3837386691973973729321),(1519,69822679752751),(1524,62129588469840),(1527,9076838540038198648975),(1528,876604),(1529,17181368496),(1530,8412670130559130435644),(1532,486445941139447844),(1533,4649056922774018572332),(1535,876636),(1536,141304357847136),(1537,6174507067),(1538,753723),(1539,9408965508355497582782),(1540,572024230804594735),(1542,140203907317905),(1543,33853833920188962826453008),(1544,4501537032622733451283),(1545,1098981675453816980),(1546,1026879545892315177),(1547,30239858483222),(1549,6174449700),(1550,6174416941),(1552,4353900032388126400519),(1553,4353900032388327940143),(1555,4353900032388126990415),(1557,3837377684772437008389),(1558,860252403705200678),(1561,69826908086366),(1563,382836208453361669),(1564,57181383041069),(1567,108312969494662),(1568,3837377682025805750308),(1569,36876591371251481760382997),(1570,10847144930335655264275),(1573,968378385771700374),(1574,9076870068535266394247),(1576,972895723387936791),(1578,9482770491349847646370),(1579,572022031244574779),(1580,73752740119740881854677140),(1582,2271899778577775274351287710793772),(1583,2271899778577775274351287710793789),(1585,6174761020),(1587,981902380337037398),(1588,9076798001594171441302),(1590,6107603012),(1591,1148550411634221218),(1592,3837386668332527419400),(1594,999917878961684551),(1595,7584055341),(1596,66498779337639292866560134),(1600,122408425186410819356295234),(1602,1004420928631717972),(1604,1013430327178862800),(1605,7423673909982550660257605573017646),(1607,9076798001593164652694),(1608,531484135765237830),(1610,123314344747336098625716290),(1612,62129185759317),(1613,1153038064986783760),(1616,7822306793146197016708),(1619,743151116342337553),(1622,1153049059701104804),(1623,126459139391593),(1624,57181383442509),(1625,9999671349),(1626,4353895506245625200687),(1628,4353900032388126859332),(1629,468400752277356561),(1630,97926828761958442332684358),(1631,9076798003793396162695),(1633,10134519862),(1634,15905554492),(1635,1148538315999994054),(1636,69825498636350),(1637,128108541542441),(1638,92369111253032),(1639,53332421533776),(1641,118761685704852),(1642,119859452272786),(1646,135255031472338),(1647,1044961020786016365),(1648,7248511027),(1650,131956697530473),(1652,62128917299232),(1653,118759403692165),(1654,972895729294057607),(1655,6198763614035793461288),(1657,14496702599),(1658,531486885349703759),(1659,8855513613009849483408),(1663,15436415081),(1664,423386197419933718),(1665,508963388580823108),(1666,14496727175),(1667,17114734768),(1668,51682885648406),(1669,14429618312),(1671,311996557122578954278853246998),(1672,17047142519),(1674,117110606307506),(1675,12684615772),(1678,16107503721),(1679,12684615777),(1680,62128917299292),(1681,9003074085041173471396),(1682,99512581062741),(1683,82473305383045),(1684,69825297309758),(1685,11342610567),(1687,21103888019888355279766656068941586452),(1689,508966138500882480),(1690,508963935651946513),(1691,10810269458237556883522),(1693,855787295776981137),(1696,55531511914516),(1697,52232909922324),(1700,1153061708313141438),(1701,118760477474949),(1702,508960090381574231),(1703,463926292661051433),(1704,34088551882774),(1707,463926290647785513),(1709,172882219992872284104305339103785099771908),(1710,4501537032622733451317),(1711,103365905580194),(1712,9445881516150320775343),(1713,77078245444448234050519202),(1717,69826572509246),(1718,3691421716),(1719,1144046262788145329),(1720,135252682399907),(1721,1013431976714756304),(1723,1031427680908943508),(1724,9445881521099398504670),(1725,17114521813),(1726,1013431976714764369),(1727,9445818464655153545404),(1728,1040435979809603750),(1731,9445881516150522241214),(1734,1031423831812767891),(1736,9999917138),(1738,17114734761),(1740,9076770979996205965462),(1741,92918800089233),(1742,9002984002601856114836),(1745,999917878962151559),(1748,1085491220020134096),(1749,454892702778163205),(1750,118209647952019),(1751,4353895502397200211990),(1754,71939646596776409689276550),(1755,531458295094239270),(1756,1153061706366836926),(1757,2576128490155799620174094440783916),(1758,797212457570738214),(1759,50581561843748),(1761,15089819494550180372486),(1762,53332018757692),(1764,16108011625),(1765,1153061705090981983),(1766,20272877106370138091793196425368715270),(1769,8523620405),(1770,67076383744045),(1771,1008923978503471252),(1772,35667370430758769427669039),(1775,252559716987521837668862312452),(1776,50581092057133),(1777,131957436235919),(1779,508963937866604583),(1780,495453140528414807),(1781,9261373532570748764310),(1782,118210252169382),(1784,125906363785349),(1785,127008694263970),(1786,54432000286740),(1788,1008899235062554720),(1789,16107995241),(1791,140200014921863),(1792,1144039660952993897),(1793,140200014946439),(1795,1013430876934627473),(1797,118758598410373),(1799,311992929976338370547801489474),(1800,990909030104334517),(1802,47832447107091),(1805,29140078370836),(1806,118761685688467),(1807,123709353525384),(1809,1062977070777933987),(1811,53332488618001),(1812,794641),(1813,139647641436257),(1814,139647641198652),(1815,8264965586775809491040),(1816,9408884439712303276198),(1817,84024698282161779601981458),(1818,14362787959),(1819,972894629648474259),(1820,999917878961578119),(1824,963869836059918422),(1825,2576128491667288936085707345477676),(1828,8781695141205171814550),(1829,17181311141),(1832,2028404386586195586886435954900998),(1834,1008926177124515936),(1835,262470492037476332790507159556),(1837,463926292795285545),(1839,999917878961954963),(1840,454892702778335252),(1841,468422194566078471),(1842,17047535735),(1843,1153045214430683344),(1844,118211661512887),(1847,38387896309805347112812623),(1848,963870935705747542),(1850,69824827506767),(1851,8560329705974398263431),(1853,4058752127206894788649),(1854,5704745013),(1856,1153061704487477410),(1860,262473513614020486333089488900),(1861,7248502869),(1862,14647106643980540108804),(1863,123709353525383),(1864,122060287959238),(1866,279808000370424893023302664236),(1867,9408915964910768808070),(1868,135802303979684),(1869,1153061704957239458),(1871,126457663250599),(1872,963850594338021462),(1873,131956831748201),(1874,8523710524),(1876,4169432579004298559535),(1877,631424986976148929156377723030),(1879,572019281593335895),(1880,71335183677954199131553924),(1882,118757323317383),(1885,9003074083391570214949),(1886,743151120033816644),(1887,99512581103701),(1888,963863238788849750),(1889,572024229798355023),(1890,247613398103503846055725809668),(1891,277331515939669825596911108140),(1892,160630891567252740476532354771047632150532),(1893,3837206520499544596488),(1894,13429734148748914237484),(1895,7248535643),(1896,7248240693),(1897,4686004449718382747689),(1898,2150158270771006118243477641109550),(1899,72846304058985436283216034),(1900,508967238012370989),(1901,14647106646730057334788),(1903,549501284328996941),(1904,57180980633668),(1906,11510685883733480587984882333470128861420972032006),(1907,1031427681043259561),(1909,139648111247486),(1910,262471398990104467996261335084),(1911,4649056922774018555943),(1914,127555161366691),(1915,4649056922774018629678),(1916,797194311400980488),(1918,1076464776828543126),(1919,1026943871617933408),(1924,6912925781),(1925,628947897750361596845895303334),(1927,6778708053),(1928,5839167529),(1930,279807698175818433819364941838),(1931,9003096605238333579428),(1933,14497013896),(1934,35666780058375669231558660),(1935,29140413947945),(1936,468400752277372935),(1937,8523726942),(1938,468430992404308006),(1939,311994441502579288907440308268),(1940,1035951070872674400),(1942,1144040760464621673),(1943,116562259910788),(1944,124807321936022),(1945,15436906601),(1947,125359358812256),(1956,1153054008510218415),(1957,135252212474006),(1960,127005875339414),(1961,999912929481638033),(1962,508967238281003085),(1965,32988905766931),(1967,32989308690452),(1972,62129789829200),(1973,1031444175731146949),(1975,17614035657403322253988199937570127876),(1977,454896551404675113),(1978,9482639883112631419022),(1979,73753182891143741054197893),(1980,55528894382085),(1981,17114259622),(1983,116011228913830),(1986,463922444504588329),(1988,8781505959783715422247),(1991,495453140528382039),(1992,1008885487810977801),(1993,103913848479794),(1996,122106193731488467680346156),(1998,1499302),(2002,82473305383047),(2003,139645896450142),(2006,73753330496623179537383588),(2008,77078245453455432767897702),(2011,126456051867702),(2012,139653412798569),(2013,1013431976714739920),(2016,74357719601440902302318798),(2017,69519913110395467901190280),(2018,1080995317645107374),(2019,65289853238753650522161189),(2020,508967237810782249),(2021,609138438975003871658447847592),(2025,1026938374059794518),(2027,14497276040),(2028,788222854663798920),(2030,2292182176090692842454464659079174),(2035,140753663148205),(2036,4538408008819061309486),(2037,34156176231213392105799726),(2039,69825901322327),(2047,12147531861),(2049,14295670947),(2050,2150170653798176453410861072367660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68444a8caf1381 0x293c17383330302 0x254c1cf86b30006 0x1c143838c5909aa) (w 0x35e46b08789112e 0x226444586a30f26 0xb9e070859910a6 0xb9c385874b18b1)) (q (w 0xb9e1b4859901c2 0xc4cd85d70b95 0x12d442982e71ada 0x1e4c3518d6c85cf) (w 0x1be438d87890006 0xb9e1b482e70dee 0x14943af843f1525 0x1552199c7250682))) (q (q (w 0xccc001899b0bae 0x168c2d0816d106e 0xf0c44882e70abe 0x226444584b50a8e) (w 0x3472173c89f10a6 0x1db41e1c0030bae 0x4ca2e5c85300a2 0x16741ee46a3822a)) (q (w 0x2bfc27f8e390116 0x214c08a85931fae 0x214c3b680030bae 0xb9c44785cb1122) (w 0x164c28842e7913e 0x14422e5c4b50b32 0x2a42363c4b50b32 0xe0469d827b0e9a)))) (q (q (q (w 0x38a441b8097149e 0x34740b4889d08f2 0x1db400181150bae 0x172c2a0885306d2) (w 0x4d22e5c6c70e6a 0x214c44c888b0d66 0x1ace637898a8baf 0x214c3c985d7112e)) (q (w 0x1cfc1bb45d79122 0x220419a8a4f0ebe 0x20dc03c8827112e 0x347444a8e2908f2) (w 0x1494001899b0722 0x22744f7855f0aca 0x222c44885470bae 0x142c2e588531132))) (q (q (w 0x227c17385cb111e 0x172e60b8ea885cf 0xf46444859307a1 0x223c3b18a690bdd) (w 0xd041608249102e 0x8840ea85fd0eda 0x25fc4bc8f310f5e 0x44c5b28eab0006)) (q (w 0x214c0b6883705e2 0x1e243c9889d0f1e 0x223a110c73706c6 0x88451145d78eda) (w 0x1cdc3c48793113a 0x2ebc001422186c6 0x2e7419a83410bdf 0x1c3439f897f0ebe))))) (q (q (q (q (w 0x3c72110c2210df2 0x1d7c16786eb01d2 0xc4bf83410556 0x8842af8b850226) (w 0x224439185471112 0x16547a9422187a2 0x1be438584d487a3 0x227c17382208b2b)) (q (w 0x88411c88928443 0x16ec4f642e7913e 0x19243308de9112a 0x347417a86bd112e) (w 0x154c3a384c90996 0x223c35785b70b6a 0x161c44f44c9806e 0x2d4a265c2211126))) (q (q (w 0x132444b827b143e 0x347463b8c0505ea 0x1e2c29887470d02 0x1e5444584cb0b6a) (w 0xdc44786af113e 0x88444982e71122 0x2a12173c89f06d2 0x16ac2148087012a)) (q (w 0xdc44882e70f2a 0x25644f82211126 0x15fc04a850d0b65 0x224c3ca80371122) (w 0x25b204ac89f0442 0x132604a82f58442 0xda46dc874712e1 0xb9c11088930f2a)))) (q (q (q (w 0x227c04a888f0992 0x18a425a82f4812b 0x227c11088930f2a 0x331a173c095113a) (w 0x2a145878cbf13d6 0x143411c8aeb0912 0xdc448857f0e6a 0x224c3ca82e7111e)) (q (w 0x25444e889f0442 0x8864a68894812b 0x225417ac66107c1 0x15b41a782088993) (w 0x3c8c4c88a491dbe 0x2242206c741081a 0x2852265c88f00a2 0x14fc1d5891718be))) (q (q (w 0x16ae2b485630e82 0x166c3f1882509d9 0x142c351459b88d6 0x43c67745fd9362) (w 0x1b1e09981391a0a 0x50620585890281 0x185215ec2bd0005 0x1be45c3440b8de6)) (q (w 0x143c08b8eb48d9b 0xa9236bc8891362 0x1afa152c50f01f2 0x23da36dc68b1812) (w 0x18f458c4703929a 0x6ec23983f28e93 0x91c06484ea8377 0xfa43d088db0f7a)))))) (q (q (q (q (q (w 0x19ac76f8fc907ce 0x1a2c60484b90db6 0x11443a08639042e 0x1c03a80710e3e) (w 0x157c7dd89148193 0x2fa47d3840708d2 0x85e357863911f6 0x14c410b854f0411)) (q (w 0x1d940648245142a 0x326003871f08a2 0x86c74687e906a1 0x13a41f381f70fae) (w 0x15ac4718d2911ba 0x1c7c06483fd0946 0xa064c00700ea 0x82619a84c50682))) (q (q (w 0x82210bc50f0ebe 0x21a1a8c32b0a1e 0xa043c2390f2a 0xb8400141938326) (w 0xb96172800285c3 0xa171c2e30005 0xd1c0014345868a 0x3ee07d8002868f)) (q (w 0x3fa16fc2df0005 0x3c400140ff858e 0x3de07b800281e3 0xa1fec71b0005) (w 0xb7400144c58e32 0x6660cc800285bb 0xd2215cc2b90005 0xb640014349858e)))) (q (q (q (w 0xaee15d800285b3 0xa0cdc19b0005 0x69400141a18342 0x69e16381a6834b) (w 0xa0d6c2c70359 0x274400142db85b6 0x141628280028ad7 0xa335cb6b0005)) (q (w 0x2a3c00140338066 0x1c6e5a780028e33 0xa3b8caaf0005 0x2cdc0014779966a) (w 0x1e8e1638b768f03 0xa3d8cacd0005 0x235400147bb9b1a 0x1f0e62580028f7b))) (q (q (w 0xa3e2ca390005 0x269400147cf9826 0x204e64d80028fdb 0xa40bcb070005) (w 0x35dc001482b98f2 0x20e65e88002906f 0xa41ec9670005 0x2d9c001483f9b5a)) (q (w 0x217e5b4800290af 0xa431ca950005 0x182c001486d94fe 0x5760ae80028c17) (w 0xa439ce1d0005 0x3494001488799d6 0x228e71b80029143 0xa453ce990005))))) (q (q (q (q (w 0x37c400141f983f2 0x22ae75f80029153 0xa456c9430005 0x2d6400143918722) (w 0x6460c88002915f 0xa178c2f10005 0x2914001422d845a 0x22d677380029163)) (q (w 0xa45bcbcd0005 0x146400148bb9d02 0x235658a80028a33 0xa46ec9930005) (w 0x282400148e19a2a 0x23b67e1800291d7 0xa47ecab30005 0x28640014921a006))) (q (q (w 0x24f670880029253 0xa0d5c1ab0005 0x380c00149439346 0x78e0f18002928f) (w 0x1f221acc3590005 0xb1c1f647c9858e 0x2206440800287db 0xa07ec0fd0005)) (q (w 0x299400140cf819e 0xf8e1f1800292a3 0xa4a9c9d50005 0x2b4400148df91be) (w 0x259e569800292ab 0xa28ac5150005 0x3ffc001496d954a 0xbce179800292ef)))) (q (q (q (w 0xa1d9c3b30005 0x14001405d80ba 0xee61dc8002800b 0xa05bc0b70005) (w 0x27c00149879c82 0x360068002813f 0xa11ac2350005 0xb14001419f833e)) (q (w 0x2860508002858b 0xa163c2c708a9 0xc1400144558aea 0x15d62f28002860b) (w 0xa2aac5550005 0x1d2400144338866 0x50628681408007 0x177c262818113c5))) (q (q (w 0xa1c0f745e58bb6 0x4fc48347498c6a 0x264e13e8f20827f 0x10cc4828b5b106d) (w 0x27c212890d00ba 0x20de479886b116e 0xfb24cdcd430505 0x20de45f8837055a)) (q (w 0xdbe080858706dd 0x23ca4d1c44b12d1 0x21ac57249a58a9a 0x1e5c4d2875f066a) (w 0x22ca4d4c741121a 0x220413d81810222 0xcd402e838105be 0x241441b88910c6a))))))) (q (q (q (q (q (q (w 0x1d7c1a589a912c6 0xbea02ec741134a 0xab42d681730092 0x1284038890a8093) (w 0x1d7c02484bd130a 0x21f41f840498e82 0x12f458988b38882 0x16b40f549ab8596)) (q (w 0x17402489ab130a 0x24241a7834d0fae 0x1d7c11e88bf11a6 0x20dc44886350e82) (w 0x269450a89a90cce 0x266a024c8f31c6a 0x1d0450183390b5a 0xb8a02ec30f047a))) (q (q (w 0x350c37a80e10556 0x1f741418805093e 0xcd43a088d31212 0x2414262830f047a) (w 0x2fc4f48d5a9337 0x6d43ea868910e2 0x266c25983171b6e 0x35ac35a868900ba)) (q (w 0x1243b9830f0972 0x26a431a89630cce 0x1d044d2875f142a 0x38d445f88d31212) (w 0x12641b889111e6 0x17042f181a106dd 0x1763ca84c51106 0xe7c02e83a71209)))) (q (q (q (w 0x197c024842511e6 0x12840758b7a80bb 0x242402e84bb0982 0x8f460288f311a6) (w 0x22fc0db8907035e 0x12f202ec8371122 0x38d402e85ad02d6 0x6c43ed87a911e6)) (q (w 0x242445f88371122 0x1f4202ecc05047a 0x17417c82b50de6 0x23cc71a88bf1212) (w 0x17611e88371122 0x1bcc25e80e11159 0x21ac02e8a0305ee 0x10944798e35117e))) (q (q (w 0x41a02ec3350092 0x338439f82f7036e 0x38d445f805d0eb6 0x12421288371122) (w 0x2d8202ec8f30a9a 0x21ac456810781c2 0x5ae024842511e6 0x6dc13581a9120d)) (q (w 0x1bb439f82f70712 0x5441b3854d0ebe 0x38d445f886b02d6 0x1e5441b889111e6) (w 0x5ae02e8049084a 0x1d143b084b70ebd 0x6d43d58b7b100a 0x3bc0738f1f1ee6))))) (q (q (q (q (w 0xab4501837911d2 0x234c484805d02d6 0x22444798e35117e 0x6440d4405d906e) (w 0x12f40db80e1120e 0x1bb439f86eb05f6 0x22fc43589a50ebe 0x20dc44888f31c6a)) (q (w 0xd2c02484250f2a 0x2014621416b80ba 0x6dc3a28dc30ebe 0x3dcc17d8b7b036a) (w 0x23a407780e71e3e 0x234c484816b055a 0x22444798e35117e 0x10943ca8865106e))) (q (q (w 0x39e02e834b0092 0x12421287950709 0x1ef2077c05d0696 0x1bdc38386350d3e) (w 0x210c09e890d025e 0x2ae43b8813501c2 0x15343af873f0dd6 0x23cc43580ef066a)) (q (w 0x10943ca88371122 0x40402e834b0092 0x36f409740ef81ce 0xf143d3416b8712) (w 0x3fa435c87db07e2 0x6463af87630e8a 0x39c17783ed01dd 0x177a02ec8bf00ba)))) (q (q (q (w 0xfc437d81af1666 0xe7c0c0865f0d7e 0x2d1423e869f03da 0xa1c03b8b030e92) (w 0x39e0ee86330d5e 0x1d047458e6f0919 0x224413d8bbc81df 0xe041838ea305c2)) (q (w 0x78c06784c5116a 0x2d940a882b910d6 0x2cc4565855f120a 0x6bc483861b0d06) (w 0x10941b08307115e 0x1abc435866b0fd6 0x28020d4c05d083a 0x25a414242b5866a))) (q (q (w 0x1af43f584250d12 0x1e7437c827b1592 0x234c48485ef0a0a 0x166402e82b905d6) (w 0x189c15a8e8b075a 0xa16479841d0cc2 0xe1414287950885 0x198415a83611ce2)) (q (w 0xa1602e81a911e6 0x17bc38d8335020d 0xa144828e71098a 0x23cc20e82b90352) (w 0x1db428c410780ba 0x23cc02e8107121a 0x2634482405d90d6 0xb1c192885915da)))))) (q (q (q (q (q (w 0xa7c58486d51122 0x2c741a5838911de 0x2c2c115855f0a52 0x1544255886b0a1e) (w 0xd04752865f00ba 0x120c6338a25121e 0x257c48741078f2e 0x16e40e885310353)) (q (w 0x1e5c02e850f0456 0xc7a083c341020e 0x17448681070a1e 0x224476b8904820f) (w 0x188431c862d120e 0x1464486810710d6 0x242a083c90d10d6 0x109c2ef41d1869a))) (q (q (w 0x1162115c6730dc2 0xa162c183630f2a 0x4cc18380af0d35 0x1d442988216815f) (w 0x2bc50380f91c3e 0x243c3a0886b00ba 0xad64a68904842f 0x1a24469824507c1)) (q (w 0x38402942c78d16 0xb1c19c82af059e 0x241c067805d0a1e 0xb1e48181070d06) (w 0xa942678a0707f1 0xd2c10b821f1ed6 0xb1c2898351061e 0x143c38b80cf13b2)))) (q (q (q (w 0x1d043b286af00ba 0x1a0c483873b0e3e 0x242415a8903020e 0x240c38f810711a6) (w 0xc546048ed4842f 0x3a9473786bd1d9e 0x1c7c76f89831322 0x15441442b58e82)) (q (w 0x14c0b48aff01e6 0x157c28781131e36 0x85c4c889830696 0x14e481805d0e3e) (w 0x15e450380611359 0x90c10f8553054a 0xa141c28389144a 0x143c39b83630f2a))) (q (q (w 0x154029890e80ab 0x240c02e81070d5e 0x4ec269405390d6 0x15628784ab12a2) (w 0xedc2568d051051 0x1c5c28784d109a6 0x63c0da899280c3 0x1f941ff87c70f56)) (q (w 0x38c3a186671fd2 0x14c46f0875f0ec6 0xa410f843d00c2 0x143c46989090b8a) (w 0xac07086af00ba 0x22fc47482ad059a 0x2412030c59900a6 0x38402e850f0bd2))))) (q (q (q (q (w 0x166402988bf11d2 0x93a030c061020f 0x3dac242809b0522 0x182c0d58553010a) (w 0xb1441480a10fda 0x54470f81331a0a 0x1841fe80fb0cfe 0x18602e850f10d6)) (q (w 0x254402a8717020d 0x22fc02e80610aa2 0x149202ac59900a6 0xccc2d040618a8e) (w 0x1d7c32a80610aca 0xd0417580b30a8e 0x1d3415d871480c3 0x12a438b86768137))) (q (q (w 0x1b8c56040a18a12 0x4ee39a8c68820f 0x1e9a0d5c5931d21 0x2ce20dacb7b1e42) (w 0x3e453942178dde 0x34044c484e68487 0x1bc45ee424f8ede 0x36ec4c842c785ee)) (q (w 0x158c11e8ad505df 0x1e1218bc95f142a 0xc7e39a874b0b12 0xb92192c76d019d) (w 0x12e2199c6f70e0e 0x203c2b743518e3e 0x1cbc16343678fc6 0x2e2473d42c7836e)))) (q (q (q (w 0x24321b7c2c70696 0x60c472409f813e 0x8e4214896e8307 0x310413142398afe) (w 0x45428343ad874e 0x18e434f890c87f3 0x108621086708853 0x387a21eca070cd5)) (q (w 0x3ec305815d1d82 0xa44fe8c668887 0x116607d89510a1e 0x33d42af8377120d) (w 0x243423c8fe90b42 0x4d439f86e90ec6 0x240c2a380b70ebe 0xcd40a8825508b2))) (q (q (w 0xe0205bc8d310d6 0x1e4c7a442918522 0x210c073890c88b3 0xd74117829108b2) (w 0xb8c46e81a10576 0x1c5c43580b705be 0x2de221889101f6 0xa1c03b863503dd)) (q (w 0x24341498d5e8523 0xb7c0c0886b0522 0x209c421445981f6 0xaec414822f08b2) (w 0xb8c4a181a50342 0x3ec38b886b05be 0x240a221c4431122 0x6a42988547107a)))))))) (q (q (q (q (q (q (q (w 0x240a22cc335016e 0x20a40d485471d1e 0x116438984ad01fa 0x110c19a80b701f6) (w 0x3f64e98132816f 0x3a84221ce291085 0x6a222cc00f0272 0x11644818ac90682)) (q (w 0x16541218531016e 0x3f41db84d50e0a 0x22a450340fd8e2e 0x11663308bf88353) (w 0x188c7e9813f1219 0x83a09fc8910c6a 0x26fc4e944b78c26 0x241c3308d9b120a))) (q (q (w 0x38a432387631086 0x23cc02a89030a8e 0x54447480e101da 0x774469886b066a) (w 0x97c1308a028a0b 0x333c32c45258e4a 0x111c3f28f271fd2 0x111e33487db0cce)) (q (w 0x1e5415084431205 0x243428283850702 0x110e48783690132 0x25dc38088d514ad) (w 0x151c47985111c52 0xcd4481834902ba 0xa341c483810f2a 0xda4221821d044e)))) (q (q (q (w 0x2644868633121e 0xd52221c90f06d2 0x2902282c21b0fd2 0x14a6055844503ca) (w 0x18d413e85250d7d 0xcd44698fea8adf 0x14a40a78ce88af3 0xcd416686350af2)) (q (w 0x224423c856f055a 0x1fd41d78bb2829f 0x1d8c3ed81e50a86 0x15bc0a784110d82) (w 0x240c166818508f2 0xe241c08795066a 0x3c7c31a83691212 0x19f20a7c891055a))) (q (q (w 0xc4c3ed84470fea 0x24242148843053a 0x1c5c35788d310d6 0x9ec36086bf11e6) (w 0x1c9478f856f0c6a 0x143c4818479055a 0x23cc0a78cb301fa 0x2244487890517ae)) (q (w 0x34cc48140fd8886 0xe141c0879504f6 0x3f45d68661066a 0x224448783690c6a) (w 0x4040b540fd8886 0x23a40db80e105fa 0x31bc19a813f120e 0x1e4c1c483850526))))) (q (q (q (q (w 0xda439282eb10d6 0x3f4486413f9122 0x3f6221890f027e 0x4f64aa83330279) (w 0x15d413d8843194e 0x243431a83690712 0x4fe4358891026a 0x23cc07283551c65)) (q (w 0x24143d487e9016e 0x198437687db0436 0x1d8c3af8c77180a 0x4fc3ca89030a8e) (w 0x242419a815104aa 0x3f409a890d0e4a 0x384221890f10d6 0xb8c15d8200829f))) (q (q (w 0x220426285c100ca 0x5ac22c890482d7 0x6bc0db812f120e 0x240c0f781e700d6) (w 0x22b413d81810482 0x53c0b5c38105be 0x243431a836901c2 0x243c43580fd026a)) (q (w 0x5aa0a7c4431122 0x4d4486863506d2 0x23ca0b5c89110d6 0x1bac4828a5d016e) (w 0x151c3b1875f0cc2 0xcd409f87951206 0x21ac09a890d02d6 0x5ae19a8916827f)))) (q (q (q (w 0x2ac52587d50e01 0x1bac0b5838104f6 0x14481854114ba 0x3ec02388f300ba) (w 0x234c0a7813f130e 0x4d4486863506d2 0x2244487886b01fa 0x1ec32b40fd8886)) (q (w 0x2dc02e8dd7130e 0x274c2888886827f 0x4fe05b813f00ba 0x1d0450a8c5f0ebd) (w 0x158c2d3847f08ee 0x142a0816d0ad2 0x1648188d31212 0x2dc02e88f30b8a))) (q (q (w 0x53e07e813f1086 0x6a44d38005121d 0x171443582b903c6 0x210c05b805d11e6) (w 0x53c45f4005827e 0x61c2104005800a 0x2de1098a1b1da2 0x51a09fc76501f9)) (q (w 0x4fc45f8737090e 0x1e4c43583690132 0x4fe22783de8133 0x24320a3c3411271) (w 0x94c02240998132 0x29c20a7c1a30bc6 0x240c0b5c3410a8e 0x79623f8e268353)))))) (q (q (q (q (q (w 0x94e3c98369089d 0xbf625684ab0bf5 0xd5633a81a10bbd 0x13921efc9b70f0d) (w 0x159434283cd1556 0x10862b384168823 0x18a2221c2450569 0x113e28784478f2e)) (q (w 0x25422784171125 0x38e409b44179116 0x14242c081150bfa 0x134438b8162889f) (w 0x1e446c3416389a6 0x1e5c571841688b3 0x11de22788910906 0x22246668361015d))) (q (q (w 0x3a9429885170486 0x253444a820912be 0x226404a8477113a 0x2244391888b10a6) (w 0x35b407d40af889e 0x111c05784950dae 0x1c5c264424381c2 0x2bc3a38929099e)) (q (w 0x109c04a8447113a 0x3aec44a44778486 0x3ec104894d05aa 0x111c44e888b1132) (w 0x113c44880950e46 0x90c215842701c2 0x82623b870f0dfa 0x1bec38b864b0a65)))) (q (q (q (w 0xefc44b84d30dee 0x109c1f58d0305fa 0x1d9410484d1073e 0x2bc3a38469012a) (w 0x22442238d1d113a 0x1a0415a4209889e 0x225432586611f82 0x225c37b86fb0e2e)) (q (w 0x222c44c816309a6 0x3dac1104163913a 0x226426881630956 0x227405787471116) (w 0x224439184471a3a 0x25320b1c095089e 0x227404a888b1132 0x113c4488723088e))) (q (q (w 0x3ec22f87c88443 0x1c5c1d886790e1e 0x1d1c2028221112a 0x58c04a8209015e) (w 0x87c1048c8882c7 0x143c22380af02c6 0x13602687aa815f 0x159c4f784171139)) (q (w 0x58e0578893012a 0x3c8a104c7171a45 0x1e9464089c704c2 0x147c40e881f18ba) (w 0x88638f87590ce2 0xb9a121c5250ee5 0x2be05788931ba6 0xb9e28580fb0d45))))) (q (q (q (q (w 0x2be05781631122 0x18620b1c70b19b9 0x399c2d98aeb0912 0x132c202c7970a1a) (w 0x2cc444e85e719fe 0x8f41104417815e 0x14fc50a8311062a 0x8863a0830f122e)) (q (w 0x2cc420b842b9126 0x223c44588990e4e 0x105e04a85c5015e 0x111e4cf8eed18c5) (w 0x111a227c0af0bad 0x2a1222fcea50cd2 0x1a64587879111ce 0xdc44880d90c76))) (q (q (w 0x224223bc0af111e 0x2bc4478037080a 0x222c44c871f0856 0x1abc057888f0b8a) (w 0xc94447442b812a 0x37cc4494325815e 0x34742658853151a 0x2bc447842b113a)) (q (w 0x5a220bc417112e 0x267c24986f301ae 0xd9413788891b6e 0x222c44c825510d2) (w 0x1c7c3a08917047a 0x223c04a853f142a 0x18247e581af015e 0x36ea06bc3250b82)))) (q (q (q (w 0x35c340899101aa 0x245c11e83251112 0x1d042b18569142a 0x222c44c853f012a) (w 0x223c39c84170abe 0x11e47b440d5815e 0xad474589a281af 0x105c44588990756)) (q (w 0x227468e865f09b6 0xdda192c0af111e 0x157c192889f02c6 0x75c4498739082e) (w 0xad434580ee82c7 0x1aea077c71f0756 0xd9c225832588da 0x33c745886101de))) (q (q (w 0x226444e8d1d02c6 0x223c26d84171116 0x182462680d5015e 0x1ce42e08607077e) (w 0x3d444f40ef8cbe 0x223c32f80ef08ee 0x3be06a8893015e 0xfbc23e806b0169)) (q (w 0x9bc44e8d1d07d6 0x31340eb8b0104ca 0x2d630383bf0c12 0x3cbc05a850d1cbd) (w 0xe7c01e8043187e 0x157c07785db0bba 0x35444980af082e 0xf639c85c1189a))))))) (q (q (q (q (q (q (w 0xf405ac76d0989 0x223a01ec0af111e 0x256205ac0af016a 0x3be39c80d907a6) (w 0x176c2ee811f187d 0xf6413b865f02d2 0x34744ac86ad056a 0x17044458899113a)) (q (w 0x1a044c8834b0e72 0x3be057876501de 0x1e5c0a88d7f0b69 0x26441a580ef0d3a) (w 0x224c20b855f10a6 0x2d401e868101aa 0xf604a844f019e 0x2d603d8119025d))) (q (q (w 0xc1c3008e690a0d 0x49c39c855f06c2 0xb8a06ac03d082e 0x117c19a8ab901c2) (w 0x226415586f30566 0x218406a88891116 0x18ec44e874106a2 0x2544c8844b007a)) (q (w 0x131420b80af111e 0x202442887e281df 0xbe402781c10f96 0xab407740f585ee) (w 0x26441a8844b01ea 0x222c44c88610e82 0x22742f384170b8a 0x2bc447803d0c76)))) (q (q (q (w 0x35444480950e3e 0x357424d8cdc81df 0x226403187d71006 0xa2207ac8890e3e) (w 0x9141df8af100de 0x19a424d849f0a0e 0x49e0d28514823f 0x12c4257839b19aa)) (q (w 0x47c37a82ab065e 0x223c2e08853008e 0x59438f8765015e 0x3d426281150abe) (w 0x1f8439c834b0ed6 0x19a43eb88030fa6 0x1dbc309888b056a 0xf431d889d082e))) (q (q (w 0x3bc1a6834f1132 0x171404a80d51112 0x31b46dd40f58bce 0x1284608411f9dc2) (w 0x47c1d487a102c7 0x19a43eb880301ea 0x222c44c8861056a 0x18ec44e85e70b8a)) (q (w 0x2bc447803d0c26 0x105c3b5876f0e3e 0x2224077834d069e 0x35a07ac09501aa) (w 0x35e2b18569048a 0xd3c1a680f51126 0x35444480ef0ede 0xf431d889d012a))))) (q (q (q (q (w 0x35a01ec4171116 0x35644b86831116 0x1afc35d82370fa5 0x25a42b88473101e) (w 0x187426d888b1132 0x11a46b940d78d06 0x111a077c4170abe 0x9ec11b80f594be)) (q (w 0xd2c07786bf0d76 0x35c1fb851b0ee6 0x1874393888b1132 0x105c06a88930d06) (w 0x2bc447803d112e 0x1aec32f85e481ab 0x11b41cf86f10b76 0x192406a8ee1184e))) (q (q (w 0x18743578727082e 0x35601e88970d06 0xc5418d8a8108cd 0x223c5248c571112) (w 0x1a0c44b8727015e 0x379c08340d7912e 0x1c9c23c811f8db6 0x59644b86830c3a)) (q (w 0x3bc3418727023d 0x59444988970c3a 0x35601e80d701aa 0x35e06a84051139) (w 0x84462e814d0fcd 0x16ac50a83cb047a 0x158c2b4853f122e 0x224a077c7410c42)))) (q (q (q (w 0x226406a80ef01ae 0x1714057888f1116 0xf601e8897082e 0x1c9c6048257020d) (w 0xf601e809481ab 0xdc44985670129 0x223c01e8891082e 0x33fc579403d815e)) (q (w 0x1abc3d98ec7112e 0x35e32f85c51132 0x225a083caf310f5 0x227468e81070db2) (w 0xe7c1d0828301ae 0x130424d86ef093e 0x1d7c1a1833b1572 0x292c04a871f0e82))) (q (q (w 0x14c42e2888b1132 0x131401b8891007a 0x256057888f0eda 0x4e468281a50109) (w 0x1db419a82df0d8e 0x224404a850d01c2 0x35e057888f006e 0x197c2f181a50735)) (q (w 0x1d8c1cf870f0a56 0x15fc56f8a5312ba 0x143406b895f113e 0x1db4262809501c2) (w 0x224401e853110a6 0x256057888f006e 0x136206bc16702d1 0x3782027ca03009e)))))) (q (q (q (q (q (w 0x155c01e41078dda 0x84201ec0af012a 0x10fc52d409582e6 0x1db4450411f87e6) (w 0x223c01e88950a9a 0x18e4790403d815e 0x5360cc82de815f 0xbac05981b50fb5)) (q (w 0xd3c395824282cb 0x18dc37b80e682e7 0x120405641b583ba 0x15b422440ad9002) (w 0x2a220e0c4410d1a 0xeb446842438cbe 0x9be373875e84cb 0xfcc1f580230099))) (q (q (w 0x1361a08e508047 0x3a40a5823f02dd 0x18c0b988e913ee 0xd04156874112be) (w 0x55451d88de82df 0x31140b742778c7a 0xd3c0318f9882df 0x18f42b582768507)) (q (w 0xace29f88bc8513 0x183218aced10fb5 0x22f218dc6091d2e 0xdc45f432f8eda) (w 0xc9a1a8c8c1117a 0x3f445f43658c62 0xeb62a3839086cf 0x22fc029843d01ee)))) (q (q (q (w 0x24143b2809901fa 0xb144e943d3800a 0xfde07d81330272 0x2414313809f1fa5) (w 0x22ac482409f800a 0xf4c4874405800a 0xbdc0db89e487a7 0x147c1a585631322)) (q (w 0x604061838109e2 0xb7c45f82ab1612 0x19b43e788e10f62 0x258c50a8335121a) (w 0x21ac484800712be 0xff40028905013e 0x23cc0ae803d01f6 0x16641e9871f080a))) (q (q (w 0x143c1fb40058a8e 0x1448180530092 0x126173800587a6 0xf204fc0f70d45) (w 0x257c48d43d3841e 0x25dc073891087ef 0x1fc09a88451232 0x10e47d644058022)) (q (w 0x24441cf84c5034a 0x4409a897714a6 0x10142a6833501ee 0x4ba202c735007a) (w 0x2554138878f09e6 0x664040828d040a 0xd1c0a8835d080a 0x101639a80f70022))))) (q (q (q (q (w 0x244477f854d04c5 0xb7c0a68181034a 0x101607b8405034b 0x69220bc9771221) (w 0x101448d8b5b01ee 0x12400288f5013e 0x69428686a2834b 0x26620d2c00501ee)) (q (w 0x16cc04285311a2e 0x1e5c58e855f1536 0x2d6c1c2834b1fae 0x21cc40d89730f2e) (w 0x10dc23244058a1a 0x25cc2bf813506d2 0x208a215c50d10e6 0x1434439842b080a))) (q (q (w 0xf43dd8910880b 0xb8a215c6390c5a 0xaf420b84c516b6 0x10cc600443f81e2) (w 0x1314488843f1236 0x20fc47a883905c6 0x101441980f1057a 0x10ce0028049034a)) (q (w 0x31dc0c0819103dd 0x13143dd82e5007a 0xe445b0891101d6 0x257c48d81351232) (w 0xcd40a882550a9a 0x4bc035842b0866 0x24544378431000e 0x20cc07882bd017a)))) (q (q (q (w 0x140d2840511ea 0x188416341a58092 0xf400189108723 0x188431c862d1226) (w 0x1bec38882e2880b 0x38c43df82008857 0x15344af891b026a 0xcd41a3834502a2)) (q (w 0xe040c08ef88403 0xf431c820105be 0x4bc035807d00b2 0x6041704431802e) (w 0x14bc0f786fd0e26 0x1ac03e812d007a 0x323c17044338232 0x192c6b784c50efa))) (q (q (w 0x18341eb86110da6 0x10fe3bc83d90e72 0x3e4220bc4c5082d 0x6bc15d81ed053a) (w 0x9ec00b843f05c2 0x1dc18c443f807a 0x6040f381ef035e 0x9ec1ec803d087e)) (q (w 0xb840ff86048633 0x265448882bb074e 0x10cc20b83190006 0x10141c2838104f6) (w 0x23d41ec8431002e 0x1f47ec43198232 0x54416d81d30402 0x5c1ec84310632))))))))) (q (q (q (q (q (q (q (q (w 0x1f6a0e9c11911ea 0x3943d38c0518ee 0x4d448c8b6101d6 0x9542a6895f1236) (w 0x2454003833502a2 0xaec20b82e081cb 0x1dc0c08845053a 0x9ec0db8af703ce)) (q (w 0x14e474a42018c42 0x115435f86650cc6 0x2114488847d168a 0xa8448c831302aa) (w 0x80401e82a3132a 0x1884072838104f6 0x1f0c46081d31226 0x4640238017000e))) (q (q (w 0xdf432640e591ea 0xb841d38ebc83a7 0x8060aa82bb1222 0x157c3bf830f1235) (w 0x23b438980670a0e 0x8bc0c988eb114e 0x74c1c584170402 0xd2c08c801700fa)) (q (w 0x7aa033c5e70e4a 0x3840c084bf07ca 0x1bcc20b82e305c2 0x6dc1c882f70556) (w 0x1c941a58067007a 0xe2c364891880cf 0x7bc308827b050e 0x211403580591656)))) (q (q (q (w 0x46405a812f0856 0x2ae205ac3d90e72 0x8bc19687150936 0x2b1448885c10342) (w 0x2d407082dd05b2 0x2d639c80170302 0x4b430883d70f05 0xbdc2818507035e)) (q (w 0xb8431d82ab0e26 0xd2c08c84c50082 0x1063bc83d90e72 0xbdc4f481e1023d) (w 0x16fc37981890a96 0x24441d38229158a 0x2d416f80e10082 0x1c941a58915008e))) (q (q (w 0x39420280671226 0x3a6c6b7404191ea 0x81430883d706fa 0x73c0ba80170ef2) (w 0x47e0c08ac4816b 0x4bc48880e1016a 0x10401e807d0006 0x19c489873907b2)) (q (w 0x23d420280e50232 0x10ac09685028007 0xf6430880690e1e 0xf2020c1190e72) (w 0x19e035807d18e2 0x244405ac19b0079 0x3841df8ac50722 0x604033812f00d2))))) (q (q (q (q (w 0xbdc15582e080cf 0x71c01e81b7082e 0x99c020891300ce 0xc4f0827504e6) (w 0x3941a581190e4a 0x1f12001c8f5080a 0x4bc070811f082e 0x254c0f180591222)) (q (w 0x5c20280031182 0x69407288f50232 0xfda001c0050092 0xcd41a3835d0a9a) (w 0x1447a80e50006 0x2b6c0d280170092 0xe00281a50232 0x168427880a9109d))) (q (q (w 0x9ec03d85470b46 0x151c6a082208083 0x3dc42b88230b4a 0x1a8c7d3800701c2) (w 0x10643987250082 0x22ac2d5811518e9 0x208c2d2881b102a 0xb9c04f855f000e)) (q (w 0x21cc020855f1c72 0x1264af8e2a8083 0xcc03f83351c59 0x303c075819080cf) (w 0x5446028b6104aa 0x249426282e3066a 0xaf429f88ab183a 0x24044998885017a)))) (q (q (q (w 0x1a4a04fc0071046 0xa2c0db87df101a 0x6043b986af03d6 0xe2c16f834b0f32) (w 0x257c28f83350702 0x1d0413d8599183a 0x303a054c72517be 0x151c05440e5980a)) (q (w 0x1ac04280a5013e 0x1042858067025a 0x1c4c171409f807a 0x157c46e85070dfa) (w 0x151c4af84f1066a 0x27c03d805b1c56 0x9ec020812d0256 0x43c2588bb88083))) (q (q (w 0x29042d285a1077e 0x1bf44ad409f88f2 0xb7c170877f025a 0x1d7c19a83810716) (w 0x4040c082ab0dda 0x96460b81eb05ee 0x2a613d806b04ae 0x1ec03f809f01c9)) (q (w 0x307439a806b014a 0x30147148c0e81cb 0x3d2075cc1d17fe 0x3014420836910c2) (w 0xe7c2d084450e32 0x2ecc23c8a41050e 0x307405480e501d6 0x9ec035800717fe)))))) (q (q (q (q (q (w 0xf402085470e4a 0x2a600488768083 0x10600180410009 0x21c40c4870111ed) (w 0x1d8c3a2823b16f6 0x13145f885470ebe 0xb9c16f82e5066a 0x1c05e80f1057a)) (q (w 0xddc75540e58302 0xd6c03381350b26 0xccc4aa834702a2 0x45400880f70066) (w 0xcd42c9804880cf 0xccc4b382df0a0e 0xd0c5414049822a 0x290c4af844108f2))) (q (q (w 0x157c71585a11e46 0x12409684ff0356 0x454042805b0a8e 0x17b4411404980ce) (w 0x206426288831e2e 0x20c440d85471156 0x1ec07282e712e6 0x6bc0d880670092)) (q (w 0x7bc0f68af70302 0x1ac00180050082 0x10601e8639007a 0x230c19a84c505c5) (w 0xaf446688ab12be 0xacc45e813501e2 0x12642d82e7105e 0x1fc033ce291075)))) (q (q (q (w 0x233439a809e81cb 0x230c440833512be 0x22f407888cb1932 0xb9c41780490566) (w 0x119c01e806b01ca 0x1644a980668093 0x104024811900f6 0x67a020c003000a)) (q (w 0x10f44624049868e 0x19e39287211cca 0x321442084f911fd 0x168c2d0816d08f2) (w 0x3ec2a380050abe 0x11ac62e409f8006 0x12f424f8a8d1a82 0x292c327841b047a))) (q (q (w 0x1c042af85a1000e 0xc2a3809f01c2 0xd4c13e8f14813f 0x1f6c226844b1d9a) (w 0x1d6c2d0881d0fd2 0x11ac3cd800b0f4e 0xea437584a10a3e 0x130425e8d410422)) (q (w 0x11c38083430676 0x151c07082e9000e 0x14f441740e58006 0x18e407280f101ee) (w 0x147c58940e5800a 0xe4a07ac725000e 0x2c3db81090966 0x193c00380470752))))) (q (q (q (q (w 0x8f425e84a10982 0x38a4606801e8017 0x3d4005882312e6 0x130420f864f0e4a) (w 0x1bac3af823d066a 0x3940018a4b097a 0x151c07880f701c2 0xc5c47c400b8006)) (q (w 0x229c47b805f0cda 0x1b4412583550ef2 0xd2c05c80b10ee6 0x204c1c080931abe) (w 0x257c28f8335047a 0x1ee42788ca10e82 0x1c3578135054e 0x215c43388fb01ee))) (q (q (w 0x3014714884105d6 0x17e07d85470e4a 0xe4072c37d02d1 0x21042cc88130126) (w 0x17c50a87b881eb 0x151c71480f5026a 0x17e07d885710ce 0x46402f84671179)) (q (w 0x3ec04f800b10ae 0x10401e8003000a 0x2e00280411a16 0x5441bf858d0f1d) (w 0x5341ae895509e6 0x1240cc80811c16 0x1cd4087811912e6 0xf72020c0db1176)))) (q (q (q (w 0x1e3c28386a50d52 0x22c10f405f8e6a 0x10ec2c9805f0a5a 0x5441bd808d0cf6) (w 0x166424b80db068e 0x17e4b9883f0962 0x64c0fe835d0701 0x1eec1de805f05be)) (q (w 0x1f4040808312e6 0x22ec2ab8041025e 0x1062cc815d01b6 0x1cd404d86030b85) (w 0x1a202fc74d0576 0x1c3c2778e771bc6 0x1d3439a878f00be 0xaec17081f103fe))) (q (q (w 0xf541ec86aa80bf 0x1e3c02f86fd0a0e 0xa340aa874d0b26 0x36c39a8381132a) (w 0xb6c1bf81c680bf 0x4dc1b4805f02a2 0x3c44b9811900fa 0x36c45d804101ee)) (q (w 0x1400580031b2a 0x24945148900800b 0x151c020c95f14a2 0x5344de83350c82) (w 0x16640ae80f70332 0x30141a18ad480bf 0x247424f83a10be6 0x12f42608df5124a))))))) (q (q (q (q (q (q (w 0x26e427840699142 0xd0c5c7866d0d1e 0x23dc47c8a15180a 0x2ffc00380691202) (w 0xcd416f80e10a8e 0x19040d780670082 0xa8c4de82050c7e 0x5742a3800500be)) (q (w 0x17e00185990016 0x151c02083351abd 0x5e40c9819b0083 0x16640ae82a300be) (w 0x17e001800b000a 0x3ccc51d83451abd 0x15ac107820d0336 0xa8c02f86131dea))) (q (q (w 0x64c020405f8016 0x16640ae82a305be 0x19e07887bb0036 0x1eec03383470081) (w 0x1062cc815d0546 0x10200fce29003d 0x1400f80f10036 0x20c040807d0006)) (q (w 0x1932020c00b00be 0x1e6406d8995068a 0x205c715405f8b32 0x16643cc80db12be) (w 0x151c02f838b066a 0x1402085990f32 0x25ca001c0030016 0x18bc028400580fa)))) (q (q (q (w 0x3412005c8191036 0x2e26d800b0a22 0x6bc02d86111225 0xbdc0978e5b0d02) (w 0x244441981111322 0x12d40188cc91182 0x237415582bd0016 0x1e7400187230856)) (q (w 0xe041a581a10092 0x5e46af8193007a 0x2f6400588e105be 0x2e16f8003007a) (w 0x64c1d982a31abd 0x5e400184db02ba 0xaec62a404185be 0x8d41718d5f070a))) (q (q (w 0x5e400584c50342 0x375a005c04105be 0x136c00589430216 0x1ec462a400b8006) (w 0x4e41c2851107fa 0x49c019835b1abe 0xc26d800b0092 0x2e16f81790082)) (q (w 0xce37c870d05c5 0x23d447b83ad11fd 0x22ac09a88fe8093 0x4d4491405b82f2) (w 0x3bfa02dc17900b6 0x246447a805104a6 0x339202dc00300b6 0x1abc02480510082))))) (q (q (q (q (w 0x5e4456800300b6 0xb8c26288e105be 0xb7c0bc813480b7 0x2884259816480bf) (w 0x1d7c3ad8bff047a 0x20ac37584a50a62 0x2d1c0288049161a 0x4444b98021024e)) (q (w 0x1c8c0a1896b0202 0xaf415c87130006 0xf401988dd14c6 0xaa4134825504f6) (w 0x17c45680410482 0xaec16f81791a76 0xce1b4838100b6 0xe0469d824119ed))) (q (q (w 0x5e4456804106d2 0x17c02d82bb05be 0x23ec38140338066 0x136c01b842511fe) (w 0x1c8c00584c50083 0xc00388e105c6 0x1c02040498066 0x16e01980030e46)) (q (w 0x341202fc50f0cfd 0x8bc088809d1eea 0x49c0d0823512e6 0xaec4e282bd02f2) (w 0x17c02d82df0092 0x2a024c0330016 0x5e402488fd0066 0x57c1c4400b85be)))) (q (q (q (w 0x4cc2aa8a9b054e 0x29401b88128067 0x16e01b80028093 0xc019850f0091) (w 0x25b468280848067 0x102024ce1f0a1e 0x9ac23e8d49036a 0x23f41ad8b7111fe)) (q (w 0xdc433884102a2 0xd1c00380330092 0x136c71a803d0016 0x253428b40338006) (w 0x240447f8ea512be 0x136c71a88fb117a 0xc0038049006e 0x1e5c3ca800b066a))) (q (q (w 0x4ac00640418066 0x25c2d785a902d2 0x36c0a8837b0aaa 0xcc020800b0f2e) (w 0x228c4b680048067 0x2922002ce1f0a1e 0x3a9413b8245164a 0x257c22888f70a76)) (q (w 0x22f448088ff129a 0xdc06d872311f6 0x36c0a88255000a 0xc00387950f2e) (w 0xcc0058347066a 0x5e40fe8b70800b 0x32b40a84041868e 0x24844b04049940a)))))) (q (q (q (q (q (w 0x124101838906b6 0x4e409983e30082 0xcc002805b068e 0x219c32e40418016) (w 0xd1c02d80410a1e 0xcc002800b068a 0x21bc041801e800b 0x341409c83e30036)) (q (w 0x136c00285111176 0xf0a00fc4b50006 0xc00f80510baa 0x18d4028401f8eca) (w 0x106584898a8067 0x102024c92110cd 0x7c024800b068a 0x16e2a381e48083))) (q (q (w 0x3faa02fc2911089 0x19e2a387630182 0x213202fc00700be 0xc02f89191c52) (w 0x54412a8005066a 0x60401e800b0092 0x265414e8041027a 0x1241ae898b068a)) (q (w 0x7e0058347003e 0x151c02d895f109d 0x145c3af4041866a 0x23043a08ea50cc2) (w 0x1c020891b122a 0x1400f83350006 0x1abc06d88170016 0xf4502865c8083)))) (q (q (q (w 0xc0288f110c26 0x16e0058345068e 0xa4c49b84211231 0x1240a8835b0712) (w 0xd1c001800700b6 0x10400f80050016 0x10668f800a803f 0x34ac09983e305fd)) (q (w 0x17e0cc820e80b7 0x136c0ae851100b5 0x12da02dc0050006 0x3bac02880810332) (w 0x375c02d87931202 0x1400184db02ba 0x16e005801f06fe 0x1bb41cf8cc50bc9))) (q (q (w 0x3cb448b84bb0b82 0xc24e83351c02 0x1e4c68e40698c26 0x16c005801f00d2) (w 0x151c00180510082 0x95403388fe80d3 0x12448081510f26 0xcd4001800700d2)) (q (w 0x1a6020801f0016 0x1ac3be8f8903d9 0x3ec2042c12f02d2 0x4046848b270abe) (w 0x1cfc04b80eb010a 0x2944714875f109a 0xdec1bf87930c72 0x54412a80670a8e))))) (q (q (q (q (w 0x16c01e80691242 0x2c19a801f0082 0x2042042c0070006 0x3449686d10d96) (w 0xb140d781b71c56 0x4040888eeb05f6 0xc443182ab1242 0x1fc411400d896a)) (q (w 0x340978e2b104e 0x136c71a805b007a 0x143cc88cd0006 0xaf43c0800b003e) (w 0x10425a803110c6 0x1dea006c08500d2 0x2fbc0b0816901ba 0x153c70740418e66))) (q (q (w 0x1bbc3af88e30a76 0x2a8c2fa86850dd2 0x16e39881b7078e 0x1c35787990eca) (w 0xf448a83350006 0x1a60ae8f291226 0xb1c2fa876f042d 0x300448d83c71546)) (q (w 0x244c79481b700d2 0x2c0018731003e 0x34460815d007a 0x11045d54069800a) (w 0x32ec05640858ada 0x36ec33782370476 0x1cc404289e51322 0x79a045c639096a)))) (q (q (q (w 0x8dc11d824705da 0x264426e8dbb0cde 0x22c43e89e51e46 0x3a94298853b0a9e) (w 0x1d04398863912be 0x22e48a8c011236 0x39c5a286611221 0xaac431408d850e)) (q (w 0x2c4080803b05f6 0x10201dc07f025e 0x20cc2e082bd0216 0x6bc01d8039060a) (w 0x234422809704f2 0x1abc3cc87330d4a 0xf403485e70116 0x136c00383fd02ba))) (q (q (w 0xdec1bf8345066a 0xc4608731003e 0x2c437815104aa 0xf201dc005001a) (w 0x37e402f40418c72 0x184c1bf800f0082 0x34ac2cb8dd6801f 0x23d4028800f0082)) (q (w 0x1400f800d0076 0x16005800309b6 0x184c79483b9131d 0x544322886f00a2) (w 0x2c001886f11ea 0x3cca006c0050572 0x22c2007c61306b2 0x257c02489010e6e)))))))) (q (q (q (q (q (w 0xc436800f00a2 0x3e002800b066a 0x23fc4af81351201 0x1240a8825500ce) (w 0x151c0018335000e 0x3c01e8f110016 0x36001800d0a8e 0x1cdc0808b511619)) (q (w 0x1d7c018873f0cd6 0x151c15c895f14a2 0xdac25a8335001f 0x54400182f3068e) (w 0x14005800d1242 0xee2af82f0803f 0xc39183fd1756 0x544322815d19fe))) (q (q (w 0xae4005800d1242 0x38bc3354041800a 0x1a0c051405f928e 0x22a41e3805f1236) (w 0x60419a84991222 0x33fc001872305e6 0x544322891302ba 0x1415c800d1242)) (q (w 0x7e005801f1232 0x2c7c7bf885f1235 0x34490834706d6 0x1a600282b90016) (w 0x7e44888043063a 0x244c1e3815d05e6 0x3449081510c8a 0xc00282b90016)))) (q (q (q (w 0x7a40d780688087 0x31741f78237073e 0x1042408ea500ee 0xeac298853b010a) (w 0x22a402f891b12be 0x244c1e380430b8a 0xff419a8007122a 0x1c8c1798181007a)) (q (w 0x544322815d19fe 0xae4005800d1242 0xc002801f0d5e 0x12d419a8003001e) (w 0x5441a3836b05e6 0x14005800d1242 0x1e5445d822c801b 0x25cc1628e1e801f))) (q (q (w 0x12428c810d022e 0x340028003006e 0x1060898004803f 0x26d409786f70f79) (w 0x54415c80410fde 0x3401b804906d6 0x1400583470006 0x21b401d8ab68083)) (q (w 0xee3a080050082 0x34287801f0265 0x23fc01d8900803f 0x1914007801f11f2) (w 0xdc02481510a32 0x2c00282b9001a 0xf1c05140058006 0x24046e4800b8d06))))) (q (q (w 0x3ec28c800f11fe 0xdc39680090bce 0x110a006c0050006 0x35ac524856d069e) (w 0x23ec0038ab702a6 0x186c3a080fb006e 0xdc00688bd0d06 0x3e00280fb0006)) (q (w 0x2400788fd1339 0x3e0028003006e 0xf44208b6f0ba5 0x1e5409a88bb0aea) (w 0x3445e800f084a 0x1407d84db006e 0x6c0030012 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,704564),(2,1212468),(3,67),(4,1335399),(5,55313042251850892385771607),(6,15100338228),(9,119860593524869),(10,140200014692499),(12,119860593524871),(14,119860593524883),(17,123616502338688522714783762),(20,8449622214436684669076),(24,139649050722388),(25,62128246136873),(26,8032096669911247673356424845508612),(27,15100207189),(28,1080987067683577991),(30,1376296),(31,534834831580289346901387812873),(36,10939433012),(37,47832446869511),(38,247607957088679772347728805894),(39,531458844581601287),(40,6980034645),(41,117660025880662),(42,8301998665618942509116),(43,104465886683271),(45,171521090423786388170876014244234267123753),(46,123709421158486),(48,436896996302168104),(49,69822679785517),(51,4169401057655399088174),(55,508963937195270151),(60,31435871731116694447652880),(67,1148541614534877391),(70,9076806952710480142353),(71,140754603090065),(72,3691421732),(74,982956431121395484359301439494),(76,140202094755926),(80,69219305198682468769243342),(84,1884323),(85,508963938873499696),(86,1248986028123281797710471682032414700171968528),(87,26391030841351),(89,1491011),(90,125905154768936),(91,13429734139950069620777),(96,508960090381541455),(97,35667148849124362691092516),(99,1153061707440439407),(100,38387564128784485617836041),(101,4353859491194313760790),(103,127008962437172),(104,140202833838288),(105,57181383270408),(106,4685968447862754123823),(107,1035949973442117782),(108,1085494519158989007),(109,1966243),(111,9445881516150522314959),(114,1157547161904398478),(115,1108011409998159889),(119,2576143350272896768503031041531970),(125,14295408692),(126,117656200593463),(127,954845044417790005),(130,51682885427207),(131,67626139557933),(142,83021383000134),(144,118209782268051),(145,104465886920839),(146,118761685704840),(148,8275485593014081778220100504617026),(152,97926828761958441661038596),(157,9408839394920943370390),(159,633899657944387576351117729954),(160,9408947489559142949079),(162,51682885623830),(163,7248551989),(164,1148541614736212181),(167,604183958513249633632395526277),(168,103915527094324),(171,42374213577181429352227435052864430230),(172,98531217821735768159494153),(173,314473646569911890550188687407),(177,4501537032622934777875),(179,15436669071),(181,6509994004),(183,48851704973589441718000206285852024872),(184,8560329705974398378119),(185,572024226576769071),(187,999917328870719671),(190,89618654216292),(191,135255031472341),(193,4021858611570007154696),(199,10773348923201055662084),(201,95119098552372),(211,774711505958502453),(212,1008923970046959636),(214,1026915284114505781),(221,549501283926122504),(223,262460819745340580137078677510),(224,572013783364001862),(225,262470492369517728868474404903),(232,21103644531930654356122563617545666566),(235,819750800968704134),(236,1035923583082487942),(237,1035927981531652230),(242,62128917282833),(251,62127776047145),(260,8707908164913421000868),(268,1148550411634647254),(269,1806001728584532012),(271,131956026753228),(272,2576158207366867602952715783282754),(273,35666484901452295575085077),(274,15101255878),(277,77380144830940816575168676),(279,102266259734690),(281,4353900032386247565359),(284,1148541614534877389),(287,571990141984759834),(289,15906611322),(290,34156176199688194714189870),(291,20273120512623192439384296576933969970),(295,574473998380472134501881274390),(296,7248388156),(305,468429892758446116),(306,31435797935126603150729252),(310,9445881510652964200638),(311,73752444949314399721979925),(319,47832447131655),(320,831924723608170158329017245737),(321,14905541226988338339893),(322,1148541614534811831),(324,8523427179288085987380),(330,51682885427219),(338,123709353992325),(345,954863183070994486),(346,38387564232380474408632386),(347,140202833830071),(348,12282388532),(353,1040450275608510599),(361,414364154623983636),(363,3837386691972967055367),(375,2576138398512259912545276376047660),(378,69826572492853),(382,117112150016204),(384,9445818456959042101453),(385,74357129229051205103542439),(387,104465886920854),(392,67076719624269),(394,14905455658594747138092),(397,631423777533779945867128914054),(399,1153061708313092311),(402,508967238281003087),(403,65289853040595266313822249),(404,65289927088805083517845558),(405,6376087612),(407,116560446799925),(408,67077793030189),(418,12685107252),(419,12684992564),(420,103916332482613),(424,963886880704430134),(427,12818825270),(431,391843407506776071),(434,7969952762092520382505),(435,117659959017558),(439,633902377325937933076073472041),(440,727944410174865749708068012038),(444,463904850171043881),(449,633902378027301564180744913030),(454,80273342496835),(455,9076622340864987152546),(458,454916892705333289),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(466,534854476256143907571915726889),(469,69825968316486),(471,11953940565911115702276),(474,71335183677961896652873934),(477,125358017388676),(478,125358554259588),(487,262474421489161483201370275844),(488,1148531717184864401),(489,1044931881580167208),(493,4501537032623068979219),(495,633902378359595186575514108066),(496,8523710517),(502,963886874261626930),(508,1108007568553951430),(511,15053020595190753755202),(512,15436791927),(513,923326993851793540),(515,131948576833633),(516,932334193106534532),(517,67075779764269),(518,314470926191651838055609286711),(519,986377388634980484),(520,35667481111223211618132047),(521,77379554463061319026835619),(524,57180846399558),(526,117661971955765),(529,1035951623716372582),(530,1144038014773264510),(532,73753330465089728425566225),(534,1080995317242536077),(538,8302016735550037934284),(539,1148550411634589886),(540,72544293816364385661157509),(552,69826572378191),(555,8560329704324594188454),(556,1148550411231813822),(560,972878134759268465),(561,21103766325432245228084983512726577172),(567,1108002618603749428),(570,468430991934283783),(582,20273019115432268041168146584536784942),(583,1148555360108077278),(584,77077876324901582950940804),(595,14757823148216879308818),(604,4686022498755535159343),(609,9408947481311798935702),(610,16443547700),(611,69822545502228),(614,9408924972111030304974),(627,51682885550102),(630,906210496653208166023113195598),(634,9408911456361728368806),(635,9408884439714182652111),(637,5172618633494152180603390147264674),(638,38387896309800398572085316),(639,999917878962077846),(642,4649056922773817245740),(656,3837161482853600772104),(657,38387305905878357156151340),(658,61026586763311),(659,531478088451285014),(667,508962288934879285),(674,6510190624),(685,972894630654484501),(686,1153045214162247885),(695,4169324478868675223593),(701,1153045214363582677),(717,1416263397510136817634925865528259760823566402),(718,72544072572557683257000068),(719,11145198977482237719080861914699655123074667626540),(722,80273342496881),(728,1040450275608535153),(739,4353900023590960005127),(740,36876591420795475506642981),(741,34155991687203214269472790),(742,118761551216787),(743,604184865318429912084599324680),(748,1108003718115508390),(751,1062977070777794724),(756,65289853238760249941073980),(764,302091525060802150676136673326),(767,1013431426489106595),(775,2150183033198864486649485104529412),(778,67073766473773),(779,2555860939762476901350322098241602),(783,4685981958111276490793),(789,8275500448898905409603325349347372),(795,604187283169807904525403889681),(803,34155954847759911646306344),(813,47834259185671),(824,13429734148748914294828),(830,97927160843895161135693894),(840,8560329707622524969126),(842,9408924972660920434886),(843,13503584176538181550126),(847,73753330465034204296323089),(849,14497276052),(856,8892393620049025999012),(857,1153061708514517154),(859,97927160843884165482463281),(870,1130533264211607716),(882,110621398472192531379150926),(908,118211795779636),(910,14966317166),(935,860288146155643045),(937,67625804152854),(938,123709488218274),(944,531478637602889783),(947,1416251145350842234205020179713939033307627524),(948,82472499339317),(950,696373),(954,954863736451006548),(955,4990044759106894469259077324824638),(965,1153061708313116862),(966,963883583311110295),(973,1751936540138848260),(975,1769950938648330244),(976,1787965337157812228),(977,12685008949),(979,1823994134176776196),(981,1842008532686258180),(982,123155436830816),(983,9076622338665963864214),(986,3252503),(992,3219749),(998,3252519),(1001,1769972931565568044),(1003,1783483730447679532),(1004,14352044320389790793794),(1005,1819512527466643500),(1006,1842030525603495980),(1009,14499618272979467206722),(1010,14942340130748496445506),(1013,17047404663),(1017,3252549),(1018,3318085),(1020,3252551),(1021,47832917008403),(1022,14942268070955837972498),(1023,14647120165776485146642),(1024,14610298737421724516418),(1025,218259904036963),(1026,224307217989731),(1029,1112515566226948150),(1032,71939646596776409890603142),(1034,80273342496875),(1035,140748361179188),(1036,1026900988382969956),(1037,954843394345042004),(1041,1143994578694602878),(1044,963850593599782998),(1047,819735405523927094),(1048,1035908187637710950),(1049,1008886589873487968),(1050,1044962119425319062),(1061,2576143350272859834476988276908076),(1066,12282134664),(1067,81922609545268),(1070,5963320608758734217031109208096808),(1072,7583998029),(1080,468400752277233669),(1082,56631627399206),(1084,30240126844950),(1086,8523472967),(1087,34088551882790),(1094,140754602934455),(1101,508966138500735047),(1106,69218973125751839574630450),(1113,69825968332808),(1115,1148541611380326452),(1116,1108005919353659542),(1124,3136266277794537988117),(1128,3837377668281373466665),(1132,887309742778802308),(1133,4353900032386247680047),(1140,32989040254996),(1144,9408663734191759048854),(1150,132506251968564),(1157,21103644531929143198848045331077283846),(1168,14295523380),(1176,1148550411634647238),(1178,347128892705994133106923329066187260969094),(1181,4353868498393568501830),(1182,990909030104334388),(1183,51682885672982),(1184,59379802611780),(1186,463918594536169494),(1187,140200014569524),(1188,56631157776406),(1189,1416241616446957777358985134688689933623803908),(1190,4686004481607777165378),(1191,1071984270166614182),(1195,51682885394454),(1199,8523579452),(1202,4353927054535982620742),(1207,1148541614937571544),(1208,140202833838296),(1209,131951194325124),(1210,508967237945262128),(1212,140200014823574),(1213,77379738971042150021243079),(1214,140754602959031),(1215,140200014921878),(1216,14429905074),(1217,69826908110942),(1218,30240126828564),(1221,17181958320),(1224,8523726910),(1227,30240126607365),(1230,1080945831702069300),(1231,262470492037476332793191841836),(1232,8523210791),(1235,1148522370866495638),(1239,17614218290707897049534109230584750124),(1243,1148522920622260386),(1245,135252212596886),(1249,123615100264526885496700934),(1252,58830784634918),(1253,1153045214161248337),(1254,1153061707440652496),(1255,9445746394416664862917),(1257,10134519894),(1259,14429905059),(1261,8188076085),(1263,609136020865042665324292497545),(1267,38387490418379831751663660),(1271,7584096350),(1272,9002970490152766119957),(1273,9408947493956987838614),(1275,32989040255012),(1276,11990861078954968186946),(1279,572010484829143110),(1281,531458844581601318),(1282,15570641059),(1286,3837377660034230853670),(1289,572010484829167686),(1290,8523710556),(1293,3959857188),(1294,17114603696),(1296,1080989267109191734),(1299,1148555905367113890),(1310,9371918885171397427326),(1313,69825297080375),(1315,508963939007643716),(1320,6174695484),(1322,7248552027),(1324,32038969437732522441342982),(1332,8560320698775009263749),(1335,454914143926263849),(1338,9003002017000365522965),(1340,53332153114644),(1345,33854018585804027250196524),(1347,1035946126090887302),(1349,10067542025),(1352,42374213577169033840686215347518963760),(1355,508963939276259364),(1356,62129185398829),(1358,9002984003701568995476),(1359,123709353427077),(1360,8187977781),(1361,495452588557656105),(1363,5839167541),(1364,9445818464106941358256),(1366,4058752127208035762198),(1374,33249297426088228964261943),(1375,8523409190731657134287),(1377,972895730301067411),(1380,140204511772897),(1383,69822218338743175975985174),(1386,314470321470415540720478142508),(1387,824228557710172247),(1388,18777495598732707489532599266479063046),(1392,495453140528324630),(1397,9445818456959042117839),(1399,8523522101),(1401,4353900032388126728239),(1402,1008923424519667808),(1406,508963939276062756),(1407,14496743557),(1409,508963937061052424),(1410,3910993502292410744876),(1412,132503634845858),(1416,56631627538470),(1419,4353900032387388325910),(1422,8523595838),(1423,140200014921894),(1425,4353900032387858489382),(1427,56630687973398),(1428,1035944471051419708),(1429,9076843046387410083975),(1436,56631157776466),(1439,8892371100950437871782),(1441,572022030372364335),(1442,62129655119889),(1446,4353927054535982506022),(1451,572019282197389378),(1463,8855391997672062066729),(1464,140749300924578),(1465,14832099436),(1466,633902378396380561943999946914),(1468,77380661402830222021550246),(1469,2150098843603716459575852614696964),(1472,12282282134),(1478,74357830281905344559308966),(1481,125356540239926),(1482,125358553505876),(1490,160630890796419660827364190261152728629252),(1492,454896551270432809),(1494,508962287257034793),(1497,508963939007627272),(1506,69826371133527),(1507,5192928283521803164900275335512086),(1508,32039965665507936691077124),(1515,5704704053),(1517,13221798029),(1518,3837386691973973729321),(1524,62129588469840),(1528,876604),(1529,17181368496),(1530,8412670130559130435644),(1533,4649056922774018572332),(1535,876636),(1536,141304357847136),(1537,6174507067),(1538,753723),(1539,9408965508355497582782),(1540,572024230804594735),(1543,33853833920188962826453008),(1546,1026879545892315177),(1549,6174449700),(1550,6174416941),(1552,4353900032388126400519),(1553,4353900032388327940143),(1557,3837377684772437008389),(1558,860252403705200678),(1561,69826908086366),(1563,382836208453361669),(1564,57181383041069),(1567,108312969494662),(1570,10847144930335655264275),(1576,972895723387936791),(1582,2271899778577775274351287710793772),(1591,1148550411634221218),(1602,1004420928631717972),(1605,7423673909982550660257605573017646),(1608,531484135765237830),(1610,123314344747336098625716290),(1624,57181383442509),(1626,4353895506245625200687),(1628,4353900032388126859332),(1630,97926828761958442332684358),(1633,10134519862),(1637,128108541542441),(1641,118761685704852),(1646,135255031472338),(1647,1044961020786016365),(1654,972895729294057607),(1657,14496702599),(1667,17114734768),(1669,14429618312),(1671,311996557122578954278853246998),(1672,17047142519),(1680,62128917299292),(1683,82473305383045),(1687,21103888019888355279766656068941586452),(1690,508963935651946513),(1691,10810269458237556883522),(1693,855787295776981137),(1696,55531511914516),(1700,1153061708313141438),(1701,118760477474949),(1702,508960090381574231),(1703,463926292661051433),(1704,34088551882774),(1707,463926290647785513),(1713,77078245444448234050519202),(1717,69826572509246),(1718,3691421716),(1720,135252682399907),(1725,17114521813),(1726,1013431976714764369),(1728,1040435979809603750),(1736,9999917138),(1740,9076770979996205965462),(1742,9002984002601856114836),(1745,999917878962151559),(1748,1085491220020134096),(1749,454892702778163205),(1751,4353895502397200211990),(1754,71939646596776409689276550),(1756,1153061706366836926),(1757,2576128490155799620174094440783916),(1759,50581561843748),(1762,53332018757692),(1764,16108011625),(1765,1153061705090981983),(1766,20272877106370138091793196425368715270),(1769,8523620405),(1770,67076383744045),(1771,1008923978503471252),(1772,35667370430758769427669039),(1775,252559716987521837668862312452),(1776,50581092057133),(1777,131957436235919),(1779,508963937866604583),(1780,495453140528414807),(1781,9261373532570748764310),(1782,118210252169382),(1785,127008694263970),(1789,16107995241),(1791,140200014921863),(1795,1013430876934627473),(1799,311992929976338370547801489474),(1802,47832447107091),(1805,29140078370836),(1807,123709353525384),(1809,1062977070777933987),(1812,794641),(1813,139647641436257),(1817,84024698282161779601981458),(1818,14362787959),(1825,2576128491667288936085707345477676),(1828,8781695141205171814550),(1829,17181311141),(1832,2028404386586195586886435954900998),(1834,1008926177124515936),(1835,262470492037476332790507159556),(1839,999917878961954963),(1840,454892702778335252),(1841,468422194566078471),(1844,118211661512887),(1850,69824827506767),(1853,4058752127206894788649),(1854,5704745013),(1860,262473513614020486333089488900),(1862,14647106643980540108804),(1866,279808000370424893023302664236),(1871,126457663250599),(1872,963850594338021462),(1874,8523710524),(1877,631424986976148929156377723030),(1879,572019281593335895),(1880,71335183677954199131553924),(1889,572024229798355023),(1890,247613398103503846055725809668),(1891,277331515939669825596911108140),(1892,160630891567252740476532354771047632150532),(1893,3837206520499544596488),(1895,7248535643),(1896,7248240693),(1897,4686004449718382747689),(1900,508967238012370989),(1901,14647106646730057334788),(1903,549501284328996941),(1906,11510685883733480587984882333470128861420972032006),(1910,262471398990104467996261335084),(1911,4649056922774018555943),(1915,4649056922774018629678),(1918,1076464776828543126),(1924,6912925781),(1925,628947897750361596845895303334),(1927,6778708053),(1931,9003096605238333579428),(1933,14497013896),(1935,29140413947945),(1937,8523726942),(1938,468430992404308006),(1939,311994441502579288907440308268),(1943,116562259910788),(1944,124807321936022),(1945,15436906601),(1947,125359358812256),(1957,135252212474006),(1960,127005875339414),(1962,508967238281003085),(1965,32988905766931),(1967,32989308690452),(1973,1031444175731146949),(1975,17614035657403322253988199937570127876),(1977,454896551404675113),(1979,73753182891143741054197893),(1980,55528894382085),(1981,17114259622),(1983,116011228913830),(1986,463922444504588329),(1991,495453140528382039),(1993,103913848479794),(1998,1499302),(2002,82473305383047),(2011,126456051867702),(2012,139653412798569),(2018,1080995317645107374),(2019,65289853238753650522161189),(2020,508967237810782249),(2027,14497276040),(2030,2292182176090692842454464659079174),(2035,140753663148205),(2036,4538408008819061309486),(2037,34156176231213392105799726),(2039,69825901322327),(2050,2150170653798176453410861072367660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2102007c61b00a1 0x215c00fce2919e6 0x3447a84db0a22 0x3600280fb0006) (w 0x3201dcfb900a1 0x12006c0031e12 0x106001849d1b22 0x23d2021c07d0079)) (q (w 0x136c00fc511003e 0x16a407280b880bf 0x4dc40b80930b5e 0x215c03d80490222) (w 0x10442b805f000a 0x1a6001800501f6 0x39c5a2866111ed 0x1ccc45b803d16de))) (q (q (w 0xf2042c8410d5e 0x22e23e86af0c6e 0x1314045807d0511 0x214212894d11ee) (w 0x1c02f80691082 0x1c8c47d804909b6 0x215c00688f90006 0x3600280fb0082)) (q (w 0x344ce804911f9 0x136c00f80050082 0x1407d88570006 0x9bc47440038082) (w 0x20bc4eb8328800b 0x7e105803c801b 0x1c943b0805b1009 0x322a020c3410c72)))) (q (q (q (w 0x77c37a87411fd2 0x1f7470a8803105a 0x6141568f6f0fae 0xb2c6974049830e) (w 0x246c32f8ea51da2 0xf1c48989311e2e 0x245417580b3077e 0x61c48881810e4a)) (q (w 0x1e4c1b7891280b7 0xd2c0e8891b086e 0x1fc409881e11406 0x13ac2af81030f36) (w 0x244438b805b09ca 0xbac0598185030e 0xd7c31c88f5122a 0x1b7a02fc2ad0e4a))) (q (q (w 0x1a642668c6f08a6 0x1a631d87931262 0x2cc03ec0c314b1 0xd7c31c891505d6) (w 0x246a042c2ad0e4a 0x78450181d100d2 0x1fc45ee81311226 0x129438b879b00b6)) (q (w 0x61c02f89110dde 0x23d41af8085030a 0xbac05984db00a2 0xab4392886f122a) (w 0x1c24247405b8c72 0x1aca02fc58f09ee 0x3952034c79310de 0x21a045c5910b16))))) (q (q (q (q (w 0x112c54140878a1a 0x210c01b88408127 0x3cbc36286b0812f 0x1ce459f8609139e) (w 0x25cc054850d0f2e 0xe5c0bd8c3f073a 0x27631d80a88137 0x26e1cb89730136)) (q (w 0x14244b987970ab9 0x26e04d83bd0776 0x109c217850f1b51 0x2044054409f92e6) (w 0x5ec1ce8e230d8a 0x25cc04f83bb072e 0xe5c4b983bb013a 0x2744b940a3813e))) (q (q (w 0x115c2ff40a5872e 0x143c2dc85b7139e 0xe5c0bd80a50152 0xeec05189730f2e) (w 0xdc40d409f813e 0x26e04d8829013e 0x27e054863f1409 0xf4317834111a1)) (q (w 0xe7c40c8973013e 0x28e1cb83bd1242 0x18e4052c09f0079 0x5f2059c973072e) (w 0x2a206ec71f0e42 0x14fc4a0865f1e2e 0x13141a08dc481cb 0xe7c4b9881b01ca)))) (q (q (q (w 0x28c04d8833187e 0x31401140e5872e 0x166c16483ff048e 0x285475285430a6a) (w 0x1ac43a084fd0cbe 0x24054892102fa 0x20ca011c5c501ba 0x8c4b940e78a8e)) (q (w 0xe7c1c688150b4a 0x26c41980e5187e 0x8e05983970146 0xfac5a187f902b1) (w 0x166c4cf880107e6 0x285476885430a6a 0x1d0426384fd0cbe 0x24840be86b1007a))) (q (q (w 0x8c00480a9013e 0xe3440a85a512e6 0x3740598c3f073e 0x28c1cb80e50b8a) (w 0x130a011c09b1066 0x22a04dc735022a 0x1cac769408b8b02 0x28e3838302813f)) (q (w 0xe3a059c50d0471 0x1ca45a140dd8572 0x3ae7a587ae81cb 0x1672078c7350281) (w 0x194479340db81b6 0x13e392804e81eb 0x3b1a07bc73707bd 0x193c62e40fb8c9e)))))) (q (q (q (q (q (w 0x46628585b08213 0x35208fc72d0821 0x1ccc18d40d584b6 0x4ae3998156824f) (w 0x2a5a096c3cd0381 0x6147b741358c4e 0x50633386b6827b 0x21720a1c62113cd)) (q (w 0x18b4069414d8e5a 0x54e0bd838281a7 0xc9a0aac3fb1095 0xa5c01e4157874a) (w 0x57614c803c82b3 0xf20afc29b0079 0x64c01e4161832a 0x5b6146803c82cb))) (q (q (w 0xf20bac2a10079 0x190401e41898546 0x64e31e803c8323 0xf20cac63f0079) (w 0xa3c01e419983e2 0x20e041803c8337 0xf2040c0810079 0x71401e419f83f6)) (q (w 0x6960e4803c8343 0xf20d5c1cd0079 0x67401e4197832e 0x6d60f9803c833b) (w 0xf20e0c1f50079 0x81c01e41c58396 0x726102803c838f 0x75a01ec20d0079)))) (q (q (q (w 0x7740ec41cb83ba 0x69e0ee81a6839b 0x1a7a0e7c6510b3d 0x88404541d38d5e) (w 0x3bc11041d78abe 0x89404d8e551046 0xe642d2838d102a 0x102420784030736)) (q (w 0x2f5c40d40ef8e42 0x208a0ecc003105e 0x7640bb859303ae 0xe642d2838d102a) (w 0x1c842e284030736 0x25cc40d863b1062 0xcfc0c18ea483b3 0x25cc31d8a868307))) (q (q (w 0x164c09d41dd83b2 0x78e6e988228277 0xe6443c81010276 0x894419413b836e) (w 0x7641cc813b03d3 0x18ec41881dd105e 0x76438c89730322 0x75c40d41d98046)) (q (w 0xe3440a8a8702ee 0x26c41184030b4a 0x1c6204dc39b0732 0x20bc077881b0276) (w 0x1c841128e550136 0x100c1cc80230bce 0x26e2e28409081e 0x9c40e5871d02ed))))) (q (q (q (q (w 0x183430388230d02 0x25cc1ce89310e72 0x3be0ec839b0732 0x26e077809b1061) (w 0x3be26280b50bc1 0x4ee1ce80230eda 0x197c011814701dd 0xe7409d881b076a)) (q (w 0x7a40ec840f0812 0x261204dc3990136 0x69a09dc53114ea 0x5de2f085db049a) (w 0x56a0d3c1890079 0x17820adc71f0d1e 0xc20e5c1910e2e 0x20cc56b838b0f26))) (q (q (w 0x25cc285850f1052 0x2c4441441d7896a 0xbac0eb832903b3 0x206410e824903b6) (w 0x179c0cc81af02f2 0x6b438c81d88333 0x6bc40c80230332 0x75e2ac893c8333)) (q (w 0x197c411813b1429 0x6b438b83b51262 0xe7401189730006 0x103c1cc839b0302) (w 0x20ba09dc1790812 0x66441881ab0122 0x5960c0819702ca 0x4ee0b281c10275)))) (q (q (q (w 0x20c404880b50331 0x3da048c1810276 0xc43408793144e 0x1c840bc8ea50bee) (w 0x3bc1e3865f0682 0x6643108829076a 0x6ac0d08831150e 0x25cc0b28091105e)) (q (w 0x12d4204840f073a 0x8c0bc81c1035e 0xd8c3c9813e8123 0x3be1b1813e816b) (w 0x1cdc4b983350169 0x1e4c1b18b78816b 0x6bc7bd413b8e6e 0x179c54388291622))) (q (q (w 0x1e8460287d6827f 0x6340c580bf0a8e 0x32e20b2c9f711d2 0x1d0c285899f1f8e) (w 0x2c9c37a87611052 0x16f46588815071a 0x29420ccc7210c42 0x5940cc41ad8a8e)) (q (w 0x3840c58815071a 0xb5c47489f7035a 0x59631085bd055a 0xd040b285251bb1) (w 0x1c84310813f105e 0x8c0eb85bd1066 0x4fe20784030736 0x385429285651dc9))))))) (q (q (q (q (q (q (w 0x3e141bc8f1f0dd2 0xf1c5ee81b71546 0x666156862108ea 0xda43ae811d060d) (w 0x72c1da80910cbe 0xe7401189730322 0x36fc4f882d48123 0x1d7439f80f6823b)) (q (w 0x197c36786c30cea 0x5dc08e81810bc6 0x1c5c41483c70122 0x4fc05a8819150e) (w 0x16641ce802312e6 0x1024207839b0bce 0xd22048c1e30012 0x1e5c1c583890646))) (q (q (w 0x2d40a38832816b 0x176c0cb865f0312 0x25cc38b81910396 0x20c207bc39d0046) (w 0xe744b9813f0d2a 0x2a1c414411d8732 0xd040b2882f15ae 0x4fc411874102b6)) (q (w 0x18b42cc88310b7a 0x78a09fc0f71032 0x25cc09f8195023a 0x3de2cc80f71032) (w 0x73a08ec18912e5 0x26440b9854f0286 0xab43a0895f163a 0xd841b4882f1046)))) (q (q (q (w 0xd2c1a085a5071a 0x4fc1128828827f 0x1e5c05a83890462 0xe6407b8833023a) (w 0xd9207bc973014a 0x20a428580f70682 0x26c04e8176823b 0x25cc08e88190e2e)) (q (w 0x20a407b839d0046 0x29bc28780e6813b 0x159c7c240e7864e 0xe34048882f0332) (w 0x5dc31d8831102a 0x25cc1ce80230e2e 0x3b22048c09d01ee 0xb541678e1b030a))) (q (q (w 0x143c26a834101c2 0xe6c1e380911066 0x5dc31d80a91062 0x25cc40a838d0e2e) (w 0x3dc31c839d0046 0x39a048c09d0e46 0x24440c86390682 0x10d2048c00301ee)) (q (w 0x285204ec833044a 0x2a40be863b19be 0x20a404d81790012 0x25cc29f863900a2) (w 0x2064048881b0046 0x19cc36284128013 0x3643cb85df1b6a 0x5e40bd80a90c76))))) (q (q (q (q (w 0xdc414809b0a1a 0x25cc40c80091066 0x24440d839d0046 0x206c1d382648013) (w 0x2400181870c5e 0xb2c6a040098122 0xe9c29f82631b8a 0x8e04d88190c5a)) (q (w 0x2940118f0f1051 0x206c001800912e6 0x2bbc411409b8122 0x206431088311262) (w 0x8c41480510136 0xe6400180911036 0x2744b98009014a 0xe64201840f0812))) (q (q (w 0x25cc0488009014a 0x8e38b85e28013 0x24604081210011 0x4aa04dc73d0bb1) (w 0x39a44bc897f0e1a 0x57c0cd822e813b 0x1c2c0b383f8814b 0x2a62c98eab02d2)) (q (w 0xc9206cc1ab163d 0x11b465e40e78d0a 0x257c29d824481ef 0x20454f411d87c2) (w 0x4fe08685cc8257 0x15e78d80570011 0xc341a587110eed 0x6ac5678101060e)))) (q (q (q (w 0x10c004415b8e76 0xd0408e415f9e36 0x596015818e823b 0xce41578a1b059e) (w 0x7220b3c7c10fa6 0x19840ab416982c2 0x5de0218fd682af 0x220bcc0f30011)) (q (w 0x301a088c1110216 0x2f7434086f1185a 0x5ee0db872f1cf6 0x5f608b81c512f1) (w 0x63e47480e10bd1 0x1e4c0ccc1891315 0x17040ce8a688337 0xedc54e41ad8326))) (q (q (w 0x72e02181368383 0x29206bc0d709fd 0x26e04d803d057e 0x2420e7c45b1d3d) (w 0x1d3c01e41d78356 0x8ba0ecc307061a 0x26dc15f83070342 0x2af44c841db91e2)) (q (w 0x230403183c70286 0x6d42e741dd8006 0x4bc38b806b033e 0x71443a8af51222) (w 0x44c7988307035e 0x14447a83c706c2 0x21d4098419f83ba 0x4bc183806b035e)))))) (q (q (q (q (q (w 0x1fcc02883610226 0xf1c1d58fef1002 0x6d648a88d7025a 0x7bc0d98281133d) (w 0x1d450d81eb07e2 0x24543ec8807030a 0xd047ad41c591ae 0x38457a80470f56)) (q (w 0xeac1ff81c5036a 0x245446b83c71fde 0x67c096805111ea 0x1d40f540478006) (w 0x385414181d10f4e 0x23040db847506f2 0x235c001819f008e 0x7a023c621122a))) (q (q (w 0x6ac7ce4075833a 0x6d60238913033f 0x18bc028846f11e9 0x1cec43780cf1222) (w 0x33e0238913036a 0x7540f58af51515 0x244c0898b81035e 0x23d40678187008e)) (q (w 0x33e0da862f00a2 0xedc011824309ad 0x18e402888f515ea 0x1c4c16088330346) (w 0x24442e087410dfe 0x2e040ea8f51019e 0x11c48981b50226 0x244c39d81131376)))) (q (q (q (w 0xedc01140cf808e 0x7163b688f4836b 0xd3419c87fb1b99 0x47415687411486) (w 0x16c13f891908a2 0x23040b9891511ae 0x5ba08ec741019e 0x5cc08e81670f96)) (q (w 0x1d0448a88d700c6 0x11c2e280cf1182 0x390c276411d8006 0x20b43a0866d0cc2) (w 0x244448a83e10fba 0x1d040b98063023a 0x230402388d70e46 0x6346154047819e))) (q (q (w 0x139c746862d1b56 0x39d42b6887d0dde 0x244448a87d7008e 0x5cc1568063023a) (w 0x33c46088d70e82 0x1fec0278dcc808f 0x290c1a683390ada 0x245446b82ad008e)) (q (w 0xc06788c10e82 0x6ac0ca803c808f 0x33e3178a0c807b 0x236418381d50921) (w 0xf442898f6a823b 0x385443c8ad90202 0x178c1db811d1182 0xfa41f388450302))))) (q (q (q (q (w 0x2bc03b846d03ce 0x1c5c0c985c103da 0x1afc32f86611222 0x235c03489190d7a) (w 0x11c48d891510de 0x97412c834b0006 0x184c02888f504c2 0x5be3918b4c823b)) (q (w 0x974309811d1226 0x18845a6411d84c2 0x98412e89130e46 0x7763b6800283a3) (w 0x2ec2ee8bdb0bb5 0x170438b81750106 0x11a423e8911108a 0x1af435f865f0cc2))) (q (q (w 0x2ee03489190c66 0x24440c0865f0411 0x18d406781e70d7a 0x24640ee88f50176) (w 0x98408e81d100d2 0x11c48d825904ba 0x97c50640bb8006 0x22067c27d1f92)) (q (w 0x45c08684fb0346 0x6c446089791efe 0x21bc0c081e7035e 0x1a448c827d04aa) (w 0x6d4004411d8b82 0x1af408b810d0cbe 0x45e0d7825f12f2 0x241db84390bc5)))) (q (q (q (w 0x75457a812f021a 0x45c0f6806b1ef6 0x1c5c08e85c104fa 0x246431a80cf1222) (w 0x21fa08bc00300d2 0xda408b88c10362 0x1a448c803311ea 0xc05d80471236)) (q (w 0x7343868dfe822f 0x2464600813b0f0e 0xd8c0b786810d0e 0x188c43f88c10e6e) (w 0x246c08b89130366 0x2ec0018255008e 0x30040c48388822f 0x2b8208ec6871232))) (q (q (w 0x5bc0d789790202 0x45c023891b023a 0x32d208ec9130c42 0x4ee4898003055a) (w 0x4ec46083630239 0x2ec023891b0e46 0x5640408168823b 0x1c4c16084fb0012)) (q (w 0x5f40d586ff0e22 0x18cc69a413b81b2 0x4043b48083108a 0x4ec4608a031aa2) (w 0x45c08e80691232 0x21bc12a80030176 0x2ee023891b0e46 0xb6017802d1309)))))))) (q (q (q (q (q (q (q (w 0x3b6435d8bfb1fb9 0x377c412887f0d2e 0xf041e4802d0f3e 0x11f458180bd07e2) (w 0x20c41988450c66 0x235c03580430102 0x24642f380bb122a 0x11c48d82ad00d2)) (q (w 0x4043b4402f8006 0x45e0178003017b 0x198454c8ed10a09 0x24440c98074823b) (w 0x24543b487ad023a 0xc48d80691232 0x2ec391811705f2 0xbc0018047055a))) (q (q (w 0x6bc05e887880eb 0xbe001802f00ea 0x199c5e484e101ed 0x3b4460280410fe2) (w 0x61409e879b0f56 0x235c08e8bfb13ee 0xd7c31a80bb122a 0xcc00182ad1e3e)) (q (w 0x246c0348919005e 0x301203ac103008e 0x4f43a283210296 0x2f6156834114b2) (w 0x261447483390279 0x40c03a80bd01ef 0xd7c05d891511ae 0x1d60178003055a)))) (q (q (q (w 0x199c5e483c10261 0x1e6c7688c050fe2 0x61c0c2813d03c2 0x2ec48a88d7010a) (w 0xcc156835f0c6a 0x122042c0e310f2 0xce414a84a50156 0x261447480f703be)) (q (w 0x3c7c03a8879010a 0x235c156802f0c6a 0xc05d8723122a 0x246c03489190bce) (w 0x3d541ff402f808e 0x14743ee80f5048a 0x13ac2748339088a 0x12940668f1f059e))) (q (q (w 0x11c48a88d70562 0x12639186350176 0x17e203ac3410005 0x1d4167832b0dda) (w 0x3d7a042c00311ae 0x21427440bd8672 0x2f403489190176 0xc023891b0e46)) (q (w 0x33607a8ede810b 0x1bac2518f1f133e 0x245446b80850de6 0x246431a85e70176) (w 0x11c48d80bd00d2 0xebc73140858006 0x1f6c0c287f70f4e 0x3c7c73082d10fba))))) (q (q (q (q (w 0x2f405d891511ae 0x1bcc0658956822f 0x12404283f5022e 0x246431a80330bce) (w 0x246c391800300d2 0x1fc0044049808e 0x4bc160884500b2 0x44c4bf828712f2)) (q (w 0x18d401788c10156 0x11c48d80691232 0x12602480e1028a 0x199c50d89c307fd) (w 0x3342464059848a 0x3c7c1e480591da2 0x139c37584a50946 0x1aea03fc4e912ae))) (q (q (w 0x1482042c1f701ea 0x11cc1f3899f0386 0x2167688ecf010a 0x235c12280750655) (w 0xabc195824680eb 0x198433380750672 0x235c26e80851fd2 0xbc2f380bb122a)) (q (w 0x246c03489190c6a 0x1d63918003008e 0x473187f3075d 0x198433380591002) (w 0x1d6c20c848c80b3 0x1d4c25284a300b2 0x12403f807509d6 0x245446b80330c6a)))) (q (q (q (w 0x179c00180bb0e46 0x11c48d80691232 0x87411389348093 0x4ec06c817d0356) (w 0x349a03ac3630e66 0xb040ea883315ea 0x2344bf8979108a 0xcc02488f50202)) (q (w 0x246401788c100ea 0x136c437873300d2 0x2c8a017c0471236 0x5bc340878f0abe) (w 0x25fc4bc870d035e 0x246c391873706c6 0xbc4898623008e 0x246437780408067))) (q (q (w 0xf1c02d87ab17ba 0x2fec4fb8185027a 0xd7c6ab81031e3e 0xcc46082ad06f2) (w 0x11c48a88d70202 0x244c00186230176 0x1c8c58b4033805e 0xcc01789130c46)) (q (w 0x157c34084f48083 0x1261e384e7155a 0x23041b18041035e 0x1c8c31180331b5e) (w 0x244c00180471236 0x4040244033805e 0x11c48d836312f2 0x1d6a020c02f1226)))))) (q (q (q (q (q (w 0x26bc024c6670832 0x112c3c58c010c2a 0x1d4c25186810abe 0xd2c5938abd09ce) (w 0x1c8c48a88d705f2 0xc15680471236 0x16e0178913078e 0x32c44078de102cd)) (q (w 0x1d0c70785730832 0x245446b84df0dea 0xc05d80470e46 0xbc48983c70066) (w 0x3a5419c8fdc80d3 0x128c30a8049091a 0x1a140348b390dd6 0xc05d891511ae))) (q (q (w 0xbc48983c70066 0x2464600819880d3 0xab42f5806880ff 0x40c0018913037a) (w 0x2304017805b00fe 0x246c01981af0082 0x18540264069808e 0x1a44b285f10dd2)) (q (w 0x6f41e3805b0206 0x235c02088c1055a 0xbc48980030e46 0x244c31081af0066) (w 0x43400a4041805e 0x246c357807e802b 0x3942026c033008e 0x21fc70a865b17f6)))) (q (q (q (w 0x2ec023891511ae 0xcc437888750066 0x17d437780030dd2 0x1c8c0208621078e) (w 0x27ca019c02f1226 0x40401988c10e6e 0x1bbc59c8b270abe 0x1c8c0b785f50d02)) (q (w 0x188402080471236 0xbe0178913078e 0xbe017804d1231 0xce0d581930d21) (w 0x4012020c1d9003d 0x1dcc4b2898315e6 0x1d0439385bd15aa 0x19bc0c585d0808f))) (q (q (w 0x16e0d7887e809b 0x28340f5806d181d 0xcdc52c80e316f6 0x61c73080c3067a) (w 0x1a61568f791ee6 0xae44a381530611 0x68406e406d86c6 0x3e1203fc34702a2)) (q (w 0x2161e3836f0abe 0x23656181cf1cbd 0x2ae0ca81a51719 0x4c00c801d0011) (w 0x1a940ac822e8027 0x1e243c583870e9a 0x87c1b4826c8033 0x15a00ec0870166))))) (q (q (q (q (w 0xd8c287812b002a 0x15c152821e8177 0xd8c2878015050a 0xd2c02d40cb856e) (w 0x21c078801280b7 0x52400940878166 0x16da059c50f0602 0x4045e340cd8a1e)) (q (w 0x4400b800881b3 0x1b743398cca8023 0x54458486a11552 0x1b46b8834500fe) (w 0x4200bc3630e6e 0x154400940118036 0x33418085b30906 0x2bac009401b8a1e))) (q (q (w 0x1b6284855d0af6 0x143c09f812b02bd 0x15ec2c2801280ff 0x6e287801b0602) (w 0x3360cb86750d61 0x9ec05c842d0161 0x2c63408de312ea 0x10e02180810011)) (q (w 0x164c44640b98582 0x3c6017890281bb 0x3d645e8051117d 0xf4a08bc34b0445) (w 0x31c55e411d8106 0x45405440c78696 0x2a60cd873506d2 0x2eca09dc6751d61)))) (q (q (q (w 0x3c6a09ec02d132e 0x3d209fc0150086 0x3724028813f01fa 0x4fe05485110eca) (w 0x540c0804307a5 0x1841a08fb705a6 0x624017853f01da 0x1abc04c80510c26)) (q (w 0x3bda076c0a9027e 0x3844a288e90b96 0x22f409b81390202 0x1ac47d87651e36) (w 0xf1c47a847907e2 0x66c47f413f8c42 0x3b447c88f3027e 0x362076c0a90a22))) (q (q (w 0x5b406cc0eb144e 0x1cdc1b1838902b2 0x2f247ee80e681d7 0x191c07480e30a9e) (w 0x11d41568d6d0682 0x1e5400880eb117a 0x18841e388cf11f6 0xdc47f805d006e)) (q (w 0x62450e40e780ba 0x2a4076842301ce 0xcfc74440a98006 0x39e4748985017a) (w 0x102075c661028d 0x5c40d5811b03ae 0x102076c1930b82 0x1a440938b2b00ca))))))) (q (q (q (q (q (q (w 0x6ac39985c10326 0x10c052803c80cb 0x39246c0810d06da 0x1a640ca81ab129e) (w 0x2961d38536807b 0x4a085c10b0085 0x1a643c9831f00be 0x49e5c980f480bf)) (q (w 0x1a640ca8aa900bd 0x1d202fc1890f26 0x1d61b181ab1bda 0x210407080831a15) (w 0x23d42a381e502d6 0x1ba09fc1dd11fe 0x31143d0406f8792 0x18447941458f9a))) (q (q (w 0x4403a88bd027e 0x1d60ee88f50152 0xf202fc0a900be 0x2a403a803d8022) (w 0x23cc03088f480eb 0x77403a88bd00be 0x262c5ba801880bf 0x1ccc2c383691592)) (q (w 0x2a400cc0110f2a 0x358a02fc00300be 0x1d610e83731dfa 0x269c6038fc50145) (w 0x1e2203ac075060e 0xd2c08083bf1bd6 0x1cd41bc8daf06de 0x1c2c1df817a8147)))) (q (q (q (w 0x40439a850109fe 0xd8c04e413f9b5e 0xf141f8409d8236 0x720a4c46d00e2) (w 0x27403a401d8f2a 0x46c4bf870d06c6 0x7740088765190a 0x1f203ac1dd117a)) (q (w 0xa03ec725055a 0x2e9204ec0751ada 0x151c60280e30a0a 0x3c7c46788fb013a) (w 0x11e42b7813d055a 0x1c9447a80030eca 0x77447f863500ea 0x7447c409d80be))) (q (q (w 0x2742bf850d027e 0x17c0ee88ff0c6a 0x7600180750e4a 0x1bac2528311079d) (w 0x149c27484e70042 0x8647d81010eea 0x33c330889b0919 0x15e57f805680eb)) (q (w 0x2dbc23f85471521 0x23d447f86351082 0x44c4bf870d00be 0x2760ee83750e6e) (w 0x2746eb8f931a75 0x44c4bf82ab057e 0x22f400e801106ea 0xd04033409d83ba))))) (q (q (q (q (w 0x3bbc3fd8b7a80cf 0x27dc50d81e710e2 0x4fe1568f1f130a 0x199c0a8c7431cad) (w 0x3043af802b01c6 0x151c0b581471836 0x23fc46788fb0682 0x274156835f11ea)) (q (w 0x740ee88f300be 0x1e544be402b8006 0x2760ee802b117a 0x35b407181510ebd) (w 0x344298846d0682 0x1afc35e84690836 0xda46a481850d02 0xab41af8795027e))) (q (q (w 0x233c47d8765013a 0x74479802b0c6a 0x7602f81dd11fe 0x743ca827b1315) (w 0x3ea00ec0030056 0xae3af875d0a92 0x300a04ec2ad1e3d 0x1e4c06e40d18672)) (q (w 0x6bc79240dd803a 0x188c390802112f2 0x2232010c1dd00be 0x743c980210abe) (w 0x37447988f911ea 0x3214051402183ba 0x188c39087930006 0x740ee805f0eca)))) (q (q (q (w 0x28c04288f28147 0x23e43118021117a 0x77402f801d0f26 0x743c980110d66) (w 0x23cc1e380c68043 0x1e4c00180a306f2 0x8402f8623003a 0x77447c88bd03ba)) (q (w 0xa7c1e380d8810b 0x21c3d1838911e6 0x23e43c9801101de 0x122400b83630e6e) (w 0xd8c15b84590026 0x1e4c47c8623010a 0x774010805f003a 0x1e4c1b48d48802f))) (q (q (w 0x8400e80170d32 0xf4a00ecd7b002f 0x142c06d4021833a 0x84c0848ed080bf) (w 0x21e38b81c0810b 0x38c3ed81490f4d 0x5ac0a38c051fd6 0x28e2b783410a8e)) (q (w 0x22063c13d08f2 0x48402140d981f2 0x26e0ca81ab0136 0x7406dcdd31201) (w 0x6e40f540dd8eda 0xebc27e407180e2 0x207c0c281090fea 0xce405b8a1b1752)))))) (q (q (q (q (q (w 0x1d0410982af1da2 0x26a05bc5350a86 0x64c2ee409b8022 0x1214245801281df) (w 0x15dc2be80a08213 0x4cc08780428143 0x4ac0bc41218272 0x1b209cc50d02ee)) (q (w 0xcfc3eb413f8f2e 0x4411741518672 0x57e0088b7082a7 0x358a0b4c01111b1) (w 0x446f9416d8022 0x5c6008875482df 0x10a008c01103b5 0x45409b86a301e6))) (q (q (w 0x21e07c8086826f 0x1c3c6a5819d0bc1 0x366472f80090dfa 0x46c39e857d1b46) (w 0x3540f641798a1a 0x154c00940d58366 0x3ba050c57d0142 0x1822077c5c10e2e)) (q (w 0x5ee2e081ab0326 0x1afc33e868513f1 0x189479241858d82 0xc3405c80408317) (w 0x10639d81950356 0x190a05cc0f301b1 0xf4c02281ab076e 0x3e40b080890392)))) (q (q (q (w 0x4ca022c15d0106 0x10a044c1cb0172 0x8ac09d40d9821a 0x3e617e84d281e7) (w 0x2e209dc1090929 0x159430b407b80f6 0x1cec0bd415d8ac2 0x9f476584b882f7)) (q (w 0x2f42ad80d0832f 0x1c09e80a28333 0x3532051c47903ee 0x30e418a413d8a6a) (w 0x183c3f98c230282 0x9c40087e5030a 0x1e40df402787e2 0x50639c880a80f3))) (q (q (w 0x17da0c2c76d1201 0xfba0d0c3cb0372 0x68e30788011db6 0x2c1458e80931321) (w 0x48e0ea81228127 0x2b544cf88db1321 0x4b47f783ab098e 0x2f41e387210c42)) (q (w 0xdc427083ee834b 0x401680250dea 0x261415680e71006 0x647481510f9a) (w 0x9625487170009 0x1638b83410009 0x38cc24f81491b75 0x200c0b186f51296))))) (q (q (q (q (w 0x261405e81510f6a 0xcc438f800711d2 0x218404f82ad0e82 0x148a073cc37014a) (w 0x3240dd81971c86 0x3263a083310e46 0x2ab446d80bf00b1 0x6943418d6b056a)) (q (w 0x3c39084511fde 0x374479400f878e 0x7448340bf91ea 0x2644874149925a) (w 0x246c06e890e8133 0x15dc0094163802e 0x129c1fd86e4832f 0x26840f641a58ffe))) (q (q (w 0x6be3a0871f1812 0x6c63288bc51229 0x6d6481801d1235 0x200c37a80c50349) (w 0x54c18987d70436 0x1c7c35784b5019a 0x15b42b389ae818b 0x12c082804f01a6)) (q (w 0x6343eb8155028a 0x261405e88e90002 0x12e3a081730e46 0x8fa069c68d0c55) (w 0x16f402641058296 0x4b40a182ee809b 0x18847f783c70756 0xfac20f87628287)))) (q (q (q (w 0x27fa0a2c4710a86 0x3420a5c7410816 0x1f6c31c871f016e 0x2de31c805101ca) (w 0x21403b80d5133d 0x35631c83ab015a 0x3540c38a1b008d 0x4b41d587e5016e)) (q (w 0xf1c31c80511fde 0x32f46488128808f 0xf1c028872301f6 0x51205bc7dd0fee) (w 0x18e400380b70682 0x151c06840b7878e 0x2d346e5818a81ab 0x52c03b80ac81cb))) (q (q (w 0xeac023804d0306 0x18e40288fef025a 0x5944744047878e 0x13c6ef404d93ee) (w 0x1724166404f90fe 0x249400e890480ef 0x243400e8936815b 0x23dc01988bc8253)) (q (w 0x52e00b8900825b 0x37520a9c5431929 0x1bb41984107820e 0xd040c741559e3e) (w 0x36bc6288e7a82cb 0xd04452418d8c3e 0x6963168904831f 0x6e67998dfb0136))))))))) (q (q (q (q (q (q (q (w 0x24340dec78d0081 0x5ec01980ed08ba 0x5e40b841bf8e76 0x6e40df8913120e) (w 0x5fa0b8c6330c26 0x2e4a0bcc1a50e72 0x5c40bc8b9517ae 0x2d20bccf331e6e)) (q (w 0x243402e80cd0312 0x28205ac17901e2 0x2860d6805f0aee 0x170405580c51ad9) (w 0x59c41282ad0e72 0x18c2e2874102e6 0x2fa055c915036a 0x230405580bf8eda))) (q (q (w 0x5e40b780ab9232 0x23e205ac171016a 0x24ac09f80c58eda 0x18cc05a8913120e) (w 0x6e3cb801a816b 0x176078890d00ba 0xd0459440cd82de 0x524495879700da)) (q (w 0xa0a036c05d019a 0x1dc027853b0ffa 0x3de41f080e312be 0x1c6b683410eda) (w 0x1d040b982ad122a 0x26c46081b50e3e 0x1b448889191226 0xbd4482404f80ba)))) (q (q (q (w 0x5c05d836680bb 0x13c078805d121e 0x247203bc16f00bb 0x1de027807705ea) (w 0x143409c812b1479 0x26c05289008137 0x740278077015a 0x1c5ab405d80ba)) (q (w 0x1740da8911122a 0x1e3441a404f809e 0x5ec0198f0b0d4e 0x17040c9873b0356) (w 0x1561a080548067 0x5bc02ec06d016a 0x2bfc4ef80fe80ef 0x46c03f8cd3024a))) (q (q (w 0x26e28688c50282 0x26c5eb802511f1 0x13c03b87410682 0x612012c05d0a1a) (w 0x7401281490142 0x13c03686af00ba 0x1ce407680aa804b 0x9402780f11226)) (q (w 0x46457788f4809f 0x3c40da8913009e 0x6c0174025804a 0x13c03f88ca809f) (w 0x3640d3405d805e 0xd440ca81ab0082 0xdc26d805d11fe 0x9202ec025005e))))) (q (q (q (q (w 0x42c099404f809e 0x18c02580e11c3e 0x13c49789230c5a 0x9401780070a1e) (w 0x16c0e3404b80ba 0x6243cb8e4b0712 0x17402588ff032a 0x12e012802f006e)) (q (w 0x143c0958cc30111 0x34da02dc02f009f 0x13422886670a76 0x247c1a083e112be) (w 0x94003806305ea 0x136025802500b6 0x12c02682f511ed 0x12e012802f006e))) (q (q (w 0xc40868043003d 0x6540d5803d0082 0xdc027814a803f 0xf6012802f0096) (w 0x10601b801b0295 0x143c4928165126d 0xbc01b814b1bf6 0x12c01e80410032)) (q (w 0x22200cc025005e 0x640d6803d8222 0x106012802f0a1e 0x6f2019c0650065) (w 0x4b4019817b08ba 0xf4a019c5c506a2 0x392c0af80f30102 0x3b12025c1890f2e)))) (q (q (q (w 0x25c581806f005a 0x1c03580830376 0x5c480874109b6 0x3542026c633006e) (w 0x1340978101049e 0x18cc000840d01c2 0x1f2c622804b11fe 0x1d04031817302ce)) (q (w 0x5c48088fb0066 0x642e281930082 0xdc39184db000e 0xf2000c025005e) (w 0x108c00cc50f0256 0x9426d802f0002 0x38aa012c0610003 0x740ca8189023a))) (q (q (w 0x2b433080990252 0x36fc32f818101de 0x42a38341028e 0x5d41e9402f8bce) (w 0x1cc1f940338106 0x184017403d88f6 0x2332017c5e70002 0x7e00f81891a0e)) (q (w 0x2e40d68111025d 0x5d40a380391442 0x1664714883b0106 0x7c0cf85e70002) (w 0x46e9802f096a 0x142c09b401f8bce 0xe60cf88be805f 0x5c4808aa7121d)))))) (q (q (q (q (q (w 0x941f64041803e 0x37400f85e7055a 0x9600f85e70002 0xacc75785c50441) (w 0x56c0d888bd024e 0x5c3f58025000e 0x402085670b32 0x24fa020c01f0bce)) (q (w 0x284c2b38a791192 0x9402080388097 0x179c000801f01ba 0x6600c80f0803f) (w 0x1e2012c0fd00c2 0x29c11985f51842 0x1b0460e86e90ea6 0x150c2a280491da2))) (q (q (w 0x291c01383f1083e 0x232c09e8479023e 0xf1c46380070336 0x25ba01cc01f118a) (w 0x2c9c2af8a510a62 0x2241a081011292 0x233401c80f10a1e 0x7c20088c51f6e)) (q (w 0x249201cc025096a 0x29440c88b3902ba 0x151c1a08033028a 0xf1c35780071c56) (w 0x66c018801f125a 0xe403f80f1096a 0x190c1db814e8063 0x1bfc0ac816107a6)))) (q (q (q (w 0x44c4bf80111e62 0xd8c05c80430012 0x4600f817d002a 0x291c0138667028d) (w 0xf1c09e8479023e 0x101c008892d126e 0x7c20080070062 0xe403f80f1096a)) (q (w 0x10c01080088023 0x3ee40c4817d002a 0x443098f331b92 0x5b2008c01f0072) (w 0x6741db86cd0abe 0x197c69080450162 0x51c2a38843015a 0x20a405d8e2901d6))) (q (q (w 0x243c00a804302fa 0x22fc02984790d5e 0x440a48099004a 0x866e98011803e) (w 0x5343e58fef0fc5 0x3c8c1e3868d0756 0x18446288c71f6e 0x9600f80070ace)) (q (w 0x3c200cc0110032 0x4403f80279ba6 0x274c04440118032 0x84481850f0256) (w 0xec48040118022 0x18c47d81428033 0x40788351006e 0x2a40038019004a))))) (q (q (q (q (w 0x62010c01f0022 0x6600f80110152 0x7c000804b11f1 0x6401082eb0022) (w 0x966e980188003 0x23fc3cb818917e5 0x7c20086210016 0xdc00080190042)) (q (w 0x6008802501e2 0x600080110839 0x46000802f01b9 0x46b680e10241) (w 0x143428581c48033 0x6600880010032 0x4ac044810f0019 0x44460850d02ee))) (q (q (w 0x22f2006c0010032 0x23343a0800d1542 0x36000801d0032 0x242008cfd70001) (w 0x446768043011a 0x36000800d003e 0x136c285850d017d 0x634000c001001a)) (q (w 0x374489400d8d06 0x285420a80fa8023 0x16442c581530026 0xd2c1a680d70fba) (w 0xde46ab8ec31392 0x27c04e8007036e 0x6608a87410002 0x1c5c26780fb16e5)))) (q (q (q (w 0x22c4888f6b082a 0x35c2c085910b16 0xde46ab834b069a 0x454000809f013a) (w 0x244a00fcdd30952 0x1abc6e9801f027e 0x23d420a80d28043 0x157c2c0808b1e46)) (q (w 0xd2c1a680d70fba 0x6dc1bc8d571392 0x404f809d000e 0x3740628025822a) (w 0x39ea010c6af0042 0xbe000887d0d1a 0x118c04a82cb00e1 0x1f5c015802f1dda))) (q (q (w 0x244c6a78379069a 0x142c6e988f5122a 0x27c3a080210a1a 0x404e86af000e) (w 0x58c7b5818e8043 0x35c2c085910b16 0x142c0b1402b89b6 0xd2c056802b0a1a)) (q (w 0x36bc1bc8d570202 0x136c010802b925a 0xab4000801d1a22 0x6400f80248043) (w 0x1448e400d801a 0x1600084a902ae 0x1604073811701ad 0x1406e88f91226))))))) (q (q (q (q (q (q (w 0x45400689271256 0x7468884db0e82 0x42002c0210002 0x252006c50b0a1a) (w 0x246477686830342 0xbc3eb8dd311ea 0xde44e4834d013a 0x1434285800d036e)) (q (w 0x3444003809f000a 0xac0008021003a 0x7468884db055a 0x374c46640058002) (w 0x46002801d001b 0x1e5c1a58d6b1195 0x8942c0897b01ae 0x7446680111182))) (q (q (w 0xcbc08a8005118a 0x3744604011800a 0x14008850d0a16 0x461a08f72800b) (w 0x367438b8dd3015a 0x45445c8d990026 0x2e439c800109b6 0x142c00284a90586)) (q (w 0x1c5c00889108033 0x33746cc80131b3a 0x2e400c81151172 0x428584a90586) (w 0x374008c0050e72 0x1db40b788f48027 0x4600280110026 0x4e008813f065d)))) (q (q (q (w 0x21c014819700bd 0xb0c55f88c30172 0x1400084a902ae 0x4400988cb0a1a) (w 0x74008800c800b 0x2304002832e801b 0x58a002c011001a 0xb0402b850b1ba6)) (q (w 0x39a466e811b1302 0x136c002873d06c2 0x337402b850b038a 0xd844c08e690582) (w 0x18e4002873d0236 0x36e409d40058002 0xda44e6857b0aa6 0x363ca89710036))) (q (q (w 0x24246e980c70131 0x404e8005000e 0x21c401e8c0e8023 0x40c74680f7005a) (w 0x1c19c81511a1e 0x30c000809d055a 0xab400081871ee6 0x51427185a08027)) (q (w 0x208443c86710836 0x3a406887ab16f6 0x151c1a0814701c6 0x27400380131ada) (w 0x374c00082ad06be 0x1c03340138022 0x405180128033 0x37a410c89268027))))) (q (q (q (q (w 0x194c4998c15080e 0x446e980130ca2 0x2432008c001000a 0x44078801b00aa) (w 0x22cc0d14013800a 0x257c01f853b0a9e 0x1f407080e301d2 0xd7c0038d6d0682)) (q (w 0x1c0348001055a 0x44078850f096a 0x760098001000a 0x3c400e801b125d) (w 0x1d9a00ec0050022 0x35b403e80e301d2 0x4156835f000e 0x3c4287800102ae))) (q (q (w 0x157c6be401f800a 0x2ffc6198be90a62 0x3c4287801d003e 0x7600980050022) (w 0x24da00fc0df0165 0x3c4287801b001a 0x1471a801d0022 0x1c3d08034801b)) (q (w 0x8433382508043 0x1eac3fb81310782 0x38407180e9007e 0x1c6b6834100fa) (w 0xab4009835f096a 0x143c000800d02ae 0x1471a801101e2 0x2fa43ca89ca8027)))) (q (q (q (w 0x34009893317fe 0x44078850f003a 0x9a006c0051c6a 0x34465801b000a) (w 0x1bcc78f80b68023 0x2ce40c5825f01aa 0x22fc46380011f1e 0x1410c88c501e2)) (q (w 0x232c4618011119a 0x1bc478f4013801a 0x35434080b71bd2 0xd5c072878b0366) (w 0x86446280130abe 0x231c0008e351186 0x444668793117e 0x1400680f11196))) (q (q (w 0x4c1a083948027 0x4e002800101e2 0x1e4c009850f003d 0x344658011119a) (w 0x8430785c68023 0x38c0748a510cce 0xd040b58547028e 0x27bc2b2813d000e)) (q (w 0x38d425a88c70022 0x1400688bf01e2 0x1bbc49d899e8027 0x17441d1875700ea) (w 0x2bf409a8a1b14aa 0x61c5d68661019e 0x231c00380f10026 0x440aa800d117e)))))) (q (q (q (q (q (w 0x4e00080051c6a 0x14c41d88e0701f1 0x2f4068819901c2 0x42200ec7170a1e) (w 0x23343ca89cd0af6 0x74c41d801d0192 0x143c0ab88c30e2e 0x231c45f80110026)) (q (w 0x1400384b5001a 0x1420e800d8002 0x4402880da8023 0x14006801701e2) (w 0x257c082890a8027 0x35b41a0807d01c6 0x23ec156835f000e 0x407a801100a2))) (q (q (w 0x140098017084a 0x3a8442a400d801a 0x14c6e980988023 0x42009c005001a) (w 0x6a4421801501c2 0x1c5c4af8429121e 0x4c3578bad120a 0x402985990a8e)) (q (w 0x461a0800d000a 0xd040088e7d11e5 0x6cc2fa4011800a 0x82009c3c7016e) (w 0x199c6f3827d015e 0x5623c80190182 0x212407281b3016d 0x1c5c78b879306c6)))) (q (q (q (w 0x374c0068847109e 0xd045378bf11c52 0x51c32f80d1020e 0x3c42a38c1b0302) (w 0x443918001000a 0x4439180128033 0x1ac449640138002 0x1e4c047401d924a)) (q (w 0x197c6e98019003a 0x4c60d8181028e 0x41c06889db0dd2 0xd045f8854714de) (w 0x6600280f10002 0xedc0b48fa50921 0x24dc2e083630046 0x644958923109a))) (q (q (w 0x38a46e9800d0026 0x41c1a08a6f17e2 0x197c0b580e101a2 0x6044ed86e9028e) (w 0x1407885471836 0x3a407180150002 0x151c0b5814717e2 0x400280f10682)) (q (w 0x5600d80138022 0x14ec2a780850125 0x257c0c181af1166 0x3c6c49b806b008e) (w 0xc9c5f880150196 0x3417580070682 0x44009850f0002 0x118403d8f1a802b))))) (q (q (q (w 0x16200cc50f109e 0x324401821507b6 0x3c333853b1002 0x1d041f0895f08a2) (w 0x14400682eb000e 0x4c2878327002a 0x4391834117e2 0x32c00c400f8022)) (q (w 0x4006871703a6 0x3c00a86af0026 0x6406589248033 0x1abc1a08327001e) (w 0x34009850f002a 0x3f9c7a8400f8002 0x3c408983610f2e 0x1c0238dd311f2))) (q (q (w 0x23ec00b89010002 0x3c47f800d000a 0x2fd2002c01100a2 0x240978f311eee) (w 0xb040c080e10cbe 0x2f476883390dfe 0x1cec064830b1436 0x23e408983610246)) (q (w 0x240447d80050016 0x1c8c028800f002e 0x1c00682eb0022 0xc00086390002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h60 h62 h64 h76 h79 h92 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1031,(R u101 Z1889 101),Z2630⟩,⟨⟨(R u76 Z181 76),Z4010,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1194,Z2035,Z2806⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,Z1379,Z2219,(R u121 Z2935 121)⟩,⟨Z883,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u79 Z2415 79),Z3252⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 Z1225 96),(R u57 Z2074 57),Z2841⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z927,(R u36 Z1723 36),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1960 37),Z2686⟩,⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1277 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u79 Z657 79),(R u62 (R u14 Z1519 14) 62),(R u14 Z2342 14),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z959,(R u36 Z1770 36),(R u121 Z2516 121),Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u62 Z2764 62)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R Z1336 u92 92),Z2185,Z2911⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 (R u79 Z1585 79) 96),Z2383,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z992,(R u36 Z1819 36),Z2591,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3701,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1038,(R u101 Z1894 101),Z2642⟩,⟨⟨Z285,Z4018,Z285,Z285⟩,(R Z1203 u32 32),Z2051,Z2814⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4127,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1389 u92 92),Z2250,(R u121 Z2939 121)⟩,⟨Z899,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2420,Z3260⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u36 Z2659 36)⟩,⟨⟨Z373,Z4040,Z373,Z373⟩,Z1231,(R u121 Z2093 121),Z2852⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,(R u85 Z1482 85),(R u101 Z2316 101),(R u57 Z3011 57)⟩,⟨Z932,(R u36 Z1727 36),Z2467,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1294,Z2154,Z2890⟩,⟨(R u14 Z677 14),(R (R Z1551 u78 78) u126 126),(R u62 Z2346 62),(R u57 Z3118 57)⟩,⟨Z969,(R u36 Z1774 36),Z2548,Z3496⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,(R u85 Z1158 85),Z2011,(R u62 Z2768 62)⟩,⟨⟨(R u14 Z476 14),Z4094,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1340 u92 92),(R (R Z2193 u44 44) u171 171),(R u57 Z2923 57)⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 (R u79 Z1589 79) 96),Z2390,Z3226⟩,⟨(R Z1012 u148 148),(R u36 Z1831 36),Z2606,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),(R u101 Z1901 101),Z2646⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,(R u96 Z1216 96),(R Z2058 u100 100),Z2827⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4133,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1393,(R (R Z2270 u100 100) u124 124),(R u121 Z2943 121)⟩,⟨Z908,(R u37 (R u1 Z1672 1) 37),(R u79 Z2426 79),Z3298⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1937 101),(R u36 Z2663 36)⟩,⟨⟨(R Z400 u80 80),Z4044,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1245 57),(R u121 Z2106 121),Z2860⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4155,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R u85 Z1493 85),Z2329,(R u57 Z3015 57)⟩,⟨Z941,Z1755,(R Z2483 u80 80),Z3380⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R Z1983 u167 167),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2165,Z2902⟩,⟨(R u14 Z685 14),(R (R Z1574 u15 15) u32 32),Z2356,(R Z3155 u126 126)⟩,⟨Z980,Z1791,(R (R Z2563 u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4001,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1168 85),(R u36 Z2022 36),Z2776⟩,⟨⟨(R u76 Z488 76),Z4102,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1355,Z2201,(R u57 Z2927 57)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1596 79),(R Z2404 u15 15),(R (R Z3232 u64 64) u191 191)⟩,⟨Z1016,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2615 u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u37 Z1907 37),Z2651⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1220,(R Z2063 u100 100),Z2837⟩,⟨⟨(R u76 Z547 76),Z4137,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1456 21),(R u37 Z2287 37),(R u121 Z2981 121)⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),Z2435,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3901,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u60 (R u36 Z2667 36) 60)⟩,⟨⟨(R Z404 u80 80),Z4051,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1265 121),Z2135,Z2875⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u62 Z1507 62),(R u14 Z2336 14),(R u121 Z3039 121)⟩,⟨Z946,(R Z1760 u100 100),(R Z2487 u80 80),Z3428⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4086,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1322,Z2169,Z2907⟩,⟨(R (R u14 Z697 14) u142 142),(R u96 Z1580 96),(R (R Z2379 u78 78) u126 126),(R u62 Z3178 62)⟩,⟨Z985,Z1811,Z2583,Z3522⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4006,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1180,(R u36 Z2028 36),Z2798⟩,⟨⟨(R u76 Z500 76),Z4117,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R Z1364 u28 28) u155 155),Z2211,(R u121 Z2931 121)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1634 96),Z2411,(R (R Z3236 u64 64) u191 191)⟩,⟨Z1022,(R u37 Z1878 37),(R Z2620 u179 179),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1034,(R u101 Z1890 101),Z2632⟩,⟨⟨(R u76 Z184 76),Z4015,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1195,Z2045,Z2811⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,Z1381,Z2220,(R u121 Z2936 121)⟩,⟨Z894,(R u96 (R Z1654 u92 92) 96),Z2416,Z3257⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u37 Z1915 37),(R u60 Z2656 60)⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1226 96),(R u57 Z2076 57),Z2849⟩,⟨⟨(R u79 Z555 79),Z4144,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z928,(R u36 Z1724 36),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1280 121),Z2144,Z2886⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 (R u14 Z1520 14) 62),(R u62 Z2343 62),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z962,(R u36 Z1771 36),Z2537,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),(R u101 Z1999 101),Z2765⟩,⟨⟨(R u14 Z465 14),Z4091,(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1337 u92 92),Z2188,(R u57 Z2919 57)⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 Z1586 96),Z2385,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z995,(R u36 Z1821 36),Z2592,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3703,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),(R u101 Z1895 101),Z2643⟩,⟨⟨Z289,Z4020,Z289,Z289⟩,(R Z1206 u32 32),Z2052,Z2815⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4128,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z1390 u92 92),(R u76 Z2253 76),(R u121 Z2940 121)⟩,⟨Z901,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u79 Z2421 79),Z3261⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u101 Z1934 101),Z2660⟩,⟨⟨Z385,Z4041,Z385,Z385⟩,Z1235,(R u121 Z2096 121),Z2855⟩,⟨⟨(R u76 Z600 76),Z4150,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u85 Z1487 85),(R u101 Z2320 101),(R u57 Z3012 57)⟩,⟨Z933,(R u36 Z1728 36),Z2472,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1305,Z2155,Z2893⟩,⟨(R u14 Z678 14),Z1553,(R u14 Z2347 14),(R u121 Z3143 121)⟩,⟨Z970,(R u36 Z1775 36),Z2554,Z3500⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u85 Z1159 85),(R u36 Z2016 36),Z2769⟩,⟨⟨(R u14 Z477 14),Z4095,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1341,(R (R Z2194 u44 44) u171 171),(R u57 Z2924 57)⟩,⟨(R u79 Z776 79),(R u79 Z1591 79),Z2394,Z3227⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2607,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),Z2647⟩,⟨⟨(R u79 Z331 79),Z4025,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u96 Z1217 96),(R Z2059 u100 100),Z2829⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4134,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1447,Z2276,(R u121 Z2944 121)⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),(R u79 Z2427 79),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨(R Z401 u80 80),Z4045,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1248 57),Z2112,Z2862⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4160,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z1496,Z2330,(R u121 Z3036 121)⟩,⟨Z943,Z1756,(R Z2484 u80 80),Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1313 u58 58) u154 154),Z2166,Z2903⟩,⟨(R u14 Z687 14),(R (R Z1576 u15 15) u32 32),Z2366,(R u62 Z3166 62)⟩,⟨Z981,Z1808,(R (R Z2565 u58 58) u178 178),Z3517⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4002,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1169 85),(R u36 Z2023 36),Z2791⟩,⟨⟨(R u76 Z489 76),Z4114,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1358,Z2203,(R u57 Z2928 57)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1597,(R Z2406 u15 15),(R (R Z3233 u64 64) u191 191)⟩,⟨Z1018,(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2616 u179 179),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u60 Z2652 60)⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,Z1221,Z2064,Z2838⟩,⟨⟨(R u76 Z548 76),Z4140,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1458 21),(R u37 Z2290 37),(R u121 Z2982 121)⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2437,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),Z1957,Z2674⟩,⟨⟨(R Z405 u80 80),Z4052,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨Z618,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z2339 14) 62),(R u121 Z3040 121)⟩,⟨Z954,(R Z1761 u100 100),Z2488,Z3430⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),Z4087,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1331,Z2170,Z2908⟩,⟨(R u79 Z765 79),(R u96 (R u79 Z1582 79) 96),(R (R Z2380 u78 78) u126 126),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z988,(R Z1813 u100 100),Z2588,Z3524⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4007,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1182,(R u36 Z2029 36),(R Z2801 u126 126)⟩,⟨⟨(R u76 Z501 76),Z4118,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1365 u28 28) u155 155),Z2214,(R u121 Z2932 121)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1636 96),(R u79 Z2412 79),Z3240⟩,⟨Z1025,(R u37 Z1879 37),Z2626,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1036 u92 92),(R u101 Z1891 101),Z2639⟩,⟨⟨(R Z190 u100 100),Z4016,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1198,Z2046,Z2812⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,Z1384,Z2221,(R u121 Z2937 121)⟩,⟨Z897,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u79 Z2417 79),Z3258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1065 85),(R Z1931 u166 166),(R u36 Z2657 36)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,Z1227,(R u57 Z2080 57),Z2850⟩,⟨⟨(R u79 Z556 79),Z4147,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1478 85),(R u101 Z2310 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z929,(R u36 Z1725 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R Z2695 u124 124)⟩,⟨⟨(R u1 Z415 1),Z4058,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1282,Z2147,Z2888⟩,⟨(R u14 Z672 14),(R u96 Z1527 96),(R u14 Z2344 14),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z967,(R u36 Z1772 36),Z2541,Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),(R u101 Z2000 101),Z2766⟩,⟨⟨(R u14 Z466 14),Z4092,(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1338 u92 92),(R (R Z2191 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 (R u79 Z1587 79) 96),Z2387,Z3211⟩,⟨Z1001,(R u36 Z1822 36),Z2593,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u101 Z1896 101),Z2644⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4021,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u96 Z1213 96),Z2053,Z2823⟩,⟨⟨(R u76 Z541 76),Z4129,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1391 u92 92),(R u76 Z2256 76),(R u121 Z2941 121)⟩,⟨Z903,Z1659,(R u79 Z2424 79),Z3262⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u57 Z1239 57),(R u121 Z2100 121),Z2856⟩,⟨⟨(R u76 Z606 76),Z4153,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u85 Z1488 85),(R u101 Z2322 101),(R u57 Z3013 57)⟩,⟨Z934,Z1729,Z2475,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u37 Z1973 37),Z2700⟩,⟨⟨(R Z429 u137 137),Z4064,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2158,Z2895⟩,⟨(R u14 Z683 14),Z1566,(R u62 (R u14 Z2348 14) 62),(R u121 Z3144 121)⟩,⟨Z971,Z1782,Z2560,Z3501⟩⟩,⟨⟨⟨Z147,Z3999,Z147,Z147⟩,(R u85 Z1166 85),(R u36 Z2017 36),(R u62 Z2770 62)⟩,⟨⟨(R u14 Z478 14),Z4096,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1352,(R (R Z2195 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨(R u14 Z792 14),Z1592,Z2399,Z3228⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2610,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),Z1905,(R u60 Z2649 60)⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,Z1218,(R Z2060 u100 100),Z2830⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4135,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u21 Z1449 21),(R u37 Z2278 37),(R u121 Z2945 121)⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R u79 Z2428 79),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R u60 Z2665 60)⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,(R u57 Z1251 57),Z2117,Z2863⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4161,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1500,(R u62 Z2332 62),(R u121 Z3037 121)⟩,⟨Z944,Z1757,(R Z2485 u80 80),Z3425⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R u101 Z1986 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2167,Z2904⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1577 u15 15) u32 32),(R Z2376 u126 126),(R u62 Z3167 62)⟩,⟨Z982,Z1809,(R (R Z2567 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4003,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1170 85),Z2025,Z2792⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,(R (R Z1362 u28 28) u155 155),Z2204,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1598 79),(R Z2408 u15 15),(R (R Z3234 u64 64) u191 191)⟩,⟨Z1019,(R u37 Z1873 37),(R Z2618 u179 179),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u36 Z2653 36)⟩,⟨⟨(R u79 Z343 79),Z4030,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1222 96),(R u57 Z2067 57),Z2839⟩,⟨⟨(R u79 Z550 79),Z4141,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1461 21),(R u37 Z2291 37),Z2999⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),Z2439,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),Z1958,Z2677⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z644 u5 5) u15 15),(R u14 Z1517 14),Z2340,(R u121 Z3041 121)⟩,⟨Z956,(R Z1762 u100 100),(R u57 Z2490 57),Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3989,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1334,Z2181,Z2909⟩,⟨(R u79 Z768 79),(R u96 Z1583 96),(R (R Z2381 u78 78) u126 126),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z989,(R Z1814 u100 100),Z2589,Z3525⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4008,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1189,(R u36 Z2030 36),(R Z2803 u126 126)⟩,⟨⟨Z505,Z4119,Z505,Z505⟩,(R (R Z1366 u28 28) u155 155),Z2217,(R u121 Z2933 121)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1641 96),Z2413,Z3245⟩,⟨Z1027,(R u37 Z1885 37),Z2627,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1037 u92 92),(R u101 Z1892 101),Z2641⟩,⟨⟨(R Z270 u5 5),Z4017,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1201,Z2047,Z2813⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4126,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1388 u92 92),Z2222,(R u121 Z2938 121)⟩,⟨Z898,(R u96 (R Z1656 u80 80) 96),(R u79 Z2418 79),Z3259⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u60 Z2658 60)⟩,⟨⟨Z370,Z4039,Z370,Z370⟩,(R u96 Z1228 96),Z2086,Z2851⟩,⟨⟨(R u79 Z557 79),Z4148,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1481 85),(R u101 Z2311 101),(R u57 Z3010 57)⟩,⟨Z930,(R u36 Z1726 36),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3325⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2152,Z2889⟩,⟨(R u14 Z674 14),(R u96 Z1537 96),(R u62 (R u14 Z2345 14) 62),(R u57 Z3117 57)⟩,⟨Z968,(R u36 Z1773 36),Z2547,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2009,(R u62 Z2767 62)⟩,⟨⟨Z469,Z4093,Z469,Z469⟩,Z1339,(R (R Z2192 u44 44) u171 171),(R u57 Z2922 57)⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 Z1588 96),Z2388,Z3225⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z1825 36),Z2594,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u101 Z1898 101),Z2645⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4023,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1215,Z2057,Z2824⟩,⟨⟨(R u76 Z542 76),Z4132,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1392 u92 92),(R u76 Z2262 76),(R u121 Z2942 121)⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),Z2425,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u60 Z2662 60)⟩,⟨⟨Z398,Z4043,Z398,Z398⟩,(R u57 Z1242 57),(R u121 Z2102 121),Z2859⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4154,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u85 Z1490 85),Z2325,(R u57 Z3014 57)⟩,⟨Z936,Z1737,Z2478,Z3352⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3917,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u37 Z1974 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4081,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2164,Z2896⟩,⟨(R u14 Z684 14),Z1571,(R u62 (R u14 Z2349 14) 62),(R u121 Z3150 121)⟩,⟨Z972,Z1785,(R (R Z2562 u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4000,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1167 85),Z2019,(R u62 Z2771 62)⟩,⟨⟨Z479,Z4101,Z479,Z479⟩,Z1353,Z2198,(R u57 Z2926 57)⟩,⟨Z830,(R u79 Z1595 79),Z2403,Z3231⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2613,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1052 21),(R u37 Z1906 37),(R u36 Z2650 36)⟩,⟨⟨(R u79 Z334 79),Z4027,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1219 96),(R Z2062 u100 100),Z2832⟩,⟨⟨(R u76 Z546 76),Z4136,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1452 21),(R u37 Z2281 37),(R u121 Z2980 121)⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2429,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R u36 Z2666 36)⟩,⟨⟨(R Z403 u80 80),Z4049,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1256,Z2124,Z2872⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4164,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,(R u14 Z1506 14),(R u62 Z2335 62),(R u121 Z3038 121)⟩,⟨Z945,Z1758,(R Z2486 u80 80),Z3427⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1319,Z2168,Z2906⟩,⟨(R (R u14 Z696 14) u142 142),(R (R Z1578 u15 15) u32 32),(R (R Z2378 u78 78) u126 126),(R u62 Z3168 62)⟩,⟨Z983,Z1810,Z2571,Z3521⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4004,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1171 85),Z2026,Z2795⟩,⟨⟨(R u76 Z499 76),Z4116,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1363 u28 28) u155 155),Z2205,(R u121 Z2930 121)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1599 79),Z2409,(R (R Z3235 u64 64) u191 191)⟩,⟨Z1021,(R u37 Z1875 37),(R Z2619 u179 179),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u37 Z1911 37),Z2654⟩,⟨⟨(R u79 Z344 79),Z4033,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 Z1223 96),(R u57 Z2070 57),Z2840⟩,⟨⟨(R u79 Z551 79),Z4142,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1462 21),(R Z2299 u173 173),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z926,Z1712,Z2444,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3905,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u37 Z1959 37),Z2680⟩,⟨⟨(R u1 Z408 1),Z4055,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u79 Z656 79),(R u62 Z1518 62),(R u62 Z2341 62),Z3105⟩,⟨Z957,Z1765,Z2511,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2753⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R Z1335 u92 92),Z2183,Z2910⟩,⟨(R u79 Z769 79),(R u96 Z1584 96),Z2382,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z990,(R Z1815 u100 100),Z2590,Z3545⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4009,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1192,Z2031,(R Z2804 u126 126)⟩,⟨⟨(R Z510 u78 78),Z4120,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1367 u155 155),Z2218,(R u121 Z2934 121)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1647 96),Z2414,Z3247⟩,⟨Z1028,(R u37 (R Z1888 u5 5) 37),Z2629,Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
