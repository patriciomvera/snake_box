import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 35738221944865) (lf 7852433461) (lf 141838207991812)) (node (lf 3556941829) (lf 7583965201) (lf 3211591) (lf 3556941829)) (node (lf 1368103) (lf 1826911) (lf 1835104) (lf 1368103)) (node (lf 132503030800529) (lf 128108541542568) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 2617319431) (lf 9445602263833815416992) (lf 8389558364) (lf 2617319431)) (node (lf 2147663880) (lf 14698586323) (lf 131951059927056) (lf 2147663880)) (node (lf 26391030824968) (lf 14967038159) (lf 138554572243056) (lf 26391030824968)) (node (lf 103916265447589) (lf 140203907735759) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 139273) (lf 126457663250566) (lf 9445881521099734106302) (lf 139273)) (node (lf 12819062935) (lf 9002984002601856041108) (lf 123157382692916) (lf 12819062935)) (node (lf 15906218149) (lf 9445746397715736690848) (lf 15906218149) (lf 15906218149)) (node (lf 12886417576) (lf 9445818464107210014928) (lf 12886417576) (lf 12886417576))) (node (node (lf 7674638247921714299016) (lf 15906480325) (lf 3162371) (lf 7674638247921714299016)) (node (lf 15101075617) (lf 15034163412) (lf 117661971955796) (lf 15101075617)) (node (lf 62125695639569) (lf 1892455) (lf 62125695639569) (lf 62125695639569)) (node (lf 139101174472885) (lf 2023635) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 1409359877) (lf 35738154827808) (lf 16443547861) (lf 1409359877)) (node (lf 1237015) (lf 132505178595473) (lf 3285391) (lf 1237015)) (node (lf 1324114368224616454) (lf 140202833862875) (lf 126459138850916) (lf 1324114368224616454)) (node (lf 1466419) (lf 132507057823917) (lf 1466419) (lf 1466419))) (node (node (lf 11208302727) (lf 125908377247941) (lf 139104127525053) (lf 11208302727)) (node (lf 14698373275) (lf 1744981) (lf 105564391079976) (lf 14698373275)) (node (lf 6789194545579406164104) (lf 53332690051153) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9002857885867424759956) (lf 140203773452463) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 79174032212100) (lf 4698177544) (lf 9408965512754617893054) (lf 79174032212100)) (node (lf 999903581619536014) (lf 51682885648406) (lf 131953475846196) (lf 999903581619536014)) (node (lf 11879702695) (lf 1876069) (lf 11879702695) (lf 11879702695)) (node (lf 12819325083) (lf 9445818464106941382832) (lf 12819325083) (lf 12819325083))) (node (node (lf 3025491222364862709779) (lf 15906480269) (lf 3293443) (lf 3025491222364862709779)) (node (lf 55528088969221) (lf 6510321749) (lf 1736788) (lf 55528088969221)) (node (lf 97318524493969) (lf 131407143297191) (lf 97318524493969) (lf 97318524493969)) (node (lf 1564735) (lf 2056371) (lf 1564735) (lf 1564735)))) (node (node (node (lf 4630814725) (lf 141300197744801) (lf 17114783959) (lf 4630814725)) (node (lf 5838659603) (lf 132506252353681) (lf 98965710602256) (lf 5838659603)) (node (lf 127005338427527) (lf 15101321431) (lf 139653278580836) (lf 127005338427527)) (node (lf 12148170899) (lf 139104127590605) (lf 12148170899) (lf 12148170899))) (node (node (lf 13355901063) (lf 1630279) (lf 9445872513899808129212) (lf 13355901063)) (node (lf 6241394709) (lf 522464291522641940) (lf 125355600674856) (lf 6241394709)) (node (lf 8560118009301034107016) (lf 53332622835744) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4228276247) (lf 1144045712428351662) (lf 4228276247) (lf 4228276247))) (node (node (lf 18119516166) (lf 1794253) (lf 141304358904033) (lf 18119516166)) (node (lf 794657) (lf 8191327264458147414166) (lf 117660629778496) (lf 794657)) (node (lf 12819226791) (lf 128108474179749) (lf 12819226791) (lf 12819226791)) (node (lf 4362575925) (lf 7785300018) (lf 4362575925) (lf 4362575925))) (node (node (lf 5704425491) (lf 14966972615) (lf 3211535) (lf 5704425491)) (node (lf 99517413531813) (lf 139103322218715) (lf 125358687682646) (lf 99517413531813)) (node (lf 132503030849681) (lf 9076843046387410583718) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953575599) (lf 1024117) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 13221601413) (lf 9445602264933595545776) (lf 16980598971) (lf 13221601413)) (node (lf 117657878806662) (lf 5839167571) (lf 123154966773776) (lf 117657878806662)) (node (lf 22542605918217) (lf 140202699612375) (lf 139653412798566) (lf 22542605918217)) (node (lf 522450545680990244) (lf 1135039063399170220) (lf 522450545680990244) (lf 522450545680990244))) (node (node (lf 73735) (lf 127008023109831) (lf 1040478) (lf 73735)) (node (lf 10805797015) (lf 121510330671253) (lf 138549740404776) (lf 10805797015)) (node (lf 11879686309) (lf 9445746397716005191888) (lf 11879686309) (lf 11879686309)) (node (lf 3355754518) (lf 7583957040) (lf 3355754518) (lf 3355754518))) (node (node (lf 113811198713999) (lf 14832771277) (lf 141304224686273) (lf 113811198713999)) (node (lf 6509830161) (lf 9076798001593970114710) (lf 1572928) (lf 6509830161)) (node (lf 8781505959783715618958) (lf 8707908163813707907236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557187765) (lf 2007251) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 696341) (lf 16040714383) (lf 3162407) (lf 696341)) (node (lf 125905424130181) (lf 139103322218701) (lf 138552827412566) (lf 125905424130181)) (node (lf 132504104607917) (lf 128108608659625) (lf 132504104607917) (lf 132504104607917)) (node (lf 17114325167) (lf 8389566565) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1106053) (lf 35738289143856) (lf 16980549861) (lf 1106053)) (node (lf 5704687637) (lf 62128917192721) (lf 3211615) (lf 5704687637)) (node (lf 2751782919) (lf 69825498701911) (lf 131956428636256) (lf 2751782919)) (node (lf 132504104607889) (lf 131957033566376) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 4764803079) (lf 1613893) (lf 8389558332) (lf 4764803079)) (node (lf 2147647496) (lf 14295916691) (lf 138548129792016) (lf 2147647496)) (node (lf 101716168319113) (lf 17114587351) (lf 139654083887216) (lf 101716168319113)) (node (lf 103915996881045) (lf 140203907735727) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 335881) (lf 5436399685) (lf 9445881521099733975230) (lf 335881)) (node (lf 12819062927) (lf 9003002017000365523092) (lf 125356405981236) (lf 12819062927)) (node (lf 12684992653) (lf 9445746396616225063072) (lf 12684992653) (lf 12684992653)) (node (lf 12819341499) (lf 9445818464107210014896) (lf 12819341499) (lf 12819341499))) (node (node (lf 7674638256168252850316) (lf 13758931085) (lf 3187075) (lf 7674638256168252850316)) (node (lf 123708011454609) (lf 9224371956933029675162) (lf 123159530176596) (lf 123708011454609)) (node (lf 1369155862660448272) (lf 843846) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 139101174472877) (lf 2023603) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 2483101701) (lf 106115691421881) (lf 16443547829) (lf 2483101701)) (node (lf 188435) (lf 132506252353741) (lf 3187075) (lf 188435)) (node (lf 96218610196615) (lf 15101321435) (lf 1867876) (lf 96218610196615)) (node (lf 434227) (lf 139104396091597) (lf 434227) (lf 434227))) (node (node (lf 13355786375) (lf 125908377182341) (lf 9445872513900345131228) (lf 13355786375)) (node (lf 119859250946194) (lf 46734814781461) (lf 116559507521576) (lf 119859250946194)) (node (lf 8560118009301034123428) (lf 53332690051105) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9002839869819446395028) (lf 131407143362735) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 147335631970308) (lf 5369282568) (lf 141304359002353) (lf 147335631970308)) (node (lf 1318945) (lf 47834259308566) (lf 138550545711156) (lf 1318945)) (node (lf 12819243183) (lf 7785455684) (lf 12819243183) (lf 12819243183)) (node (lf 12550824091) (lf 9445818463007429755056) (lf 12550824091) (lf 12550824091))) (node (node (lf 12013723795) (lf 14027448519) (lf 3326211) (lf 12013723795)) (node (lf 1315079681179164676) (lf 8389402717) (lf 138552693194836) (lf 1315079681179164676)) (node (lf 132503030849705) (lf 9076870068535266394310) (lf 132503030849705) (lf 132503030849705)) (node (lf 8523358271) (lf 1859763) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 9463472261) (lf 141300197728433) (lf 16577781975) (lf 9463472261)) (node (lf 5838659591) (lf 1080987069898670284) (lf 105562780467216) (lf 5838659591)) (node (lf 95668787273862) (lf 140202833862863) (lf 1884262) (lf 95668787273862)) (node (lf 102266662445202) (lf 139104127590573) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 13356032135) (lf 6912925767) (lf 9335178535360133824700) (lf 13356032135)) (node (lf 6241624097) (lf 522468140014665748) (lf 126455112319016) (lf 6241624097)) (node (lf 1433773) (lf 53332488618016) (lf 1433773) (lf 1433773)) (node (lf 4228177943) (lf 1974385) (lf 4228177943) (lf 4228177943))) (node (node (lf 9731956871) (lf 1794255) (lf 141304358904001) (lf 9731956871)) (node (lf 6509830161) (lf 9076798002144061571222) (lf 123158187999296) (lf 6509830161)) (node (lf 16040452263) (lf 130307497435301) (lf 16040452263) (lf 16040452263)) (node (lf 68723839311925) (lf 2023669) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 3556941843) (lf 16040714439) (lf 3277083) (lf 3556941843)) (node (lf 125905692598437) (lf 139103053766869) (lf 126458199326806) (lf 125905692598437)) (node (lf 106114751766697) (lf 9076870068535266164902) (lf 106114751766697) (lf 106114751766697)) (node (lf 140200686117039) (lf 958565) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 11074183301) (lf 9445602264933595545760) (lf 17114816731) (lf 11074183301)) (node (lf 1543675913) (lf 5704933395) (lf 125353990062096) (lf 1543675913)) (node (lf 26940786647049) (lf 14967070935) (lf 1966192) (lf 26940786647049)) (node (lf 522450545680990228) (lf 140203907735783) (lf 522450545680990228) (lf 522450545680990228))) (node (node (lf 2751537157) (lf 118211393151111) (lf 1040446) (lf 2751537157)) (node (lf 10805797007) (lf 9003002018649834406084) (lf 139649252048936) (lf 10805797007)) (node (lf 12685025453) (lf 8302034753247350751392) (lf 12685025453) (lf 12685025453)) (node (lf 4161060886) (lf 132507192107217) (lf 4161060886) (lf 4161060886))) (node (node (lf 2951623176328392572936) (lf 15906513101) (lf 141304224555201) (lf 2951623176328392572936)) (node (lf 6510092321) (lf 123709622509781) (lf 131954281152576) (lf 6510092321)) (node (lf 1450033) (lf 9003056068993060733092) (lf 1450033) (lf 1450033)) (node (lf 139101174472891) (lf 2007219) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 3556941829) (lf 1712209) (lf 3309863) (lf 3556941829)) (node (lf 125906229502117) (lf 139103053717709) (lf 139652339056726) (lf 125906229502117)) (node (lf 132503030833297) (lf 132506789404841) (lf 132503030833297) (lf 132503030833297)) (node (lf 1144019871287689390) (lf 8389566549) (lf 1144019871287689390) (lf 1144019871287689390))))) (node (node (node (node (lf 1204357) (lf 35738289143840) (lf 16980549845) (lf 1204357)) (node (lf 117110136283283) (lf 132506252353743) (lf 3318163) (lf 117110136283283)) (node (lf 6912548903) (lf 192422991355990) (lf 138553498501216) (lf 6912548903)) (node (lf 8855301943827497320616) (lf 139104396091621) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 2617434119) (lf 6778691653) (lf 68727262117948) (lf 2617434119)) (node (lf 18924920850) (lf 14698602707) (lf 139647641436176) (lf 18924920850)) (node (lf 128105521225897) (lf 17114587343) (lf 139654889193596) (lf 128105521225897)) (node (lf 6936804533563976614036) (lf 132507191861423) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 92918464454791) (lf 4765294601) (lf 9445881521099197104318) (lf 92918464454791)) (node (lf 855771900466610318) (lf 9003002018649834291348) (lf 126455917625396) (lf 855771900466610318)) (node (lf 15906349229) (lf 15504023779) (lf 15906349229) (lf 15906349229)) (node (lf 12685107355) (lf 8892402629997261095088) (lf 12685107355) (lf 12685107355))) (node (node (lf 7674638256168252850312) (lf 15906611405) (lf 3195139) (lf 7674638256168252850312)) (node (lf 1351717) (lf 1810525) (lf 125358553464916) (lf 1351717)) (node (lf 1369155863667154960) (lf 843814) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 139100905971885) (lf 2056419) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 2483200005) (lf 106115691389105) (lf 16443416757) (lf 2483200005)) (node (lf 188423) (lf 123709085556881) (lf 3219847) (lf 188423)) (node (lf 127005338443943) (lf 123710025162959) (lf 131956697071716) (lf 127005338443943)) (node (lf 417811) (lf 139104396091565) (lf 417811) (lf 417811))) (node (node (lf 13355835527) (lf 116561924366468) (lf 9445872513900345131196) (lf 13355835527)) (node (lf 4093911067) (lf 522468140014780484) (lf 117659019165736) (lf 4093911067)) (node (lf 8560081976655523119240) (lf 53332622934096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9002857884217955877012) (lf 140203773255855) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 95117487743109) (lf 5369266184) (lf 141304359002337) (lf 95117487743109)) (node (lf 270353) (lf 51682885550102) (lf 139650057355316) (lf 270353)) (node (lf 11879702671) (lf 7785455652) (lf 11879702671) (lf 11879702671)) (node (lf 16845856923) (lf 958515) (lf 16845856923) (lf 16845856923))) (node (node (lf 1220629) (lf 14966989007) (lf 3350935) (lf 1220629)) (node (lf 1315106069458231300) (lf 8389369941) (lf 139652204838996) (lf 1315106069458231300)) (node (lf 106114751783057) (lf 9076870068535266394278) (lf 106114751783057) (lf 106114751783057)) (node (lf 12953575611) (lf 1728691) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 11074084997) (lf 141300197728417) (lf 17114833147) (lf 11074084997)) (node (lf 14429642899) (lf 1080978823360118928) (lf 116557896908816) (lf 14429642899)) (node (lf 1384489) (lf 15101321423) (lf 131956831289446) (lf 1384489)) (node (lf 1482805) (lf 139104127393965) (lf 1482805) (lf 1482805))) (node (node (lf 1122313) (lf 56630687883271) (lf 9445872510601273245884) (lf 1122313)) (node (lf 6241296397) (lf 117112149942421) (lf 1376296) (lf 6241296397)) (node (lf 1532079) (lf 123709622460577) (lf 1532079) (lf 1532079)) (node (lf 4161159206) (lf 925776) (lf 4161159206) (lf 4161159206))) (node (node (lf 11745239183) (lf 14631420108) (lf 141304358772929) (lf 11745239183)) (node (lf 6510092321) (lf 9076770979996205891734) (lf 125357211287616) (lf 6510092321)) (node (lf 16040583343) (lf 9003074085041039229124) (lf 16040583343) (lf 16040583343)) (node (lf 8389140541) (lf 2056437) (lf 8389140541) (lf 8389140541))) (node (node (lf 172037) (lf 13893165199) (lf 3178789) (lf 172037)) (node (lf 99517145063557) (lf 123709890928845) (lf 1753174) (lf 99517145063557)) (node (lf 132503030833321) (lf 9076870067985174806694) (lf 132503030833321) (lf 132503030833321)) (node (lf 17114341567) (lf 958549) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 13221666949) (lf 9445602264933595480224) (lf 17114816699) (lf 13221666949)) (node (lf 2147663892) (lf 5839151123) (lf 126453501706256) (lf 2147663892)) (node (lf 22542538801160) (lf 17114587355) (lf 2064508) (lf 22542538801160)) (node (lf 522446697188851732) (lf 132507192058063) (lf 522446697188851732) (lf 522446697188851732))) (node (node (lf 73733) (lf 127007486173319) (lf 8523595838) (lf 73733)) (node (lf 12819112091) (lf 8117540287063797563540) (lf 105565196386356) (lf 12819112091)) (node (lf 15906250925) (lf 9445746397716005191840) (lf 15906250925) (lf 15906250925)) (node (lf 106115288703145) (lf 132507192107185) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 6493974569610265067656) (lf 14027432077) (lf 141303419248833) (lf 6493974569610265067656)) (node (lf 12953329809) (lf 14564376788) (lf 138551351017536) (lf 12953329809)) (node (lf 35737416572945) (lf 9003074083391570215076) (lf 35737416572945) (lf 35737416572945)) (node (lf 139100906021045) (lf 2056439) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 5704425477) (lf 7584096337) (lf 3178801) (lf 5704425477)) (node (lf 810742502202318980) (lf 1008927827197329612) (lf 125359358771296) (lf 810742502202318980)) (node (lf 106114751733905) (lf 132506789388457) (lf 106114751733905) (lf 106114751733905)) (node (lf 1581121) (lf 8389566517) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 9798992004) (lf 35738289045536) (lf 16980549813) (lf 9798992004)) (node (lf 117110136283269) (lf 123709085573265) (lf 3342687) (lf 117110136283269)) (node (lf 6912532487) (lf 123710025195735) (lf 139653010145376) (lf 6912532487)) (node (lf 8855234388183685070992) (lf 132507057823949) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 10134560903) (lf 6778560517) (lf 8389361724) (lf 10134560903)) (node (lf 14698111123) (lf 14430134419) (lf 98967321215016) (lf 14698111123)) (node (lf 128105521160329) (lf 1843297) (lf 128105521160329) (lf 128105521160329)) (node (lf 9002857885867424759972) (lf 140203773452495) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 92918464454789) (lf 5369282628) (lf 9445881518900173848766) (lf 92918464454789)) (node (lf 999887088542466190) (lf 1761367) (lf 1474612) (lf 999887088542466190)) (node (lf 15906218125) (lf 15436906723) (lf 15906218125) (lf 15906218125)) (node (lf 16845873339) (lf 9445818464107209818288) (lf 16845873339) (lf 16845873339))) (node (node (lf 1543675923) (lf 14832738445) (lf 3260675) (lf 1543675923)) (node (lf 55528894308389) (lf 68725987057749) (lf 126458065109076) (lf 55528894308389)) (node (lf 106114751783081) (lf 6912786470) (lf 106114751783081) (lf 106114751783081)) (node (lf 864795044787683500) (lf 2056403) (lf 864795044787683500) (lf 864795044787683500)))) (node (node (node (lf 4630683653) (lf 141300197744825) (lf 17114783975) (lf 4630683653)) (node (lf 712727) (lf 132505178579089) (lf 92368640737296) (lf 712727)) (node (lf 127004935774343) (lf 140202833862871) (lf 138553766936676) (lf 127004935774343)) (node (lf 12550840499) (lf 132507057627309) (lf 12550840499) (lf 12550840499))) (node (node (lf 11208417415) (lf 125358017388676) (lf 9445872513900345000124) (lf 11208417415)) (node (lf 4093911061) (lf 522468140014780436) (lf 123156577386536) (lf 4093911061)) (node (lf 8560118009301034123400) (lf 53332622934048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9002857885867424645268) (lf 1080995317645164718) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 112161729912964) (lf 1695949) (lf 141304359002305) (lf 112161729912964)) (node (lf 532513) (lf 9076798002144061571270) (lf 116561118134336) (lf 532513)) (node (lf 16040468655) (lf 63778452963364) (lf 16040468655) (lf 16040468655)) (node (lf 1548349) (lf 679987) (lf 1548349) (lf 1548349))) (node (node (lf 172051) (lf 16040730831) (lf 3178765) (lf 172051)) (node (lf 1315106070263537668) (lf 123709890978005) (lf 123159664394326) (lf 1315106070263537668)) (node (lf 132504104607919) (lf 8781695141208057757862) (lf 132504104607919) (lf 132504104607919)) (node (lf 140200686117051) (lf 9224480056518695862450) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13221568645) (lf 7121298999747529801888) (lf 16980599003) (lf 13221568645)) (node (lf 14429642887) (lf 1728595) (lf 117657408552976) (lf 14429642887)) (node (lf 26940786663461) (lf 17114603743) (lf 138553901154406) (lf 26940786663461)) (node (lf 270245118056103956) (lf 1080994217999302828) (lf 270245118056103956) (lf 270245118056103956))) (node (node (lf 2751537159) (lf 1468229559387742214) (lf 2089087) (lf 2751537159)) (node (lf 414364153214615564) (lf 121510599237781) (lf 131952670539816) (lf 414364153214615564)) (node (lf 12483674284) (lf 141302345441441) (lf 12483674284) (lf 12483674284)) (node (lf 4161159190) (lf 925744) (lf 4161159190) (lf 4161159190))) (node (node (lf 13892722831) (lf 14027432133) (lf 141304224686305) (lf 13892722831)) (node (lf 4362346513) (lf 9076798002144061472918) (lf 126456722931776) (lf 4362346513)) (node (lf 16040452239) (lf 9003074085041039229092) (lf 16040452239) (lf 16040452239)) (node (lf 8389107765) (lf 2007267) (lf 8389107765) (lf 8389107765))) (node (node (lf 434197) (lf 16040845519) (lf 3309861) (lf 434197)) (node (lf 125906229469349) (lf 139103322218709) (lf 131955757547606) (lf 125906229469349)) (node (lf 106114751766673) (lf 132506789404901) (lf 106114751766673) (lf 106114751766673)) (node (lf 17114325179) (lf 958517) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 13221798021) (lf 9445602264933327044768) (lf 2072701) (lf 13221798021)) (node (lf 1476558856) (lf 14430150867) (lf 1179664) (lf 1476558856)) (node (lf 26391030841352) (lf 140202699579599) (lf 2080894) (lf 26391030841352)) (node (lf 522450545680875540) (lf 132507192058031) (lf 522450545680875540) (lf 522450545680875540))) (node (node (lf 2751602697) (lf 127008023044231) (lf 9445881521099734106334) (lf 2751602697)) (node (lf 12819112087) (lf 9003002018649834406036) (lf 116560312827956) (lf 12819112087)) (node (lf 12684992677) (lf 9445746397716005126304) (lf 12684992677) (lf 12684992677)) (node (lf 12416614568) (lf 132507057660081) (lf 12416614568) (lf 12416614568))) (node (node (lf 7674566190327676371080) (lf 14832738501) (lf 1157563658807279808) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 15034163414) (lf 139650862661696) (lf 15100813457)) (node (lf 62126769446953) (lf 9003074085041038983332) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115557138605) (lf 2023651) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 5704687637) (lf 6510223377) (lf 3211569) (lf 5704687637)) (node (lf 1026915284316102788) (lf 1135030266232520908) (lf 126458870415456) (lf 1026915284316102788)) (node (lf 132504104607913) (lf 131957033582820) (lf 132504104607913) (lf 132504104607913)) (node (lf 35738356260897) (lf 7852564533) (lf 35738356260897) (lf 35738356260897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6ba293c07f0139 0x4da0d2c1a507b6 0x10c20d7c1ef03e6 0x66a218c43507aa) (w 0x10d60c5840100fe 0x14a6208831f059d 0xd7a295c2330599 0xdb21acc35907ae)) (q (w 0x2721afc3e307d6 0x3c41cb452d811e 0xad413081ad01ee 0xf9c21f42b587da) (w 0x74117452f87c2 0x10ac15d82bf070a 0x14c61508405082e 0x14ce18a830b04a9))) (q (q (w 0xaf229ac3cf0591 0x6da15ec2c507b2 0x105421542c58316 0xf8416b4537880a) (w 0x1dc0cd42d185a2 0x13721f0c1d105af 0x4da29cc50501c2 0x10ba0f6c1ed03e2)) (q (w 0x14da29dc415089e 0x12ec25c84b1070a 0x10ba25cc4ab096e 0x101c29d453d882a) (w 0x62c0ce453f83c2 0xace1fa82b28a83 0x10f22a1c4150859 0x113429e454583d6)))) (q (q (q (w 0x15260b981368a8f 0x242a5c3f70a81 0x5fc110400b8016 0x67c1e681968a9b) (w 0x67e1c28430832f 0xf361ed83e90859 0xf6e2038405097d 0x76c0f183a3026d)) (q (w 0x2140c881a88a9f 0x154e0f0842e8aa3 0xa641584555880e 0x3c40d782188aaf) (w 0x106409b455983c2 0x157618083308ab7 0x155a2afc38b0861 0x105c171455787ea))) (q (q (w 0x158e17c83388ac3 0x10922b2c3cf0561 0x159e1fe82eb03ae 0x66a2b4c1eb0369) (w 0x105421f456b879e 0x15be0f281368adb 0x15ba2b8c2e50585 0xe441ab456f83ba)) (q (w 0x15d60c581b48ae7 0x32406381c903f5 0x7ee236846a818f 0x10041748083055d) (w 0x11b6073834e88d7 0xcca2bbc22509a9 0x4f41e0457984fa 0x107409b457b8792))))) (q (q (q (q (w 0x15fe14183308afb 0x10922c0c27b0665 0x52410e458387f6 0x10c124458582a2) (w 0x162608681368b0f 0x162e021827d0495 0x4da2a0c07f0a81 0x4fc0d4458d83b2)) (q (w 0x10c020848e8b1f 0x164e1c983568b23 0x118623184610001 0x1122231c0d1065d) (w 0x2822cac41b063a 0x10542204597811a 0x166e0c581b88b33 0x167616583cf0371))) (q (q (w 0x10822cfc22b06b5 0x1ec05145a187f2 0x12b418184ba80f7 0x16960c481aa8b47) (w 0x19402e825d0525 0xa4e14f82d284bb 0x72e0e681cb07dd 0x16320e6c15d0411)) (q (w 0x32c19f458d83be 0xa7c16045a785ca 0x75406782088b53 0x16b617685828b57) (w 0x96c1e145af83ae 0x5b42c645b18792 0x6ba2d9c21f0436 0x16d610d822102ee)))) (q (q (q (w 0x10b41f48139034d 0x15403245b7827a 0x16ee18682ce8b73 0x87a2dec3170885) (w 0x5e40f645bf82de 0xd022e0c21b0442 0xc341a045c38622 0x8c41ba45c5850a)) (q (w 0x1726140824c8b8f 0x16340f68149043d 0x5dc0f645cb83be 0x5622e6c21b0442) (w 0x7b40b685cf80aa 0x17340ef858d0b96 0x174611983668b97 0x174e17283f10849))) (q (q (w 0x10b2149c2db0525 0xac1b845d5870a 0x1766118824a8baf 0xd0a109c2130b71) (w 0x9a402745db84b6 0x7ee0fd80008bbb 0xd141bb841306e1 0x177e14083b886e3)) (q (w 0x178629181610949 0x11022c7c58f0355 0x7b410f45e38afa 0xbdc15f45e581c2) (w 0x17a60a7857c8bcf 0x17ae0f181db026d 0x15f22f6c34506d5 0x17be22384430746)))))) (q (q (q (q (q (w 0x17c60ef81790441 0x10ac2f9c3e506b9 0x4dc0fb84428beb 0xf7422345f78afa) (w 0x8942874445888a 0x15062008540888f 0x164a2b9c4030ae5 0x10242cf45938806)) (q (w 0x11b61ff846c8b3f 0x16da2fac4030be9 0x3742e645b783ca 0x172e06e85ca8b9b) (w 0x2234c4690001 0x119c000446588ca 0x119e24584788003 0x2232c48d08c9))) (q (q (w 0x121423440018912 0x11e620385b688d3 0xad2242c2510a61 0x6f42ac42b587b2) (w 0x122e073834c8913 0xf021fcc3f90845 0x10ba1e0c3870516 0x14c61cb848d828a)) (q (w 0x13922acc18b0335 0x10aa2dbc3f507e6 0xfcc28745318a62 0xa1419c45f987e2) (w 0x130a2fec3130bf7 0x17a2261c3f307ee 0x110c222813b8276 0xc8c0fa821f0436)))) (q (q (q (w 0xffc0cc45e98822 0x88c16145ff81ce 0x180e06d85788c03 0x28a302c27d0499) (w 0x3941a7460780f2 0x9940a08396869f 0x10b421781a70c13 0x66a305c3dd07c6)) (q (w 0x4f42ad45658aca 0x110a2adc431085e 0x57c1db460d882a 0x6c0a080fe8c1f) (w 0x10bc1f481a70352 0x5b409b46118862 0x7a410b461382ee 0x28a30ac1b70c26))) (q (q (w 0x4141b246178086 0x186e13e83b88c33 0x187605081b3023d 0x7ea30fc15f0411) (w 0x28403e8071011a 0x1c404e407d8146 0xdc0fd40718116 0x1c6038807d0076)) (q (w 0x104403ec3230c19 0x1886208860c83f7 0x10ba311c3cf036d 0x15c03146258832) (w 0xc8c0fa86208c4f 0x98c0274629889e 0x22c037809c8c57 0x18be08283668c5b))))) (q (q (q (q (w 0xafa318c265085d 0x1bc2344633810e 0x40e08181b88c6b 0x87231bc44f0c19) (w 0xaac1e8463983ea 0x46c05080a30362 0x142c21d834d0696 0xba4182832e8363)) (q (w 0xedc0d88071090e 0x1c606885b709d2 0x15c20d8c0430141 0x28c199822300da) (w 0xaae021827d049a 0x1c427a8407053e 0xb9c199407181a2 0x121e211851c87a3))) (q (q (w 0x14742b8c2e70841 0x16de03884e90bf2 0xa7c20680d10555 0x18ee17584208557) (w 0x13e2155c2ab0b6d 0x1c42fc82ab0c76 0xaae227854280e3 0x181a2dbc1c10349)) (q (w 0x8941a5403f807e 0x87231dc3f30c0f 0x114c31c463d83da 0x1906225856c8c7f) (w 0x89c230847d02c9 0x284033808d0696 0x11f61f980430146 0x190e199827f03fa)))) (q (q (q (w 0x73c2db80e50699 0x1b423e81eb040a 0x1c408a80430146 0x112c310464587e6) (w 0x192630c84d68c8f 0x120c1a5822708c9 0x19c0468227860a 0x191402180a30142)) (q (w 0xfcc038864304fe 0xc160688333065e 0x137a13fc27f08f9 0xe6c28b447d8646) (w 0x190e1f9834c8907 0xf22322c3230a49 0x10c08e464b8736 0x16e05a805a8c9b))) (q (q (w 0x11fc046808b08c9 0x46c07481650142 0x11c4028805a816b 0x28c046808b08ca) (w 0x46c07480b50142 0x1461958329069a 0x144068827f0661 0x14618283f300e2)) (q (w 0x16e0d683e9085d 0x169205ac40703c2 0x28c2b4806d0382 0x190c072811b022e) (w 0x14406d81fd022a 0x147a028c51d080e 0x59628e84d90a7e 0x9fe225844f09b5))))))) (q (q (q (q (q (q (w 0x9fc26f84590a45 0x1374229852484ff 0x16a13fc27f0a42 0xe6c222405b880e) (w 0x11c620684ea8657 0xc1402882e502c9 0x15a614f82c282cb 0x1f6208844b00f9)) (q (w 0x7a428e851b0a3e 0x1b40d281cf040a 0xd34072811b0146 0xfcc03881150382) (w 0x59406d81fd00a2 0x1c600f800680a3 0x14618282eb00a1 0x142a01bc0370b2d))) (q (q (w 0x3408e405180a2 0x11241cd845e8237 0xec09041658886 0x1b430b403b81d2) (w 0x46608c81b881d3 0x922090c40708e1 0x4142b48223046e 0x10c051811f00da)) (q (w 0x18b4232848109d2 0xdc01d82eb0242 0x34417482e500a2 0xee0ea8208806f) (w 0xcbc30e843b044d 0x94051806707e6 0x144021811f0142 0x29405b4025806e)))) (q (q (q (w 0x1461d0856c806f 0x101c0f2838d0a85 0x15c144806280cf 0x960688024814b) (w 0x14f201dc0db0075 0x142a05bc4070896 0x19a012c4f5004a 0xc9412a41218896)) (q (w 0x8de1f28448844f 0xc1622981af0bdd 0x5e40b781af0bc5 0x37410e447188a6) (w 0x97c11744818306 0xbfa29ec2bf0582 0x106421642ff84a6 0x15b40aa85f68b2f))) (q (q (w 0x10b22d2c0670c42 0x178e09b856f071a 0x952124c2230491 0x187615f82c104be) (w 0x952316c1f90bdd 0x1632327c31b0642 0x17342e585b302aa 0x5bc09b45cb81ba)) (q (w 0x19c0d7465182f2 0x194e11882d880cf 0x21400346558112 0x19660aa83ae8caf) (w 0x1a32dc6210ada 0xbec29b42a7854e 0x154031465d8716 0xe8c0fc84408cbf))))) (q (q (q (q (w 0x198e15c81ac8cc3 0x18a332c261045d 0xb3a333c0650026 0x74c21146698632) (w 0x19b613982408cd7 0xbd4337c2ef04a9 0x13a339c2bb0ce3 0x4e03180650026)) (q (w 0x10aa33ac1eb0409 0xe14215467788ae 0x103c1cd84708cf3 0xa601485d688e3) (w 0x17ac10c83bd0555 0x16621dec5990746 0x9f419845d7889e 0x19f614183b88cf7))) (q (q (w 0x19fe2f881af0435 0xd4600f835101fd 0x1a061c480fb06ad 0xb52341c34506ad) (w 0x21c32b42d5853e 0xef603383bc8caf 0x1722342c15b076d 0xbdc21845c98082)) (q (w 0x1a2604782ca8d0f 0xafa2a6c1bd0a99 0x1c2345c2bb003a 0x1c60d281a90322) (w 0x344346c0770139 0x1a4606d809c8d1f 0x1112349c0d5065d 0x55c06446958746)))) (q (q (q (w 0x73c16b4697888a 0x1a6e0e8819a8d33 0x1a7622b8291067d 0x1a7e207839b087d) (w 0xe84350c3130889 0x1a6e041869a8d47 0xb0a352c3f50316 0xc5c22246a786a6)) (q (w 0x1aae19284448d53 0x78c21646ad8742 0x1abe1c98403082a 0xf861fb818b07c1) (w 0x1ac615f825f0581 0xc6167803105a5 0xb620e9c1d30869 0xe141ab46b3812e))) (q (q (w 0x1ade02080a08d6b 0x196621f86590885 0xb6235cc08f0141 0xb94231423b8476) (w 0x19e620186788d77 0x1af61ee83e70061 0x8122edc5db0861 0xc3c19c46bf819e)) (q (w 0x165e1c285968d83 0xd6a361c14b078d 0xc1c2b046c5868a 0x154e22d85528ac3) (w 0x11122eac4030ba9 0xe62363c26d04de 0xa9401846c9828a 0x62c1fb82d68d97)))))) (q (q (q (q (q (w 0x169622585a485af 0xf0a366c0e506b1 0x90416746cf874a 0x1b4e15282d28da3) (w 0x67a102c1d10409 0x112c21546d588ae 0x1b5e2018415070a 0x1b6617b84050575)) (q (w 0xcfa028c31300a1 0x14d40dc46db81c2 0xb4c11f82a68a6b 0x69a153c41305a2) (w 0x152236ec0f7031e 0xa64165454982ce 0xb2e207836a8533 0x1b7e1cd840f06e5))) (q (q (w 0x18fa07ec01f01f9 0x3842f4463f81c2 0x1582370c4550bd3 0x16f22b0c2f1054a) (w 0x70c09b46e3889a 0x70e217842b028a 0x19a620882a50cd1 0x55e0ab8279075d)) (q (w 0x6aa13cc0cf0139 0xe5c21646e587da 0x103c2cc46e785f2 0x98411646e98736) (w 0x1bb61f382d88dd7 0x110a377c3030871 0x22416c46f1881e 0x102c0ec86dc8de7)))) (q (q (q (w 0x33405146dd837a 0x16340d785be8deb 0xe5a2dfc67f0be2 0xb0a33fc269028e) (w 0x5a42dc46f787ce 0x9b613683428b73 0xcc2349c3030d25 0x9bc1d8433184f6)) (q (w 0x8b21d8c3c30796 0xa2c1e546f9803e 0xbe42ed46fb8716 0x101416d85e68bb7) (w 0x113c35745e7853e 0x1ba622586e88d5f 0x165a2fec4510bf9 0x101c2a945978806))) (q (q (w 0x18ce20686328aa7 0x1222242c2f30909 0x10042b24489889e 0x182e1e9860a8acb) (w 0x184232dc4110cb5 0x114c2df4611880e 0x19e22980668b7f 0x178a37ec3ff0915)) (q (w 0x93c17f45e3880e 0x596207816485ff 0xdca1dec4530779 0x15621b7c36f07be) (w 0x10442d2437387ee 0xef620383bc8ab3 0x1a9a2d2c0750c69 0x10bc218805b07ce))))) (q (q (q (q (w 0x1bfe1fb819a8c6b 0xf2a380c44d0ad9 0x6e2381c38d02f6 0x9842184705820a) (w 0x1be612f86f88e0f 0x27a384c23306c5 0x113c378470b811e 0x79421846f1882a)) (q (w 0x23c29a470d871a 0x9b6136833c8e1f 0xb62388c2e70659 0x1b62389c411061e) (w 0x7d42de471585b6 0xbc01982d08b7b 0x9c01582d08e2f 0x11a423d81088e33))) (q (q (w 0x3b4234847688f7 0x1c6e08285d088d3 0x672383c25f0e0d 0x153c2eb471d81ce) (w 0x4bc00a812a8e3f 0x66c0068468802b 0x4f410e400d8332 0x100434d419b828a)) (q (w 0x103404382c288d3 0x171e08085c68d37 0x1c2a390c37706d9 0x8fc35947238086) (w 0x1ace08281b4847f 0x1aca392c105023d 0x1fc04f46b38316 0x1ca60e782d68e4f)))) (q (q (q (w 0x1cae02080cd0141 0xd52396c01d0459 0x175a07ec35701fa 0xc0c2a245d7881e) (w 0x1cc611885868e5f 0x1a22399c0d5040d 0x1cd604786238c46 0x1c52103c0cf040d)) (q (w 0xa7c3454715853e 0x1c9239bc2f7080a 0x8d41b347398086 0xf4c1f181a6846b) (w 0x1cf601982408e77 0x19ea2b2c07f0ac9 0x3940cb473f8606 0x9f4181832c8e83))) (q (q (w 0x1d1601682408e87 0x1d1e18882db0675 0xf401c846508fd 0x414326416382c6) (w 0x11fe068867a88cb 0xa6438582450aad 0x1afa14cc08f00f2 0x842ce455783d6)) (q (w 0x180a011c08f0046 0xb942bc460385ca 0x1936047868c8af3 0x8d2346c0b106e5) (w 0x45c0cc4107820e 0x6660c582030aea 0x11aa101c22508d9 0x183211ac469079e)))))))) (q (q (q (q (q (q (q (w 0x7d4378446d889a 0x1bc61da851a8aeb 0x65a077c0ef0239 0x7e42cc419783a2) (w 0x8822ccc40f0752 0x16a3a4c1e108b6 0x2408d405b869e 0xd3e1cf83748237)) (q (w 0xb2a3a5c39306b9 0x1d361bb839b068a 0x67c0e787410be9 0x2440344741870a) (w 0xd141cd872080d3 0xf941aa4091881e 0x103c1d487008e43 0xd141bb83548e9f))) (q (q (w 0x13342ba84c48ea3 0x108428e4575897a 0x1d560ad82168ea7 0x140a3abc2ed0841) (w 0x6ba3acc45508a6 0x63c2a4475b83be 0x7840d281a90912 0x10643734489880e)) (q (w 0x11e42a4855b0dba 0x7843a4854d02ce 0x7e434a4479880e 0x1b1234ac56f0a9b) (w 0x20c26546c586f2 0x11140ab80c88997 0x17dc09b840f03ee 0x1a5e0fc86968dcf)))) (q (q (q (w 0x1b9a3a4c1f90889 0x1a5405b46978d2e 0x3dc36240b78896 0x5d409b46958816) (w 0xc7411346c582d6 0x93613d824c844f 0xcfa23cc45b08f1 0x1372373c457050a)) (q (w 0x1c823aec45d08ae 0x19e41be83850806 0x1d560f487548e43 0x164a3afc6510439) (w 0xe7c1b6459381e6 0x1d8e18a86e68ec3 0xf1a3b2c25b067d 0x15bc214816b074a))) (q (q (w 0x1d9e22b86788853 0xd6c1ab801d0dd5 0xab61fd82ac803b 0x496093812500c9) (w 0x10a2093c62d0bed 0x103c38043fb850a 0xbe412a4429874e 0xe4c0f6462d85e2)) (q (w 0x27a375c42d0436 0x56c1dc47698072 0x55c224476b84f6 0xe4c2a141578192) (w 0x1dbe0f6821a8edb 0x6ba0a5c14b0ab5 0x1dce22187718d5e 0x105422082770c19))))) (q (q (q (q (w 0x15bc3b685f684ef 0x1dba2fbc60d03f2 0xe340d7476d81c2 0x8641c681ec8edf) (w 0x1dbc1e14775885a 0x1dbe238839b0dd2 0x4ba35ac4030d69 0xea42eb47778a92)) (q (w 0x1de61d4836c8baf 0x17ac0f181af0bad 0x1dee0f6875e8baf 0x1d02076c0ed0a81) (w 0xe7c2f5454185ca 0x165c328477d8786 0x4dc2c487788eff 0xe2c1e54779881e))) (q (q (w 0x1e0e113869e8f03 0x4dc2c483ab06d9 0xf7420b841904aa 0x1e1e0fb81368f0b) (w 0x54e0a981490785 0x1a0a1e1c41704a9 0x64315468386ee 0x1cde16d87368c57)) (q (w 0x16f2028c44d00a1 0x115c37d45bd88aa 0x10861f884208df7 0x1562244c1bd0911) (w 0x63403445598646 0x6360de847880d3 0x1dba1fec3fd0cd5 0x115c1fd447988a6)))) (q (q (q (w 0x19ae1f2878487f7 0x1a2375c4030dd5 0x1d3c0e14069853a 0x7dc2f1460d8c1a) (w 0x1dbe20a81f90e9f 0xdaa2fbc3170bed 0x104051478584d6 0x1e2e0f486b28f13)) (q (w 0x1ba23c6c317016d 0x112c20a85990e9e 0x18c631885428e9f 0x1d823c7c287067d) (w 0x4fc07e476187ba 0xf2a07ec3450d06 0x4fe104815b0b02 0x101c2b78625026d))) (q (q (w 0x1606067852c8797 0xf5e1f283d7085d 0x922298c4170a61 0xbec12a42498462) (w 0x15d23c8c2f30c4b 0x14ea2bac3010606 0xe7c1e447938bae 0x6e00d82bc8f2b)) (q (w 0xaf610e816d0ab5 0x101420a848d0a6d 0xc5402b80c8891b 0xd0e16e83428ab7) (w 0x10141c8822906b9 0x86c0a582208f2f 0x1e6618186ba8297 0x167a3cdc0db0e7d)))))) (q (q (q (q (q (w 0x18323cec34501f2 0x1054207844d062e 0xdcc0ff84d88c1b 0x23c0c581b7013a) (w 0x6dc2c084bc836f 0x11ec0568068836f 0x2741b98039007a 0x23c0c581b90e16)) (q (w 0x14001809880d3 0xa34299804f0192 0x17ac02a85b900ba 0x116c0be82bd03c6) (w 0xa7423d400385ee 0x13042ba85350592 0x124421d81e90006 0xe401e80410196))) (q (q (w 0xb1c385809d006a 0x12fc0db81fd011e 0xd8408a806907b6 0x34426040038532) (w 0x133404e879305ee 0x1a425f83db0006 0x45404783610532 0x4640344003836e)) (q (w 0x16047818b0a96 0x1c2c0028723094d 0x1c72001c3610006 0xbdc3c9400587fe) (w 0x95201cc4ab0976 0x1dc263404f8452 0x3440d840038006 0xbdc3064099811e)))) (q (q (q (w 0x46613e83b4815b 0x70c18e83250c49 0x112c374869f0cc2 0x79a0dbc40f082a) (w 0x5c02f41c5838a 0x17a0f3c22f0032 0x24c081405f80a6 0x10641c6877a8127)) (q (w 0x1b62081c42f0862 0x100c34141ff845e 0xa360c585fe845f 0x19320e8c1d10bfd) (w 0x62c382429d81a2 0x14ec2a784448593 0x101412a8791063a 0xf6e0fa86ad0cba))) (q (q (w 0x3f61c2837701f9 0xffe2528289078d 0x862255c0d10a59 0xd3a25fc17f037a) (w 0x1c341eb83cb07ba 0x12da1a7c1e10aaa 0x182c0de85338e36 0x103c28a81e10692)) (q (w 0x4dc36e85328a6b 0x145429a850d0d5e 0x9dc222840f075a 0xbcc17d8255064a) (w 0x7d41ed84c90a7e 0x6f407881a68a67 0xd76331835c8a6b 0x1dd40f683e90a69))))) (q (q (q (q (w 0x7840bf81bd097e 0x12fc04c84ba897f 0x12fe2028533099a 0x178c12a81f70d59) (w 0x153e16f82be8a6b 0x16e60f181af0e3d 0x28a2ffc6650575 0x13a305c04300ee)) (q (w 0x189633c8721082e 0x13fa305c0d10c15 0x1b43a046618f16 0x1a7a331c4050586) (w 0x88c2c346658612 0x12640f684808d5f 0xc942a646d9819a 0x95407087628dbb))) (q (q (w 0xb0a38ec555082e 0xf9c20280b506a2 0x180402d43518aaa 0x15541f381e1080a) (w 0x16c036872280b7 0x1a1c1c5871c8c03 0x12ea38ec2f703c2 0x1e3238fc2f70f1a)) (q (w 0x33c0d8472185ee 0x23c38f872109be 0x1c860fa86ac8e3f 0x164c36286cf026d) (w 0xdf41c283e50832 0x1dd60f986a08d9f 0xe3418581c505c5 0x105c1508677085e)))) (q (q (q (w 0xd2a0e2c2f7080a 0x27403682c30446 0x135a3bdc3f3011e 0x1bec1bd878b8e12) (w 0x19dc20c86c50f1b 0x10140e282550716 0x1a7424941c585ee 0x1dec33bc0cb019a)) (q (w 0xbdc20282a10616 0x1e3412a42a189aa 0x1c341e5816b0542 0x7fa0e2c2f7038a) (w 0x7fe17b84050d16 0x1432150c6cf0c49 0x1432312c4b70916 0x1804264469d8dfa))) (q (q (w 0x12dc28683f30d3a 0xeb43ba460185ee 0x44411e83748d3b 0xfa40d3423d8756) (w 0x7840de855501ee 0x10a618984288757 0xf2a3bac38d078d 0xf6c26c477b8e1a)) (q (w 0x1ab436e87868f1b 0x1e0c0e884b28dbb 0x14220e8c65d082a 0x10540c581d10f06) (w 0x7463c687090cba 0x14d2284c71b0969 0x89c05b854d05e6 0x6dc32e8415098a))))))) (q (q (q (q (q (q (w 0x2da0dbc4050a12 0x1ab412a82f3063a 0x7440db45098ede 0x14ac0d9843c836f) (w 0xb1c25d85a30ba2 0x7461fb848b095e 0x7440ca80030a25 0x12fa0e8c50b036e)) (q (w 0x27221ec4df0766 0x344050407580ea 0x5c400944bf811e 0x21c2ff452b8266) (w 0x155402d843107ce 0x10f229ac1e1080a 0x15360e881b70dde 0xe7414481830ee9))) (q (q (w 0x2843c884990db2 0x10c04785350e56 0xb1c38d84ff05be 0x130426981e1095e) (w 0x60e1f9854d03a2 0x6dc0c1872f0a3d 0x26425841838a02 0x14220c1c18309fa)) (q (w 0x15c00941b78cba 0xd3408b836483a3 0xf6c266411787e6 0x10f21a6c29d097a) (w 0x1bbc1a68195036e 0x18c0a18012836f 0x12e42d185448287 0x8cc2c3434d858e)))) (q (q (q (w 0x88c1a686ef0a32 0x107c0ca80fd0cc6 0xd241d984050532 0x67c33c83e70dae) (w 0x17d40d182c281fb 0x5741ff41a3880a 0x13c1d2820902b6 0x13343bd80d50346)) (q (w 0xd241d9841f0972 0x105c1f386d7070a 0x1bbc0cf81cf0cf2 0x147a07ec29901fa) (w 0x9ec1e382550742 0x73c104833302b6 0xbec179838501aa 0x147a0aec0fd05ca))) (q (q (w 0xe14202815d0a86 0x6dc07e82e50d26 0x4da07ec5010306 0x1c24259415d82e2) (w 0x101425484bb0f26 0x60e08c862482e3 0x12f43c9871b0989 0x5c40c184cd080a)) (q (w 0x184c32f41718986 0x17ac069848f0307 0x68e06584a903b6 0x17ac06981830921) (w 0x18a0c1c4bd03b6 0x6de309805501ba 0x8ce181867b0c49 0x76c2f581b70921))))) (q (q (q (q (w 0x8cc26484bd0afe 0xe5c134825b0986 0x5c60b88303028a 0x60c0dbc48b0a15) (w 0x9a40b880cb0346 0x130c0a2839704b6 0x60e37e84cc82e3 0x14dc37785110976)) (q (w 0x45c26b417182e2 0x1d220d1c3a9076e 0x137c0d1847f0602 0x68e26a83cb09b6) (w 0x1cfa119c117076d 0x68c26d826981a2 0x5c40f081e50952 0xeb4355417181fa))) (q (q (w 0x16400941a383e6 0x34c13d848f0c26 0x168c197832d0196 0x76c0f185eb0346) (w 0xb9416384a90f22 0xeb4222405985f6 0x68e0f185eb035e 0x68c288848b0999)) (q (w 0x12f20d7c4c304aa 0xc0c0d784d5051a 0x6be23181cf0602 0x7961d682270e91) (w 0x15bc0f2874309bd 0x6bc0f084db04aa 0xb9417982fb00b2 0x18e202cc0fd02e2)))) (q (q (q (w 0x37431341718196 0xccc13d8283091e 0xe5c09e814702e2 0x14ec13282e50f22) (w 0x6be25b84050a86 0x6bc2d184390975 0x12aa0d7c4a9058e 0x133402d81f380da)) (q (w 0x14ec28883f30dfa 0x7d40cd4227880a 0xcb60df8218851b 0x150c1cb813d03ea) (w 0xd340c18510869b 0x6bc11382fb080a 0xf8c07481ac8307 0x150c1cb81410c6e))) (q (q (w 0xc040fa82fb080a 0x3a4065828c81d3 0xbec2028543072e 0x6bc11381830d76) (w 0xd435c40e98a3e 0xa0c249805700c2 0x954068833304f6 0x51c17282f3027a)) (q (w 0x150c2178265072e 0x3a426d84df082a 0x10142a74061880a 0xb1c21783e703e6) (w 0xe5a074c059080a 0x1e6407441838336 0x16607e805900c2 0x12d4030c60f0a35)))))) (q (q (q (q (q (w 0x3202cc0fd00b2 0x62c1b9810700e6 0x175c25384b307ee 0xd2425484bb03c2) (w 0xa74264400d839e 0x3a607e84db03c2 0xda083c0dd0285 0x423784730096)) (q (w 0x24c040807308c2 0x6141818b06e6 0x201bc613020d 0x12e0e783b50652) (w 0x12e02586190ae9 0x77409b85990c91 0x147c246804b03c2 0x16400680e90cf6))) (q (q (w 0xccc0e780008097 0x1ce0d182548003 0x12f412a81e50add 0xcbc180800100e6) (w 0x76c02b80368003 0x426f8255094a 0xbec199827b0506 0x3a402582e505e6)) (q (w 0x60688059001a 0x374006c6850439 0xde1998283091e 0xb9401b868502e1) (w 0x12a425d87710a76 0xcb201bc405096e 0x12e0fa83b702b6 0x62c28a80890e09)))) (q (q (q (w 0x9dc20783250d2e 0x32c26d82550ee2 0x4c0fb86c680e7 0x124c0c2813700ae) (w 0x12c12a80d303ca 0x65432680cb00e6 0xe441c980fd006e 0x10bc17980590a86)) (q (w 0x4e0008405082a 0x4c07e853309b5 0x10542bc842e8027 0x3440008013080a) (w 0x178433e84a48027 0x37415e404b8a46 0x10c41c981ed0096 0xdc29184050af2))) (q (q (w 0x400980d109be 0x6377805901fa 0x12d2009c0fd0a35 0x4c0e780010c3e) (w 0x10ba01bc00101aa 0x101425d84150c06 0x16620286348097 0xdc000860f0095)) (q (w 0x8f412a40378026 0xf2c1ee84170cae 0xd14202842f00b2 0x4c3cd80368097) (w 0x1c6c27f40018002 0x600085008027 0xc9c000845909b1 0x113c134851e806f))))) (q (q (q (q (w 0x401b84d90a36 0x10e428f4037864e 0x20602a852a80e7 0x24e03983030a3d) (w 0x619380010896 0x182069c15f0c35 0x625a80370002 0x17a01bc1610771)) (q (w 0x2cc346405f8ed6 0x3f6384851281d3 0x175417281cf027d 0x105436b844b020f) (w 0x131a09fc37d070a 0x27403684d90912 0x414e80d1011e 0x57c06a864c82bf))) (q (q (w 0x3ac321850a82c3 0x169428d8477027e 0x2840048001022a 0x23c34880a10046) (w 0x35408c815f02c2 0x1a2000c09302be 0x41c36b400980ee 0xd52049c415070a)) (q (w 0xfba06ac25b04ae 0x1de40ee818f056a 0x1e52075c415081e 0x1a3a083c77b02d6) (w 0xe941e1413f8112 0xf9c0ff83350792 0x13a0afc16f0df6 0xa2c12a41618ec6)))) (q (q (q (w 0x616067861682e3 0xcfa0cdc0770e45 0x180426d41a381be 0x60008500835f) (w 0x1d9a0f2c0cf0409 0x7ce22b82f70542 0x14b20fbc45b0755 0x3f20ffc0cb00da)) (q (w 0x7ac21d40038006 0x14441f9805a840b 0xbdc07e871f08f2 0x16e00084570006) (w 0x10e405083010ced 0x872113c4a90086 0x7842a9816f02be 0x7a4113845705ee))) (q (q (w 0x115c3bd805b0876 0xc000808f05ee 0xd44113871e80b7 0x115c386808f00b6) (w 0x16e001800105ee 0x73c2ab871f0001 0x115c17b81c10c22 0x57e0fe80030002)) (q (w 0x115c38e405b80b6 0x1c8c25442278002 0x57c0018227047b 0xb0a02dc05b00da) (w 0x5041f383970e0e 0x78405a85530862 0x2d617b840508b6 0x16c000800309b2))))))))) (q (q (q (q (q (q (q (q (w 0xa6439180388283 0x32c006403980da 0xe421d852d03d2 0x101422d81e1035e) (w 0xc036800101fa 0x16c0a0806d047a 0x101405684ba801b 0x3f4102803980c2)) (q (w 0x36006805b0002 0x1dea02dc06d0b01 0xa1408340ad826a 0xdec00182f7038a) (w 0x422b80fd001a 0x540158048820f 0x5fc3bb834f01c6 0x162408381bd031a))) (q (q (w 0xdec22b870d015a 0xc00082f701fa 0x7fc05a4015801a 0x340018001031a) (w 0x4ba006c01509b2 0x1b8a00ac12d0342 0x7a428f8415081e 0x147a024c1cf0d7e)) (q (w 0x3f420280490a8e 0x814006800105ee 0x1a9c219400d801a 0x6b2024c3e907da) (w 0x28205ac43306a6 0x10c083c08f019e 0x3ae20280ea826b 0xbdc02c81e109b1)))) (q (q (q (w 0x16600680010006 0x1262db80490351 0x402c845b09b1 0xe441c9804a80b3) (w 0x8f422d81e10862 0xc17b805900da 0x12e07e800d0002 0x1d8201cc6750071)) (q (w 0x1d9c1bb838502a6 0x33c01c4059868a 0xe6000804b01fa 0x15bc01c845700b1) (w 0xbdc00680fd039e 0x70402480010006 0x7f400182f7080a 0x16c00680010096))) (q (q (w 0xd412640398096 0x37c02a801500c6 0x18ac395849302d2 0x88c0ee856f0b12) (w 0xd7c0a7812c802b 0x1c2c481370052 0x1261f18191031e 0x164c05a808f0029)) (q (w 0x7dc34a834506f2 0x32c02f812c802b 0x1c2c2968493006a 0x18ac087808f0e56) (w 0x540368085000e 0x7cc26d866b0092 0x7dc34a85930f3a 0xd1407b879705ee))))) (q (q (q (q (w 0xe40018379080a 0x5607e800d0002 0x54024c2050a3d 0x7cc202835701d6) (w 0xc07b86950002 0xd1401c83790b26 0x1bc2000c0fd001a 0xb3a001c51b04fa)) (q (w 0x1362006c29f05b6 0xe742f6401587fa 0x12e2b582ae8073 0x16618582ef0675) (w 0x17042f281d90ca1 0x121414a405b8be2 0x13a202fc25104a6 0x3ae14c80b58002))) (q (q (w 0x158405c85d905a1 0x17c24a84e10082 0xcf406f80eb04f6 0x1e2202fc2f10672) (w 0x56409b40fd80f2 0x1b4c16884130e7a 0x3f424b410f84a6 0xefc1dd810f01fb)) (q (w 0x2e405e80bb052a 0x3ac12882530152 0xcf406f805f0196 0x10ac21781450672) (w 0x3f205dc41705e2 0x32c07580bb0ac2 0xbc419e80df00be 0x2e416980fc8177)))) (q (q (q (w 0x2ec1e983d905c6 0x105c06f80eb00be 0x17e178833d0196 0x92a05cc403072d) (w 0xdca05dc0a10caa 0x416e40bd839e 0x13a207ec4f500be 0x3f602f80fd05b6)) (q (w 0xe34087c1e30861 0x3f618580fc8283 0x9520a7c4110e01 0xc1c02f415384d6) (w 0xe9c11c82ca80bf 0x6860eb82d682bf 0x6be208830f08d9 0x242032c0e300c9))) (q (q (w 0xda019c74d0066 0x35c0e640378502 0xa6400084e281af 0x7361c2822e838b) (w 0x17520a7c30f029d 0xaba0ebc4150896 0xbac21041d98536 0x7de187829283bb)) (q (w 0xcf20ffc2590679 0x7ac0f2422785de 0xb6c20482c083cb 0x1b4059852c83d7) (w 0xe611c8038845f 0x1a00dc01f0035 0x54a00fc095012e 0xcf41a082ef05ea)))))) (q (q (q (q (q (w 0xb64118836282a7 0x104c11c85ba847b 0x90c2ae80ba849b 0x2c421340bb848a) (w 0x2c605080af815e 0x90e1f881d50845 0xac415782230a81 0xc1c36942658802)) (q (w 0xa0e18d804e84d3 0x10341518085057d 0xa6e0f086c8851b 0x1e0214ec4510c95) (w 0x7c153428f851e 0xa8e2e9833e8543 0x1dfa13ac2750e89 0xe2153c16f0bd6))) (q (q (w 0xe1c3a840398826 0x34405d42af809e 0x2ee021858b0c0a 0xad633486cb0481) (w 0x1a7a160c08f0e55 0x14bc29442c388a6 0x160a165c26f04d6 0xa9a16bc2ed03aa)) (q (w 0x1dc413b42a788b2 0x1540a142778822 0x1dca0a1c16d01ba 0x9da16ec44f0822) (w 0x10443204277889e 0xbbe1d0831f05c7 0xc1201cc3770071 0xbd412a42fb8822)))) (q (q (q (w 0x36606c86b68607 0x1962182c3f10845 0x114c19543258836 0xcae225865c8653) (w 0x110c0e181550ad9 0x7541fc41c3882a 0x101422581c2865b 0x25e04b823a865f)) (q (w 0x6600c82630459 0x27a03dc00b00f5 0x102c340423b8b22 0x102c07d874a84c7) (w 0xcee03b86f4866b 0x732087c395021d 0xcf61c287510df2 0x6e20fbc41103ed))) (q (q (w 0x114c39041098212 0xd3622a869c8683 0x156a1a7c40d0aa1 0xa7c0f5435181be) (w 0xb2e18f82ca83d7 0x17da02dc45d00b5 0x102c1ae4353880e 0x114420d866486ab)) (q (w 0x15f40a4836c86bb 0x13920a4c40f07ca 0xdce278835f8532 0x11641c285f30ba9) (w 0xc3c01843958806 0x115c34343978822 0xc440ff85c2873b 0xa6400084e683ff))))) (q (q (q (q (w 0xc2c11343a189e6 0xeae1d4857c844f 0x4441b7802d02b1 0x99c031402d86ee) (w 0x99e229864a8223 0xdbe13685db04a9 0xca20c2c0790309 0xc8c21f432983ea)) (q (w 0xee61768420875b 0x11220aec17b02b9 0x1a0a0bdc3af0afa 0xda422443af8812) (w 0x105422f436985b2 0xf0e17284208777 0xcbe19782ef0f21 0xd9a1ecc4590ebd))) (q (q (w 0xf3c14b81b90caa 0x1c8c036861c86cf 0xb9c21043db85be 0xf161c383c487e7) (w 0x1da20a3c1470bb9 0x94c19243fd811a 0x10c0588722864b 0x84e109858c8163)) (q (w 0xe021ffc58d098d 0x1b9c1e4827106ea 0xf6412a8155050a 0xf7420b816f0b0a) (w 0xf5c3bd80ad0716 0xbdc3438553033e 0x13ca056c18d03c2 0x78426341558dd2)))) (q (q (q (w 0xd141bb826282df 0x9c61cf85ce84c7 0x5de0ef81770439 0xe06207841b0885) (w 0xd7a1e4c4570ac5 0x71c09b435f8002 0xf6613e8710838f 0x1034146868b000d)) (q (w 0x13e414c84ea851b 0xc9618c83248847 0x7b40f883890761 0x18240d241f1841a) (w 0x7860f082ab0a7e 0x125a106c5670a41 0xfe27084ad007e 0x131a155c2230d99))) (q (q (w 0x71427743b18bc6 0xcc619883c6838b 0xe021afc35f09e1 0x80c26743098612) (w 0x94263438189aa 0x64404281ac804b 0x10e61d386a0884f 0x10f62da875b0b65)) (q (w 0x18cc043801b0dc9 0x117e0ea84d08037 0xe9e1d3831f0ad9 0x1b7a231c7910f25) (w 0xc44278446d8202 0x10c405c842e88df 0x13e02782ba8173 0x69a128c2510a61))))))) (q (q (q (q (q (q (w 0x15b215dc0fb03be 0x104418f852904e6 0x11de1ea86f688e7 0x11021e4c28b0791) (w 0x49a23fc3a30d86 0xc6415a41278646 0x644263425384a6 0xad61ea85f28323)) (q (w 0x1472157c409055d 0x11640a040b5816a 0x3c607884c68283 0x131a0c9c1950325) (w 0x6ac26341a7834e 0x6a60d484c68357 0x131a0efc1df098d 0x69426341ad835a))) (q (q (w 0x21604284c6834b 0x131a043c087098d 0x10342634407880e 0x102e20584c6881b) (w 0x131a0dec1bd098d 0x63c26340f581ea 0x3de07b84c6831f 0x6fa07dc0fb098d)) (q (w 0x163c26341bf832a 0x12262b784c6890b 0x131a090c121098d 0x14fc263448b8ab2) (w 0xef61de84c6891b 0x131a247c5cb098d 0x19c26344918b7e 0x1c603884c680cf)))) (q (q (q (w 0x131a24ac555098d 0x1a6c26344a58cae 0x12a639d84c6894f 0x131a05bc0b7098d) (w 0xfec263418d831a 0xd4e1a984c687f7 0x131a255c74f098d 0xf2c263435586aa)) (q (w 0x16e02d84c68797 0x131a14dc29b098d 0x654265434f869e 0xcd619a84c6832b) (w 0x131a146c28d098d 0x5dc26342138426 0x109e21384c682ef 0x131a056c0ad098d))) (q (q (w 0x784263426384c6 0x10f621e84c683c3 0x131a00dc01b098d 0x4540df42bb8576) (w 0x125c066803e895b 0xfd4303835e895f 0x13dc2ef849686bf 0xcee020833a8963)) (q (w 0x11121b7c45b06dd 0xeee20784490776 0x12ce20e818f07dd 0xb6c14f8409009d) (w 0x50e0a183fe809f 0x1382058c08f0161 0x84422440eb81d6 0xc6421f4211887e))))) (q (q (q (q (w 0x6b221fc4110836 0xe5412f83e90e5a 0x5bc22c819f0baa 0x68426e425f8816) (w 0xa8616d82a0872b 0xa3415087370729 0x93418880310ce2 0xa36209829f05b6)) (q (w 0xa861e983e30355 0x6aa025c4010095 0x38402d43958312 0x8de1ef823680b7) (w 0x50c0b680550221 0x1a8a088c0dd07fe 0x1dc04f414388a2 0x68e14881a282db))) (q (q (w 0x952200c1e90589 0xe6c1ae84510782 0x20c02543c186ee 0x11a41e782648893) (w 0x9d406442658106 0x4e415a86ea88d3 0x1db4110849b0726 0x6fc05e845b0b9a)) (q (w 0xbc41a88254817b 0x5341e5818705f2 0x116c0f6821d0192 0x10b209cc16f0112) (w 0x101c1c980fb056a 0x5bc09c850b01f7 0x116c1118311017a 0x12d4021809f044a)))) (q (q (q (w 0x12d402180a30196 0x5bc07d81ec8273 0x88c240850b01f7 0x5360b7822508b6) (w 0x126c15380fb0439 0x116c111816f029a 0x33409c80bd044a 0x10c11280a30196)) (q (w 0x157a05ec223096a 0xa6427a40fb85f2 0xbdc070826c8273 0xc543c7414d88b6) (w 0x116c000833b092e 0x3840a682db05ee 0x48c0a38358829b 0x19409286670032))) (q (q (w 0xa1c02b817d00c6 0x48e0a684e880cb 0x116c2e68065037d 0xcec24f406581c2) (w 0x1bfc0e78065024b 0x48c03f814d0316 0xfdc303850a80cb 0x10c2032c12300ca)) (q (w 0x116c17c838b0e52 0x51e07e82548247 0x9520a6c63b0a15 0xefc31e418785e2) (w 0x61c0a08431067e 0x10d40e780e10622 0x51c09c806508b6 0x48e032845b0246)))))) (q (q (q (q (q (w 0x9542a4810f0c79 0x52c07e8419037e 0xfdc0708699085e 0xaa4032818b08b6) (w 0x1a07ec40505ee 0xb6402e802b008e 0x19fc0c180c10186 0x29c0548613054a)) (q (w 0x88414a81bf00bb 0x4f41e980e1067e 0x10c405c842f0726 0xbc41838561082e) (w 0x48c032845b04aa 0x1b6a053c435039e 0x10c41c8825b08de 0xb1c22d80a705f2))) (q (q (w 0x10c2053c435039e 0xa52054c2f90eca 0x10c419f83d300ba 0x954178856104a2) (w 0x116c07083110152 0x29c1a48005096a 0x62c03f8435039e 0x2a2002c12300ca)) (q (w 0x51c07083110e52 0x16032845b000a 0x3f400280eb0272 0xe841378784800b) (w 0x13dc18a8233067e 0x4278838304aa 0x1a1c1eb8393021e 0xb6c0c684b507ba)))) (q (q (q (w 0x105c0b780e106de 0x116c00282f7092a 0x56c00084b080bb 0x1740f6821d057a) (w 0x5bc203836f05b6 0x116c17b8495082e 0x384056800501c2 0x176274800508b6)) (q (w 0x19600280e10319 0xaca053c07900b9 0xb940328079017a 0x38405440ad80ba) (w 0x105c0b782550622 0x116c00280ad092a 0x9ac379823a8153 0xf74070833f050e))) (q (q (w 0x14056849507ce 0x2a4186806508b6 0x1602e8139014e 0x138202ec00109e9) (w 0xa6405a40658c76 0x1741b98065014f 0x234230405d883e 0x8408440658116)) (q (w 0x119c032859b0e4e 0x860c580ed08ea 0x22e30980dd043d 0x73c06f80d7092d) (w 0x23622b82f7033e 0x2a600280cf09a1 0x1d8c12a828b0685 0x2b622b8679082e))))) (q (q (q (q (w 0xf1c13283a50911 0x18b4142820902b6 0x115c1c2800509a2 0x2b627080ad039e) (w 0x185c036816108ed 0x7cc33c84b5082e 0x2a422b80ad05ee 0xfc02583fa8153)) (q (w 0x32c0e780df00f2 0xbdc270862d05ca 0x23425a404b8152 0x1e600284d103e6) (w 0xdf436286fb04a9 0x1e406f803f0d9e 0x12c33c84170832 0xfe22b80a90196))) (q (q (w 0xcd2025c0df095d 0x57409b80630032 0x994257808100ae 0x165c00284d10096) (w 0x1b3c14283e505f2 0x115c2ea86d50c5a 0xe1401f839d09c2 0x101c1de81e08033)) (q (w 0x12e09884b4807f 0x6a2031c0f70969 0xb0a03cc3d507d2 0x23618f815f07ca) (w 0x952054c3230651 0x11c42d882670d8e 0x103c0fa84410836 0xf6a056c4530736)))) (q (q (q (w 0x12d414c84e30682 0x110420d83e707aa 0x114c1cd840f03ea 0x2b41bd80a909de) (w 0x8c4080859c815b 0x2d6047836b06da 0x6ec05cc23108d9 0x2d411b81e90e6a)) (q (w 0x2d6207839b011e 0x2f620a84110759 0x18c2060c45701f5 0x8c431740c3882a) (w 0x3ae22886c081af 0x109a07bc2030049 0x104419240fb881a 0x42612782ae81fb))) (q (q (w 0x94a087c40f074d 0x102c15d41318822 0x6e206801a8283 0xb720a3c4030679) (w 0xe7c016414b882a 0x49e2088126805b 0xda20aec44d06a5 0x8541094161881e)) (q (w 0x12140e380788307 0x12d203cc3e907aa 0x5d425a417382e6 0x3c607884b482eb) (w 0x12d20b3c1670969 0x5fc25a417d82fa 0x61e1be84b482ff 0x12d20c6c3790969)))))))) (q (q (q (q (q (q (q (w 0x6f425a41a986f6 0x6060c084b4837b 0x12d20b5c16b0969 0x11c25a416982d2) (w 0x11602284b4808f 0x12d207ac0f50969 0x43425a410b8216 0x3ce07984b4821b)) (q (w 0x12d207cc0f90969 0x4a425a412b8256 0x4be09784b48253 0x44a096c12d0969) (w 0x45407f4113822a 0x45608a81c081ff 0x6fe205806306b5 0x7620e0c1510225))) (q (q (w 0x118404e80b307ea 0x6b204ec3fd00ca 0x44c0d440b3881a 0xe6c1f2836b06ea) (w 0xea41dd41138d3e 0x6f410c41c783f2 0x5d40b5813683b3 0xe1c114835882d7)) (q (w 0x6240c7861482eb 0x11141d5844283c3 0x84e14684d683e7 0x13f210ac0ad09a5) (w 0x3e42cf421987f2 0x16a207cc18d068a 0x11a416842258456 0x9c01582d48453)))) (q (q (q (w 0x8de0b381368467 0x3e008800f0a95 0x141c26980a909fd 0x18a40e240118a06) (w 0x8ee20885b88153 0x14140d081df024d 0x5fc0fa81d8824f 0x2b427f81a10c32)) (q (w 0x712093c505024e 0x11fa0efc5050916 0x30c215848904b2 0x94620384150716) (w 0xc64310869f0cc1 0x13f2129c415038a 0x20c0cb80e704ca 0x94c12a832b09c6))) (q (q (w 0x134c0ef81c505de 0xe8c21f40838a0a 0x1044128848904aa 0x112426740e785de) (w 0x73c17282f3032f 0x75c073823b0dae 0x954195819683bf 0x1b5c0e782e503be)) (q (w 0x75c073823b05de 0x2f61cd80bc832f 0xb2a0efc6450651 0x10fc2d8825505c2) (w 0x5fc1cd81a904ce 0x51c0cf42538846 0xa9c1bb83850efa 0xadc1198128828f))))) (q (q (q (q (w 0x1c21783b10216 0x69c04383e9031e 0x6f407d84a9034a 0x42e0bf840502de) (w 0x43e202810f08c5 0x133a119c30d0bf5 0x88c2b24259800a 0x1fc0cf8741039e)) (q (w 0x96c31d84d484b7 0x61c031835884b7 0xc3c1cb86d084cb 0x15ec0a4426d8822) (w 0x14320a4c39b053a 0x38c21e426f8406 0x5de0718176850f 0x54c1a680790421))) (q (q (w 0x9b41cb8273094a 0x104414f82db001a 0x9cc1364079861e 0xa7c16d800d088a) (w 0x1ac43374211861e 0x95214ac4a5057e 0x1c4a14ec4390612 0x103c0898375005e)) (q (w 0x1a7c1f2839b0a5e 0xe3c1e34113861e 0x44c11c82550516 0x89c2e282548227) (w 0xb6c07081ff83fe 0x7fe16d81fe844f 0x8e60798389075d 0x100c1c980f306ad)))) (q (q (q (w 0x4bc031837e81e7 0x27423a412f8252 0x19b4167409d81da 0x110c22283e70d7a) (w 0xc28040ed8822 0x112c0c38092854f 0x5600a851c8127 0x4c4157c25104a9)) (q (w 0xad6225841105de 0xad406d809306bd 0x24e17082a7046a 0x13a404983f30a39) (w 0x1362049c50109b2 0x5740a640db8d4a 0xa6427a84110a3a 0x1c4a049c0db0126))) (q (q (w 0x55c06483e704ea 0x24a064c411061e 0x24e27484d905ae 0x55e270870909cd) (w 0xbbc1c6862d0861 0x7242b0415d88a2 0x5741d18255026e 0x6bc0a782ef0182)) (q (w 0x6600c805c8183 0x108c02ec45f0b59 0x72631681c282bb 0x3b211ac0a90a09) (w 0x114c17081f50646 0x10d215ac093054e 0x3a4159409d813a 0x181c04e807b001e)))))) (q (q (q (q (q (w 0x17a203dc3f5032a 0x1422a807b037a 0x10740b9823680f7 0x1b82074c443043a) (w 0x1ec2d78237837a 0x30203dc093056a 0x73c31f423b8476 0x3c00586048577)) (q (w 0x9640d084ea8017 0x1ec04982b503fa 0x3e04982b5046e 0x3e00781570272) (w 0x95203dc2ef0c59 0x9dc20180fd0186 0x16bc2824093889e 0x55e2d7823481fb))) (q (q (w 0x2f2049c16f0125 0xecc21b84dd04fe 0x5240af8170817b 0x1144187869f07ca) (w 0x1914167417186ba 0x91c1588231052e 0x9f41fa8447032a 0x8de3148520846b)) (q (w 0x1e4c061831905f9 0x113c2eb84030296 0x52e31480da8187 0x65411a83490139) (w 0x103c21b800b0296 0x36c11b82e1001e 0x4e406d81570b5e 0x10fc04682548017)))) (q (q (q (w 0x108a046c39b08a6 0x16c423c808d0ae2 0x114c1cd81a9015a 0xfd4007800b02fe) (w 0x16bc28e400b81b6 0x2e06d800b000a 0x952046c2d709a5 0xbbc2258251087e)) (q (w 0x36e0c6814c813b 0xa9425981c7026d 0x57c2b982550632 0x103c1a2806301e6) (w 0x2c06d814d080e 0x1d4a06dc51d001e 0xee406d40f385ce 0xe6c04e851c81b7))) (q (q (w 0xfd40794157881e 0x55c207839b013a 0x3ce00780db0016 0xe6c04e808d0a09) (w 0x3c207800b01b6 0x692046c13901e6 0xd6c00e82610536 0x634031840b06ae)) (q (w 0x2340a681bd068a 0xf4206dc00f0016 0x99c065825304f6 0x6a40568491077a) (w 0x6f406d817f08a6 0x2c007840f011a 0xc3c22681c8811b 0x101c21481c881b7))))) (q (q (q (q (w 0x3ce187840f089a 0x6e40f4808902c1 0xfa41f68101036a 0x5c0d6812d0312) (w 0xe6409e8145045a 0xd5c1ad801d04c2 0xd140c680630816 0xc3c079814d001e)) (q (w 0x5e046800b001e 0x101c214862d0c19 0x574046800b001e 0xaba00bc299002e) (w 0x17200ec45100a2 0x5c400e84230532 0x103c00b81a906ba 0x3e046800b001e))) (q (q (w 0x3c0de86e10271 0x2e274800b011a 0x7e402a816902b1 0x110a007c3a9021a) (w 0x7a404482310dda 0x104435982c90c5e 0x67415582b2802f 0x14631484d6803b)) (q (w 0x15614c814b09e9 0x17618083d90c89 0x11aa046c5af0a2d 0x104421b805d06ce) (w 0x35c168405d820a 0x2c02a805c81af 0xa6427a8055011a 0x1742d7852080bb)))) (q (q (q (w 0x2a4269405580aa 0x23635280fd00bb 0xcdc064405580aa 0x5c0f4808901ae) (w 0x15418786b30592 0x1a9426b40178016 0x1a9437084d68153 0x1540058017095a)) (q (w 0x52c28e40178272 0x15604683f50ae2 0x100c30780050701 0x5c207842901b6) (w 0x16bc28e800b00aa 0x36c201826e811b 0x136a064c40f0852 0x148425681d30dc2))) (q (q (w 0x2c02a808d0192 0x5e14c84f5002e 0x111202ac0610015 0x24c26c40618c8a) (w 0x5c02a82c7004a 0x147402a805d0016 0x236069800a80ab 0x23401280c309b1)) (q (w 0x15416380170016 0x2360c2800a80ab 0xee428e805500ba 0x1760fa81f280ab) (w 0x144a061c7390a2d 0x34e00580c98c32 0x137206bc1f502ed 0xb5c26c40db830a))))))) (q (q (q (q (q (q (w 0x15406980f301b6 0x128a07ec00b002e 0xdc3ab845501ae 0x3f422a805d07ea) (w 0x3cc005830f0822 0x146c00b805501a6 0x11d407740178272 0xde08d80650136)) (q (w 0x108a00bc01709d1 0x3541e2405582aa 0x5c03e851c80cb 0xee09c803b03d2) (w 0x10dc13f81fb0a39 0x5c1d9829909ea 0xfcc01d807d83d2 0x169c212403b8a02))) (q (q (w 0x30c14581d50412 0x110c1cd841b04aa 0x10440d7830f088a 0x2c00b814308a2) (w 0x2a04dc1e909ea 0x5e415d40c38186 0x186417684d7084a 0xe6c2f783f50016)) (q (w 0x13d41878411088a 0x34e00b84510532 0xc3c222839b0186 0xfd404d84f5035e) (w 0x5c01d84510532 0x26e103803b83d2 0x30e01d87330a01 0x191c30c84830889)))) (q (q (q (w 0x10dc13f832301ab 0x35e00580170766 0x10dc30c85710021 0xfd400580170766) (w 0x42077c0c301ae 0x702079c6b307e6 0x1412019c0910066 0x145a041c0830896)) (q (w 0x14600586b300a2 0xe6c2b681df0179 0x10dc13f841100a2 0x1372028c0170766) (w 0x2c012819703ea 0x5c1d9843704fe 0x3f60198024817b 0xc8c14c80510179))) (q (q (w 0xd9c12282ac80a3 0xb9c39281050c5e 0x46e0fa84d6817b 0xa6400b80bd01fa) (w 0x2c01d80510822 0x2f40fa847c817b 0xecc21b805101e6 0x2c077803b002e)) (q (w 0x1acc03340bd8186 0x134c0088453024e 0x10dc07780c3017a 0xec00b83b30016) (w 0x35a008c29909ea 0xee14c84f500a2 0x50c221841b04a9 0x146187841108a2))))) (q (q (q (q (w 0x30436b838101cd 0x19e228823b00f6 0x13d418780d301a9 0x5c228800b0532) (w 0x161c2e3811e817b 0xcc20885770086 0x46c34f83e50736 0xc3c0058619017a)) (q (w 0x114414c809b09ea 0x2f40fa80170022 0x1222008c0110136 0x10440eb809d0746) (w 0x26e00b86a50a3a 0x4428581170a25 0x13d404d80bd8016 0x1f401d409b8532))) (q (q (w 0x140203ec5010136 0x19203ec07d07e6 0x16540b2825507aa 0xcc01c86e90c8a) (w 0x2c21b8377068a 0xe6c207801102b6 0xe60fe801700fa 0x6641c582010661)) (q (w 0x10fc0f4830104aa 0xbbc374809d05c6 0xe6c207815b0896 0x19407b850e80cb) (w 0x1f400880170072 0xe600583f50532 0xcc1b982030955 0x5c01c80550846)))) (q (q (q (w 0x2c14c807d06c2 0x7a437480608067 0xcc13f803b09ea 0x1f41cd83b3086e) (w 0x20a019c299002e 0x5c0058033015a 0xce28083f300fa 0x5c03d86d70179)) (q (w 0x36a01cc51d0066 0x7f401c839b029e 0xe600b80330016 0xa6401c80190845) (w 0x2a01cc033002e 0xd74089403b8c32 0x15609984510736 0xbec02a803b0a2d))) (q (q (w 0x13d4187806709ba 0x56c00b800b0072 0xe601982990022 0xe401d811b01a5) (w 0xbea01cc033011a 0xdd201dc30f00aa 0x1542be81510e62 0xddc1f2803b0aee)) (q (w 0xe6c0b8869f088a 0x2c228801102b6 0x23427a830f0822 0xe40198299002e) (w 0x7d4354400b89d2 0xb4c04484008023 0x2c14f841101da 0xce0208162802f)))))) (q (q (q (q (q (w 0xe60228047000d 0x14740058411065d 0xbc16c403b854e 0x77401d402f8e7a) (w 0x113c32d403b8a02 0x59c0fa817a808b 0xac097404782e6 0x4ba02ac2410e7a)) (q (w 0x15416c802f004e 0xbe22a8078804f 0x3413987010029 0xb6c14f826d0822) (w 0x79a00ac00b054e 0x1c115849b01be 0x172428e85a1012a 0xafc17285a90446))) (q (q (w 0x146c206829f05b6 0x9cc3808015094a 0x34127827504d6 0x7dc16d826d072e) (w 0x2c14f8411054e 0x128c06e825c802b 0x904125802b0082 0x141413e823104ea)) (q (w 0xac09f82d88057 0x114005829f0a0a 0x6842088015008e 0xac10685028057) (w 0x64a015c015008a 0x9cc1f782d900d6 0x18dc2b6834703de 0x105413b8405089e)))) (q (q (q (w 0xac28e829f0822 0xae0d0800b002a 0xac16d8455002d 0x11ca00bc0150016) (w 0x1140e1803f056e 0xa7c2088093089e 0x18c10c402b881a 0x6441a781ab039e)) (q (w 0x147201fc40d010a 0x5c00581bd0056 0xe40c14045802a 0x3d424c81a5091e) (w 0x1c13d8281010e 0x10440238027076a 0x2c0de802f053e 0x8ac0e78218804f))) (q (q (w 0x1c253808700e2 0xfc013809705fe 0xa7c20880450232 0x6f4015802f081a) (w 0x146c0058015002e 0xc1f084d2802b 0x9e227810e802f 0x9c00181a10a09)) (q (w 0x5e0058015002e 0x5c00a83e10519 0x95c19c40278016 0xa741ea82f50ce6) (w 0x7a401384550886 0xb6c1268411058a 0x7dc0448015053e 0x85a00bc00b002e))))) (q (q (q (q (w 0x5f406e800f07fe 0xa52007c1f5037a 0xa7c16d8397049a 0x5400b82a7081a) (w 0x2fc10840158016 0x5c0d48170802f 0xec22881f703fe 0x560058411002a)) (q (w 0x5b200bc4090449 0x7dc04480150086 0x16a2013c00b0076 0x129420682310d5e) (w 0x10440068397004e 0xec005829f05b6 0x82006c323002a 0xb4411883630c76))) (q (q (w 0xf429380890602 0xb84039807f0146 0x562748327001a 0x52010c28904a9) (w 0x6341ab401581a2 0xae1908282804f 0xf2402f823304a9 0xd74098402f88ae)) (q (w 0x3ac2fe828b04aa 0xee209823e8073 0xf6183830d009d 0xf201fc45d03fd) (w 0x144201ec30d0606 0x9a022c4ed0406 0x742013c3450812 0x5cc1cc40478512)))) (q (q (q (w 0x22a027c04b06ae 0x17340ed81e303da 0x81400284d880ab 0x134202fc51f0a3a) (w 0x8c416a4061800a 0x88c04f85870112 0xb6c2f3871500da 0x13aa032c4130086)) (q (w 0x18427c406784b2 0xa9c0d0805e80c3 0x1ac00684f480d7 0x1ac391806900d7) (w 0x1a603b806b0e12 0x127a008c4550021 0x1a035c3b50502 0x8438140718076))) (q (q (w 0x120408181ed05e6 0x8622c840501ba 0x17ac105810d04e1 0x1164147802100aa) (w 0x84a010c1a902fe 0x13cc28b812307c2 0x117411384f480ab 0x6600c84f880e7)) (q (w 0x145c27381230151 0x15dc1a584d480ef 0x13ca03cc3f700ce 0x49203dc519001a) (w 0x140426c80150042 0x3428f805f040a 0x1a428984f50a3a 0x860848254802b)))))))))) (q (q (q (q (w 0x1f6292800d09f1 0x182c004c0090029 0x13fc02a8076802b 0xdc200ac069002a) (w 0x4742c381010462 0x7343a880e50446 0x1560218403070a 0x15400483f7036d)) (q (w 0x5600a800900d2 0x2400a860b0389 0x147421b805f002b 0x1dc00a807c80ef) (w 0x1540328044802b 0x1f400a8019001a 0x24034807700f6 0x540cd8008802b))) (q (q (w 0x117411340098342 0x137c00684d0802b 0x13bc00685068033 0xd940d9868e808b) (w 0x19600485010876 0x61c10e81f10441 0x181c21a850f039e 0x48c039853909d6)) (q (w 0xc9c21b836107ee 0x24034817f0eba 0xbdc017407380ca 0x7203bc2db005f) (w 0x96c0c3838505ca 0x1dc033807900fe 0x1d741fb818b0622 0x19427a807309ba)))) (q (q (w 0x3428f401d80d2 0x68400e806589ea 0x24384806503ca 0x7430c8008803b) (w 0x7603084ee8013 0x141a030c06709c5 0x1f400e800d000a 0x144400684f0800b)) (q (w 0x13dc0068522803b 0x1a605384f480cf 0x62039c05f0a01 0x2c2764005800a) (w 0xc4c0a4869e80ef 0x1e622883c1050a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980287575),(1,1966177),(2,567521729212760128),(4,53),(5,2089172),(6,2089175),(7,9408879915218397200424),(8,140203706294465),(9,1035951066040688681),(10,1085491219684565185),(11,8449581681490282053765),(12,105561572687936),(13,8117540287062052216884),(14,125352782102614),(15,14429642884),(16,8892371100950639321294),(17,5838544903),(18,1026874047126208553),(19,8707903660213207859240),(20,9076843046387410083975),(21,1031446924644491461),(22,72846304058972241673969799),(23,76473450434700799750365397),(24,9076798002144061571207),(25,504430098984878089),(27,3689583024465072283669),(28,9408924968811891458263),(29,1040453574143393927),(30,8449622218285310992597),(31,8892344071655957995680),(34,123153758814294),(35,72845418502659016081277073),(36,2080833),(37,8560118009300698333224),(39,2810226050486519311394213959276384946062688296),(40,9408924968811555815614),(42,9335137995816192106537),(44,8302021240249244057760),(45,1085491218207932468),(46,77380661402826375878418604),(47,17047494780),(48,954831297166606400),(49,125905154768936),(50,1032278),(51,131949851967574),(52,1753212),(53,1179761),(56,8523395679382683140228),(57,17046667360),(58,2147663877),(59,14228111444),(60,9408924972660920459489),(61,126452293746774),(64,8892267504412428337297),(66,117107988783156),(67,117107988668468),(72,1148550411634647206),(76,6510272553),(82,8892262985418631422092),(83,1015895),(87,8388878357),(88,8389320745),(89,7859159749997756579892),(90,9408924972660920402007),(91,9408979020803647176756),(92,9408924972660919164967),(93,9076766473641289064489),(99,76774980764684476340158606),(100,1884201),(108,6509740049),(116,5192928282311992302438310472843304),(120,95118829191208),(124,1040457422299242536),(125,959370085729984564),(127,1026915284114505769),(131,5839003656),(133,5192923329040419722055532677595176),(136,8154397735417671721012),(138,12886417449),(144,1148557009375043636),(148,6789194543930004275240),(149,8560118009300832780328),(154,5839003689),(157,1148555909729329329),(160,8449478081654073696308),(163,77380587593332083373277377),(166,1867861),(169,77379554490087315307290784),(179,106114751782952),(181,132503634845736),(183,139101174472756),(186,8892375604549931081892),(187,77379554359468629777588276),(191,132504104607784),(192,132503030603816),(195,132506789388328),(198,128108608659496),(199,12550823988),(207,9445872508951536042172),(209,9445818456959444811921),(211,9002857885867223318580),(212,132506789404712),(213,9002839868169239298100),(216,2751725590),(222,106115287646248),(223,8560320698773867495464),(229,9076897086833086128283),(236,77378373754336014173110312),(238,1024097),(240,477901681466886725111348887574),(245,8449622213886928781460),(246,12953575596),(251,1148541614467752086),(255,9445818456958974992544),(258,1040449),(265,8302003224200056979520),(266,9408924972110693793856),(276,69521425955105634350530710),(279,81919858106429),(284,8892371100950303449128),(286,9076798001593969721447),(289,1024065),(292,13356277768),(303,76473450452709699157786676),(305,1085494519158644788),(306,8892393618947298459688),(308,9076811514592278274198),(316,4362256404),(323,77380661308229890432180276),(326,8523409190181766955072),(329,9076811516241478590614),(332,712789),(336,1112490274037334068),(337,77379554490082913703403580),(352,712721),(360,999917878962077846),(386,1024060),(405,1148557009375371469),(406,8389435457),(423,959370087072161844),(426,4787215711312250152694669764755508),(458,9002839860471583375411),(471,8892393620049025999012),(476,1024085),(481,1810557),(486,1153060608666992819),(511,106115557081140),(517,16443547700),(518,16443416628),(528,1024092),(546,1153061708313116862),(562,6912548900),(573,3763315956463528099844),(576,9445818439365111021713),(578,9002839868169843277876),(579,16912384060),(582,1148557007965921332),(583,1153027619828146228),(594,117107988676660),(596,1112492474402897972),(607,6510272520),(668,1134995625105686592),(670,73752887684684622807072900),(683,8523358268),(692,9003002018100078477460),(704,5839003668),(707,4698177577),(720,8389435484),(725,8389140528),(734,1148555360443572417),(739,9076870067985173766183),(746,9445872513900143747260),(764,16913301621),(775,7583834153),(779,2751725588),(780,843817),(785,47833453936662),(797,827477),(804,126456722620457),(807,14967038156),(809,9076798001593969721415),(836,5839142982),(847,9445881521099398504670),(858,9335137996365948010660),(868,1135039063399170237),(878,1153061708514320556),(887,8523620439),(900,843863),(901,5838635016),(903,6308945958),(907,999917878961823879),(908,999917878961578119),(917,180241),(931,8302025743299115614368),(937,16912384092),(938,7121289990347640266801),(939,8389558357),(940,1157565304919687264),(942,1157557610485874752),(965,126456722808896),(968,139103053717710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1f628883af0a31 0x13c1a78029000d 0x3e40df82610d92 0x104c1a2818d004e) (w 0x240de80630816 0xa622c810a804f 0x2421982b90165 0x73c2ab84d8809f)) (q (w 0xf941f5804f02de 0xe1413281870d6a 0x13e004840b00c6 0x1f4015801f0479) (w 0x9941ef822b009e 0xd241c281870d6a 0x24006829f00c6 0x1f61028064809f))) (q (q (w 0x13c006800300e5 0x1c2027c0690a3a 0x1c614f822b0056 0x31418d81cb0155) (w 0x394232851280ff 0x17541e683e506aa 0x136422c816f033e 0x20e0048385040a)) (q (w 0x2430b80370361 0x20c28c810501a2 0x3428e80550692 0x14c03f404f809e) (w 0x1cc027800280a7 0x254329404f801a 0x88c01580710b0e 0xea015c413053e)))) (q (q (q (w 0x27c003808900a6 0xa7c0368085010e 0x1a201dc0090826 0x24014404f809e) (w 0x5e04380168053 0x82029c00900b5 0xffa010c3150616 0x12a4094805582ce)) (q (w 0x2401887190e2e 0x188c2e381ba8063 0x1a610284d880b7 0x1c2c0dc806d0729) (w 0x12c09580350202 0x18c205818702fe 0xd600481bd011e 0x13a025c70909fd))) (q (q (w 0x13a038c50103ba 0x9240f5407f8486 0x28c044806d05a2 0x10616d80410e56) (w 0x11c026801f018d 0x16412a80a500ae 0x60414880df0102 0x10200fc64f05b6)) (q (w 0x193c00f8493019a 0x136c21b818702ea 0x18c03f801909ea 0xa8200fc00900e2) (w 0x1060048293094a 0x2540038009002d 0xb6c18880310082 0x6f427a8017853e))))) (q (q (q (q (w 0x240388063003e 0x1bc01980a0803f 0x23c2c080cf0b56 0xb409b4031809e) (w 0x8bc059402d82d6 0x3ec003802d031e 0x7a42108305039e 0x135c07c82390876)) (q (w 0x24031804f0e12 0x137c03c878a800f 0x61c01a8031000e 0x240f081a6800f) (w 0x73c182804e805b 0x1cac25080e3005a 0x1c01884db037a 0x18c205801f011e))) (q (q (w 0xb2003c00900e2 0xd940e780e10366 0x13640de848700d6 0x18c20f840b0876) (w 0x2403e804f07e2 0xc610984d0803f 0x6f4031801709e5 0x9c27a40338012)) (q (w 0x107c00f80310066 0x7e03e83b3009e 0x240de8063002d 0x87c02a821a802f) (w 0x5c27d81f508aa 0x7c00c81bd01c2 0xb200bc00900fa 0x1ac0de80e1039e)))) (q (q (q (w 0x107c20584d9090e 0x5c04783f100c6 0x1c004807f009e 0x10ec03d400780e2) (w 0x28401b81050366 0x5e00480430c2e 0x13cc26b803f09fd 0x5c06580d10c32)) (q (w 0x10ec28f40178692 0xdc08081b30122 0x10c1a486170142 0x15a200cc009002e) (w 0x7b4015803b0786 0x9e14684d2803f 0x13c205801f0931 0x2413183450086))) (q (q (w 0xa8a00fc027007e 0x7b40108481039e 0x13bc24b845d0522 0x344066801f09a2) (w 0x240658263009e 0x10ea00bc0170032 0x185c05080370366 0x146a00cc0090086)) (q (w 0x4142894017802e 0x10c30b80a1006e 0xd24068801f8012 0x7b410781408043) (w 0xb4411483e302a6 0x27c18880890526 0x192427f82db015e 0xd2400f80cb0042)))))) (q (q (q (q (q (w 0x2402786190086 0x1c03f861909e6 0xa4c134803c803f 0x27c044850105b6) (w 0x104c05d8019015e 0x5c0218349053e 0x1fc00f84f5009e 0x1a00bc065000e)) (q (w 0x1e02780170162 0x5e0048455050d 0x12200cc00709d1 0x6200fc0070016) (w 0xfd43a9402185d2 0x9c12f84d8804f 0x7c00c80630042 0x62015c009000e))) (q (q (w 0x1362010c021004e 0x51c064401f803e 0xac010801f08b2 0x6aa00fc003000e) (w 0x2420640218012 0xae004816e804f 0x482016c0090909 0x2424640318012)) (q (w 0x9600480248067 0x123a01ac009016d 0x2400d40378012 0xee00481108037) (w 0x3c201ec0090379 0x240ec403f8012 0x11e00481768083 0x14a004c009001d)))) (q (q (q (w 0xec0d1400f807a 0xee22e82910902 0x7e00f843700e5 0x7c1f887570031) (w 0x1dc14c80650033 0x102003c0070032 0x66015817f08b2 0xa400c803f03d9)) (q (w 0x13a4034851d0006 0x1c012850103ba 0x13d4003814d0a02 0xb407f40038dde) (w 0x7e1f6853c8033 0x142a001c0030a01 0xc440174029800e 0x18416d81ff0a72))) (q (q (w 0x18ec001875d064e 0x1362015c029040a 0x81400184e9002a 0x146c27a802b0772) (w 0xae01e8068802b 0xac001805300d1 0xb605380148057 0xac01680b10029)) (q (w 0x1c00c8020802b 0x5600a851a8033 0x8621b805f0005 0x3843a3814d09d1) (w 0xb9403483b504f6 0x8400180290b42 0xa627a8007002a 0x10ec01e80e10ea9))))) (q (q (q (q (w 0x5400184d9076e 0x8140108305039e 0xc05880208007 0x1c2400e40038052) (w 0x19200ac003000e 0xc7401a401d8006 0xc436e879104aa 0x72010c32b0896)) (q (w 0x5600a832d014e 0xb32014c0030a3d 0x2d4180870f0172 0x142a015c08f0352) (w 0xf3c34482450696 0x1bc011847b0372 0x33c13c80a100ea 0x42fc8015011e))) (q (q (w 0x1c014800b003a 0x136c015878a802b 0x54014800d09ea 0x1c2401b849c8047) (w 0xae01e84530056 0x128400487090a29 0x8c04780d90056 0x26014800d09ea)) (q (w 0x1472015c01509b1 0xccc17282eb0066 0x9f4014802b01a2 0x85402540098012) (w 0x5400684f5001e 0x1cac250400f8052 0x3c281808f002e 0x3427a8023007a)))) (q (q (q (w 0xed2007c0090052 0x13bc00b84970502 0x4ec0744015801a 0x7d400885bd043e) (w 0x127420780e1062e 0x140422a80170e12 0x5401e808f0e56 0x24014802b007a)) (q (w 0x7742924009801e 0x2400180250002 0x60018507000e 0x1c013801f0031) (w 0x17e43a9400f8012 0x3c00d82e5000e 0x8406780a300da 0x7f400682df022a))) (q (q (w 0x3e00080090086 0x4a008c0990011 0x13d40048011042a 0x1dc0078001001a) (w 0x12fc01240018006 0x2400085030086 0x7a402d4001800e 0x103c34f844507ca)) (q (w 0x4d4004400d8736 0x2fc028400f803a 0xb6c01c81ff05ea 0x1272008c45103ee) (w 0x7d401d87090582 0x32009c78b062e 0x11440098317011e 0xa403b801109ea))))))) (q (q (q (w 0x36001800f0002 0x24021810700cd 0x1282007c00d0006 0x103c02e80470582) (w 0xc5c0fa87090a2a 0x19c00784db0eb2 0x4193800d0a46 0x183c00440018006)) (q (w 0x1c0128044801b 0x2003c0030012 0x29c0034001801a 0x1c0ee8500800f) (w 0x40538004800f 0x60018007064e 0x400e80b10011 0x2c01440018552))) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h60 h64 h79 h91 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1620,(R u57 Z2956 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z476 14),(R u36 Z2030 36),Z3644,(R u14 Z476 14)⟩,⟨Z936,Z2382,(R u53 Z4135 53),Z936⟩,⟨Z1227,(R (R Z2697 u100 100) u124 124),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z91 1),Z1658,(R (R (R (R Z3179 u54 54) u61 61) u64 64) u190 190),(R u1 Z91 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u121 Z2096 121),Z3914,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u79 Z2426 79),Z4163,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1325,Z2840,Z1325,Z1325⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1814 u97 97) u100 100),Z3259,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z762 79),Z2167,Z4041,(R u79 Z762 79)⟩,⟨(R u85 Z1109 85),Z2486,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),Z2906,(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩⟩,⟨⟨Z402,(R u101 Z1937 101),Z3317,Z402⟩,⟨(R u79 Z813 79),(R (R (R Z2275 u76 76) u100 100) u124 124),Z4114,(R u79 Z813 79)⟩,⟨Z1201,Z2594,Z1201,Z1201⟩,⟨Z1539,(R u121 Z2937 121),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2980 121),(R u1 Z37 1)⟩,⟨Z512,Z2047,Z3823,Z512⟩,⟨(R (R Z959 u17 17) u23 23),Z2411,Z4141,(R (R Z959 u17 17) u23 23)⟩,⟨Z1235,Z2792,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z117 65),Z1755,Z3204,(R u65 Z117 65)⟩,⟨(R u79 Z660 79),Z2117,Z4019,(R u79 Z660 79)⟩,⟨Z1036,Z2437,Z1036,Z1036⟩,⟨Z1337,Z2850,Z1337,Z1337⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3263,(R (R Z189 u76 76) u100 100)⟩,⟨(R u79 Z775 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4046,(R u79 Z775 79)⟩,⟨(R u85 Z1156 85),Z2541,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1487 85),Z2910,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R Z429 u137 137),(R u101 Z1941 101),Z3325,(R Z429 u137 137)⟩,⟨Z899,(R u14 Z2342 14),(R u53 Z4118 53),Z899⟩,⟨Z1214,Z2639,Z1214,Z1214⟩,⟨Z1553,(R u121 Z2941 121),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1642,(R u121 Z3037 121),(R u1 Z45 1)⟩,⟨(R u27 Z528 27),Z2057,Z3901,(R u27 Z528 27)⟩,⟨Z981,(R u79 Z2415 79),Z4147,Z981⟩,⟨(R u121 Z1271 121),Z2796,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1765,Z3208,(R u65 Z129 65)⟩,⟨(R u14 Z684 14),(R (R Z2141 u44 44) u170 170),Z4026,(R u14 Z684 14)⟩,⟨Z1041,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1041,Z1041⟩,⟨(R u27 Z1353 27),(R Z2858 u117 117),(R u27 Z1353 27),(R u27 Z1353 27)⟩⟩,⟨⟨(R (R (R (R Z326 u5 5) u15 15) u23 23) u39 39),(R u101 Z1891 101),Z3298,(R (R (R (R Z326 u5 5) u15 15) u23 23) u39 39)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2218,Z4069,(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1166 85),Z2583,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u14 Z1512 14),(R (R (R (R u57 (R Z2929 u49 49) 57) u59 59) u61 61) u185 185),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z1995 101),Z3384,(R u12 Z463 12)⟩,⟨Z920,Z2358,Z4125,Z920⟩,⟨Z1218,Z2644,Z1218,Z1218⟩,⟨(R u79 Z1587 79),(R u60 (R u57 Z2947 57) 60),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1654,(R u121 Z3138 121),(R u65 Z68 65)⟩,⟨(R (R Z562 u76 76) u91 91),(R u57 Z2067 57),Z3909,(R (R Z562 u76 76) u91 91)⟩,⟨Z992,Z2420,Z4153,Z992⟩,⟨(R (R Z1310 u28 28) u154 154),(R Z2803 u117 117),(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1808,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u79 Z751 79),Z2161,Z4032,(R u79 Z751 79)⟩,⟨(R u85 Z1103 85),Z2482,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z336,(R u101 Z1933 101),Z3305,Z336⟩,⟨(R u12 Z795 12),Z2222,(R u53 Z4073 53),(R u12 Z795 12)⟩,⟨Z1180,Z2590,Z1180,Z1180⟩,⟨Z1527,(R u121 Z2933 121),Z1527,Z1527⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u101 Z2000 101),Z3498,(R u14 (R u12 Z472 12) 14)⟩,⟨Z925,Z2369,Z4131,Z925⟩,⟨Z1223,Z2677,Z1223,Z1223⟩,⟨(R u79 Z1599 79),(R u57 Z2951 57),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2977 121),(R u65 Z19 65)⟩,⟨(R u14 Z478 14),Z2031,Z3752,(R u14 Z478 14)⟩,⟨(R u27 Z944 27),Z2388,Z4137,(R u27 Z944 27)⟩,⟨Z1228,(R (R Z2699 u100 100) u124 124),Z1228,Z1228⟩⟩,⟨⟨(R u1 Z92 1),Z1712,(R (R (R (R Z3180 u54 54) u61 61) u64 64) u190 190),(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u121 Z2100 121),Z3916,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1029,(R u79 Z2427 79),Z4164,Z1029⟩,⟨Z1331,Z2841,Z1331,Z1331⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z1819 36),Z3260,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z764 79),Z2168,Z4042,(R u79 Z764 79)⟩,⟨(R u85 Z1110 85),Z2487,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u85 Z1475 85),Z2907,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z403,(R u101 Z1938 101),Z3318,Z403⟩,⟨Z823,Z2325,Z4115,Z823⟩,⟨(R (R Z1205 u22 22) u23 23),(R (R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59) u179 179),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z1541,(R u121 Z2938 121),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1633,(R u121 Z2981 121),(R u1 Z38 1)⟩,⟨(R u27 (R u12 Z515 12) 27),Z2051,Z3866,(R u27 (R u12 Z515 12) 27)⟩,⟨Z968,(R u79 Z2412 79),(R u53 Z4142 53),Z968⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2793,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1758,Z3205,(R u65 Z118 65)⟩,⟨(R (R Z669 u69 69) u78 78),Z2126,Z4023,(R (R Z669 u69 69) u78 78)⟩,⟨Z1037,Z2439,Z1037,Z1037⟩,⟨Z1338,Z2851,Z1338,Z1338⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3292,(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨Z777,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4048,Z777⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2562 u49 49) u52 52) u54 54) u178 178),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u85 Z1490 85),Z2911,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1985 101),Z3327,(R u65 Z446 65)⟩,⟨(R (R Z904 u17 17) u22 22),(R u14 Z2345 14),Z4122,(R (R Z904 u17 17) u22 22)⟩,⟨Z1215,Z2641,Z1215,Z1215⟩,⟨(R u27 Z1560 27),(R u121 Z2943 121),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1647,(R u121 Z3039 121),(R u65 Z62 65)⟩,⟨(R u27 Z532 27),(R Z2058 u100 100),Z3903,(R u27 Z532 27)⟩,⟨(R (R Z983 u81 81) u91 91),Z2416,(R u53 Z4148 53),(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2797,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1773 36),Z3209,(R u65 Z130 65)⟩,⟨(R u14 Z687 14),(R (R Z2143 u44 44) u170 170),Z4027,(R u14 Z687 14)⟩,⟨(R u85 Z1060 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u27 Z1358 27),Z2859,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1895 101),Z3299,(R u79 Z331 79)⟩,⟨(R u14 Z792 14),Z2219,Z4070,(R u14 Z792 14)⟩,⟨(R u85 Z1168 85),Z2586,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1513,(R u121 Z2930 121),Z1513,Z1513⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1996 101),Z3446,(R u14 Z465 14)⟩,⟨Z922,Z2361,Z4126,Z922⟩,⟨Z1219,Z2645,Z1219,Z1219⟩,⟨Z1588,(R u60 (R u57 Z2948 57) 60),Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1655,(R u121 Z3143 121),(R u65 Z69 65)⟩,⟨(R u12 Z567 12),(R u57 Z2074 57),Z3910,(R u12 Z567 12)⟩,⟨Z1001,(R u79 Z2421 79),(R u53 Z4154 53),Z1001⟩,⟨(R (R Z1311 u28 28) u154 154),Z2837,(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z155 12),Z1809,(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u12 Z155 12)⟩,⟨(R u79 Z752 79),Z2164,Z4033,(R u79 Z752 79)⟩,⟨(R u85 Z1104 85),Z2483,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2888,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z375 u136 136),(R u101 Z1934 101),Z3306,(R Z375 u136 136)⟩,⟨(R u12 Z796 12),Z2250,Z4075,(R u12 Z796 12)⟩,⟨Z1182,Z2591,Z1182,Z1182⟩,⟨Z1530,(R u121 Z2934 121),Z1530,Z1530⟩⟩,⟨⟨(R u12 Z473 12),Z2011,Z3505,(R u12 Z473 12)⟩,⟨Z927,Z2372,Z4132,Z927⟩,⟨Z1224,Z2680,Z1224,Z1224⟩,⟨(R Z1601 u91 91),(R u57 Z2952 57),(R Z1601 u91 91),(R Z1601 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2978 121),(R u65 Z21 65)⟩,⟨Z495,Z2045,Z3756,Z495⟩,⟨(R u27 Z945 27),(R (R (R Z2408 u15 15) u39 39) u45 45),Z4139,(R u27 Z945 27)⟩,⟨Z1230,Z2790,Z1230,Z1230⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1726 36),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u1 Z102 1)⟩,⟨(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45),(R u121 Z2102 121),Z3917,(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45)⟩,⟨Z1033,(R u79 Z2428 79),Z4167,Z1033⟩,⟨Z1335,Z2842,Z1335,Z1335⟩⟩,⟨⟨Z173,(R u36 Z1822 36),Z3261,Z173⟩,⟨(R u79 Z771 79),Z2169,Z4043,(R u79 Z771 79)⟩,⟨(R u85 Z1111 85),(R u121 Z2516 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1481 85),Z2908,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z404,(R u101 Z1939 101),Z3319,Z404⟩,⟨Z883,Z2329,Z4116,Z883⟩,⟨(R (R Z1206 u22 22) u23 23),(R (R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59) u179 179),(R (R Z1206 u22 22) u23 23),(R (R Z1206 u22 22) u23 23)⟩,⟨Z1544,(R u121 Z2939 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1637,(R u121 Z2982 121),(R u1 Z43 1)⟩,⟨(R u27 (R u12 Z520 12) 27),Z2052,Z3868,(R u27 (R u12 Z520 12) 27)⟩,⟨Z969,Z2413,Z4144,Z969⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2794,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1760 u97 97) u100 100),Z3206,(R u65 Z127 65)⟩,⟨(R u14 Z674 14),(R (R Z2138 u44 44) u170 170),Z4024,(R u14 Z674 14)⟩,⟨Z1038,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1038,Z1038⟩,⟨Z1339,Z2852,Z1339,Z1339⟩⟩,⟨⟨Z285,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3293,Z285⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4049,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2563 u49 49) u52 52) u54 54) u178 178),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u85 Z1493 85),(R u57 Z2918 57),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z459,(R u101 Z1986 101),Z3328,Z459⟩,⟨(R (R Z906 u17 17) u22 22),(R u14 Z2348 14),Z4123,(R (R Z906 u17 17) u22 22)⟩,⟨Z1216,Z2642,Z1216,Z1216⟩,⟨(R u79 Z1582 79),(R u121 Z2944 121),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1648,(R u121 Z3132 121),(R u65 Z64 65)⟩,⟨(R u79 Z551 79),(R Z2060 u100 100),Z3907,(R u79 Z551 79)⟩,⟨Z989,(R u79 Z2417 79),Z4150,Z989⟩,⟨Z1288,Z2799,Z1288,Z1288⟩⟩,⟨⟨Z141,Z1785,Z3210,Z141⟩,⟨(R u14 Z689 14),Z2152,(R u53 Z4028 53),(R u14 Z689 14)⟩,⟨(R u85 Z1066 85),Z2479,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R (R Z2880 u52 52) u54 54) u55 55) u64 64) u184 184),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3300,(R u79 Z334 79)⟩,⟨(R u14 Z793 14),Z2220,Z4071,(R u14 Z793 14)⟩,⟨(R u85 Z1170 85),Z2588,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u14 Z1516 14),(R u121 Z2931 121),(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1997 101),Z3488,(R u14 (R u12 Z470 12) 14)⟩,⟨Z923,Z2366,(R u53 Z4127 53),Z923⟩,⟨Z1221,Z2646,Z1221,Z1221⟩,⟨(R u79 Z1589 79),(R u60 (R u57 Z2949 57) 60),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1656,(R u121 Z3144 121),(R u65 Z70 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u57 Z2080 57),Z3911,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u79 Z2424 79),(R u53 Z4158 53),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1312 u28 28) u154 154),Z2838,(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1810,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u79 Z753 79),Z2165,Z4035,(R u79 Z753 79)⟩,⟨(R u85 Z1106 85),Z2484,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1431,Z2889,Z1431,Z1431⟩⟩,⟨⟨Z400,(R u101 Z1935 101),Z3310,Z400⟩,⟨(R u79 Z811 79),(R (R (R Z2273 u76 76) u100 100) u124 124),Z4077,(R u79 Z811 79)⟩,⟨Z1199,Z2592,Z1199,Z1199⟩,⟨Z1533,(R u121 Z2935 121),Z1533,Z1533⟩⟩,⟨⟨(R u12 Z474 12),(R u36 Z2028 36),Z3545,(R u12 Z474 12)⟩,⟨(R Z930 u81 81),(R Z2377 u78 78),Z4133,(R Z930 u81 81)⟩,⟨Z1225,Z2686,Z1225,Z1225⟩,⟨Z1606,(R u57 Z2953 57),Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2979 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z505,Z2046,Z3757,Z505⟩,⟨(R u27 Z956 27),Z2409,Z4140,(R u27 Z956 27)⟩,⟨Z1231,Z2791,Z1231,Z1231⟩⟩,⟨⟨(R u65 Z116 65),(R u36 Z1728 36),(R (R (R (R Z3182 u54 54) u61 61) u64 64) u190 190),(R u65 Z116 65)⟩,⟨(R u79 Z657 79),(R u121 Z2106 121),Z4017,(R u79 Z657 79)⟩,⟨Z1035,Z2435,Z1035,Z1035⟩,⟨Z1336,Z2849,Z1336,Z1336⟩⟩,⟨⟨Z179,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3262,Z179⟩,⟨(R u79 Z772 79),Z2170,(R u53 Z4044 53),(R u79 Z772 79)⟩,⟨(R u85 Z1112 85),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u85 Z1482 85),Z2909,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1940 101),Z3323,(R u1 Z408 1)⟩,⟨Z898,Z2341,Z4117,Z898⟩,⟨Z1213,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z1213,Z1213⟩,⟨(R Z1547 u78 78),(R u121 Z2940 121),(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1639,(R u121 Z3036 121),(R u1 Z44 1)⟩,⟨(R u27 (R u12 Z522 12) 27),Z2053,Z3900,(R u27 (R u12 Z522 12) 27)⟩,⟨Z972,Z2414,Z4146,Z972⟩,⟨(R u121 Z1268 121),Z2795,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1761 u97 97) u100 100),Z3207,(R u65 Z128 65)⟩,⟨(R u14 Z683 14),(R (R Z2140 u44 44) u170 170),Z4025,(R u14 Z683 14)⟩,⟨Z1040,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1040,Z1040⟩,⟨Z1340,(R Z2855 u117 117),Z1340,Z1340⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 Z1889 101),Z3294,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 (R u12 Z789 12) 14),Z2217,Z4068,(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1159 85),(R (R (R Z2565 u49 49) u52 52) u178 178),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1500,(R u57 Z2928 57),Z1500,Z1500⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u101 Z1987 101),Z3372,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z908 u17 17) u22 22),Z2356,Z4124,(R (R Z908 u17 17) u22 22)⟩,⟨Z1217,Z2643,Z1217,Z1217⟩,⟨Z1583,(R u121 Z2945 121),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1653,(R u121 Z3137 121),(R u65 Z65 65)⟩,⟨(R u79 Z556 79),Z2064,Z3908,(R u79 Z556 79)⟩,⟨Z990,(R u79 Z2418 79),Z4152,Z990⟩,⟨(R (R Z1309 u28 28) u154 154),(R Z2802 u117 117),(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1791 u33 33) u39 39),Z3211,(R u12 Z149 12)⟩,⟨(R (R u14 Z695 14) u142 142),Z2156,Z4030,(R (R u14 Z695 14) u142 142)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2480,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64) u184 184),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1932 101),Z3304,(R u79 Z335 79)⟩,⟨(R u12 Z794 12),Z2221,Z4072,(R u12 Z794 12)⟩,⟨(R u85 Z1171 85),Z2589,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u14 Z1519 14),(R u121 Z2932 121),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1998 101),Z3495,(R u14 (R u12 Z471 12) 14)⟩,⟨Z924,Z2367,Z4129,Z924⟩,⟨Z1222,Z2674,Z1222,Z1222⟩,⟨(R u79 Z1595 79),(R u60 (R u57 Z2950 57) 60),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1657,Z3158,(R u65 Z71 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u121 Z2093 121),(R u53 Z3912 53),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2425,(R u53 Z4160 53),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1314 u28 28) u154 154),Z2839,(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z158 12),Z1811,Z3258,(R u12 Z158 12)⟩,⟨(R u79 Z756 79),Z2166,Z4039,(R u79 Z756 79)⟩,⟨(R u85 Z1107 85),Z2485,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z2901,(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩,⟨⟨Z401,(R u101 Z1936 101),(R Z3316 u124 124),Z401⟩,⟨(R u79 Z812 79),(R (R (R Z2274 u76 76) u100 100) u124 124),Z4078,(R u79 Z812 79)⟩,⟨Z1200,Z2593,Z1200,Z1200⟩,⟨Z1537,(R u121 Z2936 121),Z1537,Z1537⟩⟩,⟨⟨(R u12 Z475 12),(R u36 Z2029 36),Z3546,(R u12 Z475 12)⟩,⟨(R Z932 u81 81),(R Z2379 u78 78),Z4134,(R Z932 u81 81)⟩,⟨Z1226,(R (R Z2694 u100 100) u124 124),Z1226,Z1226⟩,⟨Z1609,(R u57 Z2955 57),Z1609,Z1609⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
