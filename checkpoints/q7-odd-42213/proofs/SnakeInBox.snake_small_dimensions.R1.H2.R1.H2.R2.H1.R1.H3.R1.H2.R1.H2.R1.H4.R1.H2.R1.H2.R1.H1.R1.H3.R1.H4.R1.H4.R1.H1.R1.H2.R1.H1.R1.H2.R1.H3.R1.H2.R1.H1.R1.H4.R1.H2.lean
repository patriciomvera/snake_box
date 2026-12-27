import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 55530236715013) (lf 8523735119) (lf 57349)) (node (lf 3025491222364862709779) (lf 15906513101) (lf 141304291885280) (lf 3025491222364862709779)) (node (lf 125905692598437) (lf 6376087635) (lf 1597475) (lf 125905692598437)) (node (lf 33538661720085) (lf 1153045214564843680) (lf 117661166649416) (lf 33538661720085))) (node (node (lf 10000343173) (lf 56629748359175) (lf 1007667) (lf 10000343173)) (node (lf 10738630792) (lf 14966972615) (lf 3309861) (lf 10738630792)) (node (lf 1044931881915941000) (lf 6510321741) (lf 125355600674856) (lf 1044931881915941000)) (node (lf 4094124085) (lf 531481937547378758) (lf 125358687682646) (lf 4094124085))) (node (node (lf 40134926016521) (lf 468418346611163204) (lf 7986798679) (lf 40134926016521)) (node (lf 1812127759) (lf 123709085556937) (lf 3195211) (lf 1812127759)) (node (lf 12685025453) (lf 6510338139) (lf 15772057652) (lf 12685025453)) (node (lf 139101174472885) (lf 7047258153) (lf 139653278580836) (lf 139101174472885))) (node (node (lf 3154239495) (lf 1794253) (lf 68726725247036) (lf 3154239495)) (node (lf 123708011454609) (lf 121510330671253) (lf 3342715) (lf 123708011454609)) (node (lf 4362477609) (lf 123710025162959) (lf 14227767363) (lf 4362477609)) (node (lf 12953559201) (lf 1007723) (lf 12953559201) (lf 12953559201)))) (node (node (node (lf 1204357) (lf 97926681079912863791333380) (lf 7449976913) (lf 1204357)) (node (lf 46732801122323) (lf 6376005711) (lf 3187075) (lf 46732801122323)) (node (lf 1892521) (lf 14967070875) (lf 15435874339) (lf 1892521)) (node (lf 32988905898004) (lf 1876069) (lf 15772221512) (lf 32988905898004))) (node (node (lf 4764803079) (lf 98531217785703672605851654) (lf 549504032302579762) (lf 4764803079)) (node (lf 1310856) (lf 5436465225) (lf 3326251) (lf 1310856)) (node (lf 1532077) (lf 8389369941) (lf 138549740404776) (lf 1532077)) (node (lf 4362575925) (lf 7047274597) (lf 138552827412566) (lf 4362575925))) (node (node (lf 11342520455) (lf 114912455614601) (lf 8523833435) (lf 11342520455)) (node (lf 270353) (lf 941365585509941392) (lf 3342667) (lf 270353)) (node (lf 7449485359) (lf 69825498701903) (lf 109964048269376) (lf 7449485359)) (node (lf 1581243) (lf 7047028777) (lf 139653412798566) (lf 1581243))) (node (node (lf 2951695242168969052172) (lf 1925327) (lf 572024230805094494) (lf 2951695242168969052172)) (node (lf 1351717) (lf 423386199232135190) (lf 13087408144) (lf 1351717)) (node (lf 97318390276241) (lf 1144037465621479630) (lf 15033172035) (lf 97318390276241)) (node (lf 1597507) (lf 7315693645) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1597587) (lf 8412634141899923931268) (lf 60480388137040) (lf 1597587)) (node (lf 12147925139) (lf 5302181903) (lf 3260675) (lf 12147925139)) (node (lf 57177826205732) (lf 6510321755) (lf 98967321215016) (lf 57177826205732)) (node (lf 549472143847866394) (lf 486445941139456068) (lf 123159530176596) (lf 549472143847866394))) (node (node (lf 13355786375) (lf 118210990497927) (lf 1876181) (lf 13355786375)) (node (lf 14631256219) (lf 6510223437) (lf 3178821) (lf 14631256219)) (node (lf 1417261) (lf 123709890928845) (lf 13087703092) (lf 1417261)) (node (lf 4094074925) (lf 7047274569) (lf 15033262176) (lf 4094074925))) (node (node (lf 13490004101) (lf 1044945627757707400) (lf 2072701) (lf 13490004101)) (node (lf 6509830161) (lf 5839151123) (lf 3309933) (lf 6509830161)) (node (lf 3288719401) (lf 6376087639) (lf 125357211287616) (lf 3288719401)) (node (lf 17047224506) (lf 128108608430249) (lf 17047576702) (lf 17047224506))) (node (node (lf 6493974569610265067656) (lf 5436448837) (lf 69826908110942) (lf 6493974569610265067656)) (node (lf 55528894308389) (lf 14899929286) (lf 123154966773776) (lf 55528894308389)) (node (lf 97318323159184) (lf 53332622934048) (lf 15436636262) (lf 97318323159184)) (node (lf 811075) (lf 7315497005) (lf 811075) (lf 811075)))) (node (node (node (lf 2483200005) (lf 56630151028807) (lf 1007735) (lf 2483200005)) (node (lf 14295670933) (lf 14027448519) (lf 3178761) (lf 14295670933)) (node (lf 11879653541) (lf 53332555767885) (lf 109962437656616) (lf 11879653541)) (node (lf 1548349) (lf 1062977070777794724) (lf 15772319828) (lf 1548349))) (node (node (lf 40133315338247) (lf 8486466157489704943750) (lf 974951) (lf 40133315338247)) (node (lf 6241394709) (lf 5436416017) (lf 3211591) (lf 6241394709)) (node (lf 4094009381) (lf 1135030266232471756) (lf 123157382692916) (lf 4094009381)) (node (lf 106115557187765) (lf 860261) (lf 126459138850916) (lf 106115557187765))) (node (node (lf 7379454313395251101828) (lf 745551) (lf 68727664902236) (lf 7379454313395251101828)) (node (lf 6510092321) (lf 50583239802948) (lf 3187075) (lf 6510092321)) (node (lf 35737416605737) (lf 8523604055) (lf 138551351017536) (lf 35737416605737)) (node (lf 35738154827808) (lf 1925227) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 7674638256168252833928) (lf 7315497029) (lf 141304359002337) (lf 7674638256168252833928)) (node (lf 88253503491431971867082756) (lf 14899929286) (lf 139647641436176) (lf 88253503491431971867082756)) (node (lf 11289668610479358230546) (lf 123709890896033) (lf 16913031292) (lf 11289668610479358230546)) (node (lf 46734412161093) (lf 1957999) (lf 46734412161093) (lf 46734412161093))))) (node (node (node (node (lf 155655) (lf 55531042086981) (lf 8523735087) (lf 155655)) (node (lf 10335977619) (lf 14832738501) (lf 141304291885248) (lf 10335977619)) (node (lf 99517145063557) (lf 8255168603) (lf 13422362659) (lf 99517145063557)) (node (lf 32988906012708) (lf 1153045214430625952) (lf 123158724870216) (lf 32988906012708))) (node (node (lf 13221568645) (lf 56630687948871) (lf 811091) (lf 13221568645)) (node (lf 10738630792) (lf 16040714439) (lf 3326245) (lf 10738630792)) (node (lf 483373) (lf 8389402717) (lf 126455112319016) (lf 483373)) (node (lf 68723570860085) (lf 531485236149411910) (lf 126458199326806) (lf 68723570860085))) (node (node (lf 9740205138888510980100) (lf 468414498119122952) (lf 8523849851) (lf 9740205138888510980100)) (node (lf 17593931055118) (lf 123709085556881) (lf 3244363) (lf 17593931055118)) (node (lf 11879686285) (lf 53332690001999) (lf 138550545711156) (lf 11879686285)) (node (lf 139101174472877) (lf 57731139051561) (lf 15435915366) (lf 139101174472877))) (node (node (lf 113809185431687) (lf 1925325) (lf 16980353213) (lf 113809185431687)) (node (lf 303139) (lf 120960574849172) (lf 92368640737296) (lf 303139)) (node (lf 3288670225) (lf 140202833862871) (lf 14228676692) (lf 3288670225)) (node (lf 12953460897) (lf 1941739) (lf 12953460897) (lf 12953460897)))) (node (node (node (lf 1597573) (lf 117111747322053) (lf 7449976881) (lf 1597573)) (node (lf 5704425477) (lf 7449747535) (lf 3195139) (lf 5704425477)) (node (lf 1892487) (lf 1810525) (lf 1925155) (lf 1892487)) (node (lf 103366241058964) (lf 59930162520133) (lf 138551887888456) (lf 103366241058964))) (node (node (lf 4764852231) (lf 98531217821735768159698950) (lf 2072805) (lf 4764852231)) (node (lf 10738630792) (lf 6510223439) (lf 3277107) (lf 10738630792)) (node (lf 1925293) (lf 8389369933) (lf 139649252048936) (lf 1925293)) (node (lf 68723839311925) (lf 7047274597) (lf 139652339056726) (lf 68723839311925))) (node (node (lf 13490004103) (lf 1044949476249747652) (lf 8523833403) (lf 13490004103)) (node (lf 532513) (lf 5839167571) (lf 3318163) (lf 532513)) (node (lf 7449468943) (lf 6510338127) (lf 116561118134336) (lf 7449468943)) (node (lf 17114341563) (lf 7047028777) (lf 16912449643) (lf 17114341563))) (node (node (lf 2951695242168969052168) (lf 1794243) (lf 69827176611950) (lf 2951695242168969052168)) (node (lf 29140078370853) (lf 531476438915366934) (lf 109960827043856) (lf 29140078370853)) (node (lf 106114751766673) (lf 1843297) (lf 15033983072) (lf 106114751766673)) (node (lf 565315) (lf 7315693613) (lf 565315) (lf 565315)))) (node (node (node (lf 106662426886276) (lf 8412670172895966150788) (lf 60480388137008) (lf 106662426886276)) (node (lf 14295408787) (lf 7449862223) (lf 3293443) (lf 14295408787)) (node (lf 57177356402696) (lf 68725718605909) (lf 105564391079976) (lf 57177356402696)) (node (lf 1548475) (lf 486445941139456036) (lf 125358553464916) (lf 1548475))) (node (node (lf 1171591) (lf 127008023109831) (lf 1876149) (lf 1171591)) (node (lf 4093861909) (lf 5436448785) (lf 3227973) (lf 4093861909)) (node (lf 3288703013) (lf 139103322218709) (lf 109963242962996) (lf 3288703013)) (node (lf 68723570810925) (lf 7047274537) (lf 15772418144) (lf 68723570810925))) (node (node (lf 11342585993) (lf 1044949476249747592) (lf 68727732019261) (lf 11342585993)) (node (lf 6510092321) (lf 1744981) (lf 3211631) (lf 6510092321)) (node (lf 35737416622097) (lf 8523604059) (lf 126456722931776) (lf 35737416622097)) (node (lf 1581121) (lf 128108474212521) (lf 139654889193596) (lf 1581121))) (node (node (lf 7674566190327676371080) (lf 6241787981) (lf 572024230805094494) (lf 7674566190327676371080)) (node (lf 55528088969221) (lf 14899929286) (lf 126453501706256) (lf 55528088969221)) (node (lf 105564995944592) (lf 53332622835744) (lf 1925187) (lf 105564995944592)) (node (lf 1614019) (lf 68726792429645) (lf 1614019) (lf 1614019)))) (node (node (node (lf 4630683653) (lf 43435608825863) (lf 974931) (lf 4630683653)) (node (lf 954862087049461892) (lf 14966989007) (lf 3211529) (lf 954862087049461892)) (node (lf 11342749833) (lf 68725987057749) (lf 116559507521576) (lf 11342749833)) (node (lf 35738222026805) (lf 1892455) (lf 138552693194836) (lf 35738222026805))) (node (node (lf 40134925950983) (lf 1646665) (lf 974935) (lf 40134925950983)) (node (lf 414364153214615564) (lf 6510223377) (lf 3227975) (lf 414364153214615564)) (node (lf 3020201997) (lf 1826911) (lf 125356405981236) (lf 3020201997)) (node (lf 139101174472891) (lf 7047258185) (lf 15301697636) (lf 139101174472891))) (node (node (lf 5167521805) (lf 12175328519692063703106) (lf 68727664902204) (lf 5167521805)) (node (lf 12953329809) (lf 50583239802900) (lf 3219847) (lf 12953329809)) (node (lf 3288703017) (lf 8523604047) (lf 139650862661696) (lf 3288703017)) (node (lf 4362469408) (lf 893035) (lf 4362469408) (lf 4362469408))) (node (node (lf 1204243) (lf 7315628109) (lf 141304359002305) (lf 1204243)) (node (lf 88255274378863047984037892) (lf 1794139) (lf 11274616867) (lf 88255274378863047984037892)) (node (lf 1482805) (lf 1153045214564942032) (lf 17046683715) (lf 1482805)) (node (lf 55530505183301) (lf 8523735143) (lf 55530505183301) (lf 55530505183301))))) (node (node (node (node (lf 9518817198302440767492) (lf 55531042021381) (lf 110621361574202983892762670) (lf 9518817198302440767492)) (node (lf 1220629) (lf 1695823) (lf 141304157438144) (lf 1220629)) (node (lf 1026915284316102788) (lf 4501428942933745877018) (lf 14227767331) (lf 1026915284316102788)) (node (lf 32988906012692) (lf 6913040483) (lf 125357748158536) (lf 32988906012692))) (node (node (lf 13221666949) (lf 56630151012359) (lf 811059) (lf 13221666949)) (node (lf 1310868) (lf 1712209) (lf 3244331) (lf 1310868)) (node (lf 876603) (lf 68725718556749) (lf 11275165736) (lf 876603)) (node (lf 8389107771) (lf 130857454854342) (lf 14362173526) (lf 8389107771))) (node (node (lf 9740205152082650513412) (lf 468418346611163144) (lf 8389615707) (lf 9740205152082650513412)) (node (lf 51679194202126) (lf 123709085524113) (lf 3260747) (lf 51679194202126)) (node (lf 15906250925) (lf 69825498701911) (lf 139650057355316) (lf 15906250925)) (node (lf 139100905971885) (lf 860233) (lf 15772467302) (lf 139100905971885))) (node (node (lf 13825597574) (lf 1695939) (lf 1153060608667254972) (lf 13825597574)) (node (lf 417827) (lf 1761367) (lf 98965710602256) (lf 417827)) (node (lf 4362477585) (lf 140202833862863) (lf 14362001475) (lf 4362477585)) (node (lf 17248559281) (lf 1958123) (lf 17248559281) (lf 17248559281)))) (node (node (node (lf 1204359) (lf 125907840344261) (lf 7449747505) (lf 1204359)) (node (lf 5704687637) (lf 6375989319) (lf 3227907) (lf 5704687637)) (node (lf 15436415110) (lf 53332555817045) (lf 16912449571) (lf 15436415110)) (node (lf 8254890043) (lf 55531981545509) (lf 139651399532616) (lf 8254890043))) (node (node (lf 4764917767) (lf 118211393167559) (lf 2072789) (lf 4764917767)) (node (lf 221203) (lf 53331750395977) (lf 3309875) (lf 221203)) (node (lf 1925307) (lf 123709890978005) (lf 105565196386356) (lf 1925307)) (node (lf 68723839311917) (lf 57731273498697) (lf 125359358771296) (lf 68723839311917))) (node (node (lf 9731907717) (lf 936859236700815496) (lf 8255135803) (lf 9731907717)) (node (lf 794657) (lf 6107603027) (lf 3228003) (lf 794657)) (node (lf 1450033) (lf 8523620447) (lf 117660629778496) (lf 1450033)) (node (lf 2089153) (lf 128108608659657) (lf 16913358972) (lf 2089153))) (node (node (lf 2951695242168969035784) (lf 1925339) (lf 69827176611934) (lf 2951695242168969035784)) (node (lf 55528357437477) (lf 531472590289027094) (lf 116557896908816) (lf 55528357437477)) (node (lf 106114751733905) (lf 53332690051153) (lf 15301640259) (lf 106114751733905)) (node (lf 581699) (lf 8389501005) (lf 581699) (lf 581699)))) (node (node (node (lf 1409359877) (lf 1630279) (lf 60480119504944) (lf 1409359877)) (node (lf 12147925125) (lf 7449731087) (lf 3326211) (lf 12147925125)) (node (lf 57177826205704) (lf 6241869909) (lf 11274838056) (lf 57177826205704)) (node (lf 12685107355) (lf 468429893160960036) (lf 126458065109076) (lf 12685107355))) (node (node (lf 1630343) (lf 127008023044231) (lf 1745077) (lf 1630343)) (node (lf 6241345557) (lf 6510223433) (lf 3293509) (lf 6241345557)) (node (lf 4094042157) (lf 139103322218701) (lf 116560312827956) (lf 4094042157)) (node (lf 8389107765) (lf 7047274569) (lf 138553498501216) (lf 8389107765))) (node (node (lf 13490069641) (lf 1044949476249731208) (lf 68727731888189) (lf 13490069641)) (node (lf 4362346513) (lf 51132995624981) (lf 3285391) (lf 4362346513)) (node (lf 4362477615) (lf 69825364418639) (lf 12885778496) (lf 4362477615)) (node (lf 4362567728) (lf 128108541542600) (lf 4362567728) (lf 4362567728))) (node (node (lf 7674638256168252850316) (lf 7315529805) (lf 17249067231) (lf 7674638256168252850316)) (node (lf 55528894341157) (lf 1818839) (lf 15771762704) (lf 55528894341157)) (node (lf 3959857203) (lf 53332488618016) (lf 1925315) (lf 3959857203)) (node (lf 1630403) (lf 110016824868412175078228012) (lf 1630403) (lf 1630403)))) (node (node (node (lf 4630814725) (lf 56630687899719) (lf 1007715) (lf 4630814725)) (node (lf 5838659603) (lf 16040730831) (lf 3178789) (lf 5838659603)) (node (lf 11879653513) (lf 6510321749) (lf 117659019165736) (lf 11879653513)) (node (lf 4362575931) (lf 4353927054535982596166) (lf 139652204838996) (lf 4362575931))) (node (node (lf 40133315338245) (lf 44535120453701) (lf 8523800679) (lf 40133315338245)) (node (lf 6375612443) (lf 123709085573321) (lf 3342663) (lf 6375612443)) (node (lf 7315365933) (lf 53332690034775) (lf 126455917625396) (lf 7315365933)) (node (lf 139100906021045) (lf 7047258153) (lf 15772450916) (lf 139100906021045))) (node (node (lf 112711552868493) (lf 1695949) (lf 68727664771132) (lf 112711552868493)) (node (lf 15100813457) (lf 46734747664404) (lf 3277179) (lf 15100813457)) (node (lf 4362477613) (lf 123710025195735) (lf 13422362691) (lf 4362477613)) (node (lf 35738154827808) (lf 909419) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 1543675923) (lf 14027432133) (lf 141304358772929) (lf 1543675923)) (node (lf 88255274414894044026257412) (lf 6376104027) (lf 12080021539) (lf 88255274414894044026257412)) (node (lf 33538661834789) (lf 1013431976714698912) (lf 17047249022) (lf 33538661834789)) (node (lf 55531042054213) (lf 7449927759) (lf 55531042054213) (lf 55531042054213))))) (node (node (node (node (lf 1106053) (lf 97926090784102505085681668) (lf 131407344877774) (lf 1106053)) (node (lf 5704425491) (lf 5436465223) (lf 3162371) (lf 5704425491)) (node (lf 1384583) (lf 14967087323) (lf 15301640227) (lf 1384583)) (node (lf 29140413874196) (lf 106993846205060452603936802) (lf 126457259802696) (lf 29140413874196))) (node (node (lf 1543577607) (lf 56630687883271) (lf 679987) (lf 1543577607)) (node (lf 1212552) (lf 53331750412361) (lf 3309867) (lf 1212552)) (node (lf 10994736881380318609442) (lf 6241820749) (lf 15771959336) (lf 10994736881380318609442)) (node (lf 35738221977645) (lf 1908841) (lf 15772336214) (lf 35738221977645))) (node (node (lf 9731907719) (lf 468418346611146760) (lf 8389615675) (lf 9731907719)) (node (lf 1318945) (lf 1008921229322191048) (lf 3293515) (lf 1318945)) (node (lf 11611185293) (lf 6510338135) (lf 12885450816) (lf 11611185293)) (node (lf 1135012671898730668) (lf 860201) (lf 138553901154406) (lf 1135012671898730668))) (node (node (lf 1187857) (lf 1794255) (lf 2089087) (lf 1187857)) (node (lf 811043) (lf 531476438915366982) (lf 105562780467216) (lf 811043)) (node (lf 106114751766697) (lf 140202699612375) (lf 14362894422) (lf 106114751766697)) (node (lf 1153027620096835744) (lf 8389501029) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 1597575) (lf 117111478853765) (lf 7315726385) (lf 1597575)) (node (lf 46732801122309) (lf 7449731143) (lf 3252619) (lf 46732801122309)) (node (lf 1384489) (lf 68725987057755) (lf 17046683683) (lf 1384489)) (node (lf 3959840795) (lf 59930162274341) (lf 117661971955796) (lf 3959840795))) (node (node (lf 1122439) (lf 127008023060679) (lf 2072757) (lf 1122439)) (node (lf 745499) (lf 5436448841) (lf 3350935) (lf 745499)) (node (lf 15704998060) (lf 139103322218715) (lf 12080144436) (lf 15704998060)) (node (lf 8389140541) (lf 860263) (lf 126458870415456) (lf 8389140541))) (node (node (lf 11342520453) (lf 8560226109437932765320) (lf 114248139091603012690067514) (lf 11342520453)) (node (lf 4362346513) (lf 5704933395) (lf 3309923) (lf 4362346513)) (node (lf 35737416622121) (lf 69825364451415) (lf 123158187999296) (lf 35737416622121)) (node (lf 2089147) (lf 128108608659625) (lf 17046683755) (lf 2089147))) (node (node (lf 114910844559497) (lf 1053962173398220994) (lf 69827176546398) (lf 114910844559497)) (node (lf 29139809902597) (lf 531476438915268630) (lf 117657408552976) (lf 29139809902597)) (node (lf 105564995944616) (lf 53332622934096) (lf 15302418532) (lf 105564995944616)) (node (lf 680003) (lf 8389500973) (lf 680003) (lf 680003)))) (node (node (node (lf 4630585349) (lf 47834058006599) (lf 59380607877168) (lf 4630585349)) (node (lf 14295408773) (lf 4058707078566841466894) (lf 3350935) (lf 14295408773)) (node (lf 468400752277356552) (lf 8389369947) (lf 13087604776) (lf 468400752277356552)) (node (lf 1532059) (lf 486445941139210276) (lf 14227955796) (lf 1532059))) (node (node (lf 1122313) (lf 8486430125394151096454) (lf 1040503) (lf 1122313)) (node (lf 4093911061) (lf 53331750363153) (lf 3342661) (lf 4093911061)) (node (lf 7315267629) (lf 1135030266232520916) (lf 117659824472116) (lf 7315267629)) (node (lf 8389107757) (lf 7047274537) (lf 139653010145376) (lf 8389107757))) (node (node (lf 13490266249) (lf 647245) (lf 68726792364093) (lf 13490266249)) (node (lf 6509830161) (lf 51132995510293) (lf 3252619) (lf 6509830161)) (node (lf 3288719377) (lf 6376054863) (lf 15772155968) (lf 3288719377)) (node (lf 4362567712) (lf 128108541542568) (lf 4362567712) (lf 4362567712))) (node (node (lf 7674638256168252850312) (lf 6241755205) (lf 140754603065566) (lf 7674638256168252850312)) (node (lf 55528894275589) (lf 1761478) (lf 138548129792016) (lf 55528894275589)) (node (lf 3557187603) (lf 123710025113761) (lf 16912449603) (lf 3557187603)) (node (lf 1613893) (lf 139104127393965) (lf 1613893) (lf 1613893)))) (node (node (node (lf 9463472261) (lf 47833655336967) (lf 1007699) (lf 9463472261)) (node (lf 5838659591) (lf 14027448463) (lf 3227941) (lf 5838659591)) (node (lf 15637815465) (lf 68725987057741) (lf 123156577386536) (lf 15637815465)) (node (lf 68723839311931) (lf 531485236149411938) (lf 123159664394326) (lf 68723839311931))) (node (node (lf 40134925950981) (lf 40136939708425) (lf 8523800663) (lf 40134925950981)) (node (lf 6375612439) (lf 123709085573265) (lf 3162443) (lf 6375612439)) (node (lf 11879686309) (lf 69825498701915) (lf 12080472116) (lf 11879686309)) (node (lf 106115557138605) (lf 7047258185) (lf 138553766936676) (lf 106115557138605))) (node (node (lf 112161729912964) (lf 1679555) (lf 563017030879117372) (lf 112161729912964)) (node (lf 15101075617) (lf 50583239688212) (lf 3309947) (lf 15101075617)) (node (lf 35737416572945) (lf 140202833862875) (lf 13423370312) (lf 35737416572945)) (node (lf 12953559217) (lf 876643) (lf 12953559217) (lf 12953559217))) (node (node (lf 3422740499) (lf 14832771277) (lf 141304224555201) (lf 3422740499)) (node (lf 99517413531813) (lf 8255152219) (lf 12885426211) (lf 99517413531813)) (node (lf 33538661834773) (lf 1153045214564941984) (lf 116561655005256) (lf 33538661834773)) (node (lf 46734143692805) (lf 7449927727) (lf 46734143692805) (lf 46734143692805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a227c3e1089d 0x110c23645d5843a 0x176616582ea8baf 0x176e22c841f05b1) (w 0x11b20e5c1cb025d 0xe0a2eec41b083e 0x106c17445df88fa 0xfec23542e985de)) (q (w 0x106e16582da85df 0xbca2f0c44308b9 0xe722f1c361045a 0x136c26045e5870a) (w 0x17a623e837e8bcf 0x144c2a483d30aa1 0x17b611782f68bd7 0x11a22f7c44308d1))) (q (q (w 0xbca2f8c2e7083e 0x10dc23545f38462 0x17de0b3812e8beb 0x17e6217842d0a69) (w 0x131a2fdc43708d9 0x49c12d84a70996 0xa4414a85f08bfb 0x17c61188012852b)) (q (w 0x12a609384970951 0xe522ffc2cb05b9 0x9f41294601884a 0xc241b4427d84a2) (w 0x73e0e7812e8c07 0x181629c80df0a59 0x152a2f8c1f50be1 0x1532303c59101be)))) (q (q (q (w 0xe52304c59f01be 0x1124236460b870a 0x183e21382dc8c1b 0x11c2253c4a7024d) (w 0xfec1ce461187f6 0x17741754613870a 0xc8c0da845c8c2b 0x18661f384608c2f)) (q (w 0x61230dc16503b9 0x179c269461d884e 0x34c0ed44d384b6 0x187e26b848c8bcf) (w 0x6f60de81c5025d 0x96c002861f0985 0x187e26b84c2838b 0xb9a310c41d0725))) (q (q (w 0x1252311c43f068a 0x108c1c84495892e 0x442312c2d9092f 0x1162313c3bd01e2) (w 0x23416d46298886 0xe52316c31d0c57 0x1522317c0f10786 0x76a318c55103fa)) (q (w 0x6ac0ee463382c2 0x18de1f7845a8c6b 0xb6231cc2bb06e5 0x1234002463b83fa) (w 0x109c16d448d891e 0x7f429d448f830e 0x9e422c463d8a66 0x190621081848c7f))))) (q (q (q (q (w 0x1162093c4a5024d 0xe42252c2db083e 0x130c12d4643883a 0x6e60dc812e8987) (w 0xb64322c41f08b9 0x7f41dd82408c8f 0x192e0b086268c93 0x193615a82bb09d5)) (q (w 0x12327c31905b1 0xdc2243c489090e 0xcec1b84489863a 0x194e1f384588ca3) (w 0x61432ac42108b9 0x196608485128caf 0xdc232dc08505b5 0x18c416c465d819a))) (q (q (w 0xfbc0d9845a8cbf 0x198e02b80aa8cc3 0xb8a0dcc1bf0371 0x31c0eb466583ee) (w 0x19a61ac846c8ccf 0x19ae0c384250725 0x234336c3290835 0x19c61fd84688cdf)) (q (w 0x1052339c32905b5 0xd74178467587f6 0x79c09f818a8cef 0x7042e681b8827f) (w 0x19e631882dc8383 0x62a33dc385073d 0x108c1d0467d81d2 0x1a06185837a8cff)))) (q (q (q (w 0x432341c02f0151 0x19ea342c2f7006a 0x10741ce468787f6 0xcd416083828d13) (w 0x1a361f3845a8d17 0x8605480210149 0x91a347c30b05c5 0xe82348c0410572)) (q (w 0x4ba349c385043a 0x7dc12646958392 0x1a6621b85d68d2f 0x10dc308469b86b2) (w 0x1a7610e82ec8c23 0x17ba2ecc43b0bb1 0xa041c1469f87f6 0x125624a80048503))) (q (q (w 0x19a2350c36305e5 0x64c0e84669887e 0x19d615c86748d47 0x19f2352c36305e9) (w 0xe141d0467d8332 0x1a4e22086928d4f 0x13b2354c16309ed 0xcec1bf46ab82c6)) (q (w 0x70c0dd812e8d5b 0x1abe04686728377 0x82412d861f0965 0x162c0fe85be8967) (w 0xce01980648c3f 0x101a032c1f50471 0x7d411b423987ca 0x84e0f98212846f)))))) (q (q (q (q (q (w 0xfd2108c1f30421 0x3940bc43f587b6 0x8260f5820882f3 0x8a2115c1ed0455) (w 0x38c07c422983da 0x81e0f5820681f3 0xe1a202c3dd0809 0x38c07d438787be)) (q (w 0x3f607180fc81f7 0x1752203c3ad0d25 0x10f417746938882 0xa561aa829485df) (w 0x19d2358c3230cb9 0x110434e46758762 0x124e24980048d3b 0x12245c48b0009))) (q (q (w 0x12ac0bc40058922 0x5e625681788923 0x96a255c4bf04b5 0x131412d44ad8982) (w 0x1306263825a897f 0xe1a12dc4c904b5 0x133c1c344c5899a 0x131e26e844e870f)) (q (w 0x113a264c4e1089d 0x1364255444f89be 0x122e26d848a8957 0x127a256c4db0959) (w 0x135c25d449f89ae 0x131626b84c48977 0x12fa002c4d50009 0x132c25a44bf89aa)))) (q (q (q (w 0x124e2658492896b 0x128a260c4cb0981 0x15d400944a3895e 0x9961328012895f) (w 0x4a0f9c1f30025 0x7a400944cb8a02 0x7d60fa801283d3 0x4a12fc25f0025)) (q (w 0x145c009426b84d6 0x133e2b78012899b 0x4a26ac55f0025 0x15e400944d78ac6) (w 0x136e2be801289b3 0x4a26ec5670025 0x15ac00944df8ae2 0x1406298801289c3))) (q (q (w 0x9ba009c4e90025 0x2c13740118022 0x3e007826e8017 0x1312137c0e7070d) (w 0x10fc14a438781ce 0x13161e48690852b 0x19aa274c425030d 0x3c41cb451781e2)) (q (w 0x3c430081828a63 0x158e0d481dc8abf 0xd961af8365001d 0x13322b3c08d05b9) (w 0x75a2b5c093012e 0x9e42fe456f8352 0xe4c1ca83db026e 0x14cc10e853c8ae3))))) (q (q (q (q (w 0xb4410f848c8aeb 0x1302168c2eb05d2 0x14f2174c35706a2 0x7f42c6457987f6) (w 0xee429d457d8b82 0xee41e285848c03 0x1a4607881828cd7 0x6ec0f3816b0d29)) (q (w 0x1a3421086908d67 0x1ade25882068d6b 0x1ae61c9841d08b1 0x71616782cd0389) (w 0xdd235dc2b5048d 0x3a41ca46bd8562 0xb6404284230316 0x183c0c246bf85be))) (q (q (w 0x1b060b5812e8c1f 0xdc2361c33f0c19 0x5840ee46c58682 0xf6c1ee84128d8f) (w 0x1b2e07181108d93 0xfd626084d107e9 0x1b12268c2cd05b5 0xe3408846c5861a)) (q (w 0x1b3e01b81168d9b 0xb6a35ec3190d79 0xe4c28346d18616 0xe42369c0e301ce) (w 0x15b42bb86d587ce 0x172a36bc1eb03e2 0x1b661ed83e108b6 0x11621a5c34b06e5)))) (q (q (q (w 0x111c22e46db87c2 0xffc1cf46dd834a 0x1b860a4846a8dbf 0x1b8e0f781eb05b1) (w 0xbc2372c14908e1 0x125425b46e7845e 0x81e0f5801b040e 0x1b6a374c3df0725)) (q (w 0x4d423046db87b6 0xfcc10186248dd7 0x1bbe32184588ddb 0x19ea378c3f304e2) (w 0x80c0e246f38292 0x1bd637182db05be 0x11a237bc3850721 0x17ea37cc3e107ba))) (q (q (w 0x9ec1c846fb8896 0x1bfe11783a48dfb 0x11a2353c4390d4d 0x1c061a483730516) (w 0x116a374c3db0dd1 0x67c0eb47038c86 0x4400784ce8e0b 0x4dc37547078016)) (q (w 0x1c2621c867a8dd7 0xbca385c34d0d31 0x7d2386c2150676 0x9d42ed470f8022) (w 0x111422e427584e2 0x53c0ac84a68e23 0x2c00784dc82b3 0xbda389c5a70022))))))) (q (q (q (q (q (q (w 0x106423747158462 0xd342e9446f88e2 0x1c5e191837088e3 0x174214cc299058d) (w 0xbda38cc3e508ee 0x6643234235846a 0xf9c312471b8d7e 0x8c4387471d8636)) (q (w 0x84c128470f845a 0x8c125427d84fa 0x84c125471f84a6 0x1c8e11c84768e43) (w 0x1c96120828d06e5 0x1c9207cc4a301f1 0x1bcc0ed4725854e 0x7ec1f983908e4f))) (q (q (w 0x1ca6371856087e7 0xe72395c2a70695 0xbc2396c28b050e 0x6ac22d472f86ce) (w 0xce413083368e63 0x1dc00f805e866f 0x364244401f80ea 0x1cce15e83808673)) (q (w 0x19234fc43d0d3d 0x25405547358542 0x6fc09f473780a2 0x16209fc47d0396) (w 0x6fe054809b001a 0x79c232814502e1 0x1c6e0fe871a828b 0x90a39cc3e70e05)))) (q (q (q (w 0xc411b473b83fa 0x1cf617a82f706c2 0x148239cc1ab0e71 0xad41b9473f8772) (w 0x1d0e02680aa8e83 0x8da3a2c2bb082d 0x8641ce47478542 0xd34308421987fa)) (q (w 0x1d2e19d84888e93 0x93a3a6c34d0911 0x12c4104424f854a 0x21420d474f890e) (w 0x1d4e06b87408ea3 0x3343aac34d0e81 0x1d661a3836e8eaf 0xdca3adc31d06e9))) (q (q (w 0x1d7e069875d868e 0x175a3b0c3bf0e35 0xa5414b4763887e 0x19c214ac401042e) (w 0x3843594297887a 0x19c60b2841481c3 0xb7a359c49705b9 0xea41c9476583fa)) (q (w 0x110c2fa4767870a 0xbf418082da8beb 0x15b41dc86d68603 0x1da619486e28daf) (w 0x1b5a3b5c0d10c71 0xd1c32e46d788a2 0x1ca23b7c3230edb 0xf041ca4729863a))))) (q (q (q (q (w 0x2340d481848ee3 0x7ac07887708ee7 0x15c053477183e2 0x1c7e38f87208eeb) (w 0x1c8617a82a105ed 0xdc23bbc0df0149 0x57c0ed477981a6 0xe4622983908ef7)) (q (w 0x1192229c0850309 0x37c1bf42818502 0xfec2fa477d88fe 0x1dfe04880828beb) (w 0x90a3c0c0d503b9 0x18da3c1c1eb03da 0x24c0f44637835a 0x1e1e0b084148f0b))) (q (q (w 0x1e123c4c1ab0305 0x3642b14785812e 0x1e3606c81d68f17 0x1cf2342c5ed0d09) (w 0xd1c173478f8212 0x1e4621d81ef03da 0x7523c9c04b0151 0x15da3cac1610352)) (q (w 0x10c42b087698ed2 0x32c0ee47978856 0x14523cdc1610f33 0x1c5c2bb479d8ee2) (w 0xcec052842d018e 0x1e7e3c8856505ea 0xbdc3cf80350f09 0x1e723c2c7910aca)))) (q (q (q (w 0x1ca42b0479180ae 0xee42b647298f0a 0x1e442b647858f2e 0x1e5c36b47918f2e) (w 0x1e443c1855c8daf 0x15bc2a3455d806e 0x1ca42b480c701be 0x2a43c8878e8a8f)) (q (w 0x15b43b885150a8e 0x151e39485690f2e 0x15822aec7850ab9 0x29c04285ff085a) (w 0x1b5c2bb81eb0aba 0x1da22a3c5470aca 0x14bc21a8561085e 0x9841b445478a8e))) (q (q (w 0x15b6065856e8abb 0x2a22bbc43b05cd 0x34c0ee45ff80ae 0x2c00884d68daf) (w 0x135a394c599001e 0x84a3b4c091012a 0x96a109c02505c2 0x862170c27b05fa)) (q (w 0x23c24a42198762 0xc6c32343b18112 0xaf4160800e8c8f 0x1e0e0c9812e8ee3) (w 0x113a3c2c4430c2d 0xd1c3a0478f8982 0x185621b86148f23 0xf9c369479786b2)))))) (q (q (q (q (q (w 0x1b4e1d384330a0e 0x1c5a3cec0cb03ad 0x10bc286479f81b2 0x42c1eb46d38da6) (w 0x4840a087828f43 0x142c081804f0316 0x48402b85028f07 0x71c19481410e36)) (q (w 0x10bc0dc81930a1a 0x142c21a818b0a0a 0x42428483ab0da6 0x20a0c9c4330a0e) (w 0x64c07f812f032e 0x1b4c28587830996 0x2542654193820e 0x41c0c981c78122))) (q (q (w 0x132e0d781d68327 0x140e0c983c709f5 0x1972283c31d0cb9 0x1b4e18e850b869a) (w 0xe7c0e683fb0a1d 0x39e21c850301ce 0x1424073816109fd 0x140c36581c70216)) (q (w 0xdc053819309f6 0x13ec28180e30226 0x6d427e40e78326 0x38c072818301ce) (w 0x61a0c9c0e709fa 0x13f407280e3011a 0x21433240e381ce 0x39e14d838281cb)))) (q (q (q (w 0x14140c9842d0a19 0x107c31140e381c6 0x1a9a0c9c701050e 0xcd414041c78756) (w 0x9be0f8826e8503 0x84a0f8c1f1070d 0x2643b442138506 0xe1e1d587088507)) (q (w 0x184a170c3db05c1 0xf6c1fa44fb8752 0x38623f80e087eb 0xa5227ec3b90da9) (w 0x10f427d429586aa 0x13fe19286ec89f7 0x9d2281c2730de1 0xaa414a4275864a))) (q (q (w 0x944012827c852b 0xc3418c825a804b 0x142607b81868a0b 0x11da286c0e30e9d) (w 0xec4282450f88f2 0x184e071863b05ba 0x1c1a332c21d0739 0xa8430146a78b7a)) (q (w 0x26a301c2f705ea 0xb62365c00d000e 0x3f231fc3250c7e 0x2543a146d58266) (w 0x1bc604880a48ddb 0xdd2380c0df0155 0x3343a0470781ae 0xd341a385aa8e13))))) (q (q (q (q (w 0x1886310868c8e37 0x13aa08dc11b014d 0xad415d85890d82 0x2c00880128d83) (w 0xdfa009c4f5001e 0xb5c29840e781ce 0xf041f386b90a2e 0x4dc1fa474381e2)) (q (w 0x17f209bc411082a 0xe541c9827907d6 0x8bc33b474f81c6 0x11241a784688cef) (w 0x1e0e25e82288ed3 0x38c1a783550bf9 0xdcc1398370869f 0x15c607185708f47))) (q (q (w 0x12243c0e3090d 0x38c245400581c6 0x71607181c48917 0x123224ac0e30929) (w 0x38c249448d81c6 0x129e07184a68927 0x49a254c0e30951 0x38c168412781c6)) (q (w 0x1bd607186f485a3 0x5622fec0e30bf9 0x38c103415981c6 0x38e07183b0840f) (w 0xbaa1d8c30706d1 0xad42c047a5813e 0x1684078851c8f4f 0x126624384988f53)))) (q (q (q (w 0x1e3a3d5c2b50829 0x1bd621486f505fe 0x13823c7c0490151 0x16cc008800b001e) (w 0x1ebe24a825a8f5b 0x1ec621b84390b91 0x10423d9c0df0705 0x1ed620084690512)) (q (w 0xefc16e8181072d 0x85c173439783fa 0x1b0a1aac43706aa 0x23432b47b7887e) (w 0xc6c3bc47b98652 0x83c04b82e28ef3 0xc2c04682de841f 0x7f41f184650f77))) (q (q (w 0x1ef43a185cc8f7b 0xe0a3a1c1df03ca 0x149c0b682c90f76 0x98c11d81fd0e86) (w 0x1d0e0f281e304d2 0x1eee37f841b0b4d 0x123a3dec3e507a2 0x1ef63de852701e2)) (q (w 0xcec34c81cd0ba1 0xc2c232837f0b9a 0x2340f283e30f7a 0x78c0ef87430b12) (w 0xb1436883828e87 0x1b460f1808d03ca 0x7dc3dfc1190731 0xb2c368817105ba)))))))) (q (q (q (q (q (q (q (w 0xf3404686ff0b4e 0x16f41f183e50256 0x21405241718e86 0x1c4a3e0c41b0da3) (w 0x1a642e887c106c6 0xe0c1c0830b0676 0x9a413182c90f83 0x17340b881e304da)) (q (w 0x7943a185bd0856 0x1f0403780a882e3 0x16f421585cd02e2 0x9b413482630e86) (w 0x17f2037c1e503c6 0x100c2f0833f0346 0x1c64149857307b2 0xfb41f7836f0676))) (q (q (w 0x189c35341718636 0x105c0b885cd0856 0x4b40a686c10f56 0x794136826904c6) (w 0x9a43d685270b12 0x184a19fc26d04c6 0xf414783e9038a 0x19243d584170072)) (q (w 0xadc2b983d9048e 0x5c42e6403983fa 0x16f43d584170856 0x5b400982b70072) (w 0x1eb40f2814d067e 0x1624136826304d2 0x173201cc589078a 0xf8c185831b08ca)))) (q (q (q (w 0x16f41e687ba807b 0xe4046803d0f7a 0x98c1f2806f0f5a 0x77c0f2826d04d2) (w 0x174438d87628073 0x175a01ec2e5039a 0x1be21b82f50676 0x17420b8c1cd0ba2)) (q (w 0x5c42d381cd0d36 0x166421681718b9a 0xe642de40398072 0x796078811683bf) (w 0x5c215bc0850cd9 0xe601c8541085e 0x5c626184bb0451 0xade04c82b70b31))) (q (q (w 0x18aa19fc1e30d05 0x19d42c443998596 0x7342e880a900ae 0x98c0a6816d0026) (w 0x17140f1826d04d2 0xe419f810d0072 0xe61a6836e8027 0x71a0f1c3ef0bf9)) (q (w 0x25c380433f842a 0x184e24a878287df 0x171233ac42f0b99 0x6d42e646c18212) (w 0x1c6606581da8e03 0x77a3a1c093014d 0x77e1f181f703fa 0x1e0e009812b02dd))))) (q (q (q (q (w 0x6a42ab47ab8212 0x27424a47ad8026 0x10cc2de47bb84b6 0x4e409e83928f7b) (w 0x1f0621885bc8727 0x12f23e1c05504a5 0x126402147c5892a 0xbc08e810c8087)) (q (w 0x126601a82f6823b 0x9a424c823705ed 0x101c3e047c78f56 0x1f1c2d387ab0b8a) (w 0x10b42e647c18b12 0x1f0412881f709fa 0x47c0e38215023a 0x1e0c21885bd070a))) (q (q (w 0x8da3c1c7ab0b8a 0x47c3df4237806a 0x120c34082d88f7f 0xa5c21581f70676) (w 0x107421182a50f7e 0x19ec1cf84150b7a 0xf8c095816f07f6 0x1eac2e28439029a)) (q (w 0x4c23387830b32 0x1a063d585c5075e 0x17343e0c1ab03a9 0x5343de85410856) (w 0x1f1e2de80130aae 0x5bc162811f04a5 0x474009812b02e6 0x1eac2e281c7042a)))) (q (q (q (w 0x87435085a682e7 0x71c10a81730b12 0x17443d585c50f8e 0x47c0b741738d02) (w 0x16ca129c0130256 0x3a40c1417382e6 0x1174323842103be 0x15042e6831b0356)) (q (w 0x162412984330856 0x155c0b987830b32 0x89425941df8026 0x1074222850d0742) (w 0x118400d808904f2 0x6ac32b864708ba 0x171421c857307b2 0x77c11d83890f56))) (q (q (w 0x166418d80130aae 0x17320efc1730f06 0x15040ef82538856 0x6ac32341df8866) (w 0x150421581f70b9a 0xedc29387bd0f7e 0x17141f1838903be 0x5cc3c185990f56)) (q (w 0x17f20efc0130aae 0x1eb436b43b787fe 0x4c2ab8173029a 0x155c069817287c7) (w 0x47401246478026 0x16f40e382150f06 0x47c3d585c503be 0x4641f185410316)))))) (q (q (q (q (q (w 0x1d9418d8674804b 0x62c04280250b12 0x77c2de87830b32 0x4641f1854102e6) (w 0x66432381dc804b 0x4c2ab814d004a 0x4e009812b02de 0x2a2012c44308b5)) (q (w 0x1bc437684af008e 0xd141b7411981b6 0xfac1f485fc823b 0x8401784ae823f) (w 0xc6c3b0416f8152 0x77e0fe860e82e7 0xe521f1c227038d 0xbf422c43958032))) (q (q (w 0x68c22d43eb888a 0x100c0934647888e 0xe140fe84fc8d03 0xebc37f85c48daf) (w 0x143a37fc3e5074e 0xc641ba476587ca 0x1eae0aa85fc8f07 0xfb422c82730821)) (q (w 0x1eb61f3841084e7 0xbbe1fd868905dd 0x4b6233812d03a1 0x5ba0e8c2cb0c7d) (w 0x5be09680df0de2 0x18fe04987b90b31 0x96a011c02305c5 0xc542398495051e)))) (q (q (q (w 0xb9c210801d04ee 0x2740c2818905b6 0xb2c2ec860f013e 0x10dc2b983d906b2) (w 0x77c2c44473811a 0x118c2de87b30492 0x169c05482f70856 0x79c0cc808d08e6)) (q (w 0x37c0b785410026 0x66623f842d0b32 0xbc25781b50c7d 0x37c0548021014a) (w 0x5bc2a081990b9a 0x452096c5b3025a 0x29c293803702c2 0x155c21785cd056e))) (q (q (w 0x1714203858882df 0x16f4053810900ae 0x173415b816f0866 0x17440e6816f885e) (w 0x2fc0eb4199825a 0x15c33380a8817f 0x4242e2821d0b12 0xb9c0d4879b0a4e)) (q (w 0x10b419d85990596 0x1e720efc43b0eca 0x155c0ef85cd0356 0x4b42e885b30a82) (w 0x4b42e881cd0332 0x77e0d5879a8333 0x17440cc86a50b4d 0x1ef2096c5b3025a))))) (q (q (q (q (w 0xf1c0964199877e 0x1b041d7812c8493 0x179a096c2490a4e 0x19d2124c12d02c2) (w 0xf42e642b788a2 0x9242ab812d056e 0x1d24096403d8a4e 0xf42e881090b8a)) (q (w 0x92620e839e807b 0x17f215bc3fb052e 0x1b943d184638516 0x1d7c23787b7034e) (w 0x1bec3c685e701a6 0xd1421d857307b2 0xf42a0812d0ba2 0x16f4078874e88e7))) (q (q (w 0xe942b983d9079a 0xf9430884030b8a 0xb1c00f43a588de 0x4c13482630256) (w 0xcc06d812d06d6 0xe942c4875309ea 0x10742258215051e 0x11bc3db846d0c46)) (q (w 0x10ec13485270bba 0x150409685d1068a 0x4e2398557007a 0x4c08486110b89) (w 0x4e09685d1068a 0x150400fc0d30add 0x7342ab812d02de 0x3641ba40138026)))) (q (q (q (w 0x4ae3c6812c807b 0x155a0b7c097014d 0x35c096412b8256 0x13d206bc12d0c72) (w 0xbd206bc0d70232 0x9b413481cd06d2 0x4c2d3812d06d6 0x122409641198256)) (q (w 0x1662095c12d01a6 0x4ae2a0812b086a 0x3c40fe84e90c5d 0x4ac0d4811884c7) (w 0x35e06b812b8aae 0x7342e885dd0c59 0x4b406b85410256 0x94e0da82528257))) (q (q (w 0x150408c842d0e01 0x35e095859901ae 0x4663b984270c59 0xcec00982f50b4d) (w 0xee43de401381ae 0x4ae047848c81af 0x150206bc0d70025 0x35c09682cb0c5a)) (q (w 0x1bfc00940d78b4e 0x10ac32b85cc84d3 0x16f42a08253011a 0x9a42c483bf0332) (w 0x4b400980d7063a 0x10c41dc85bc81af 0x4e00980d70b32 0x35e11480290229))))))) (q (q (q (q (q (q (w 0x1fc22486cd0851 0x35c25c848b095a 0x105a096c02d03d6 0xc120ccc27507da) (w 0x1bf416c418f831e 0x124421442298406 0xf7c092c3e1024a 0x9a6189871084a7)) (q (w 0x63e210818f02f1 0x5e2136c43b0ed1 0x452091c0fd0246 0x10a213ac1130daa) (w 0x128413a42c7889e 0x8fc28643058926 0x59420b4369802e 0x1bec0ac81da874b))) (q (q (w 0xf36008850082b3 0x6221ecc49302f1 0xf321f2c1a701ea 0x151c3dd43cd8016) (w 0x81401682db04ee 0x1562227c2cb05ba 0xa1c3c38473885e 0xb6c18a844f051e)) (q (w 0xb2c21d82e70bb2 0x124621785b4889f 0x1eec143828f0f0d 0x9dc2a3844f0a5a) (w 0x176421d82e7005a 0xb6c16e8315040a 0x88c3dd444f8596 0xa3c3d644af805a)))) (q (q (q (w 0x113c2578171050e 0xb6c13b8547062a 0x176421d82e7005a 0xb2c16e81fd040a) (w 0x24402584d8889f 0x187c39b80a50152 0x1244257c0df085e 0xfec09644e98712)) (q (w 0xb9c2ec8415051e 0x7f410282cb0876 0xd941af83cc825b 0x13940b1812d0a8a) (w 0xe0c07382a5058a 0x181423f877d0d16 0x13a429c863d0a86 0x19b400981d30712))) (q (q (w 0xb6c13b830b089e 0x492096c2cb05ba 0xf7c214807f000a 0x151c102812d07c2) (w 0x10ec173802d05ba 0x44a092c5d90596 0x14b2096c017003a 0x85c3d7436588e6)) (q (w 0x128c13a43cd83fe 0xda2227c209096e 0x27424344b7813a 0x44c00e86d5093a) (w 0x12dc0168547022a 0xb9c01682770a8e 0xb742ec82cb0876 0x49609282cb05b6))))) (q (q (q (q (w 0x16ea243c1610d91 0x10a224ec53f0866 0xc7409244b7831a 0x1a52092c2cb05b6) (w 0xc9c3d744e98026 0x156227ac08b062a 0x44a293c42f0652 0x31200ac0150032)) (q (w 0x1412984f50522 0x22c00cc0b9016a 0xb9c016807d0a8e 0x15062ec82cb0876) (w 0x155e1f083df0851 0x10422a0c5410249 0x15022b9c287051e 0x32c0ac454182f6))) (q (q (w 0x16260fc825a82b3 0x94c0ac86990ab1 0xb9c01680050926 0x151c2ec82cb0876) (w 0x150416c801b085e 0xb2c0bd812500fa 0x1a642da45418bb2 0x2142a0842f0eee)) (q (w 0x5622a0c17b024a 0xb42a380150926 0x49429f852d00fa 0xb2c21d82e70a82) (w 0x112c23640158bb2 0xa3c224825a82b3 0x9dc225c46f08da 0xb424a82db05ba)))) (q (q (q (w 0x1764165843b05ce 0x27421d86f90a8e 0x5c08945998bb2 0xb742cc80ef002f) (w 0x100c23745998596 0x166604685988b4f 0x7f41824015802a 0x181436843058036)) (q (w 0x540e98541024a 0x150611f8112802b 0x5628385990029 0x5d409381510229) (w 0xf3413782ff0852 0x124c1b4850d043a 0x3bc07880eb091a 0xda613b85470596))) (q (q (w 0xe4c09381510221 0x9dc24685410a1a 0xb9c01682db05ba 0x6242ec82cb0876) (w 0x5c0c38175084a 0xb6c16e854706d2 0xb2c21d82e7005a 0x130413740178bb2)) (q (w 0xe4e10b821d06d3 0x85c1c984c1058d 0x176404e80168a83 0x7342438554802f) (w 0x5409280170b9e 0x5e00981ce802b 0x4960ad8151024d 0x73e19283130985)))))) (q (q (q (q (q (w 0x117a182c23f0609 0x5222fc447034a 0x13d416c4599811a 0xc161658217060a) (w 0x16ce08981630085 0xb2c173802d0031 0x151c2ec807d0876 0x1a406080ba8033)) (q (w 0x9c408a80430192 0x3f428681390276 0xb42a384930942 0x52c06480c480d3) (w 0x184c08a867b0086 0x12340938259015e 0xa1c20b40438a8e 0x2ee2268428815f))) (q (q (w 0x2bc12d818f0086 0x3b41c68203071e 0x94c249849500d2 0xb2c2a3802d000a) (w 0x2ec09340438222 0x184c12d86f3031e 0x94c249848d092a 0x80c1c78573000a)) (q (w 0xb2c09986d5071a 0x1a62a384930942 0x10c03485470b65 0x94c182801905b2) (w 0xb403e8547000a 0x1764165843b05ce 0x162cc80150116 0xb6c16e82770a19)))) (q (q (q (w 0xbfc0c684c8802b 0x10e2c482d88033 0x612034c4910a71 0xf340bb8541096e) (w 0x1512057c2cb0726 0x7040c540bb885e 0x2be10f80ae8183 0x3160fc821f0799)) (q (w 0x96c176809f01c5 0x22416581f9018a 0x44a099c35706a2 0x4e604f82ed0052) (w 0x4ee1388279082d 0x2bc0a5c09f05d9 0x3bc0bb84b3092a 0x96c1658189030a))) (q (q (w 0x173c0e68554815f 0x4440be8428831b 0x54420983ff04de 0x6c425484c707ea) (w 0x2bc12d84bf0342 0x9dc165835705d2 0x5f623f85b6815f 0xb6c16e8301015d)) (q (w 0x2be0c685470596 0x63e23d84790a9d 0x5f60c7817d0ab5 0x1421d808d015d) (w 0xec12240af8f2a 0x141ac80ae8343 0xb840bb8494815f 0xb7428b8187040a))))) (q (q (q (q (w 0xb2c1ab80f105b6 0x3c409c808d0a8e 0x14165843b015e 0x87c01d8242815f) (w 0xb2c35780ae8363 0xbb411f8274815f 0x82424a807f0383 0x96c25084b1025a)) (q (w 0x151c21d84c10956 0xb6c16e82770602 0x48a03fc3570596 0xa240d041238942) (w 0x12d42608209051a 0xc00081390246 0xb74180827700fe 0x151c165843b05b6))) (q (q (w 0x632001c0af000a 0xc002848706b2 0x2b404e80808007 0x1fc096849480ff) (w 0x87c0a5407f84b6 0x2b600084b30103 0xbb40138245089d 0x9e000828d0512)) (q (w 0x12cc250803b04e9 0x600080270982 0xc0416d827700fe 0x2bc001855705ba) (w 0x10ec1658547000a 0x35a001c00506ae 0x27c36a82ed044e 0x22c27a81390362)))) (q (q (q (w 0x12b425084b9010e 0xc9c16b82cb0982 0x151c17e8357090e 0x10cc2df40278876) (w 0x1eba091c54300ff 0x61a883570002 0x12cc03e84a10381 0xd5c00d800105d2)) (q (w 0x58409d800186a2 0xb642a3843b090e 0x14b2013c2cb004e 0x4ee2a2812d839a) (w 0x9e0918027085e 0x9a0a5c08709e9 0xc057800506b2 0x4c06f813e8007))) (q (q (w 0x6860b08416804f 0x4ba0d8c0130395 0x4c0dc412f8026 0x6ee00981ba8373) (w 0x2a0dec0130379 0x4c007400b8026 0x460098010801f 0x1c3a09fc013027d)) (q (w 0x4c07041c18026 0x72e00985f681c3 0x12009c0130ee1 0x2dc0614209868e) (w 0x3f409c40b38166 0x1bac092849f091a 0x2bc21d82cb0332 0x413c845f0a8e))))))))) (q (q (q (q (q (q (q (q (w 0x142a380af0876 0xca416c808b010e 0xc057849d0596 0x2c28040018cda) (w 0x6000800281fb 0xf9c35c867d08c1 0x18404f80b28007 0x18626185fd091a)) (q (w 0xe2c09c83d90851 0x2ce18183eb071e 0x3b41c7806108c1 0x1b74261848d0272) (w 0x2bc05983570876 0x22c04380050a8e 0xb2c16c800109fe 0xca420d843b0dba))) (q (q (w 0x18419486da80c3 0x2ce194846080c3 0x666165808705b5 0x3a41b280c10275) (w 0xd44261848d0272 0x30621d854706ae 0x814101819906b2 0x18400080af000a)) (q (w 0xb6416582db010a 0x22c06041998596 0xc9c16e8085010e 0x1a409d8473095e) (w 0x1840cc83470596 0x1405780010712 0xb72034c00506b2 0x58406b40c18296)))) (q (q (q (w 0x6661f1809f05da 0x96c25d8087092a 0x10ec1ab83510986 0xb6c31d8547000a) (w 0x1a416c8203040a 0x1e1a10fc0010596 0xac0614227854a 0x2d405c809f05da)) (q (w 0x151c21d82cb0296 0xf5a015c00506ae 0x8540b882510736 0x27426c82ed00a2) (w 0x1ee261848d00f6 0x9f205ac43b0331 0x1c02580350f42 0x130c25d80b500f6))) (q (q (w 0x8140fe82030c3e 0xd5c01582dd03ee 0x151c21d82cb05a6 0xbf403480010712) (w 0x43c0028061043e 0x89c1bd4001885e 0x151423c850f07f2 0x2bc00085390a86)) (q (w 0x82403480610676 0xd64002821f0616 0x10bc29f4001800a 0x18400085cb015e) (w 0x1609f851e8003 0x214331863b0b19 0x106c000852b0596 0x37c32d80048057))))) (q (q (q (q (w 0x1600082cb0a3e 0x16d2030c0850005 0x9e0428061004e 0x106a030c1670361) (w 0x1abc2884027804e 0x1a600082cb0a52 0x1ee1a3866f0c09 0x189423081810c79)) (q (w 0x21433183e70d72 0x1ee03d841b0712 0x214331863b0b15 0x1ec2da80df05b6) (w 0xd1c01380690596 0x16dc06f802a804f 0x1562013c347004e 0x14b2015c7510006))) (q (q (w 0x9e013802b0732 0xae008800f01f9 0x12030c06103cd 0x2342884005868e) (w 0xb2c29582db000a 0x23430240058002 0x10cc099854480d3 0x16dc06f86630b1a)) (q (w 0x7342e082d9068e 0x9c21d82cb010a 0x1620d80050a8e 0x10cc03dc08d0a59) (w 0x106c01380050aa2 0x2c00884cc800b 0xcbc15e8013004f 0x14643be868b0702)))) (q (q (q (w 0xb2c28f80df0c76 0x70c0d840138002 0x10bc034847b00c2 0xd1c009806185b6) (w 0xcec002847b0596 0x421585208027 0xb2c009834700c2 0x23405d4013800a)) (q (w 0x79c0e481ca80c3 0x18416d40698376 0x4e00282cb0026 0x1420d842f00f5) (w 0x69c25340058026 0x21c24640138336 0x1182030c4c3015a 0x186203dc279035e))) (q (q (w 0xb2c03040ad835e 0x1ec030c01b0876 0x2b4371835706a2 0x1420d82cb05b2) (w 0x2b63a8877480f7 0xb6400085290c3e 0x1fc03d82cb0712 0x18ac2a1407f80f6)) (q (w 0x1ee165807b00fe 0x5e4163407f885e 0xfd41c5819d05d2 0x105420981d904e2) (w 0x374272808702ca 0xb6420d8547018e 0xd441ab82cb0876 0x4c428783f908a2)))))) (q (q (q (q (q (w 0x141a38539002e 0x1603f833b00f6 0x14cc1c481f900c1 0xd4400286630c7a) (w 0x151c000851106ae 0xb6420d808500fe 0x1620d808d0596 0x1fc002862b0a89)) (q (w 0x18619480058596 0x14a203dc47906fd 0x162a03fc001085e 0x4242e38775080e) (w 0x41c26c40af8246 0x2e60488095016b 0x184217807f015e 0x42420385c6815f))) (q (q (w 0x30e08485748177 0xc2c1bd82a50ce1 0x11e419d80dd09ca 0x143c1fc837f0a86) (w 0x1842a1813b08f2 0xcec05783470a72 0x1bd2057c0050616 0x12340bb81850336)) (q (w 0x3f616e8205070a 0x734099c56d0a9d 0x152209fc347015e 0x42411c41798bfe) (w 0x37c2a4837b057a 0x60411d86788303 0x144c23c84770856 0xcec00082cb0ab2)))) (q (q (q (w 0xca4057808d0616 0x15b409f80df000a 0x7342894181815e 0x6760e685588333) (w 0x4fc185833b00f6 0x15b40c080050652 0x4242e44005815e 0x123404e869d00f7)) (q (w 0x10ec040857b03fe 0x37c03440818596 0x156c1a385b702fa 0x24408384da815f) (w 0xb74040858d0eea 0x206000852b0596 0x14030842f0ba5 0x4fc2b68544827f))) (q (q (w 0x14ac03085d3015e 0x662002c0050002 0xa8c23b40618002 0x292032c0650542) (w 0x106c0428371018e 0x10a2057c005063a 0x142424a838d0032 0x6616e8187030a)) (q (w 0x21421987750cbd 0x1840e682cb0836 0x1840e6852680c3 0x6bc3ce4061825a) (w 0x10cc217861e827f 0x1d443ba82cb05b2 0x5f6030813f00fe 0xb2c16c842b0c79))))) (q (q (q (q (w 0x428880ad0a86 0x2b6030813f02fa 0x10bc09180bb0b15 0x18409f807f0eea) (w 0x25421780b48177 0x4fc03f80bb0122 0x314060407f80c2 0x2d618a82cb042e)) (q (w 0xf441bb82bd0e45 0xb740fb8251049a 0x1dd404280a90177 0x85405a853300ae) (w 0x151c21d82cb05ce 0x27c04e80010a22 0x176429c854308f2 0x18409f80ad00fe))) (q (q (w 0x52030c005015e 0x4242d7407f803a 0x3062c1821d015b 0x292091c1cd0a9d) (w 0x4fe0d580850cce 0x31422d838f0029 0xb742108177003a 0x9a416581850312)) (q (w 0xb42b481ab027e 0x61c00c807e827f 0x17f200cc2dd05b6 0x88c1cf83ff062a) (w 0x10940ba81090b5e 0x4c42b4823b0032 0xb7404e8277002e 0xb409f808d05b6)))) (q (q (q (w 0x147c165843b05ce 0x2bc09185d90002 0x147c060800500c2 0xb2c21d82e70002) (w 0x18200cc0af000a 0x306336807f811a 0x19205dc0570175 0x1dd436580bb0cb2)) (q (w 0x416582e505a6 0x10ac33c406581be 0x15640c780650177 0x40cc82cb01be) (w 0x5e411d80ba80cb 0x66403281cd0ab2 0x1fc06080010596 0x64030817b015e))) (q (q (w 0x129c0a9806a80cb 0xf9402282870522 0x123400a849b0986 0x62400e848b0926) (w 0x6a418a80b502ea 0x151c271809d0ee6 0xb7416d8277005a 0x31c2b740158596)) (q (w 0x9e0078026808b 0x146402a82c50499 0x27406580b5002a 0xb410a85470002) (w 0x1fc16e81f705b6 0x1764165843b05ce 0x18400c8065000a 0x662ff858a802b))))))) (q (q (q (q (q (q (w 0x130c11181090b0d 0x31400e848d0bfe 0x6a418a81770312 0x151c02280150ee6) (w 0x176421d82e7005a 0xb7416d8277000a 0x18403282cb00fe 0x1428385b6802b)) (q (w 0x17fc2c64061802a 0x4242ea85c880cb 0x18406f80650876 0x429580050596) (w 0x1c0a030c0150ab6 0x87403d406b872e 0x1dd4173858d00f7 0x14ac002843b0596))) (q (q (w 0x1fe0428001002a 0x20426140af8836 0x10ec16582e70446 0x4242e4807f0af6) (w 0xc542c68775012a 0x14000852b064e 0x17242ea80af002a 0x1421d82cb0212)) (q (w 0x20600080150a56 0x17041e9824f0ebd 0x10ec11184c301fa 0x7dc01682150af6) (w 0xc342c682dd04ee 0x1fc3bc82cb05b6 0x163408485c900ae 0x1764165843b05ce)))) (q (q (q (w 0x1403080810a8a 0x1fe00a80010a56 0x13e4057c1650ac5 0x16dc03280c701ba) (w 0x1514000852b00fe 0x1ec00a80610102 0x1400a852b05ce 0x16000843b0596)) (q (w 0x110c236801586b2 0x421d842f0a52 0x42426f4061800a 0x52c24a804280cb) (w 0x1ee1c984288087 0x10e04580870085 0x5403fc6990009 0x21e201846a8103))) (q (q (w 0x10a045c7750b09 0xb40f686690892 0xb2c1aa85d905ce 0x10e00a80050876) (w 0xb2c221831300f5 0x2d203dc1ed0876 0xb40f680bb813a 0xb2c17380430836)) (q (w 0x10e00a85d90876 0xe52045c4330115 0x8a412d84950036 0x1124237828f0116) (w 0x7b40308669083a 0x10ec16582e7005a 0x542ec807d0086 0x1254225401b800a))))) (q (q (q (q (w 0x7b40458205013a 0xb2c21d82e7005a 0x6c20d82dd04ee 0x1400a85d90596) (w 0x5c200dc04300c2 0x1124237828f0c22 0xb9c01681ed0cd2 0x142ec843b0596)) (q (w 0x21420d82dd04ee 0xb2c00a80430036 0x6c29780b48037 0x1f416c82e7005a) (w 0x176421d82cb05ba 0x1dd42994043802a 0x21400085110086 0x10e00d82cb05ba))) (q (q (w 0x1444030c0850ee9 0xa9409b407d8002 0x15e412686870ed2 0x14f402b852f0876) (w 0x7dc03f82770212 0x854084853d0446 0xb9c061807d0836 0x4288843b0596)) (q (w 0x1400d80150086 0x10e37081d48037 0x7ac062817700f5 0x100c209407b83fa) (w 0x23c24681ce80fb 0x1fe16e82d90112 0x22e00d82cb0acd 0x2d600c806902f1)))) (q (q (q (w 0x2ee01681eb0175 0x6405a847f02f1 0x154c34385ea8033 0x152402b810904a2) (w 0x15b405d801901be 0xb2c2ec82e7042a 0x6c00280010876 0x22c0fb8081002a)) (q (w 0x2062b6801a8033 0xb2c15b862d0159 0x5400d80050876 0xa3c23740198032) (w 0x6c00c83988117 0x1fc189807a8033 0xb2c1aa844303a2 0x11fc0dd814480f7))) (q (q (w 0x37c03d852901c2 0x6c00280810a26 0x10ec173802d0a2a 0x400c85d90596) (w 0x5c203dc30b002a 0x9dc18a82b70116 0x37c052808505ba 0x1403d80810a26)) (q (w 0x10ec173802d0a2a 0x400c85d90596 0xb2c00d862b002a 0x14316851e800b) (w 0x400c801b0596 0x4241cf85c2800b 0x10ec00ac3df07ba 0x600280010a4a)))))) (q (q (q (q (q (w 0x1362002c3fb0d11 0x18ea00cc04f0092 0x1b8403e401b863a 0x1fe1f681e280f7) (w 0x1392040c41d0e9d 0xcd4015408b82ca 0x7430740ad865e 0xd601a81f4816b)) (q (w 0x17f205dc4010bf9 0x3ea060c3250626 0x30e0c28187034e 0x1792062c43f0ba9) (w 0x10fc15b40fd8812 0x4fe212839c826f 0x2020a2c4410cc9 0x11bc23684030802))) (q (q (w 0xf1c39f408182b2 0x54e1e385188297 0x5e6000842b0295 0x14420bec3b90b59) (w 0x10ac3004181878e 0x63e1d78000830f 0x44005800f09a9 0x69e1d785b88333)) (q (w 0x4a0e4c42b0aa1 0xff41db41cb82aa 0x74621b85ee839f 0x7120ecc3c7090d) (w 0xd343b541c583de 0x5c60f6817083c7 0x47a03fc3db00fd 0x10f415b411f87b6)))) (q (q (q (w 0x73e1ee81ce83ff 0xa101c1b50f71 0x7f416e40038772 0x82606386ac840b) (w 0x84e05582130499 0x12a210bc131024d 0x54a10fc15d02aa 0xee40d34153878a)) (q (w 0x5e40008109034f 0x89e1d7853c82f3 0x161a0bcc42b02f1 0x72c0ed4229875e) (w 0xf0428b41cb83ae 0x3be07781128473 0x1a02089c1750309 0xabc20b841507e2))) (q (q (w 0xb42092c4c3024a 0x1e2a11fc48d013e 0x594271424382c2 0x58438c424f82c2) (w 0x22e045871884a7 0x3c42af80e50311 0x4243cd851a81cb 0x5e421685350352)) (q (w 0x35c01f806c84b3 0x12f4249805b0566 0x12a425385fd0192 0x100c3d2809d0892) (w 0x11b417381590802 0x4c423785dd0c2a 0x1aac1e384e906b2 0x1a4070851b09da))))) (q (q (q (q (w 0x11fc21f85970a8e 0x5e41cd859102f2 0x10b42ce82590a96 0x15b4303405b82f2) (w 0x5e4216853500b6 0x6240bb820680b7 0x3260fb853080db 0x64a06bc3c50451)) (q (w 0xc2c32e41778876 0x15406d80a88327 0x8a61fd8386840f 0x7b60f681ef05cd) (w 0x31614b841f0189 0x8fa075c0eb0221 0x157a088c2d1013a 0x1b6078869100da))) (q (q (w 0x7be01f82010d75 0x8061fe82230bc9 0x173a0bbc17706e5 0xd140bb42238df2) (w 0xbac016817082ef 0xc441b8402d85ce 0xeac2a84171867a 0xed42a4423f8aa6)) (q (w 0xebc2a942598aa6 0x9c60e685b684df 0x9d60b280cf0ac5 0x45a13cc04909c1) (w 0x58435d81a1071e 0x18340404117856a 0xeec0fe871c8103 0x15540ec8524851b)))) (q (q (q (w 0x173c2e181cd0212 0x5be028816e8523 0x7641d780150a49 0x1ac200ac18d0872) (w 0x54148418d8676 0x14fc3988554802b 0xf741f0846a83b3 0xb6a00ac015086e)) (q (w 0x108c17342918c3a 0x104a144c72d0512 0x1c8a157c3e7077a 0x158c29b42b388f2) (w 0x5940638179085e 0xade197837f05ea 0xdfc1b582f50c11 0xade0bc82b7065e))) (q (q (w 0xb1415b82f509dd 0xade0bc832f06f6 0xb1e04681a90c1d 0x98413380dd0591) (w 0x986197837f06f6 0x10b42a542b7856e 0xdac057860685a3 0x17e4276837f018e)) (q (w 0xdec13082c5085a 0x14ea130c2b7065e 0x131215bc63d0d66 0xd7413042d783fa) (w 0x5e429b42db88fe 0x5e426b42dd8a6a 0x10ac2d042e9885a 0x105c2018401023e)))))))) (q (q (q (q (q (q (q (w 0xcec1528159082a 0xcbc17d837f0706 0x58c0e685ab0aca 0x13bc23f80690a3a) (w 0x10dc1e382db01c2 0x1a428e81cd0b56 0xb6e06f82db08fe 0x167402d81370b29)) (q (w 0x146c1e38179085a 0x10b4130833b00d2 0xdac06f82db02f2 0x16e23f81cd085e) (w 0x1cca16dc1fd0ded 0x1b3c10942eb86c2 0x58c109c3810542 0x14dc27782bd0f52))) (q (q (w 0x26a150c51d0e26 0xbac05280210022 0x5e4150409b81be 0x3c410942a18d16) (w 0x146c2c986ab057a 0xb7407082a10e52 0xccc02d868b0136 0x37c23f842b085e)) (q (w 0xa861e3851a8427 0x26a175c3c70a39 0xa840bc82eb085e 0x11fc345805b0426) (w 0x37c2ff833301be 0x5e417b87128137 0x2c0fa842d0e52 0x1a2c04d80e70022)))) (q (q (q (w 0x37c02d847f0f26 0xb240dd828080b7 0x37c23f80e70706 0x1ca204dc0e100b6) (w 0x6fa073c71302f2 0x38421780a50042 0x16c04d833300d2 0x153a02dc47f01be)) (q (w 0x14ca034c5490e82 0x153204dc4e500aa 0x6ee16880e18002 0x1fa0dfc1ab0f19) (w 0x1b7422e807f888a 0x111c03f42138646 0x9e6027827880ff 0xa060bc842d0b21))) (q (q (w 0x143a150c42d05b9 0xc2c23042c986c6 0x1d1c17b42d185c6 0xe3c16842dd85ea) (w 0xd8c15942d183ee 0x226044812a8567 0x4ae23e83630701 0x176a175c0cd06e9)) (q (w 0xbda176c1f907da 0xc9417642fb83ea 0xbfe221865285db 0xc061dc84330d4d) (w 0x1a3a181c43109ad 0x3c411c86b9010a 0x135c18184cf07ce 0x1c4c0f983c70002))))) (q (q (q (q (w 0x9ac12f826505f6 0xbec38982e909b2 0x8e6135825f04ca 0x3d4222832b039d) (w 0x191c34684610822 0x137c0da83e70ece 0x93412882a507a2 0x10b426c83b900ae)) (q (w 0x7cc0f48431099e 0x994135819903ea 0x3d611c84cd04be 0x133400083af00c9) (w 0x3d438984d70472 0x99412f826b05f6 0x421a84d680cb 0x9ac17d87130602))) (q (q (w 0x194280825f04ca 0x1ae0fe806a80cb 0x6940db807b0bf9 0x1a3203dc32b062e) (w 0x136421884cf036a 0x135c21a850105d2 0x1c4c03283c50002 0x9ac12f826505f6)) (q (w 0xf9c21886a681eb 0x426b81b508c2 0x1c4c17484d9078a 0x9ac12f826505f6) (w 0x10d4280419980ca 0xf1400084d70332 0x99417d871300ca 0x1a3c0ccc26b04be)))) (q (q (q (w 0x1941e2800109ae 0x97c13282fb0e26 0x140422981f304d6 0x10840cc8455086a) (w 0x136400084d701ea 0x1c4c03282e9078a 0x9ac132825f05f6 0x3d606f85e880cb)) (q (w 0x1a320ccc47904c1 0x110c31487b500f6 0x23c07d407b87ce 0x66c0ba8183030a) (w 0x24404a84dc8337 0x7ce194876083d3 0xdd20fac6550d21 0x1c211cc2ad063e))) (q (q (w 0xbd203cc079053e 0x2dc230425f86ba 0x9860d78780816f 0x2a135c41d0721) (w 0xaa0e0c1c1045a 0xa6e183829b04fe 0xa7e16182bf0055 0x14f2060c4010181)) (q (w 0xba610a822f09f6 0x74c29c86050255 0xc061e285328257 0x14d2181c4310c01) (w 0x842182c5370002 0x22c29642118862 0xe2045c05b057e 0x22c29c830b054a)))))) (q (q (q (q (q (w 0x11ec01e852c8073 0xa9401c854508ee 0xa7404585390616 0xa9417540398536) (w 0x2b429c808b8616 0x2b619b80398072 0x602130c16504c1 0x2b41bc83010bfe)) (q (w 0x1d6429c40ad8606 0xa9401582bd0607 0x1b9c29b827f0616 0xcb418143078536) (w 0xa943738537060e 0x14da181c29b0616 0xc0c29a80010dce 0x1512181c0ad0536))) (q (q (w 0xbd429b43078bc2 0xac19685350002 0xc4e056827f0536 0xc5e0b180410229) (w 0xafc27281090a22 0xc0c29980ad0626 0xc2c15287588627 0x14da18fc3130a72)) (q (w 0xc4c14c831f05e2 0x9fe181827f0536 0x139214cc29b05e9 0x14e4196829f04c2) (w 0x14d401c85430116 0x2b414c85370002 0x55c1a7408b825a 0x139414b83ed082a)))) (q (q (q (w 0xcb414f85790dba 0x18a409e811d0a72 0x22c2a284430bc2 0xa6429b80010a6a) (w 0x150c056827f0a7a 0xa9429f852f0072 0xf9c0d040398616 0x13941f383a48117)) (q (w 0xa9421882c50a76 0x57407c40ad875e 0x22c20b801d04b6 0x1d9c37b83f30432) (w 0x14e200ec38507ce 0x844171408b8646 0xaec04d824c81f3 0xb640fb8375054a))) (q (q (w 0xca40d780d90c8a 0x1a9429b411d8476 0xca40d783070002 0x4741168722827b) (w 0xdc42f0833b0a8a 0x4f429c848501b2 0x429b845103a6 0x4720abc1af0652)) (q (w 0x429b8157045e 0x14e43508306823b 0x14dc0ab822f023a 0x4760d783290002) (w 0x14e401ec2b50079 0xca408e8533027a 0x4f61a6846e823b 0x14b20abc33b0a0d))))) (q (q (q (q (w 0xbcc150415d80b6 0x14ec15082e90676 0x15e2108c46f0856 0x84615082110bda) (w 0xc741ba840d03b5 0x8bc29e84390bca 0x14ec0c382f3042a 0x10b429a82a10856)) (q (w 0x61e21685350e96 0xa840c386a50a71 0x61e06582110a8a 0x57213fc34d0a89) (w 0x70417b415d830e 0x33429c42998542 0x1cbc13f429b82ba 0xba4391854484ff))) (q (q (w 0xa8419d827f045e 0x57429c842b0a76 0xa6c244427f84ce 0x14e414c85f904fe) (w 0x64c232427f82ba 0x6c419d81c307ee 0x8bc17485450e46 0x61c296842b0a76)) (q (w 0x57429c82a104ba 0x14d40ab82f08327 0x57429c82a1085a 0x15120aec27f0326) (w 0x14b40ae847b0422 0x9742ae415d830e 0x64e32185fa830f 0x9020e1c1f90c9d)))) (q (q (q (w 0xd241538469051e 0x91c014822a8423 0xe41bf422b8482 0xd3409d40398702) (w 0x20c18481c08277 0xb8c10582f705ea 0x8e04b80228417 0x1a12123c03105ed)) (q (w 0xcc40e0427f80ae 0x82c14cc25f05ee 0x11f401c420b8126 0xbda14dc3630073) (w 0x1c2429942c5867e 0xbdc162853d045e 0xbd419d86a50a72 0xb66218853a858b))) (q (q (w 0x1bc2a242c5858a 0x1842162c2c500df 0xbc617782e98e1a 0xb14181c42d0a85) (w 0xae198802a858b 0xaa183c13503b5 0x125c102402b865a 0xa22189c1fd07ce)) (q (w 0x19fc1734287850e 0x33e06784f08513 0x992173c1fd0c49 0x9a132c093012e) (w 0x64a013c32d0662 0x10ac31e853b023e 0x17ec20184010892 0x14bc19d86fb08de))))))) (q (q (q (q (q (q (w 0x66208fc2c50a6a 0x1104100419386be 0x8061df873a8333 0xa1a0f7c3c303dd) (w 0x10f417742878882 0x4460f6811085df 0x45a03dc3b900f5 0xf2409241178786)) (q (w 0x2063748080824b 0x7b62c583b50b8d 0x171a18fc3c70a51 0x21c253432d875e) (w 0x10cc0c043318982 0xc7c35780010296 0x6060bc80010596 0x1860c080610cd9))) (q (q (w 0x403081090659 0x762030c18102f2 0xf142c5418187b6 0x80c219830083b3) (w 0x2c03243018cd6 0x5e418081d8866f 0x18603081d98002 0xc062ab83690851)) (q (w 0xbf622282fd08b9 0x153219ec2ad0f05 0xdba1a4c54b00c2 0x16521a7c1d10812) (w 0xd462d18179085a 0xd5602a80990155 0xd5e15d80d10eb9 0xd76294842d0a35)))) (q (q (q (w 0xc7a0f2c3c303c9 0xc7e000832d0212 0xcb604a809109b1 0xd86026804709b1) (w 0xd9604a80910069 0x166a01ec03d0ab1 0xdde21a8369863a 0xde606986330a51)) (q (w 0x162c1bc80b90ee9 0xf62ac8377007a 0x2c21bbc4710671 0x20c0ca82f50612) (w 0xc7c2d480a70032 0x46c0c584350b36 0xcb405240198172 0xddc2da40838d06))) (q (q (w 0x76c0af84f701ba 0xf42da86a5018e 0x166c18f85a90ab2 0x640418529086a) (w 0xf63a582f48033 0x16d418f85a9018e 0x166c041801901be 0xeac37b4019886a)) (q (w 0x81413d81c48107 0x150a05cc1fd05be 0xcec384411b8646 0x65615d870682bf) (w 0x116420f84450059 0xad415882ab0236 0x150c21d853f082e 0x14b430280388237))))) (q (q (q (q (w 0x5540ea40398a72 0x1174230807f02ab 0xac142807f8a5e 0x14e408e85350616) (w 0x2e420f821083ab 0x151415b8205086e 0x36c05081cd010a 0x7bc35d80370076)) (q (w 0x14e4162853503fa 0xef41c4853f00b6 0x150c150815d0a66 0xa3c0e2801a840b) (w 0xfa416285350c92 0x7bc0d087870076 0xef429f82b5022e 0x150c150815d0a66))) (q (q (w 0x28c04280b88037 0x45e01b803f0076 0xbcc350811f0a89 0x47e2a182a102ba) (w 0x45c0518085056d 0x90410082a9006e 0x7f406e811f042a 0x14cc1de83890a7e)) (q (w 0x6c29c854302ba 0x14d200dc2050a5a 0x150c150801b058a 0xc0c16b85348037) (w 0x574299801b09ca 0x12ac35b401b8a86 0x3cc222826b0147 0xef435c865308c2)))) (q (q (q (w 0x6bc3cd40f387ce 0x12920d0c01b022f 0x14fc03d40b7816e 0x71600d843b0a5e) (w 0xdf42a2830b0c51 0x7be29c86050072 0x7bc15a836d01e5 0xf9c297853f0676)) (q (w 0x6c0d08503054a 0x8f42bb41ef877a 0x1184079841f04d6 0x140c00083e70ca6) (w 0x1ec2a240f3877a 0x1814079830b0bbe 0xa940f7811b0a72 0x415784170516))) (q (q (w 0xef4297853f0876 0x68429683e708a2 0xca429a40f38036 0x6c0798537058a) (w 0x189404d86968237 0x1514117812b0576 0x46c17382ff0a66 0x14b429e83e7077a)) (q (w 0xb1429a801b0342 0x3ce15280f30a6e 0x26c0fb822f0499 0xa3415d871d0a66) (w 0x46e15282c50a6a 0xf9c1de80f3082d 0x10dc03d40f38036 0x14fc14d85450257)))))) (q (q (q (q (w 0x139406d801b0a5e 0xb4c18280f302c6 0x7be1de81a10a5a 0xc6c08d80b706e9) (w 0xb4c18281ef0a72 0x6c29e83e7077a 0x18a40e68544816f 0x6c0d0852d07ce)) (q (w 0x46c191801a8237 0x3d41af829e83df 0x151207ac0db0bbe 0x7bc29c80f5038a) (w 0xb1429b811b0616 0x58c27280b70a6a 0x2de0d0852d01e6 0x151418580f50115))) (q (q (w 0x22e00d80b70452 0x14cc04d833f04a1 0x111422381cf03f6 0x14bc033808b0ca6) (w 0xe241cd810f07ae 0x1d9c076808303ee 0x6c05b838707ce 0xa6c018873480cf)) (q (w 0xe412582550c0a 0x14e415282b90a66 0x13940b18745082e 0x8a40fb854500ce) (w 0xe240e983d70106 0x6c1f383bd021e 0x14b2018c0b70736 0x6e00d8031022e)))) (q (q (q (w 0x150a018c42b0a76 0x151201cc03100de 0x14dc01885430d36 0x42428840318072) (w 0x32c29640318062 0x144201cc031039a 0x4240e6852d0c66 0x472018c0390062)) (q (w 0xaca01cc031044e 0x89c164811f0546 0x1d6a033c5430062 0x14e4069806f856a) (w 0xb4c113830500ce 0x150c0ae85330062 0xba417740398072 0x1514018853d00cf))) (w 0xc411383050072 0x3985a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,815232904803950684),(2,4686027002354558885958),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,14905446628856040955950),(10,107),(11,2089132),(12,16912916604),(13,98962824921129),(14,1393957205799731199095828985062631841961877556),(15,6510092341),(16,1310853),(17,120960574365829),(18,69827377856572),(19,8302030245798761267240),(21,8302030245798761365556),(22,19608263125813677294180403933310713928),(24,15503622196),(25,1687695),(26,13355860100),(28,98961751285812),(30,118204010242080),(33,4686022498752313917487),(34,10805059637),(45,16980385985),(48,712789),(50,9798992004),(51,118206023663719),(52,8265042170506778247200),(53,309517654655852341341196984373),(54,2109620688057955812204622354128902),(55,53332018798624),(60,7637744768020833730696),(61,4686036009553947828290),(62,572016533283668015),(63,54406273983050791283818548),(64,38387748672795764643610660),(67,69827176611887),(68,14647097636781151133702),(81,2150158272584468679683760567369732),(86,4564069586452151894083903500591156),(87,35737684934673),(89,68726725189692),(90,3136216737647807332357),(92,2211045120614873819911350741155844),(93,2576140874392338474293128824471596),(95,52231164887063),(96,21104030009140724628202379155176013868),(97,722987208486467894123423760388),(98,572013783833829449),(100,7268503610982702424105),(103,1008885487811174433),(107,15436677225),(112,963875880353570880),(113,15089819494550180372486),(114,66498778860209895488528425),(115,9335034403677772824780),(117,468403501526261801),(119,468403501056196613),(124,8117526771316441645188),(125,10773348923201055662084),(126,35667333537270622210105414),(136,14647246270964299276292),(137,32989308690452),(140,53332018733109),(145,140202765713472),(146,8032148671855894959514784274792489),(147,1783483730447679532),(149,572025879267156034),(150,140199812661300),(151,1523884),(153,123158187999285),(155,572014334193680471),(156,35667148993257142550298631),(157,810701265616502836),(158,8523726945),(159,4353927054535982366771),(162,4058752127208774099017),(165,15302197353),(169,13423149161),(170,4362567727),(171,14966071381),(172,69826907979835),(175,14966071369),(183,14295834757),(184,53332421566496),(185,6678284360168126455881),(187,572010484829118496),(188,16979255381),(190,125359358812256),(192,864790092891242603),(195,139653010940109),(198,14966300769),(199,6912925781),(201,140204712927451),(202,6510313489),(204,468430992874070095),(205,722987209224391705216009207848),(206,140204644991040),(211,15436906601),(216,17114341548),(220,12953559221),(221,1139528366354661440),(222,16980091061),(223,68725986828341),(224,981902929958609095),(225,436895898602676297),(227,6913040454),(228,139101106634816),(229,1819512527936462880),(231,33551491928950896100589612),(232,69827377872990),(234,547223903638175185387829821492),(236,13422485589),(239,68723839246377),(241,8523620369),(242,3726571094802407170056),(244,963869836059918422),(246,1135033563357347945),(248,218259904036963),(249,815220258809487433),(250,4612140932571314167849),(255,69825968529502),(257,8389304373),(259,13490462865),(260,1153045214429700129),(261,1013428127954182291),(263,120960574890117),(265,37782953690057279629918254),(267,1783520567308533806),(268,531481387455864905),(271,1842030526073356337),(273,139645896450142),(275,126455917649972),(277,807168341448901064183173947460),(282,15503908999),(283,126457663258823),(284,563003284903239712),(287,1035953271506542656),(289,53330676457513),(291,14429528199),(292,554007632735436903),(295,92368640942129),(297,532521),(300,1035937878343753792),(301,15053020595190753755202),(303,15101288663),(304,8389140497),(305,3726625148993387438100),(306,117111881113734),(308,68725584339004),(310,69826371084375),(311,126456722956352),(312,123158255353952),(313,563017031013433421),(314,4362510353),(316,1008899235062554720),(318,70126110207819738898301060),(319,14430052489),(320,139103254085719),(321,99515802632276),(323,468430991934496847),(324,4353900032387858489414),(328,414377898989232148),(330,69824827482185),(331,69827176489054),(332,1013431426623381705),(336,139102583685172),(354,118211795648564),(355,46733808115765),(356,1148557009174143191),(360,64380760693730304969900069),(364,117110068772916),(365,3984965150914137202761),(366,126458267238534),(368,15053034108739421585474),(373,6510313552),(374,68725181620297),(376,968343746792718439),(381,118207298977924),(382,68725852823612),(384,20273120512623192439384296576933969970),(387,35738221912096),(393,4612154448319676489748),(395,57179503927313),(399,138546787311701),(408,21103969179243074112474447020456099884),(411,981897982155833478),(412,53332622876737),(414,436895898267099168),(420,117661972824128),(421,53331683303456),(423,4686036004605541466204),(424,139103657705574),(426,959377233696522385),(427,6510272529),(430,92367298920488),(432,1134987380178100348),(434,13356146837),(436,1135023662652203101),(451,7382818917),(472,1144037465621504206),(503,1013427027099844741),(506,307042076661112988414421516332),(514,13503584176538181550126),(515,56631627538505),(561,2251609936497483573855380341899308),(567,8523726942),(580,53332622876704),(583,414377898519330836),(585,1823994134176776196),(588,1761415),(591,3252517),(593,3350821),(596,1842030525603495980),(608,14942340130748496445506),(613,8389140512),(616,50583642480660),(617,13540387581146570522690),(624,1008886589873487968),(628,1581228),(638,68726255534148),(640,810728206269186100),(642,123314344747336099095494722),(643,6510329941),(645,8523620444),(651,3984965149811403989012),(675,67),(689,35737685065760),(693,959359089606967336),(694,532533),(695,4362510368),(696,17282012711237326575327518455906025508),(702,9371972920119111884869),(723,8523595823),(747,69827377938526),(752,69827377725500),(753,123709488226505),(758,15503909065),(760,968384434159108228),(761,122060220735623),(762,8523849831),(764,16979230772),(766,262470492037476332793191841836),(767,13490266272),(769,139653010874523),(773,468430992873914404),(776,8523669598),(779,68727664812085),(780,68726255484988),(781,35738154696721),(784,4612172464368527048740),(786,3984965149814021595204),(787,55528894365737),(788,69827377856604),(792,8412616123095850721344),(794,562985691106377760),(795,68727664549933),(800,67623992074260),(802,68725651431484),(804,454910296977907782),(805,55529699713065),(806,109960827248721),(808,122602056810528),(816,68727664451629),(825,68725181661204),(827,1040455223679312073),(831,531481937547255878),(833,1310855),(834,14430052520),(835,572022030842257509),(838,68727664844860),(840,454896551270432809),(841,463922444504809545),(844,8523849822),(845,8523849815),(846,463918595878494230),(847,69827377815646),(849,17047224509),(850,17114603735),(852,1134986279256465449),(858,563005482785480745),(860,4612172464368527310884),(861,468427692459982856),(862,53332018831392),(863,56826191711672146827321412),(865,69826908004443),(866,53332421550112),(867,35738154770464),(873,8523620437),(875,563006585048834121),(876,16912310332),(879,531481937547378735),(880,572024230804594735),(882,572022030170726447),(883,127008492937417),(886,99516540919941),(887,4612172464368527310916),(888,12148015251),(893,8523595835),(897,4612172464368527114300),(898,68723839295520),(900,6510329929),(901,8523849825),(906,14430052487),(907,68725987065888),(908,532528),(909,139652338819167),(910,4612154448320481894468),(911,70126110207823587592184006),(912,1761487),(913,1153061707776245966),(914,3837359659931050475552),(915,35667149065325183559393312),(917,53331616145440),(920,563017030878896181),(923,110513066606725),(924,4612154448318535573557),(926,1035951623783383177),(929,14295392392),(934,69825498619936),(938,69825498521632),(939,8523620425),(944,6678284360167790911561),(945,69827377741911),(949,6510329873),(950,6510313559),(951,8389402711),(953,46733606690866),(954,13490266260),(955,15101075604),(957,35736879628305),(959,12147966099),(960,35738154827793),(962,69827377766453),(964,562985691106394148),(966,6510092348),(967,11342708871),(968,53332153016352),(969,13490192519),(970,4362510377),(971,8523538454),(972,4362567728),(973,4362567721),(974,532540),(975,68725987065921),(977,53332622811168),(979,963880277930328145),(980,8412679160296561352741),(981,2150158270771006118245676664365100),(984,17047535735),(988,68725181481013),(992,68723839246384),(993,1044949476249747601),(994,1472713363241877508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd1c150879f0a85 0xe429a82c50a6e 0x7416c40838a72 0x14bc29f837d054a) (w 0xbf200ec3b50872 0xe429a801d035e 0xc429e833b0106 0x6bc0ea401d818e)) (q (w 0xed4041836b003a 0xe8a00ec0310a7a 0x22e21c81db0292 0x17e42a1801d0995) (w 0x71c29d401d8072 0x14f401c85350862 0x15c126409b8062 0x13f4056851103ee))) (q (q (w 0x10c429d83850036 0x74299809b042a 0x17e42a180310a7a 0x7601c85350106) (w 0xac14281af00fd 0x41c280402b8616 0x6c28887750126 0x14d410784310a76)) (q (w 0x20c01585330072 0x14d416282a10a86 0x19fc349401b8072 0x74113801b043a) (w 0xc429e84390a6e 0x6e01c8535058a 0x14f40e686110a89 0x4ec018801b0a5a)))) (q (q (q (w 0x6c096401d8036 0x150c2fa853c8057 0xc400d852d00b6 0x151200dc01d0a72) (w 0x1a7a00dc01b0056 0xc6c175401d8676 0xd0c1b7402b856a 0x36426540318556)) (q (w 0x1fe13387228073 0x118a041c71b0a0d 0x5643d18373026a 0x75c09e86e50d86) (w 0x6a04dc0d303b6 0xa4c19840ad8372 0x19205bc5d708d6 0x1414b40ed846a))) (q (q (w 0x16a418f859a800b 0x1fe1b3807e81e7 0xb8a07ac30b03e9 0x32618584570192) (w 0x19208bc36705e9 0x46e39b86f10f26 0x1a1208ec0910ee9 0x6d4012411f8bfe)) (q (w 0x10ec21c85a2825b 0xbdc12f81c0826b 0x168c03085948277 0x5263a6858c827b) (w 0xc6c314834d069d 0x58e2f6810c82bb 0x1cc20d0c2810b3d 0x21406441b98842))))) (q (q (q (q (w 0x32607886b90a2e 0x254048810b00c9 0x6b60d684a88383 0x612020c04103c9) (w 0x3d407241858372 0x3d61f3862081cb 0x1aa0e2c3e70ddd 0xf9c0e2831305aa)) (q (w 0xbec073406b8776 0xccc005800f0022 0x10d400d400b866a 0x71635f801a81cf) (w 0xf9c38182d101e9 0x14640fe851a83ab 0x7960d7852883b7 0x6bc2a641ef8a26))) (q (q (w 0x1cc0a1805e83eb 0x3c19b405f80ee 0x5e42a6400f8022 0xb0400740118a96) (w 0x1de16685fc80e7 0x52a0a1c1cd0a55 0x18428d41fb8862 0x8162b580a48403)) (q (w 0x4b629083e70259 0x26a108c2d306b9 0x148204dc437069a 0x8a61f382278862) (w 0xdc20f7c45103dd 0x1b8420a422f861e 0xebc09b423d8806 0x3fe07f801a826f)))) (q (q (q (w 0x6a04cc0990035 0x24400d418b8316 0x25604a801a8123 0x6a125c42f0035) (w 0x40c00d424d8866 0x6f60de801a8207 0x6a128c77f0035 0x1bc400d42678506)) (q (w 0x9ee376801a84d7 0x6a140c7610035 0xc00d417382e6 0x5ee0bd81808007) (w 0x6a0c0c3550035 0xd9400d40198032 0x7ce0f9801a8507 0x6a0e0c1c10035))) (q (q (w 0x7a400d411b8236 0x6e08e801a83d3 0x294054804b03d1 0x23c05a8188823b) (w 0x6261e28316816b 0x16c07982030b1d 0xa2e12685a083d3 0x3cc2c781e903e6)) (q (w 0x4742c0428d80b6 0x47606f828d03d2 0x4720f4c07b0b41 0x16940f4859f0862) (w 0x16c2d484370aca 0x7a60e685ab0b3e 0x922039c2bd00e5 0x67c0d642498832)))))) (q (q (q (q (q (w 0x1c541078064833f 0xc7a0d6c2990416 0x37413d420b82f2 0x21e21b8086841f) (w 0xdd2104c30b0411 0xd5c2da427b8f4e 0xd72146c5a909ee 0x8d4102428f8416)) (q (w 0x85421b80050a46 0xcec1b182f70a56 0x59438c420585ea 0x37406f84e30a26) (w 0x54e0d68153040a 0x25c023806300bd 0xafc12e826501ba 0x144a023c0dd014a))) (q (q (w 0x1a6c0a1405f84c2 0x54c28e828f00be 0x612023c04709c6 0x2140f780990452) (w 0x1ce4113405f8a26 0x17c17181f701ce 0x7ec0238513004e 0x9e0a9851d051e)) (q (w 0x50c07384310259 0x54c28e828f004e 0x9c3c6851e804f 0x1e140a185130356) (w 0x84407380270a3e 0x11e039837a804f 0x93202fc42b0a51 0x18e013851b0406)))) (q (q (q (w 0x17a096c1ab0f01 0x92411e405f80c6 0x902031c3fb087a 0x75a0a9c1f9055a) (w 0x2341484185860e 0xd4c1ad825a835b 0x8020fdc4a903df 0x23c3e24201804e)) (q (w 0x1aec11582cf0052 0x7e40e1815305be 0xf5c38f4029856a 0x97402f80270dce) (w 0x17c0a54153845a 0x85407e86248297 0x10e412a87c303ee 0x9c28d852307ae))) (q (q (w 0x52c152805f0a42 0xce419d86e700aa 0xad415d851909c6 0x146c18e80d906ea) (w 0x156100851d004e 0x52c02f86870a41 0x17b429140fd886e 0x52e100851d01fa)) (q (w 0x148429481e50c31 0xa740a941c380be 0xdea0a9c2010a3a 0x64c0a980730016) (w 0xd8c0e182c908f2 0x15428f814b0a56 0x11a0a5c2010a3a 0x11e1b184790326))))) (q (q (q (q (w 0x1cc33b80fd0a45 0xca429480470a56 0x52c18580270a36 0x80428e80550a3e) (w 0x374127871881fb 0x147c0a5830b06fa 0x11ba07ec0fd00aa 0x169c06581850176)) (q (w 0x14ac07e833b0df6 0xca41938529008e 0x14940a5830b062a 0x1474013851b0a2a) (w 0x11e02a851f0402 0x146c29483290385 0x76c163824b004e 0x146c02f8521008e))) (q (q (w 0xcbc0054047804e 0x16c369851e8017 0x1ec29480270a36 0x149428a805f0a42) (w 0x11c2898143086e 0x89409f8182804f 0x127c047808901f6 0x1561d682da808f)) (q (w 0xda202fc64d06e9 0x10ac3d4408f8646 0x167c087831d091e 0x23402d842d0b1e) (w 0x153205dc42d0b1e 0x3f62d580fb839a 0x36c38d876b09dd 0x6042c7413f88ce)))) (q (q (q (w 0x119c3ab80830b02 0x3f40f184ef027e 0x29a041c1e903a6 0x48401340fd812a) (w 0x160c0c484f08243 0x9e4028804d004e 0x16b2004c00901fa 0x1ddc004404d83e6)) (q (w 0x9ac0324009812a 0x9ac27040fd81be 0x180a09fc00901fa 0x3f4270825108ce) (w 0x160a0a1c0830012 0x62c08287750502 0x45c05841058b5a 0x50c2db81050252))) (q (q (w 0x4fc19481e1049a 0x92c00c82510b22 0x39c07e84e10122 0x7ea004c0090106) (w 0x9cc03181a5036e 0xca415c85e103a2 0x18e1fd83af0886 0x160c118801d05e5)) (q (w 0x13c42d8854700c6 0x3b42d7401d81b6 0x1644003800d003a 0x761258018801b) (w 0x20c0048271001a 0x13400c400d81ce 0x1e4c2c1824b049a 0x39c004800d0b22))))))) (q (q (q (q (q (q (w 0x3406f8682801b 0x9342e040098012 0x1c2c2ce858d02e6 0x58a006c1cd01ce) (w 0x24041800d0096 0x7041eb827c801b 0x93404a80990506 0x1944179404b814e)) (q (w 0x12e006804a809b 0x22026c5f10099 0xa0c17c4063831a 0x3f615382ea81db) (w 0x18e03180ed0105 0x39c0e6870b0b39 0x31c06d805e81db 0x3b418d80ab020b))) (q (q (w 0x24006804b00c6 0x3fc0d8400d803a 0x192025c0ad0316 0x12c04a80910f1e) (w 0x17e063805e8097 0x6c06380950099 0x36c02f801b8eea 0x92c00c83230096)) (q (w 0x12e004800d0106 0x136073824b011d 0x17e0b6864d05d6 0x17c056810503cd) (w 0x92c1b58481009a 0x17c00d811a80bf 0x20c006804b009a 0x23c00140098012)))) (q (q (q (w 0x1db2001c5910b26 0xc000817d011e 0x2400e845101ce 0x2001c777049a) (w 0xc4109400d878e 0x2200dc32308c2 0x7342ce401d831e 0x92c2c9801900f6)) (q (w 0x151c126801d0b2e 0x2422080030132 0xc0428672803b 0x2600482cb0416) (w 0x1652024c049004d 0x24133801d0216 0x1182001c0030132 0xbda004c1b50646))) (q (q (w 0x33a00ec743006a 0x128c0cd403581a6 0xc3418c85050bfa 0x13617e822e8097) (w 0x66202fc0b900a9 0xf840bd40638752 0x20e1d986de80f7 0x10a047c1eb0145)) (q (w 0x10f400240438886 0x28e2208288800b 0x9a055c0c901c9 0x5a401340ad82ce) (w 0x32607f80268173 0x9a067c3cf004d 0x14c01340ed87a6 0x15e02b802680a7))))) (q (q (q (q (w 0x9a027c04f004d 0x42401340ff8206 0x40608080268207 0x432013c107004d) (w 0x43c02c4105821e 0x2de1ed80b680b3 0x41e2a884310a95 0x4e2084c1b90f11)) (q (w 0x1b60c1806d084e 0x292051c21d0145 0x13c1f7410b8126 0x2a40248064821b) (w 0x124c01f8114821f 0x1e6c04e809f0026 0xd643cb85a702c2 0x6ec3b185588027))) (q (q (w 0x119c1ac82230026 0x4e1e2843705ca 0xfe088803f01dd 0x9b42748403042d) (w 0x564111803f024a 0x40c009846706b2 0xf1421b82950a8e 0x10b434d858a8027)) (q (w 0x4e00981d90afe 0xb941a8869b0b8d 0x10b42bf40138026 0xfec0e880c50b16) (w 0x4e0098359031e 0x7201fc3e70155 0x14c054409d8092 0x2ae1e0803e813f)))) (q (q (q (w 0x29a062c5ed0209 0x2ac2d640ef84fe 0x4462f981048157 0x1b1a08dc4990209) (w 0x190404c41258352 0x2660ea868d010a 0x76003802f0039 0x62a003c0070139)) (q (w 0x16ba017c09501fe 0x1a6c2da409d8206 0x28207fc2e50342 0x6ac0aa40a180a6) (w 0x4fe21885ac8273 0x50e0008591070e 0x2aa089c1a30225 0x2ae00685910862))) (q (q (w 0x1a4a07fc0ff04e1 0x16d205fc69d017e 0x2ae17281a10156 0x16420a5c1df0b69) (w 0x1f0420780010862 0xb940d085b50212 0x116a084c0ff0a9e 0x50c1d0840b083a)) (q (w 0x33c2c185af043a 0x10ec09083a701da 0x53417281a10b6a 0x153c0b284f100a6) (w 0x6842da81ab01fe 0x3a407f854f05ca 0x1f042d680ab0212 0xb940d085b50a9e)))))) (q (q (q (q (q (w 0x2ae2d6824d01fe 0xee400080990b21 0xb940d085b50156 0x16d407f854f035e) (w 0xb7a04cc2e50342 0x16c2a540ab8c62 0x42c086810e819f 0x13040e540e981be)) (q (w 0xcf4362872b01ff 0x2ba086c0d30213 0xf52087c4f1006a 0x1920a1c4850856) (w 0x164a024c049009e 0x71c04582850096 0xcec17c8215046e 0x4c401a837506e6))) (q (q (w 0x193406b80170856 0x3dc071805e8097 0x182c392822105c2 0x154068876b032a) (w 0x154427386310c92 0x1934025854b0a92 0x1c2025c0d70856 0x4840a380790066)) (q (w 0x153a029c0530172 0x5c029804b021e 0x542a384850286 0x161c08685948097) (w 0x151c02585af0aa6 0x1bc2a4404b802a 0x4342c940538a96 0xbe410a81c70b0a)))) (q (q (q (w 0x14c215854708ea 0x7f41634053890a 0x16442c1854f0b5a 0x31c242842b00a6) (w 0x161c037859480a7 0x12c06380530b5e 0x15b40dd404b802a 0x1214025805381ae)) (q (w 0xbe2025c4850496 0xcec23b87230546 0x12c00f80cd00d2 0x162a029c0530266) (w 0x151c0698109037e 0x1c1411c87aa80ab 0x34c39581dd009a 0x1542bf859b0356))) (q (q (w 0x13600b81310a8e 0x15642a5802b0a91 0xae00a8053009a 0x11c24f84250185) (w 0x73c2fe81270432 0xd404280a0808f 0x11c3828113018e 0x2d409882ed04d2)) (q (w 0x6ac36b8139002e 0x160c2a785b50872 0x5401585910b5e 0xae029854701ae) (w 0x167a01ac0e10a95 0xac12540478132 0xbc0a08120809b 0x2c41288065009e))))) (q (q (q (q (w 0x4a4064824d07aa 0x1fc027c017004e 0x9ea025c02b0096 0x163a029c0010636) (w 0x11c029857f0f22 0x6402580350196 0xae06b802b009a 0x172a025c21f04b5)) (q (w 0x12c3cc404d80f6 0x5d413b83150432 0x1dcc1638291084a 0x5421c81a9011a) (w 0x1a941a440538a8e 0x4f2029c02b00a6 0x14e01580530d4a 0x14c03086a50b01))) (q (q (w 0x45c02740538056 0x15412580f280ab 0x14c02a405f80a6 0xb0c15f800e80df) (w 0x4f436b828a80e3 0x14c030805f00de 0x14c02a858080bf 0xaa029c05f00c2)) (q (w 0x19fc05f402b8d4a 0x1562c7821d0872 0x1f04398840b0289 0x17e05f841f0846) (w 0x15fc06b80550b29 0x1e742a540558352 0x92c2cd81af00a6 0x14c2a5802b00aa)))) (q (q (q (w 0xed42c1402b839a 0x31c01e854e80a7 0x15c05480c70ade 0xaac1a5403d8056) (w 0x151c35e80ff00ab 0x1a9401e406f8d8a 0x1e61018558807b 0xf42a5801f0b21)) (q (w 0x34c037403d8d4a 0x1ee10180f280df 0x15b42a983af0069 0x244032403d807a) (w 0xac01380ef012a 0x67c0eb407f807a 0x15412d824b01e6 0x9342d087270d8a))) (q (q (w 0x1af42b285a50b46 0xd42cf803d0196 0x1a9403f81350002 0xf9c0fa80b2806b) (w 0x9342d0824b01e6 0xd601e80350002 0xf401a824d034d 0x15606c8170806b)) (q (w 0x18c222832b011d 0x29c013826680c7 0xd401e802b00ae 0x18408e402b839a) (w 0x46418e80aa806b 0xa41fa403d811a 0x216081802a80ff 0x212035c1fd00d5)))))))) (q (q (q (q (q (q (q (w 0x1bc2cf408b8236 0x22e0bc80150116 0x21404581190295 0x23e0ab82f48117) (w 0x23c04ac0bb0a99 0x286042808b02f2 0x734050808b00f1 0x1a9403cc08b0246)) (q (w 0x2143ca854c8117 0x1e401ac061006a 0x1e6c04240618116 0xd0403f40798352) (w 0xe2418e836f01fa 0x154203fc2b50a8e 0x5c098807f0c4e 0x153c15a839b082e))) (q (q (w 0xa42694017839a 0xdbc07e84050682 0x119c03f831d0822 0x153c15a85470736) (w 0x5440ad803d039a 0x2141e38061002e 0x15242a782e5002a 0x1843738079039a)) (q (w 0x1e40ab8122802f 0x86c1224017802e 0x5a014c2a90076 0x25200bc6a50406) (w 0x5c2cf85a500de 0x5c03d8085001a 0x21200bc017006a 0x23c2a7403584a6)))) (q (q (q (w 0x1a9400b8003006a 0xd400680fa802f 0x152a006c085002e 0x360068035039a) (w 0x154200bc1b50035 0x3c4036401b8006 0xee3a185f0806b 0x13c12380450151)) (q (w 0x1a201ec11705ba 0xb7412380a9018e 0xf601e82f50676 0x15c0b7803b05ed) (w 0xf6006803d0077 0xbd2022c09700c9 0x40c01e404f82be 0xf60e682f506c6))) (q (q (w 0x4fa030c0e50aa1 0xfe21685b5007e 0xf41e5800d01ce 0x13e17a8363009e) (w 0x162a034c1ab03ad 0x13c006842d0076 0xbd419d8716809f 0x1562027c04f00db)) (q (w 0x1b4006842d024a 0x74c0ce404f809e 0x1b4006804f085a 0x13e00680e7019a) (w 0xd8c027803f0019 0x39c01e83c705ea 0xc742ce403d801a 0x1d5401e8375007f))))) (q (q (q (q (w 0x5242bf404f856a 0x482027c03d009e 0x334027406d8202 0x542a3809a809f) (w 0x1e60ad80ea80df 0x30203dc0dd013d 0x6cc093407f8806 0x24c02440858346)) (q (w 0x1b6076806c8093 0x16fa022c0930089 0x54403e408b8862 0x10c42e0407d87ea) (w 0x24e1a885c6811f 0x17f204bc05b0a99 0x2f40c8407d80fa 0x10dc0d1817502b2))) (q (q (w 0x33c2cd409f8886 0x25e04b85a88143 0x4a055c42d0141 0x13442fe40b18476) (w 0x7bc0e8840100fe 0xc0203fc1130952 0x1a6405b835b02ea 0x9a416a8443086e)) (q (w 0x110c33085e1004a 0xa403b8428804b 0x2140bf808903e2 0x21c03f80250346) (w 0xbb42218661086e 0x13c2d1402580d6 0xf42d440298b5e 0xf42a6406b8ba6)))) (q (q (q (w 0xf42db40778ab6 0x25c2cf407f8b3e 0x21e0508590810b 0x21401e805b0b6d) (w 0x1672044c07700d6 0xa1c1b940a1801a 0x4742a640b38686 0x2de21685a8816b)) (q (w 0x168a05cc5470255 0x1cf405440bb8206 0x15b42a980df023e 0x27604e80bb0206) (w 0x4b205dc27509ed 0x12405440bd82ca 0x31c30d4049814a 0x1ec05e84f2814b))) (q (q (w 0x40c04c82e50126 0x3a42a940bd813a 0x264081813d017a 0x154204cc09d05ca) (w 0x154c2a484070862 0x1e3404c40bd8206 0x2cc02540998356 0x1c143d1822f0c6a)) (q (w 0xebc2a3834701a6 0x2f404c842d009a 0x1360d5805e8097 0x1ec02480a509d5) (w 0x11c06b81ab009a 0x40c05e80990096 0x1361a380a28097 0x134023807b0175)))))) (q (q (q (q (q (w 0x7b404985590b16 0x12e21681030096 0x1a3423080f700c5 0xf9c1c284fd01ea) (w 0x156411f8107036a 0xb4c08185530aaa 0x12c218823b085a 0x12406380688097)) (q (w 0x13da02fc04b009b 0x7c023807b015e 0x12c02f8049018e 0x1dbc023404b885a) (w 0xa3202fc04b01d2 0x3a4024806381b6 0x12e216804b00be 0x1ec02480a509dd))) (q (q (w 0x12c0d581bf0b3e 0x126025854d016e 0x12c02481cd0b55 0x17e1a281368093) (w 0x124233871b0d3d 0x15340f481030b46 0x1842026c04b009a 0x1342b680850e36)) (q (w 0x124233804b0b46 0x63c2e440498206 0x40c024802b0b3a 0x42026c69b0097) (w 0x12402680f30ada 0x82c02f80868023 0x440e9804d0126 0x4608180490096)))) (q (q (q (w 0x7bc04f86370951 0x6ac221854703ae 0x10c22e83250b4a 0x16ac221858f0356) (w 0x4409a80490056 0x16ac2d1869f0206 0x4408180490056 0x11c0ae85aa8087)) (q (w 0x163c0158043016a 0x10e08180110092 0xac2d5871b03fd 0x15b404281030b46) (w 0xebc02180490022 0x4608180110b46 0xae1a685070b29 0xd3400f84890a95))) (q (q (w 0x15c05480c70076 0x19c04e40438022 0x10e00882e50086 0x44081802705b9) (w 0x44081873c8093 0x10e02180488097 0x35403f807b09f1 0x1dc0d481d70f1a)) (q (w 0x4401e82e50086 0x40c00f826e8087 0x69a00fc1330086 0x4ec0398255041a) (w 0x97c1d3810300ae 0x15b412c40498022 0x10c081801f0092 0x12240338594803f))))) (q (q (q (q (w 0x4401d80cd069a 0x1c16e40438206 0x10c024c04f000f 0x272021c0110206) (w 0x1ec4172804305e2 0x10e0088103007a 0x37c05480570095 0x65427c404b803e)) (q (w 0xec103804d807e 0x12c02185b7003e 0x16dc0248011007a 0xf4081804b0086) (w 0x2b4036403b8022 0x40c02b81a709d2 0x14a00fc03b003e 0x7c0038029009e))) (q (q (w 0xec00882e50206 0x1e142ac40078096 0x152a008c06f085a 0x4cc008806f0da6) (w 0x10b438b806a8023 0x16dc17282f50676 0xfc0d6401f807a 0x34c0d4801f0b3a)) (q (w 0x4403b803d0b6e 0x142a9401185ca 0x17b4002c2150676 0x152c2188060803f) (w 0x15b400381b50406 0xdf400f82f68053 0x156c2f180730016 0x1564008825f007a)))) (q (q (q (w 0x722005c56d0052 0x1c005854904c6 0xa42ac80ab011a 0xbd2005c56d0022) (w 0x156c2f682f7000a 0x1522002c56d007a 0x139c00380050312 0x15b4008800b01ba)) (q (w 0x2e0628006800b 0x1600283c7000d 0x16ba005c01d0015 0x1ec400582f10056) (w 0x37c08f4011807a 0x1342db401f800a 0x14103803d0022 0xf1c2f6801f0016))) (q (q (w 0x8c053400b800e 0x61c1d8804501f2 0x4617a801d0e42 0x2c01e836b009e) (w 0x98c21585ac803b 0x16d40088087011a 0x74005803d0b06 0x7e003800503a6)) (q (w 0x914237840d0229 0xbdc17a82150676 0x16c054858b006e 0x74044801f01be) (w 0x2c0e982e5000e 0x17d4012401f800a 0x442db85830b22 0x2c01e80070a8e))))))) (q (q (q (q (q (w 0x4600e801f002a 0xcc007805d00e9 0x414274823302d6 0x1a0c02c807105ee) (w 0x37c12f80210152 0x1400580070022 0x5a002c007078e 0x90c04a400b8a8e)) (q (w 0x142d48007008e 0x3c3ca8096801f 0x1682007c005000e 0x1400386b50862) (w 0x163a008c00f036a 0x3c0da80110f72 0x1042df400f800a 0x4600386a909ee))) (q (q (w 0x2a43c9805100c9 0x5d42b840178216 0xd43488257084a 0x158c045814f01e2) (w 0x1540d480d90072 0x1c21d80010a8e 0x5a00ec00f085a 0x10b42ac858b00c6)) (q (w 0x760028047003a 0x111404183470059 0xc432283ed083a 0x2430b800b0db2) (w 0x10ec00e81b50646 0x14023842d000e 0x10c40084009801e 0x1438480468017)))) (q (q (q (w 0x11c00783470012 0x192c0034005800a 0x156406f80168013 0x10b4045858b0012) (w 0x5c0094009800a 0x41c0e680df011e 0x240da80e50ada 0x14003800f0002)) (q (w 0x42c1b0800a8013 0x15b42ac80df0152 0x160048005085a 0x2600780b10011) (w 0x10c42a881cd0b81 0x6d4072856d0012 0x1f2002c007000a 0xc44066817700f2))) (q (q (w 0x151c0ac850b0642 0x167404383450b2e 0x4003843b001a 0xe24002856d001e) (w 0x164c07880808013 0x151c04383450012 0x342ce80070876 0x142b6800f0002)) (q (w 0x3434d859c8013 0x240078001000a 0x39c002c007078e 0x26002824c800f) (w 0xa005c0050031 0x140c54003800a 0x460028090801f 0x6f2009c0050495))))) (q (q (q (q (w 0x140e24017800a 0x7600282508033 0x83a00fc00504d5 0x140644021800a) (w 0x96002802e8047 0x16aa002c0050035 0x26c2c8401b801a 0x5400385610a96)) (q (w 0xae369854e8053 0x3c0cb8023025d 0x940328011003a 0x463738110801f) (w 0x132c00ec0130015 0xc014802b0196 0x9634180648047 0xc01386a3001d))) (q (q (w 0x178410481d6801f 0x2c0d780230d32 0x74c23380130906 0x7405c8009000a) (w 0x340074005802a 0x1c050400f800e 0xcec19c4013800a 0x4600780130022)) (q (w 0xfc00580170031 0x1fc008857d0e3a 0xf04000801b0ab6 0x1400380130b82) (w 0x92000c009001e 0x13e406e8021003e 0x42ad80cb0ef6 0x1c006800f000a)))) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h15 h28 h44 h56 h60 h64 h75 h76 h78 h91 h92 h108 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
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
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have u81 := (R u85 (R u83 (R u65 Z868 65) 83) 85)
  have u19 := (R u83 Z936 83)
  have u87 := (R u95 (R u85 (R u83 Z1166 83) 85) 95)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1728,(R u56 Z2814 56),(R u1 Z3 1)⟩,⟨(R Z429 u137 137),(R u101 Z1934 101),(R (R Z3311 u120 120) u124 124),(R Z429 u137 137)⟩,⟨Z922,(R u37 Z2287 37),Z3990,Z922⟩,⟨Z1305,(R Z2486 u108 108),Z4104,Z1305⟩⟩,⟨⟨(R u65 Z63 65),Z1775,(R u57 Z2925 57),(R u65 Z63 65)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u101 Z1995 101),Z3495,(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨(R Z1041 u92 92),(R u14 Z2344 14),Z4026,(R Z1041 u92 92)⟩,⟨(R u14 Z1506 14),(R (R Z2618 u19 19) u179 179),Z4125,(R u14 Z1506 14)⟩⟩,⟨⟨Z160,(R (R Z1839 u44 44) u164 164),(R u57 Z3013 57),Z160⟩,⟨(R u15 Z735 15),Z2048,Z3663,(R u15 Z735 15)⟩,⟨(R u85 Z1104 85),(R u15 Z2386 15),Z4045,(R u85 Z1104 85)⟩,⟨Z1539,(R u60 Z2662 60),Z4147,Z1539⟩⟩,⟨⟨(R u15 Z317 15),(R u101 Z1891 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z317 15)⟩,⟨Z823,Z2161,Z3872,Z823⟩,⟨(R u56 Z1200 56),Z2413,Z4081,(R u56 Z1200 56)⟩,⟨(R u95 Z1635 95),(R u37 (R u21 Z2720 21) 37),(R u95 Z1635 95),(R u95 Z1635 95)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1735,(R u56 Z2862 56),(R u65 Z21 65)⟩,⟨Z469,(R u37 Z1960 37),Z3318,Z469⟩,⟨(R u91 (R u83 Z971 83) 91),(R u101 Z2317 101),Z4003,(R u91 (R u83 Z971 83) 91)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2541,Z4109,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z92 1),Z1788,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u1 Z92 1)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u56 Z2017 56),Z3525,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R u85 Z1062 85),(R u14 Z2348 14),Z4032,(R u85 Z1062 85)⟩,⟨(R u14 Z1512 14),(R u56 Z2648 56),Z4131,(R u14 Z1512 14)⟩⟩,⟨⟨(R u76 Z175 76),Z1851,(R u57 Z3117 57),(R u76 Z175 76)⟩,⟨(R u15 (R u14 Z779 14) 15),(R Z2060 u120 120),Z3670,(R u15 (R u14 Z779 14) 15)⟩,⟨(R u21 Z1133 21),Z2390,Z4067,(R u21 Z1133 21)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R u56 Z2666 56),Z4153,(R u95 (R u91 Z1580 91) 95)⟩⟩,⟨⟨(R Z377 u136 136),(R u101 Z1896 101),(R (R Z3232 u64 64) u191 191),(R Z377 u136 136)⟩,⟨Z883,(R (R Z2192 u44 44) u171 171),Z3905,Z883⟩,⟨Z1220,(R Z2432 u79 79),Z4085,Z1220⟩,⟨Z1659,(R u56 Z2765 56),Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1761,(R (R (R u56 Z2880 56) u64 64) u184 184),(R u65 Z32 65)⟩,⟨(R u76 Z488 76),(R u37 Z1971 37),Z3323,(R u76 Z488 76)⟩,⟨(R (R (R Z1011 u19 19) u28 28) u148 148),(R u14 Z2333 14),Z4017,(R (R (R Z1011 u19 19) u28 28) u148 148)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R Z2562 u58 58) u178 178),Z4115,(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z118 65),Z1800,(R u122 (R u121 Z2980 121) 122),(R u65 Z118 65)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u56 Z2025 56),Z3632,(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨Z1076,Z2366,Z4037,Z1076⟩,⟨(R u14 Z1517 14),(R u56 Z2653 56),Z4135,(R u14 Z1517 14)⟩⟩,⟨⟨(R u76 Z182 76),(R Z1868 u108 108),Z3158,(R u76 Z182 76)⟩,⟨(R u15 Z786 15),(R u57 Z2080 57),Z3816,(R u15 Z786 15)⟩,⟨(R u56 Z1189 56),(R u15 Z2395 15),Z4071,(R u56 Z1189 56)⟩,⟨(R u95 (R (R Z1603 u79 79) u87 87) 95),Z2683,Z4161,(R u95 (R (R Z1603 u79 79) u87 87) 95)⟩⟩,⟨⟨Z400,(R u37 Z1906 37),(R (R (R Z3236 u31 31) u64 64) u191 191),Z400⟩,⟨Z898,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3909,Z898⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4090,(R (R Z1231 u87 87) u120 120)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u56 Z2769 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1771,(R u57 Z2919 57),(R u1 Z43 1)⟩,⟨(R u76 Z501 76),(R u101 Z1985 101),Z3351,(R u76 Z501 76)⟩,⟨(R u83 Z1016 83),Z2340,Z4022,(R u83 Z1016 83)⟩,⟨Z1500,(R Z2590 u113 113),Z4119,Z1500⟩⟩,⟨⟨Z148,Z1817,(R u60 (R u57 Z3001 57) 60),Z148⟩,⟨(R u14 Z684 14),(R u56 Z2030 56),Z3644,(R u14 Z684 14)⟩,⟨(R u21 Z1081 21),(R Z2381 u78 78),Z4041,(R u21 Z1081 21)⟩,⟨Z1527,(R u60 (R u56 Z2658 56) 60),Z4141,Z1527⟩⟩,⟨⟨Z190,(R u37 Z1879 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z190⟩,⟨(R u14 Z793 14),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3866,(R u14 Z793 14)⟩,⟨Z1193,(R u15 Z2401 15),Z4077,Z1193⟩,⟨(R (R (R Z1630 u31 31) u64 64) u160 160),Z2700,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z1630 u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z405,(R u37 Z1911 37),Z3293,Z405⟩,⟨Z904,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3917,Z904⟩,⟨(R Z1256 u27 27),Z2476,Z4100,(R Z1256 u27 27)⟩,⟨Z1723,Z2806,Z1723,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1729,(R u56 Z2815 56),(R u1 Z9 1)⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u101 Z1936 101),(R (R Z3312 u120 120) u124 124),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨Z923,(R u37 Z2290 37),Z3993,Z923⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2487 u108 108),Z4105,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z65 65),Z1782,(R u57 Z2926 57),(R u65 Z65 65)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u101 Z1996 101),Z3496,(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨(R u21 Z1046 21),(R u14 Z2345 14),Z4027,(R u21 Z1046 21)⟩,⟨Z1507,(R (R Z2619 u19 19) u179 179),Z4126,Z1507⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1842 u44 44) u164 164),(R u57 Z3106 57),(R Z163 u12 12)⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z2052,Z3665,(R (R (R u15 Z745 15) u31 31) u143 143)⟩,⟨(R u85 Z1105 85),Z2387,Z4048,(R u85 Z1105 85)⟩,⟨Z1541,Z2663,Z4148,Z1541⟩⟩,⟨⟨Z333,(R u101 Z1892 101),(R u122 Z3203 122),Z333⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2165 u105 105) u108 108),Z3900,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u56 Z1201 56),Z2414,Z4082,(R u56 Z1201 56)⟩,⟨(R u95 Z1640 95),(R u101 (R u85 Z2736 85) 101),(R u95 Z1640 95),(R u95 Z1640 95)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1749,(R u56 Z2863 56),(R u65 Z23 65)⟩,⟨(R u14 Z477 14),(R u37 Z1961 37),Z3319,(R u14 Z477 14)⟩,⟨(R u91 (R u83 Z982 83) 91),Z2329,Z4006,(R u91 (R u83 Z982 83) 91)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2547,Z4112,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z101 1),Z1791,(R u122 (R u121 Z2977 121) 122),(R u1 Z101 1)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u56 Z2019 56),Z3559,(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u85 Z1064 85),(R u14 Z2349 14),Z4033,(R u85 Z1064 85)⟩,⟨Z1513,(R u60 Z2649 60),Z4132,Z1513⟩⟩,⟨⟨(R u76 Z176 76),(R Z1865 u108 108),(R u57 Z3118 57),(R u76 Z176 76)⟩,⟨(R u15 (R u14 Z780 14) 15),(R u57 Z2067 57),Z3756,(R u15 (R u14 Z780 14) 15)⟩,⟨(R u21 Z1145 21),(R u15 Z2391 15),Z4068,(R u21 Z1145 21)⟩,⟨(R u95 Z1583 95),(R u60 Z2667 60),Z4158,(R u95 Z1583 95)⟩⟩,⟨⟨(R Z378 u136 136),(R u101 Z1898 101),(R (R (R Z3233 u31 31) u64 64) u191 191),(R Z378 u136 136)⟩,⟨Z894,(R (R Z2193 u44 44) u171 171),Z3906,Z894⟩,⟨Z1222,Z2435,Z4086,Z1222⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u56 Z2766 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1763,(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u76 Z489 76),(R u37 Z1972 37),Z3325,(R u76 Z489 76)⟩,⟨(R (R (R Z1013 u19 19) u28 28) u148 148),Z2335,Z4019,(R (R (R Z1013 u19 19) u28 28) u148 148)⟩,⟨(R u95 (R u85 Z1475 85) 95),(R (R Z2563 u58 58) u178 178),Z4116,(R u95 (R u85 Z1475 85) 95)⟩⟩,⟨⟨(R u83 (R u65 Z126 65) 83),Z1808,(R u122 (R u121 Z2981 121) 122),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u14 Z677 14),(R u56 Z2027 56),Z3635,(R u14 Z677 14)⟩,⟨(R u21 Z1077 21),Z2367,Z4038,(R u21 Z1077 21)⟩,⟨Z1518,(R u56 Z2654 56),Z4136,Z1518⟩⟩,⟨⟨(R u76 Z184 76),(R Z1869 u108 108),Z3167,(R u76 Z184 76)⟩,⟨(R u15 Z787 15),Z2117,Z3820,(R u15 Z787 15)⟩,⟨Z1190,(R u15 Z2398 15),Z4072,Z1190⟩,⟨Z1606,Z2689,Z4167,Z1606⟩⟩,⟨⟨Z401,(R u37 Z1907 37),(R (R Z3237 u31 31) u191 191),Z401⟩,⟨Z899,(R (R (R Z2218 u75 75) u105 105) u108 108),Z3911,Z899⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4092,(R (R Z1232 u87 87) u120 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2770,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1772,(R u57 Z2921 57),(R u1 Z44 1)⟩,⟨(R Z510 u78 78),(R u101 Z1986 101),Z3352,(R Z510 u78 78)⟩,⟨(R u83 Z1018 83),Z2341,Z4023,(R u83 Z1018 83)⟩,⟨Z1501,Z2594,Z4122,Z1501⟩⟩,⟨⟨Z151,Z1818,(R u60 (R u57 Z3002 57) 60),Z151⟩,⟨(R (R u14 Z695 14) u142 142),(R u56 Z2031 56),Z3645,(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1082 21),Z2382,Z4042,(R u21 Z1082 21)⟩,⟨Z1530,(R u56 Z2659 56),Z4142,Z1530⟩⟩,⟨⟨(R u14 Z262 14),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 Z262 14)⟩,⟨(R u76 Z820 76),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3868,(R u76 Z820 76)⟩,⟨(R u56 Z1195 56),(R u15 Z2402 15),Z4078,(R u56 Z1195 56)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z406,(R u37 Z1913 37),Z3294,Z406⟩,⟨Z906,Z2276,Z3981,Z906⟩,⟨Z1288,(R Z2482 u108 108),Z4101,Z1288⟩,⟨Z1724,(R u56 Z2811 56),Z1724,Z1724⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1732,Z2832,(R (R u1 Z18 1) u5 5)⟩,⟨Z459,Z1958,(R (R Z3316 u120 120) u124 124),Z459⟩,⟨(R Z932 u81 81),(R Z2299 u173 173),Z3995,(R Z932 u81 81)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z4106,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z70 65),Z1784,(R u57 Z2927 57),(R u65 Z70 65)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z2011,Z3521,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R u21 Z1057 21),Z2346,Z4028,(R u21 Z1057 21)⟩,⟨(R u14 Z1510 14),(R (R Z2641 u113 113) u123 123),Z4127,(R u14 Z1510 14)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z1843 u44 44) u164 164),(R u57 Z3111 57),(R Z165 u12 12)⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z2055,Z3666,(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨(R u85 Z1106 85),Z2388,Z4049,(R u85 Z1106 85)⟩,⟨Z1544,(R u60 (R u56 Z2664 56) 60),Z4149,Z1544⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R u101 Z1894 101),(R Z3208 u125 125),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2170,Z3901,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u56 Z1202 56),Z2416,Z4083,(R u56 Z1202 56)⟩,⟨(R u95 Z1641 95),(R u101 (R u85 Z2742 85) 101),(R u95 Z1641 95),(R u95 Z1641 95)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1750,(R u56 Z2869 56),(R u65 Z25 65)⟩,⟨(R u14 Z478 14),(R u37 Z1969 37),Z3321,(R u14 Z478 14)⟩,⟨(R (R u83 (R Z985 u81 81) 83) u87 87),Z2330,Z4013,(R (R u83 (R Z985 u81 81) 83) u87 87)⟩,⟨(R u21 Z1456 21),Z2551,Z4113,(R u21 Z1456 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1796,(R u122 (R u121 Z2978 121) 122),(R u1 Z103 1)⟩,⟨(R u15 (R u14 Z619 14) 15),Z2022,Z3560,(R u15 (R u14 Z619 14) 15)⟩,⟨(R u85 Z1073 85),Z2356,Z4035,(R u85 Z1073 85)⟩,⟨Z1515,Z2650,Z4133,Z1515⟩⟩,⟨⟨(R u76 Z178 76),(R Z1866 u108 108),(R u57 Z3124 57),(R u76 Z178 76)⟩,⟨(R u15 (R u14 Z781 14) 15),(R u57 Z2070 57),Z3769,(R u15 (R u14 Z781 14) 15)⟩,⟨Z1182,(R u15 Z2392 15),Z4069,Z1182⟩,⟨(R u95 (R u91 Z1586 91) 95),Z2676,Z4159,(R u95 (R u91 Z1586 91) 95)⟩⟩,⟨⟨(R Z379 u136 136),(R u101 Z1901 101),(R (R (R Z3234 u31 31) u64 64) u191 191),(R Z379 u136 136)⟩,⟨Z896,(R (R Z2194 u44 44) u171 171),Z3907,Z896⟩,⟨Z1225,Z2437,Z4087,Z1225⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u56 Z2767 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1765,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u1 Z37 1)⟩,⟨(R u76 Z499 76),(R u37 Z1974 37),Z3327,(R u76 Z499 76)⟩,⟨(R (R (R Z1014 u19 19) u28 28) u148 148),(R u14 Z2336 14),Z4020,(R (R (R Z1014 u19 19) u28 28) u148 148)⟩,⟨(R u85 Z1481 85),(R (R Z2565 u58 58) u178 178),Z4117,(R u85 Z1481 85)⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),Z1811,(R u122 (R u121 Z2982 121) 122),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u14 Z678 14),(R u56 Z2028 56),Z3639,(R u14 Z678 14)⟩,⟨(R u21 Z1078 21),Z2369,Z4039,(R u21 Z1078 21)⟩,⟨(R u14 Z1519 14),(R u60 Z2655 60),Z4139,(R u14 Z1519 14)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1870 u108 108),Z3168,(R u76 Z185 76)⟩,⟨(R u14 Z791 14),Z2124,Z3823,(R u14 Z791 14)⟩,⟨(R u56 Z1191 56),Z2399,Z4073,(R u56 Z1191 56)⟩,⟨(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R Z2694 u120 120) u124 124),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z403,(R u37 Z1908 37),(R u95 Z3247 95),Z403⟩,⟨Z901,(R (R (R (R Z2219 u75 75) u105 105) u108 108) u123 123),Z3913,Z901⟩,⟨(R u57 Z1242 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4094,(R u57 Z1242 57)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2778,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1773,(R u57 Z2923 57),(R u1 Z45 1)⟩,⟨(R u15 Z525 15),(R u101 Z1987 101),Z3488,(R u15 Z525 15)⟩,⟨(R u83 Z1021 83),(R u14 Z2342 14),Z4024,(R u83 Z1021 83)⟩,⟨(R u14 Z1503 14),(R Z2615 u179 179),Z4123,(R u14 Z1503 14)⟩⟩,⟨⟨Z154,Z1819,(R u57 Z3010 57),Z154⟩,⟨(R u15 Z728 15),Z2042,Z3651,(R u15 Z728 15)⟩,⟨(R u21 Z1085 21),Z2383,Z4043,(R u21 Z1085 21)⟩,⟨Z1533,(R u56 Z2660 56),Z4143,Z1533⟩⟩,⟨⟨Z289,(R u101 Z1889 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z289⟩,⟨(R u76 Z821 76),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3870,(R u76 Z821 76)⟩,⟨(R u56 Z1197 56),Z2409,Z4079,(R u56 Z1197 56)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1932 101),Z3300,(R u1 Z408 1)⟩,⟨Z908,(R u37 Z2278 37),Z3983,Z908⟩,⟨Z1293,(R Z2483 u108 108),Z4102,Z1293⟩,⟨Z1726,(R u56 Z2812 56),Z1726,Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1734,(R (R Z2855 u87 87) u120 120),(R u65 Z19 65)⟩,⟨(R u14 Z466 14),(R u37 Z1959 37),Z3317,(R u14 Z466 14)⟩,⟨(R u91 (R u83 Z970 83) 91),(R u101 Z2304 101),Z4001,(R u91 (R u83 Z970 83) 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2511,Z4107,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z90 1),Z1785,(R u57 Z2928 57),(R u1 Z90 1)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z2016,Z3524,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u14 Z2347 14),Z4029,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1511,Z2647,Z4128,Z1511⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1844 u44 44) u164 164),(R u57 Z3112 57),(R u76 Z172 76)⟩,⟨Z777,(R Z2058 u120 120),Z3668,Z777⟩,⟨(R u85 Z1108 85),(R u15 Z2389 15),Z4065,(R u85 Z1108 85)⟩,⟨(R Z1550 u78 78),(R u60 (R u56 Z2665 56) 60),Z4152,(R Z1550 u78 78)⟩⟩,⟨⟨Z353,(R u101 Z1895 101),Z3211,Z353⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2191 u44 44) u171 171),Z3903,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1219,Z2420,Z4084,Z1219⟩,⟨(R Z1658 u92 92),(R u56 Z2764 56),(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1753,(R u56 Z2872 56),(R u65 Z27 65)⟩,⟨Z479,(R u37 Z1970 37),Z3322,Z479⟩,⟨Z989,Z2332,Z4015,Z989⟩,⟨(R u21 Z1464 21),Z2560,Z4114,(R u21 Z1464 21)⟩⟩,⟨⟨(R u83 (R u65 Z117 65) 83),Z1799,(R u122 (R u121 Z2979 121) 122),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u15 (R u14 Z622 14) 15),(R u56 Z2023 56),Z3613,(R u15 (R u14 Z622 14) 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87),Z2358,Z4036,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87)⟩,⟨(R u14 Z1516 14),(R u60 (R u56 Z2652 56) 60),Z4134,(R u14 Z1516 14)⟩⟩,⟨⟨(R u76 Z181 76),Z1867,Z3129,(R u76 Z181 76)⟩,⟨(R u15 Z785 15),(R u57 Z2074 57),Z3773,(R u15 Z785 15)⟩,⟨Z1187,Z2394,Z4070,Z1187⟩,⟨(R u95 (R u91 Z1592 91) 95),Z2677,Z4160,(R u95 (R u91 Z1592 91) 95)⟩⟩,⟨⟨Z398,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3235 u31 31) u64 64) u191 191),Z398⟩,⟨Z897,(R (R Z2195 u44 44) u171 171),Z3908,Z897⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4088,(R (R Z1230 u87 87) u120 120)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u56 Z2768 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1770,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u1 Z39 1)⟩,⟨(R u76 Z500 76),(R Z1983 u167 167),Z3328,(R u76 Z500 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u14 Z2339 14),Z4021,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u95 (R u85 Z1487 85) 95),(R (R Z2567 u58 58) u178 178),Z4118,(R u95 (R u85 Z1487 85) 95)⟩⟩,⟨⟨Z141,Z1814,(R u60 (R u57 Z3000 57) 60),Z141⟩,⟨(R u14 Z683 14),Z2029,Z3641,(R u14 Z683 14)⟩,⟨(R u21 Z1080 21),(R Z2378 u78 78),Z4040,(R u21 Z1080 21)⟩,⟨(R u14 Z1520 14),(R u60 Z2656 60),Z4140,(R u14 Z1520 14)⟩⟩,⟨⟨(R u76 Z187 76),(R u37 Z1873 37),Z3178,(R u76 Z187 76)⟩,⟨(R u14 Z792 14),Z2135,Z3854,(R u14 Z792 14)⟩,⟨(R u56 Z1192 56),(R u15 Z2400 15),Z4074,(R u56 Z1192 56)⟩,⟨(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R Z2695 u120 120) u124 124),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z404,(R u37 Z1910 37),(R (R Z3258 u123 123) u125 125),Z404⟩,⟨Z903,(R (R (R (R Z2220 u75 75) u105 105) u108 108) u123 123),Z3916,Z903⟩,⟨(R u57 Z1245 57),Z2470,Z4099,(R u57 Z1245 57)⟩,⟨Z1712,Z2799,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1774,(R u57 Z2924 57),(R u65 Z62 65)⟩,⟨(R u15 Z530 15),(R u101 Z1988 101),Z3491,(R u15 Z530 15)⟩,⟨(R u83 Z1022 83),Z2343,Z4025,(R u83 Z1022 83)⟩,⟨Z1504,(R (R Z2616 u19 19) u179 179),Z4124,Z1504⟩⟩,⟨⟨Z157,Z1822,(R u57 Z3011 57),Z157⟩,⟨(R u15 Z731 15),Z2046,Z3661,(R u15 Z731 15)⟩,⟨(R u85 Z1103 85),Z2385,Z4044,(R u85 Z1103 85)⟩,⟨Z1537,(R u60 Z2661 60),Z4146,Z1537⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 Z1890 101),(R (R Z3183 u58 58) u190 190),(R (R Z298 u69 69) u78 78)⟩,⟨(R u76 Z822 76),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3871,(R u76 Z822 76)⟩,⟨Z1199,Z2411,Z4080,Z1199⟩,⟨(R u95 Z1634 95),(R u37 (R u21 Z2719 21) 37),(R u95 Z1634 95),(R u95 Z1634 95)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1933 101),Z3306,(R u1 Z420 1)⟩,⟨Z920,(R u37 Z2284 37),Z3987,Z920⟩,⟨Z1294,(R Z2484 u108 108),Z4103,Z1294⟩,⟨Z1727,(R u56 Z2813 56),Z1727,Z1727⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
