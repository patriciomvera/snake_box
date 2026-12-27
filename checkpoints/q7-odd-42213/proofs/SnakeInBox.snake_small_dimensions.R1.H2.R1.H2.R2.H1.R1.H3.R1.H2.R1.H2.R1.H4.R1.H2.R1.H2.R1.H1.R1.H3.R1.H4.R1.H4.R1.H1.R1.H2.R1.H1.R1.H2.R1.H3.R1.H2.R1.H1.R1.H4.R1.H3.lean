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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 846776247694688404) (lf 68725987057741) (lf 9445872513900345131196)) (node (lf 3556941829) (lf 292768064666468384) (lf 1876069) (lf 3178833)) (node (lf 99517413531813) (lf 468418346611163204) (lf 909419) (lf 123156577386536)) (node (lf 12685025453) (lf 5436448841) (lf 2023635) (lf 15772319828))) (node (node (lf 11074084997) (lf 9224227824150620029082) (lf 1135030266232520908) (lf 9408965512754617893054)) (node (lf 1523867) (lf 1597507) (lf 1892455) (lf 92368640737296)) (node (lf 10847144907794593103878) (lf 1695939) (lf 110016824868412175078228012) (lf 12080472116)) (node (lf 12819243183) (lf 1728595) (lf 8389566517) (lf 126459138850916))) (node (node (lf 9740205138888510980100) (lf 8389107765) (lf 69825364418639) (lf 3178761)) (node (lf 794657) (lf 55531042021381) (lf 9076870068535266164902) (lf 12080930868)) (node (lf 128104984289447) (lf 15906513101) (lf 140203773255855) (lf 13422362691)) (node (lf 3288703017) (lf 1098999269653364932) (lf 17114783975) (lf 3288703017))) (node (node (lf 13825851535) (lf 69823350956079) (lf 141302345490641) (lf 3277107)) (node (lf 811043) (lf 47834058006599) (lf 7047258153) (lf 15435874339)) (node (lf 1532077) (lf 7449731087) (lf 974931) (lf 17046683715)) (node (lf 864788446912544912) (lf 4501428942933745877018) (lf 68727732019293) (lf 864788446912544912)))) (node (node (node (lf 1335429) (lf 9002857884217955877012) (lf 6241820749) (lf 9445872510601273245884)) (node (lf 12147925125) (lf 106115691323553) (lf 4280131071041755430948) (lf 3342691)) (node (lf 125906229469349) (lf 128106595147973) (lf 1958123) (lf 15771959336)) (node (lf 15906218149) (lf 5436416017) (lf 2056371) (lf 15301640278))) (node (node (lf 11074183301) (lf 68723839311931) (lf 53332690034775) (lf 141304224555201)) (node (lf 6241394709) (lf 811075) (lf 4353900032388126785574) (lf 109960827043856)) (node (lf 15503581351) (lf 1925339) (lf 1067481769849749676) (lf 12885450816)) (node (lf 16040452263) (lf 5839151123) (lf 16980549861) (lf 139653278580836))) (node (node (lf 110512261111941) (lf 139100906021045) (lf 140202833862875) (lf 3309861)) (node (lf 4362346513) (lf 117111747322053) (lf 7047274597) (lf 1335363)) (node (lf 1044931881915957412) (lf 15906611405) (lf 7449976881) (lf 704579)) (node (lf 4362477609) (lf 9003002017000365523092) (lf 8523849851) (lf 4362477609))) (node (node (lf 6493974569610265067656) (lf 12953575611) (lf 141302345474209) (lf 3227973)) (node (lf 1859747) (lf 56630687948871) (lf 7047028777) (lf 1925283)) (node (lf 1925295) (lf 16040730831) (lf 1007667) (lf 123158724870216)) (node (lf 11289668610479358230546) (lf 14698569883) (lf 563017031416119388) (lf 11289668610479358230546)))) (node (node (node (lf 1409359877) (lf 1531963) (lf 139103322218715) (lf 572024230804963390)) (node (lf 116560313360516) (lf 141300197728433) (lf 128108474179749) (lf 3342703)) (node (lf 125906229436549) (lf 1044949476249731208) (lf 8389501029) (lf 12080144436)) (node (lf 1433647) (lf 114912858284177) (lf 9224480056518695862450) (lf 16912449622))) (node (node (lf 2617319431) (lf 35738221977645) (lf 69825498701911) (lf 141304157438144)) (node (lf 414364153214566412) (lf 1859779) (lf 131407277777063) (lf 125353990062096)) (node (lf 26940786663433) (lf 6241787981) (lf 7449927759) (lf 12885606464)) (node (lf 35737416622121) (lf 51132995624981) (lf 16443547829) (lf 139653412798566))) (node (node (lf 3020038157) (lf 139100905971885) (lf 1843297) (lf 3309863)) (node (lf 15100813457) (lf 125907571875973) (lf 7047274569) (lf 14227767331)) (node (lf 385069) (lf 1695823) (lf 60480388137008) (lf 15301640259)) (node (lf 106114751783081) (lf 51682885648454) (lf 8523833403) (lf 106114751783081))) (node (node (lf 7674638256168252850312) (lf 140200686117039) (lf 9445746397716005126304) (lf 3227975)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 128108608430249) (lf 17046986878)) (node (lf 1417261) (lf 16040845519) (lf 4501537042519412064306) (lf 15772221512)) (node (lf 1482805) (lf 68725987057755) (lf 4612235521360850026556) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 3959840795) (lf 139103322218701) (lf 9445881521099734106302)) (node (lf 10738630792) (lf 1153027620231151776) (lf 8707908163813707907236) (lf 3277179)) (node (lf 1368103) (lf 1695949) (lf 8389500973) (lf 12080300084)) (node (lf 4228243495) (lf 123709085524113) (lf 958549) (lf 15033262176))) (node (node (lf 1122313) (lf 68723839311917) (lf 8523620447) (lf 3252619)) (node (lf 34087008157710) (lf 55531042054213) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 468400752277356552) (lf 7315497029) (lf 110621361574202983892762670) (lf 12885778496)) (node (lf 4362477615) (lf 522464291522641940) (lf 974935) (lf 17047576702))) (node (node (lf 112161729937549) (lf 1564735) (lf 53332622934048) (lf 3309867)) (node (lf 1335331) (lf 7822338331541218279556) (lf 860261) (lf 15033172003)) (node (lf 876603) (lf 6375989319) (lf 958563) (lf 1925187)) (node (lf 106114751766673) (lf 1794139) (lf 16980598971) (lf 106114751766673))) (node (node (lf 1220629) (lf 35738356260897) (lf 6913040483) (lf 3244363)) (node (lf 55528894275589) (lf 1646665) (lf 128108541313192) (lf 13087604776)) (node (lf 7315234853) (lf 53331750412361) (lf 2007251) (lf 123159530176596)) (node (lf 522450545680990244) (lf 8389369947) (lf 141304224522429) (lf 522450545680990244))))) (node (node (node (node (lf 155653) (lf 1098981675319574692) (lf 6510321741) (lf 9445872513900345000124)) (node (lf 5704425477) (lf 35738289045536) (lf 59930162520133) (lf 3211601)) (node (lf 95119098552453) (lf 468414498119122952) (lf 876643) (lf 125355600674856)) (node (lf 15906250925) (lf 6510223437) (lf 2023603) (lf 138552693194836))) (node (node (lf 13221568645) (lf 1548349) (lf 1135028616763703500) (lf 141304359002337)) (node (lf 4093861909) (lf 565315) (lf 61029942616135) (lf 98965710602256)) (node (lf 11745435815) (lf 1794255) (lf 139104127590605) (lf 15772057652)) (node (lf 16040468655) (lf 5839167571) (lf 7852564565) (lf 15301697636))) (node (node (lf 9731907717) (lf 8389107757) (lf 6376054863) (lf 3178789)) (node (lf 4362346513) (lf 97926090784102505085681668) (lf 9076870067985174806694) (lf 12885426211)) (node (lf 128104984289445) (lf 14027432077) (lf 1076488969238724782) (lf 13423370312)) (node (lf 4362477613) (lf 990909030104334484) (lf 2089207) (lf 4362477613))) (node (node (lf 1187857) (lf 8523358271) (lf 141302345490593) (lf 3309875)) (node (lf 1351843) (lf 56630151028807) (lf 57731139051561) (lf 15436374118)) (node (lf 1925293) (lf 4058707078566841466894) (lf 974899) (lf 17047249022)) (node (lf 1466419) (lf 14967087323) (lf 68727732019261) (lf 1466419)))) (node (node (node (lf 1597573) (lf 1098981675319459988) (lf 8389369941) (lf 2089087)) (node (lf 14295408773) (lf 141300197744817) (lf 4280113054993776934948) (lf 3309933)) (node (lf 125905424130181) (lf 936859236700815496) (lf 1925347) (lf 138549740404776)) (node (lf 12684992653) (lf 6510223377) (lf 1859795) (lf 15435874390))) (node (node (lf 13221666949) (lf 4094124085) (lf 69825498701915) (lf 141304291885280)) (node (lf 6241624085) (lf 1614019) (lf 4353927054535982366758) (lf 116557896908816)) (node (lf 1035923583082487970) (lf 1053962173398220994) (lf 1135037413930401964) (lf 13087801408)) (node (lf 16040583343) (lf 14698586323) (lf 16980549845) (lf 15435915366))) (node (node (lf 11342585993) (lf 106115557138605) (lf 140202833862863) (lf 3326245)) (node (lf 6509830161) (lf 125907840344261) (lf 57731273498697) (lf 1597603)) (node (lf 1044928033423917192) (lf 14832738445) (lf 7449747505) (lf 1597526)) (node (lf 3288670225) (lf 1098999269653250196) (lf 8389615707) (lf 3288670225))) (node (node (lf 7674566190327676371080) (lf 140200686117051) (lf 1153045214564942032) (lf 3293509)) (node (lf 1351717) (lf 56630151012359) (lf 7047028777) (lf 16912449571)) (node (lf 1532067) (lf 14966972615) (lf 811091) (lf 125357748158536)) (node (lf 1482931) (lf 9224371956933029675162) (lf 563017031416119356) (lf 1482931)))) (node (node (node (lf 4630585349) (lf 4228358203) (lf 139103053766869) (lf 572024230268092478)) (node (lf 1319061) (lf 141300197630113) (lf 130307497435301) (lf 3252619)) (node (lf 6641602578041397330052) (lf 647245) (lf 7315693645) (lf 13087703092)) (node (lf 3288719399) (lf 123709085573265) (lf 2007157) (lf 17046683734))) (node (node (lf 4764803079) (lf 4362575925) (lf 6510338135) (lf 3162371)) (node (lf 4228128795) (lf 1613893) (lf 135805324288167) (lf 126453501706256)) (node (lf 468400752277372964) (lf 7315529805) (lf 7449927727) (lf 123158187999296)) (node (lf 26941189333009) (lf 51132995510293) (lf 16443416757) (lf 16912449643))) (node (node (lf 5167521805) (lf 864795044787683500) (lf 53332690051153) (lf 3326247)) (node (lf 15101075617) (lf 125908377247941) (lf 7047274537) (lf 14228414548)) (node (lf 483373) (lf 5436465223) (lf 60480119504944) (lf 15302418532)) (node (lf 106114751783057) (lf 64877494984786) (lf 114248139091603012690067514) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 17114325179) (lf 1153045214564843680) (lf 3260743)) (node (lf 55528894308389) (lf 127007486189767) (lf 128108474212521) (lf 98967321215016)) (node (lf 3288703013) (lf 14966972559) (lf 2023669) (lf 138551887888456)) (node (lf 33538661834789) (lf 6510321755) (lf 563013732344234044) (lf 33538661834789)))) (node (node (node (lf 4630814725) (lf 4501284810151336230938) (lf 139103053717709) (lf 9445881521099733975230)) (node (lf 221203) (lf 9445602264933595480224) (lf 9003056068993060733092) (lf 3309947)) (node (lf 56628003282983) (lf 1679555) (lf 7315497005) (lf 123157382692916)) (node (lf 7449468967) (lf 1008921229322191048) (lf 958517) (lf 15772418144))) (node (node (lf 40134925950983) (lf 8389140541) (lf 69825364451415) (lf 3293443)) (node (lf 1318945) (lf 46734143692805) (lf 9076870068535266394278) (lf 11274616867)) (node (lf 97318121824421) (lf 7315628109) (lf 140203773452495) (lf 15772155968)) (node (lf 3288719377) (lf 522468140014665748) (lf 8523800679) (lf 139654889193596))) (node (node (lf 112161729912964) (lf 4362592315) (lf 436900847076114464) (lf 3326251)) (node (lf 303139) (lf 8412634141899923931268) (lf 7047258185) (lf 15033720928)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 958547) (lf 1925315)) (node (lf 106114751733905) (lf 6376104027) (lf 17114816731) (lf 106114751733905))) (node (node (lf 3556941843) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 128108407095464) (lf 109962437656616)) (node (lf 7315365933) (lf 5436465225) (lf 2007219) (lf 125358553464916)) (node (lf 522450545680990228) (lf 53332555767885) (lf 139104664395965) (lf 522450545680990228))))) (node (node (node (node (lf 155655) (lf 1098981675319574676) (lf 8389402717) (lf 9445872513899808129212)) (node (lf 5704687637) (lf 35738154827808) (lf 59930162274341) (lf 3318163)) (node (lf 125905692598437) (lf 468418346611163144) (lf 1007723) (lf 126455112319016)) (node (lf 12684992677) (lf 6510223433) (lf 2056419) (lf 139652204838996))) (node (node (lf 10000375941) (lf 35738222026805) (lf 1135030266232471756) (lf 141304359002305)) (node (lf 6241345557) (lf 581699) (lf 4353927054535982596166) (lf 105562780467216)) (node (lf 127005338443943) (lf 1925327) (lf 139104127590573) (lf 138550545711156)) (node (lf 12819226791) (lf 6107603027) (lf 7852564533) (lf 15772450916))) (node (node (lf 11342520453) (lf 106115557187765) (lf 8523604055) (lf 3227941)) (node (lf 6509830161) (lf 97926681079912863791333380) (lf 1908841) (lf 12886237248)) (node (lf 128104984289417) (lf 14832738501) (lf 1144045712696787118) (lf 14227767363)) (node (lf 3288702993) (lf 1098999269653364884) (lf 2023655) (lf 3288702993))) (node (node (lf 44532435656713) (lf 8523341883) (lf 141302345474257) (lf 3350935)) (node (lf 1368227) (lf 56630687899719) (lf 860233) (lf 1925155)) (node (lf 1433763) (lf 14027448519) (lf 1007715) (lf 116561655005256)) (node (lf 3959857203) (lf 14832853203) (lf 68727731888189) (lf 3959857203)))) (node (node (node (lf 13020446852) (lf 1564839) (lf 8389369933) (lf 572024230805094494)) (node (lf 14295670933) (lf 141300197744801) (lf 4280131071041755185188) (lf 3342701)) (node (lf 125906229502117) (lf 1044945627757707400) (lf 2056427) (lf 139649252048936)) (node (lf 15906349229) (lf 101553310987325458780586000) (lf 1859763) (lf 876630))) (node (node (lf 13221798021) (lf 68723570860085) (lf 6510338139) (lf 141304291885248)) (node (lf 270233571573268492) (lf 1630403) (lf 135805726957799) (lf 9664380944)) (node (lf 1384489) (lf 1679437) (lf 1957999) (lf 109964048269376)) (node (lf 16040452239) (lf 119860996235458) (lf 16980549813) (lf 15772467302))) (node (node (lf 13490069641) (lf 139101174472885) (lf 123160269373646) (lf 3227943)) (node (lf 6510092321) (lf 125908377215173) (lf 57731273498665) (lf 13422362659)) (node (lf 1044931881915957384) (lf 15906480269) (lf 7315529777) (lf 15033172035)) (node (lf 4362477585) (lf 52232641470535) (lf 8389615675) (lf 4362477585))) (node (node (lf 7674638247921714299016) (lf 12953575599) (lf 1013431976714698912) (lf 3342661)) (node (lf 29140078370853) (lf 56630687883271) (lf 128108608659657) (lf 16912769148)) (node (lf 1925307) (lf 16040714439) (lf 811059) (lf 126457259802696)) (node (lf 12550840499) (lf 1810525) (lf 563017031415988284) (lf 12550840499)))) (node (node (node (lf 4630618117) (lf 4094124083) (lf 123709890928845) (lf 572022031244836926)) (node (lf 1319049) (lf 869299194305052832) (lf 9003074085041039229124) (lf 3187075)) (node (lf 8412490009117514285188) (lf 876623) (lf 7315693613) (lf 109963242962996)) (node (lf 4228259887) (lf 123709085556937) (lf 1024117) (lf 125359358771296))) (node (node (lf 4764852231) (lf 68723839311925) (lf 69825498701903) (lf 3187075)) (node (lf 6375612443) (lf 46734412161093) (lf 128108608413863) (lf 15771762704)) (node (lf 468396903785332744) (lf 5436448781) (lf 8523735119) (lf 125357211287616)) (node (lf 3288719401) (lf 522468140014780484) (lf 1040503) (lf 16913358972))) (node (node (lf 95117487743109) (lf 1135012671898730668) (lf 53332622934096) (lf 3162411)) (node (lf 123708011454609) (lf 117111747289221) (lf 7047274569) (lf 704547)) (node (lf 876589) (lf 6376005711) (lf 59380607877168) (lf 15435874371)) (node (lf 106114751766697) (lf 64877025181766) (lf 17114833147) (lf 106114751766697))) (node (node (lf 3422724115) (lf 17114325167) (lf 1153045214430625952) (lf 3162443)) (node (lf 55528088969221) (lf 113263121064130) (lf 128108541542600) (lf 105564391079976)) (node (lf 4094042157) (lf 16040714383) (lf 2056437) (lf 139651399532616)) (node (lf 33538661720085) (lf 68725718605909) (lf 141304224768189) (lf 33538661720085)))) (node (node (node (lf 2508919334607006007301) (lf 12819341499) (lf 1008927827197329612) (lf 9445881521099197104318)) (node (lf 483355) (lf 1153027620231053472) (lf 9003074083391570215076) (lf 9663963152)) (node (lf 56627600613383) (lf 1794253) (lf 68726792429645) (lf 125356405981236)) (node (lf 7449600047) (lf 941365585509941392) (lf 8389566565) (lf 138553498501216))) (node (node (lf 40134925950981) (lf 4094074925) (lf 6376087639) (lf 3326211)) (node (lf 270353) (lf 55530236715013) (lf 8781695141208057757862) (lf 11275624488)) (node (lf 128104447402149) (lf 14027432133) (lf 140203773452463) (lf 138551351017536)) (node (lf 35737416605737) (lf 121510330785941) (lf 8523800663) (lf 35737416605737))) (node (node (lf 3154239495) (lf 69823350956091) (lf 53332622835744) (lf 3178801)) (node (lf 319523) (lf 8412670172895966150788) (lf 7047258153) (lf 15301640227)) (node (lf 1433773) (lf 5302181903) (lf 958515) (lf 16912449603)) (node (lf 864788446912544936) (lf 6376087635) (lf 17114816699) (lf 864788446912544936))) (node (node (lf 5704425491) (lf 35738289143856) (lf 15504023779) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 1925227) (lf 116559507521576)) (node (lf 3984766962290204639244) (lf 6510223439) (lf 2056439) (lf 126458065109076)) (node (lf 522446697188851732) (lf 68725987057749) (lf 139104127525053) (lf 522446697188851732))))) (node (node (node (node (lf 9518817198302440767492) (lf 1098977826827436180) (lf 68725718556749) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 106115691421873) (lf 4280131071041755430980) (lf 3309923)) (node (lf 99517145063557) (lf 468418346611146760) (lf 1941739) (lf 11275165736)) (node (lf 11611185293) (lf 53331750363153) (lf 2056403) (lf 15033172054))) (node (node (lf 11074117765) (lf 4362575931) (lf 1826911) (lf 141304358772929)) (node (lf 4093911061) (lf 680003) (lf 4353927054535982596134) (lf 13087408144)) (node (lf 15503532199) (lf 1794243) (lf 130307497500845) (lf 139650057355316)) (node (lf 11745419407) (lf 6107619411) (lf 7852433461) (lf 138553766936676))) (node (node (lf 13490004101) (lf 139101174472891) (lf 8523604047) (lf 3260709)) (node (lf 6510092321) (lf 97926681115943859833552900) (lf 7047274597) (lf 1597475)) (node (lf 792726454291169416) (lf 15906480325) (lf 7449976913) (lf 14228676692)) (node (lf 35737416572945) (lf 1098995421161226388) (lf 2056315) (lf 35737416572945))) (node (node (lf 44533509398537) (lf 8523341871) (lf 123709890896033) (lf 3178821)) (node (lf 1466531) (lf 47833655336967) (lf 860201) (lf 1335403)) (node (lf 1532079) (lf 14966989007) (lf 1007699) (lf 13422477384)) (node (lf 3557187603) (lf 14967070931) (lf 68726792364093) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 135252682358950) (lf 123709890978005) (lf 572024230805094462)) (node (lf 117110136283269) (lf 106115557105825) (lf 130307766132933) (lf 3285391)) (node (lf 125905692565637) (lf 1044949476249747592) (lf 1941613) (lf 105565196386356)) (node (lf 15906218125) (lf 123709085573321) (lf 1728691) (lf 1925206))) (node (node (lf 7231862348606289805445) (lf 8389107771) (lf 53332690001999) (lf 141304291655872)) (node (lf 414364153214615572) (lf 1728707) (lf 131407277777095) (lf 123154966773776)) (node (lf 26940786663461) (lf 5436448837) (lf 8523735143) (lf 116561118134336)) (node (lf 1450033) (lf 1744981) (lf 16443547861) (lf 138553901154406))) (node (node (lf 13490266249) (lf 139101174472877) (lf 139652943790286) (lf 3260711)) (node (lf 12953329809) (lf 117111478853765) (lf 860263) (lf 13423108168)) (node (lf 1044931881915941000) (lf 8707854109071898083468) (lf 60480388137040) (lf 15033983072)) (node (lf 91880723694654925561987088) (lf 531476438915366982) (lf 8523833435) (lf 91880723694654925561987088))) (node (node (lf 7674638256168252850316) (lf 17114341567) (lf 1153045214564941984) (lf 3211591)) (node (lf 55528357437477) (lf 98530627489893313900199942) (lf 128108608659625) (lf 17046683683)) (node (lf 1053944579064430754) (lf 13893165199) (lf 679987) (lf 13422649416)) (node (lf 1532083) (lf 53332555817045) (lf 563017030879117372) (lf 1532083)))) (node (node (node (lf 2483200005) (lf 8254890043) (lf 139103322218709) (lf 9445881521099734106334)) (node (lf 10805747849) (lf 1153027620231151792) (lf 9003074085041039229092) (lf 3219847)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 8389501005) (lf 116560312827956)) (node (lf 7449485359) (lf 123709085556881) (lf 958565) (lf 126458870415456))) (node (node (lf 4765048839) (lf 4362575917) (lf 6510338127) (lf 3227907)) (node (lf 6375858209) (lf 55530505183301) (lf 131407143297191) (lf 138548129792016)) (node (lf 468400752277372936) (lf 6241755205) (lf 8523735087) (lf 126456722931776)) (node (lf 35737416622097) (lf 522468140014780436) (lf 974951) (lf 17046683755))) (node (node (lf 112709673787525) (lf 1135011022429913260) (lf 436900847076114464) (lf 3244331)) (node (lf 123158188531856) (lf 125908377182341) (lf 7047274537) (lf 1335382)) (node (lf 876591) (lf 7449747535) (lf 1007733) (lf 15436636262)) (node (lf 97318390276241) (lf 64877494984774) (lf 16980599003) (lf 97318390276241))) (node (node (lf 369322658980069395) (lf 1581121) (lf 1859683) (lf 3195211)) (node (lf 55528894341157) (lf 126457663250626) (lf 128108541542568) (lf 11274838056)) (node (lf 7315267629) (lf 1712209) (lf 2007267) (lf 14227783764)) (node (lf 270245118056103956) (lf 6241869909) (lf 141304224653533) (lf 270245118056103956)))) (node (node (node (lf 9463472261) (lf 12685107355) (lf 1135030266232520916) (lf 9445881518900173848766)) (node (lf 745499) (lf 1153027620096835744) (lf 9003074085041038983332) (lf 10939924496)) (node (lf 10846892702916925472774) (lf 1925325) (lf 68726792429613) (lf 126455917625396)) (node (lf 11879702695) (lf 1008921229322190992) (lf 8389566549) (lf 139653010145376))) (node (node (lf 40134926016521) (lf 68723570810925) (lf 8523604059) (lf 3350935)) (node (lf 532513) (lf 55531042086981) (lf 9076843046387410583718) (lf 12080021539)) (node (lf 97318121824393) (lf 14832771277) (lf 131407143362735) (lf 139650862661696)) (node (lf 26941055115281) (lf 121510330671253) (lf 7986798679) (lf 26941055115281))) (node (node (lf 113811198713999) (lf 4362592303) (lf 53332488618016) (lf 3326257)) (node (lf 417827) (lf 1630279) (lf 7047258185) (lf 15302156388)) (node (lf 1417379) (lf 7449862223) (lf 1007735) (lf 16913031292)) (node (lf 797232803100295312) (lf 8255168603) (lf 2072701) (lf 797232803100295312))) (node (node (lf 46732801122323) (lf 35738289143840) (lf 8634112179769926238370) (lf 3342667)) (node (lf 88255274414894044026257412) (lf 44535120453641) (lf 893035) (lf 11274993704)) (node (lf 11879686309) (lf 53331750395977) (lf 2023651) (lf 14227955796)) (node (lf 522450545680875540) (lf 6510321749) (lf 9445872513900345131228) (lf 522450545680875540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf3a2e9c5050ba5 0x15ec10547bd85ca 0x172430842018402 0x1f061d183d28f7f) (w 0x1f0e2f485670769 0x9ae135827102dd 0x1f162b085670c21 0xf423e3c62708e9)) (q (w 0x18121e8c3d70ac2 0xf421ebc6090aea 0x15dc24f460585ca 0x163425d44998932) (w 0x14bc307449f8b06 0x1f262e186168c13 0x1f2e2c085870c2d 0x158e2b1856f07a5))) (q (q (w 0xf0e1e585790785 0x16ac2ff85870789 0x16ac2ea85fe8797 0x1f3e1d183b68f9b) (w 0xf1a3e8c5c90bd9 0x1f5604787d3859e 0x1292327c68f0c9d 0x189430147d788f2)) (q (w 0x2341e247d98baa 0x1f762ea86028fb7 0x1f7e12685ad0fb1 0x180a3f0c62708dd) (w 0x1f8e31185d504a2 0x122a3f2c4cf0aa5 0x13cc24a47e78ad6 0x1fae2e4860c8fd3)))) (q (q (q (w 0xf3c3f6c5670c19 0xeee2cc83ba8fdf 0x18023f8c2c90781 0x16cc3ed47f38baa) (w 0x4243d2816e8fb7 0x1f723fac0e30202 0x13243ca47dd8c46 0x1fe62da860e8fef)) (q (w 0xf0a3fdc1d502dd 0x143c30342c98592 0x15740fb47fd87da 0x23438a41f783fe) (w 0x109c22d41ff8eca 0x1ffe2d587168abb 0x2006393808d0f09 0x18423ffc5ad0ffd))) (q (q (w 0x171c30848038b6a 0x1964342867c900b 0x1fba403c15b062e 0x180a1aec35d06c2) (w 0x1fbe2d68361849a 0x196e0ad863f0cb5 0xa5a404c3a30771 0x202e126810104d6)) (q (w 0x5ba406c56d0915 0xcf4187480f8bb2 0x5fc0b74811861a 0x2056139816e9027) (w 0x205e38d80d30e1d 0x20663bc80d30e5d 0x1e1c40dc0d30e61 0x38c072814a903b))))) (q (q (q (q (w 0x208628783d6903f 0x1842404c5991011 0x15bc1dc48238b9e 0x196632c815a904b) (w 0x209e2d584170fb9 0x17fa414c52f0c29 0x14bc252482b8af6 0x53a417c479105b)) (q (w 0xf4a418c1d50202 0x1d8c00648338f8a 0x20d612085ec8ec7 0x14442f94837880a) (w 0x20ee20285ec9073 0x26241ec0bb0509 0x32c22d483f8072 0x210e0e682849083))) (q (q (w 0x7ea422c2cd0935 0x3ac09948478ade 0x212e13182829093 0x175430b484d818e) (w 0x195c3498636909f 0x6242954851800e 0x53a429c4950936 0x215629581830312)) (q (w 0x926124825102dd 0x19e242bc2d710a5 0x159424448598d26 0x16f421883ce90b7) (w 0x217e291849490bb 0x18f2430c2230409 0x15ac243463d8c7e 0x7bc2c8463f876a)))) (q (q (q (w 0x201612c880490c7 0x1374432c0f30265 0x21a62e485e890cf 0xffc435c085076d) (w 0x138c245486d8b4e 0xae4396486f81e6 0x72414148718e6a 0x21d62ee816e90e7)) (q (w 0x17aa43bc2350509 0x6bc14248798a32 0x21f61c5845c90f7 0x1a43fc2b90769) (w 0x17b231bc6390c6e 0x15bc1db46398b3e 0xae438e488183fa 0x8d431c48838e2a))) (q (q (w 0x221e0d78282910b 0x5ba444c1eb0405 0x21440ad4125824a 0x222e2b481fa90a3) (w 0x22162cf8885046a 0x56a446c59f03f5 0x159c2f446578cae 0x1594243488f876e)) (q (w 0x19e633c83169123 0x17b2449c24502dd 0x225e1da88958ace 0x81244cc1c910cd) (w 0x149424b489b830a 0x227e1fd83b4913b 0x18ce31a8633000d 0x186231ac3ff08b1)))))) (q (q (q (q (q (w 0x143443a48a184de 0x228e15983b490eb 0x126a452c5d50c31 0x14442f448a785ae) (w 0x15a42f648a98b3a 0xf0a456c1fb1157 0x10c438648af85ae 0x49c37a48b18dfe)) (q (w 0x169c1ff87ce9167 0x1ae021806a916b 0xeda45ac0851169 0x30422c48b780f2) (w 0x146411f85ea9173 0x22f602780989177 0x952449c24b1125 0x14dc30648bf830a))) (q (q (w 0x126c1a384969183 0x231615983c29187 0x1842463c50f0aa1 0x18e2464c44504c6) (w 0x1222465c2410816 0x233e0fe88cd8ada 0x1684042840b0f9d 0x69e0d3806091a3)) (q (w 0x142c3ad83ad0b21 0x1292469c50d0652 0x235e1ea88d58ad6 0xa7414c81d31125) (w 0xa64292826a91b3 0x236e2ea824d0c02 0x18042c4817f0405 0x14bc30648dd8306)))) (q (q (q (w 0x238620583b691bf 0x27604e809f100d 0x77a471c53d02dd 0xa7414c81a30302) (w 0x239e297855291cb 0x23a614f817f0401 0x23ae12687b51125 0xee2476c2b30939)) (q (w 0x21c639a88710b46 0x17b2477c479094d 0x23c62cf85c90816 0x5840f681150405) (w 0x23ce075820082c3 0x151247ac42308d5 0x15ac25448f786da 0x23ee23e84ba91f3))) (q (q (w 0x81a47ec52f094d 0x23fe04480990042 0x11d2480c5650949 0x241620c8903872a) (w 0x130a483c5110bd5 0x242e296890985be 0xf0a486c5110919 0x87445f490f87da)) (q (w 0xc1a45fc207040a 0x244e01f89118712 0x83a48ac19f0539 0xb9425449178252) (w 0x14b4252491988f2 0x1f462ca87d09237 0x247617288f907a9 0x1efa48fc26902dd))))) (q (q (q (q (w 0x248e22289218b6a 0x24962e1826f041d 0xeda493c52d0971 0x24a620583a30b2a) (w 0x24ae27584d70ed9 0x20a2496c52f0ef9 0xb941ea48298b6a 0x204e0d08812925f)) (q (w 0xa7c102820b03da 0x24c62cc88e08417 0xf1a3e0c5b90f81 0x14bc3f54933811a) (w 0x24de22287c0926b 0x24e62bb858d0405 0x24ee2bb858d040d 0x1a49ec1a30539))) (q (q (w 0x14404e463d8c7a 0x2be05e80af0162 0x1552183c03f060d 0x2454107493f8712) (w 0x24dc3c7491584da 0x250e12c89229283 0x23224a2c2e50955 0x9d440a49478b7a)) (q (w 0x25260b38254902b 0x252e2d88111040d 0x18644a6c1a9041d 0x253e2e185d504ea) (w 0x245a473c38911cd 0xb7c1e749178b8a 0x254e1f687ce92a3 0xa0244dc89b040d)))) (q (q (q (w 0x14bc2a8495584c6 0x23ce11188f292af 0x12a24acc52d0c41 0x1724464495b88f2) (w 0x16fc48c48c98b7a 0x7ac4a782489233 0x257e43a861892bb 0x1aaa4b0c1cb0d6d)) (q (w 0x72c35449638396 0x259e0e586b092cb 0x11ba4b4c4170789 0x91c0b7496b884e) (w 0xb7c493496d849e 0x169c04288e0924f 0x5740b3825691c3 0x25b40d188a492df))) (q (q (w 0x25ce2c4861892e3 0x17fa4bac023078d 0xb7c185448f891e 0x2164334497787aa) (w 0x25e61628859862e 0x12724bdc5110a2e 0x141c300497d8b0a 0xa64102820b0b12)) (q (w 0x15f430f420b849a 0xae43d3461d8c3a 0x61c08a461f8ee6 0xbda4bfc0e3004e) (w 0x14242a142f7855a 0x11fe158847e8a87 0xeb217ac2ad05e9 0xaac16e43ad855e))))))) (q (q (q (q (q (q (w 0xb6615582d885bb 0x4aa16dc2ab05b5 0x14242a2412b81ca 0x14a628385288a8b) (w 0x452295c5070a55 0x38c089411581c6 0x45e07181168227 0x23da409c0e31025)) (q (w 0x13fc29048f78a12 0x47e06e811e8a43 0x7a2090c0dd0241 0xa8c16341e981be) (w 0xb1615182c4858f 0xbc2177c2a505dd 0x36c07d42f1854a 0xb0e15182c281f7))) (q (q (w 0x11ea29cc5010a71 0x36c07e447b8a06 0x3fe06d80fe81fb 0x1d8a3f1c5ad0fc5) (w 0x16bc42247638de2 0x22762d4889c908b 0x24ca453c5af114d 0x132c48c49338b66)) (q (w 0x26062df87bc9233 0x21ba304c5bb0c11 0x94446e486f8b4a 0x2156283885491bb) (w 0xd720b0c16b02c1 0x16bc42b435d8882 0x260e20288b890af 0x25ea4b8c29112e1)))) (q (q (q (w 0x38c405497b89fe 0x236e2d488da9017 0x24ba473c4d111cd 0x18ec003492f8b7e) (w 0x56e32a815a800f 0x7a231dc66103d1 0x19d418b41e98cc6 0x198633b83168cab)) (q (w 0xc5a331c67b062d 0x19fc18b46758cfa 0x19de344847a862f 0x174a23dc68708f5) (w 0x1a6c2e9467b8d32 0x56e34a815a8ba7 0x198232ac6950ca9 0x1a4c32246618d2e))) (q (q (w 0x1936349864c8c8b 0x19c2334c6930cd1 0x1a3c32346718d26 0x19ce34786728c8f) (w 0x19aa331c68f0cc5 0x1a14003466b8d0a 0x19d63428674800f 0x194a325c6650c95)) (q (w 0x199432f46538cca 0x19963ad800c8cbf 0x32190c3210019 0xaac00642af855e) (w 0x19f6363800c8557 0x32150c2a10019 0xac400642ad855a 0xc6e18d800c8563))))) (q (q (q (q (w 0x32193c3270019 0x1d4c006467f8df2 0x1a1e3a1800c8d0b 0x32344c7470019) (w 0x1d7c006468f8e56 0x1a563a5800c8d27 0x3234bc7570019 0x1c4c00646998e9e)) (q (w 0x36353800c8d37 0xcaa353c6cb0655 0x1ba4353400b8016 0x199637486648657) (w 0x19f223fc0e908fd 0x1b24150467d81b2 0xac607482b08543 0x11ea33bc0e10ced))) (q (q (w 0x1af433f447b81c2 0x1a1636f86848cff 0x1a22343c6cf0d0d 0x1b1434746898da6) (w 0x1a4e37686928d1f 0x1a5a34ac6d70d29 0x1b6c34c46978dc6 0x1a6e360869a8d33)) (q (w 0x2372006c69f0019 0x16f41ae469f8b5a 0x1a9e274891286bb 0x25ea363c28712e1) (w 0x189446d46cb8546 0x1be62b681fc8dd3 0x1272389c0f3119d 0x1d0e2f9872b8a1e)))) (q (q (q (w 0xf0c1e383ed0b16 0x3cc24647478b5e 0x3cc40681f88e97 0xf0c16782ae8e9f) (w 0x1d4e2d58417078a 0x3c40f381e510a1 0x4523abc1f703f6 0x1d6e103889b0042)) (q (w 0xa123a7c5a50e9d 0x1684483475f8466 0x236e2ce8906919f 0x49c46ec5c5097d) (w 0x244e0c68602920f 0xd1c2c389718a52 0xf2c2d583c50786 0x6840f043cb882e))) (q (q (w 0x261612a820492f7 0x17762c485dd1136 0x19fa4c3c26304fd 0x144449f49898116) (w 0x8cc4c3498b839a 0x16642cb877a931b 0x5dc19c8806931f 0x2646244848b09fe)) (q (w 0x264e38a82e50e3d 0xf441d482e70c6d 0x10f433a499587a6 0x14bc38f49978886) (w 0x266e0e682829333 0xaac4cec2ad0619 0x26860838206933f 0x26962d689a383d6)))))) (q (q (q (q (q (w 0x1ea24d3c4d90e39 0x13943b549a989b2 0x13643d349ab89b2 0x17762ba85dc935b) (w 0x1e9a4b8c9710bfd 0xf0a4d7c5950b2e 0x166c38e49b18556 0xd1c4b849b38b2e)) (q (w 0x16ac3e685d50782 0x139449f49b5882e 0x3cc2d281f8927f 0x1b1c138829c936f) (w 0x76448f46c792da 0x247e14f829903a6 0x74c4dcc26d0539 0xf2248fc91f12da))) (q (q (w 0x1b1c14c49bb8566 0x233c2b489b68d8f 0x26f61118284919f 0x7b44dfc0290405) (w 0x1a7c0d0816f02c2 0x586105829f0532 0x17a24e0c6670585 0x270e2ce84890aca)) (q (w 0x122a4e2c38308bd 0x15ac10089c781d6 0x168c1dd83b500f2 0x272e0c485289393) (w 0x180c10189cd8692 0x273e2be85830c02 0x203a4e8c82503f5 0x60e1eb86030306)))) (q (q (q (w 0x18e631c85691119 0x203e08d811d10a1 0x582428c5d50c35 0x4520b0c24d0b5a) (w 0x80c10280290312 0x22361eb86030b12 0x7660ec81d302dd 0x208a4e9c43908b1)) (q (w 0xe0c18b49d58856 0x144c2a749d786fa 0x117c3fe855493b3 0x276e21684588ffb) (w 0x277629684270c2d 0x15424efc1c90509 0x4ca4f0c4ff0a02 0x14824f1c0dd01b6))) (q (q (w 0x276a345c6750d16 0x10ac22c43ef87de 0x279e1f6882093cb 0x4e24f4c3490a51) (w 0x176430149eb8072 0xfee1fd89c493db 0x1fc24e2c3f313c9 0x2c34749e58836)) (q (w 0x1ee4005876293df 0x27ce312885093e3 0x10e44fac2650c21 0x122436e49f78ba2) (w 0x18324fcc0db01c2 0x144424349fb8872 0xaa43a8875d13fb 0x17ac3d949ff8546))))) (q (q (q (q (w 0x236a500c4ff0a0a 0xff44e14a038b92 0x10dc22e4a058a22 0x1882503c9d7086f) (w 0x14142f44a0984de 0x283612f82829417 0x8bc507c5cd0bd9 0x1f562d987d49423)) (q (w 0x284e0ca81970c1d 0x285615382a30769 0x285e0ca81970c29 0x1a0250cc6250fe5) (w 0x18f43364a1b8caa 0x287615180190586 0x122250fc1eb0409 0x13fc5054a218a06))) (q (q (w 0x288e0ba85f29417 0x289628e82bf0c7d 0x17a2507c229141d 0x289e28e832f1122) (w 0x65e0cb819311dd 0x165c514c4790911 0xd641af84a49457 0x16b41268a1e945b)) (q (w 0x28c619782c2945f 0x2222519c479090d 0x180a51ac5ad049a 0x183251bc2090b12) (w 0x200a51cc5050a02 0x121a51dc25d0ba2 0x16b451b4a3d8676 0x28fe2d98782946f)))) (q (q (q (w 0x256a520c2270159 0x143c2ff495b8b6e 0x11741ab860c9487 0x13fc5104a45886a) (w 0x147c0ba85ea9443 0x224644885ea948f 0x9fa524c02d0555 0x291a525c22904b6)) (q (w 0x1a1228fc51f10b6 0x5dc5114a478016 0x29362db88ee9447 0x23aa51fc5ad147d) (w 0x2922475c24d0dda 0x1cec4f74a4981c6 0x293e075848c93df 0x1082528c5d10c1d))) (q (q (w 0x1f0a529c3c7068a 0x17b23e1c32f0666 0x6f432c4a558b96 0x2c34a4a578362) (w 0x157c3094a598f1e 0x101422c46138c2a 0x10d421586788c2b 0x10d61f684588857)) (q (w 0x1ee252dc36d0c41 0x80a52ec50d0c2e 0x297252fc0e701c6 0x10ac3064a5d8a12) (w 0x272411188968857 0x298611c82849393 0x204640882dd0619 0x81223fc50b08fd)))))))) (q (q (q (q (q (q (q (w 0x192c07d49bf937e 0x6de0db8a0c8c97 0x121a0cbc1970505 0x14762ce82b70a3a) (w 0x1172506c379086d 0xdc1774a2d945a 0xd5c1a984a485df 0x81a516ca2d14c7)) (q (w 0x97c0cb4a6581d6 0x27262ce89c8832f 0x299e038801f00dd 0x3ea534c123041d) (w 0x14b42534a6b82f2 0x17b42e385650c42 0x8d42f54a6d8b6e 0x29c61b582f494df))) (q (q (w 0x107a539c43308b1 0x45220fc425063a 0x7c02d4425859a 0x260200fc06f00e2) (w 0x16ec49a405b8ace 0xdce1b9806080df 0x24d602380890131 0x189c135824b11d1)) (q (w 0x82e2d6820a91d3 0x181a53ac5c31149 0x105c1e1495392a6 0x9bc2e186c694ef) (w 0x272615c89c88d8f 0x224253cc5111121 0xfb422b48918b3a 0x169411a8a7888af)))) (q (q (q (w 0x29ee2b383d294f3 0x1b1a53ec4d90e05 0x12dc09546c78c4a 0x189445244b78352) (w 0x2a061c2845c94ff 0x18d2541c0430131 0x12bc2a14a858176 0x2a1e1c58554895f)) (q (w 0xb8e29882e30949 0x1c12544c4330f81 0x452545c6fb09aa 0xc02248c02d0922) (w 0xb3c2124a8d85ca 0x2a3e2dc83d2884b 0x2a4631986670589 0x81c549c89b0229))) (q (q (w 0x166403c87ce952b 0x2a6605d8458952f 0x201a54dc4cf12ad 0x18441ad85370ba2) (w 0x117254ec3cf0c26 0x32c5404a9f8182 0x2a8e21c8a809543 0x10cc22a4aa58182)) (q (w 0x2aa62d98204954f 0x117a555c2230fa1 0xe1422a4aad87fe 0x2ac6219845c955f) (w 0x168c43f4ab3818e 0x272626f89c890ff 0x253255ac5bd0f7d 0x25cc492494d8356))))) (q (q (q (q (w 0x18324b9c1290a7a 0xd741b14ab78a6a 0x237a1aec53505c2 0x16744fe43638b76) (w 0x186c4a6887491bf 0x122a4fec8150c3a 0xb341e04ab98572 0x247e06a891e9577)) (q (w 0x154a55ec0791135 0xae41dd4abf839a 0x11e426384889583 0xfc421484589587) (w 0x8e45118284958b 0x1fe62e487f8958f 0xf761ed83dd076d 0x27fe3a884d913fd))) (q (q (w 0x15c2564c235119d 0xac1e24acb8b92 0x31443e4acd8782 0x2b4621988b8959f) (w 0x13941804ad3880a 0x2b5e17984b895ab 0x122a56cc5c10a76 0x4241004adb89c2)) (q (w 0xa9c152885c95bb 0x2b86061884a95bf 0x4ec25d4ae3838e 0x2b9e225861c95cb) (w 0x2ba6042823303f5 0xaa415180f315b5 0x6240894adb8b36 0x2bb6166874695d7)))) (q (q (q (w 0xf22577c4930791 0xb341e34af185ae 0x1754127860095e7 0x3f257ac5250b52) (w 0x16ac4b44af78c8a 0x2bee069829895f3 0x2bf61e28345078d 0x1162529ca530789)) (q (w 0x10541e14aff818e 0x2c0e06382829603 0x11aa2f1c5e3090d 0x1252582c377084e) (w 0x1e40fd4b07859a 0x163c2fc82049613 0x2c2e04689330786 0x2792579c5af15e5))) (q (q (w 0x161c30149e58b56 0x18a4069846e961b 0x2c4629787f8961f 0x234589c2cd0785) (w 0x2c5e0278310962b 0x6960a481a50539 0x14aa58cc0c90509 0x11f424d4b1b831e)) (q (w 0xd863148360963b 0x2c7e22485db07d5 0x2c861b383690c39 0xd041e085870bfd) (w 0x21e2591c5ab067a 0xe242a948798472 0x5fc44e4b25839a 0x2ca60e48552964f)))))) (q (q (q (q (q (w 0x1262595c23503f1 0x3343af4b2d81d6 0x2cc6066827e965f 0xf02599c0230131) (w 0x2bac24a4b358b5e 0x2bae2bc858b0936 0x52a59bc23304fd 0x8cc13e4b39824e)) (q (w 0xf5259ec1c91677 0xa9c15287490b72 0x181c2878554967f 0x2d0e12c827c9683) (w 0x7245a2c0bf0509 0x109c1bb8470968f 0x105c2d583c09693 0x105c31187cc9697))) (q (q (w 0x2342d98206969b 0x9f24e3c9c7169f 0x26325a8c259035e 0x16e41e7498d817e) (w 0x2d560468a2e96a7 0x7ac5abc5b1040d 0x2d6e326812096b3 0x44a5aec0c70509)) (q (w 0x4245ac4187830e 0x13c4024814a96bf 0x1e04005868896c3 0x2d96044868896c7) (w 0x80a5b3c1a30a89 0x1fea5b4c10903da 0x171410747fb83a2 0x2db61d183d496d7)))) (q (q (q (w 0xb7601583bf05b9 0xc5a1dfc5c10971 0x218a5b7c33b07b6 0xb408948638b8a) (w 0x2dce23e890696e3 0x225a171c4d105c5 0x205453a4b7587fa 0x63410e816e94eb)) (q (w 0x20da5bbc6030bfe 0x149c24e48378b92 0x2dce2778b728a4f 0x17ca3f8c4150fe1) (w 0xdd42a14b7982f2 0x2de40fc4b7b835a 0x162448a4b79847e 0x2dfe2198a8096fb))) (q (q (w 0x11142da82631065 0x1aec5af86dc9703 0x252a5c1c4d70992 0x7ac33e8b858112) (w 0x2e260c08146970f 0xeda5c5c26d14d1 0x14444fc4abd957a 0x13142ca8b870dba)) (q (w 0x23f647e86e093f3 0x2e362d9808f1341 0x226c09e8815041d 0x7ac37280d9040e) (w 0x2e460468b8f8b86 0x18525c9c0bf04fd 0x7244f14615819a 0x2ae25cbc4c5172b))))) (q (q (q (q (w 0x2bea55cc0e101b6 0x1b5454486d90c4e 0x13c447e4afb84de 0x37455c8b998d9a) (w 0x16d42cb84c501c2 0x2ae45aa86d09573 0x249437781090dba 0x27e43758a35027a)) (q (w 0x2a8c5cc413d83d6 0x131407080dd0b6a 0x1bac2d68b909547 0x2a8c3774b9193f2) (w 0x4f436180cd1722 0x2e46044867c9547 0x27e437585ad171e 0x1b7427788fc971f))) (q (q (w 0x2e3c37785b51572 0x38406e8aa30da2 0x2e5c35d48fd898a 0x2e4451748fd91fa) (w 0x27e437588fd0d86 0x2a8e111898691fb 0x247c34e81cb13c5 0x1aec37280d90c52)) (q (w 0x27e437584c5027a 0x1b0a09ec8fd0db2 0x269209ec13d172e 0x1aec33e869d8112) (w 0x4f64fc86eb027a 0x15cc33e80891341 0x109c53648fd83d6 0x24dc377840b0f82)))) (q (q (q (w 0x88c370820d0992 0x80459c814b0dd6 0x41c022869d0da2 0x19f436a8b8d0112) (w 0x165c09e81eb01ba 0x4f647e8b870dba 0x2b2a47ec23b04fd 0x16b436886eb0746)) (q (w 0x38607080df0b66 0x1b443e883ed0fb5 0x160451786eb11e2 0x81411185c30dde) (w 0x1b0a4d0c1eb0ae6 0x1aec4d089a5972a 0x17143708b83027a 0x1bbc22288329343))) (q (q (w 0x27e62dc825904ea 0x1b3449b87d50da1 0x1b4249bc0dd1232 0x246436687d50f82) (w 0x4a4370867d01ba 0x2e1c36e89f9041e 0x1b6206ec1eb0daa 0x109c219861d0c4e)) (q (w 0x24dc377894d01ba 0x27e410781290dc2 0x2e1c36e86d503d6 0x13844d289a10cfa) (w 0x4f435d8b870dba 0x1b3621383d281bb 0xf4a370c5b90c42 0x1b843778937888a))))))) (q (q (q (q (q (q (w 0x27e406e85870742 0x1b542dc81eb129a 0x4a447d40dd9342 0x3765c880dc91f7) (w 0x268609e84e70d75 0x22e24d2c5990f9d 0x10e445c49f987fe 0x1bba55cc3ff14db)) (q (w 0x16cc07086d115f6 0x7243618893143e 0x2e4436a85970b72 0x1b9406c8b870dba) (w 0x1aec4d089e301ba 0x1fb41e940d9827a 0x3862c7820681bb 0x4f620c85290c01))) (q (q (w 0x52235dc10d1139 0x109c30e46dd8202 0x10d43ed46e58a5a 0x1fb604688bc886b) (w 0x9162d8824516d1 0x7e406c82410d7d 0x1afc2d080db01be 0xdb417a49a181b2)) (q (w 0x29ca565c4bb13c7 0x7bc1074afb87da 0x2e1e11981f89707 0x88c4104b8f8d86) (w 0x36c04281fc9043 0x36435f85a701be 0x36c06f81fc9723 0x23125cac0d90d7e)))) (q (q (q (w 0x33c14e48c580f2 0x105c5868968972f 0x29c53949698b56 0x37c0fc81fd0156) (w 0x36435f859b01b6 0x2c361b3847494e7 0x88c4b4808b0cf9 0x37c53986d903f2)) (q (w 0x1b444d086eb01b6 0x36435f859b1722 0x37c3148b8e8cfb 0x166c4d086eb01b6) (w 0x1b4633e80d90d7e 0x36435f859b170d 0x2dfa539c0df01b6 0x10c422c4b87818e))) (q (q (w 0x189405580a70dde 0x29cc4d086eb0d86 0x1b4436c8b9503f2 0x166c06d80df0cfa) (w 0x217206cc0d90d7e 0x36e52283530ace 0x29fa06fc5c511f5 0x37233ec5c304de)) (q (w 0x83c2c683d11216 0xc3235fc4310b8a 0x33c14f46c385be 0x1b66159830c8da3) (w 0x279a375c4c912b5 0x36436a46ef8446 0xb6601682d881b3 0x11ea36ac4271501))))) (q (q (q (q (w 0xaa433b447b8552 0x19de1a68b1a8553 0x2bd216ec34505b9 0x2345b243458c4a) (w 0x242e2648a4c91f7 0x2c8a4adc5af1575 0x16b41b049a1867e 0x279e27f8b6e86c3)) (q (w 0x20ba522c5b116d1 0x16943a5482f898e 0x136e26d898a8e97 0x28aa2eec5d50bb9) (w 0x30c0db498b8992 0x20de2d08836836f 0x26d2405c6251015 0x169c4e849b58c46))) (q (q (w 0x273e2b989ce93a3 0x225a515c08d1361 0x13fc34548978b3e 0x18fe2d1863e8d17) (w 0x2252512c59f1449 0x16b4446455b8ab6 0x26be4d789fe911b 0x25ca0d2c1d10349)) (q (w 0x16cc58549738b8a 0x247e314891e93ff 0x237a46bc5bf11ad 0x16e45b648df89b2) (w 0x1c4e2d28712949b 0x1f0a513c59d144d 0x5cc28f47c38b3e 0xd76220835c8a3f)))) (q (q (q (w 0x3724fec5c313f9 0x16e435f40dd8b7a 0x12f42bf84c08d7f 0x13062dd882e897b) (w 0x25ca417c4071449 0xcc4513497384ea 0x1f0e20387c2944b 0xd7228fc59d0a3d)) (q (w 0xac408435d86f6 0x13843d04811861a 0x16942454a2789ae 0x2a2a539c47901e6) (w 0x1324539492b9256 0x21fc377874a94e7 0x7ea377c4df0e9e 0x145432b4a8b8b36))) (q (q (w 0x7f257ac0d90a02 0x3645484b0b81f2 0x2c6e311884e9523 0x11e4591c2e50949) (w 0x291e3d28a4696cb 0x2da62ea85c30b21 0xed22acc5590df1 0x18f4548831707ea)) (q (w 0x5cc07f46f981b2 0x2a0e0448a8296db 0x2342d98a93169d 0x2dbe06980989527) (w 0x117a5c7c1eb1719 0x10145c8c3870196 0x19de33b802e972b 0xf225ccc2d7093a)))))) (q (q (q (q (q (w 0xc6c19382ab0842 0x2e7621986049737 0x1e4a5cfc0c11501 0x2dfa5d0c4390866) (w 0xfb45534ba38182 0x2e9e288893e974b 0x236a5d4cba108b1 0x163c5cd485b90b6)) (q (w 0x804103824d01ce 0x2eae5c7808d0b66 0x16cc12682af1735 0x2345d580e3171e) (w 0x2e3e04685b3143e 0x2e6e2d9808d143d 0x130c471c50911c5 0x2c0064bab8b82))) (q (q (w 0x2c342374bad8d6a 0x159c2b08ab6961b 0xce428a88068ac3 0x2ade06c848b0912) (w 0x2ebe2e7843b0c19 0x36421d8441100d 0x25c429285fe9763 0x117419884589767)) (q (w 0x27606c809c976b 0x1d5a057c0d9015d 0x364407475781b2 0x264606c8990901f) (w 0x18f2319c0d90c65 0x36431b463d81b2 0x1e06c80068c6f 0x196a32cc0d90cb1)))) (q (q (q (w 0x36432b465b81b2 0x56e06c815a8caf 0x201a4cac0d91329 0x36452b480781b2) (w 0x287606c8a1c94af 0x113206cc0d91539 0xde44034a9d87c6 0x2ee6167830c976f)) (q (w 0x1d9a5ddc2631661 0x13bc25d4bbd870a 0x1bfa5dfc47d024e 0x1ada5e0c78901e6) (w 0x19025e1c773070e 0x193408f46338c66 0x2c34c46418cae 0x18f418b4bc58f36))) (q (q (w 0xeec0fa855a978f 0x3cc0fe4bc987fa 0x53401081489797 0x20ae2c4882a979b) (w 0x153a092c0e50249 0x2f3e29a860d06aa 0x94a5e8c2e1079d 0x27525e9c15d02ce)) (q (w 0x2144564bd58b7a 0x205431048ad8816 0x2ba62d38ae897af 0xf0a5ecc3fd15fd) (w 0x130a5edc2cf0116 0x1f3c3c74bdd824e 0x26943c747cf8b36 0x248413787b897bf))))) (q (q (q (q (w 0xf5c23787b5084e 0x96428387cf07da 0xa2414380850516 0x14342d486008513) (w 0xb6424b47cf8a0e 0x142c283831f092a 0x2efe2e28bbe85b3 0x1ed25f0c3fd076d)) (q (w 0x141c1f683fd07ae 0x2f140428bdf17c7 0xca4192831f0512 0x2c1a144c2870516) (w 0x142c28385af09da 0x1ee45d08ab4960f 0x18025efc25904de 0x2f96283850d0b56))) (q (q (w 0x96413789230f71 0x1e045f287b50f1e 0xa2614582870512 0x2c1c145c4e50ee1) (w 0x1e925f2c4d90f4a 0x56c3334be78932 0x4c1d98a310336 0x1c4c24685550aa2)) (q (w 0x8b44e188670272 0x166c28888cf047e 0x3cc09c448d81e6 0x2fae2c7893297d3) (w 0x142c284814315c9 0x2b964df86648287 0x29625f6c0791251 0x9bc3dc8921088a)))) (q (q (q (w 0xc7c57285ad0f6a 0xa1c12c8329064a 0xbc2143c2890e46 0x1c8a5f7c6790ce2) (w 0xa1e143828903d6 0xa262b98583137d 0x141c28685ad0c01 0x2345f6878097e3)) (q (w 0xc942268a5c97db 0xe8c4354a5d8652 0x16bc24a4bf38b36 0x2fd62858507059a) (w 0x1ed4391824d0c01 0x141c28685950b36 0x2fe608c820e97ef 0x2f261fe8bc90769))) (q (q (w 0x172c1db81f50bd9 0xdf45e48979074a 0x109c22a83850706 0x2f1431583fd0c42) (w 0x1a0c1ee86609793 0x15ac37c838d00fe 0x145c1aa803305fe 0x154c25584a70c1a)) (q (w 0x1ee429789570b92 0x14345e484510c4e 0xca4192831f0a12 0x16dc3da875909fa) (w 0x1e04099813701e2 0x16bc2d48bf90e46 0x15cc2bd85930b62 0x1c242698287035e))))))))) (q (q (q (q (q (q (q (q (w 0x58c3d281df00c6 0x202452c459382d2 0x13e41668781010a 0x58c24888890e46) (w 0xacc1948325063e 0x125c01686648923 0x128428585070922 0xccc50d838c8923)) (q (w 0x154c5d784310882 0x13f4297895701ba 0x26237cc5b70eb2 0x124424e86650052) (w 0x124628585070072 0x199250dc4a109f1 0x125c24e8a1b05a2 0x164c248813901d6))) (q (q (w 0x134c2858507035e 0xa4c14887090f4a 0x14bc2e489fa8923 0x113430e45938b6e) (w 0xc9428485930f72 0x17fa4fdc4510652 0x27ec3da85a9083a 0xca418f850d08a2)) (q (w 0x269452c49fb8a0e 0x17fc39183ed010a 0xc7c28685a9049a 0x286e2838329064a) (w 0x187421387c10f1d 0xfb42f685c90f72 0x88c3c085990a12 0x18625fcc7b50532)))) (q (q (q (w 0x14242868bfb8b86 0x154c5a4860c97fb 0x2ff43dc852f0b92 0xa6450d87b517f2) (w 0x134c4fd879b01aa 0xa1c0d787810b6e 0x1e940b4816303be 0x13e24fdc4910e12)) (q (w 0x141c24b849d059a 0x10aa50dc5af0a16 0x1ec2b483830c6e 0x7dc0fc8553023a) (w 0x105c0078bc50266 0x17fc11187230226 0x14340b187cf049a 0x13f41948325063e))) (q (q (w 0x1c2426987590a0e 0x3ac2d78bf70b6e 0xddc239442b8a5e 0x3543068553084e) (w 0x2f125a4c7b50b92 0x10ac3da8b490b26 0x286c5fe87b90a5e 0xc7c0d785b713f6)) (q (w 0x12841438329064a 0x134c0b4816303be 0x10ae24887090f4a 0x2fea248c519100d) (w 0x134e2868509050e 0x170c4fdc44d0c41 0xa1c19483250c4e 0x134e269850d0a12))))) (q (q (q (q (w 0xc7c192832914b1 0x2d26095820e9437 0x28d41038bed0f69 0x7ac5a44bf783d6) (w 0xa2414788fe97f3 0x15cc0b18bf7022a 0xa1c0b48bf903d6 0x286c21584810942)) (q (w 0x7f41d48a1c8513 0xf442b183d305ca 0x4cc08e84450f82 0x6bc539898b0672) (w 0x134c3dc85bb099a 0x10ac07985a51436 0xa2614487230e12 0x11c215c08b16dd))) (q (q (w 0x2a1e2888a869437 0x1f925fbc4f317e9 0x2fe63148bc50716 0x34c14c85fb08e9) (w 0x1f941bb838b0f36 0x2ff604580988bf7 0x105c5ffc9410f01 0x17fc3f2838b0f36)) (q (w 0x141c28681af0bf6 0xc940ed8bad050e 0x1ed4297831f0652 0x2fe426987b90512) (w 0xc940ed8bad035e 0x1ee4297831f0652 0x17ee3da828909a6 0x1e6c2798bf511e9)))) (q (q (q (w 0x14441bb838b0f4a 0xd8c4ab87e5084e 0x177c2978329063e 0x134c3dc84cf0b92) (w 0xca419281db175a 0x17ec0d78289063e 0x1dc41c487e491eb 0x76c5d681af11ea)) (q (w 0x14bc18f8329064a 0x23d626987b90512 0x22f4188802b0cc9 0x1e943b884f3009e) (w 0x1f9428883770712 0xca41928bad12ae 0x133c3dc852f063e 0x134c14481db035e))) (q (q (w 0xae47a82930bf6 0xf42144c4f103bd 0x171426184d385be 0x12542b981428bf7) (w 0x50e28585070932 0xa4c1478be31789 0xed403c809901a6 0x13c0a182b30772)) (q (w 0x1eb458387810b32 0xc7c19283290056 0x5a44758bf08287 0x2dc424a42938f6a) (w 0x141c0b188f5892e 0x171425d49578a16 0x50c1d1878e960f 0x1dc43d287090f02)))))) (q (q (q (q (q (w 0x139426c84e717ca 0x2c1a0a1c02b0f5a 0x2dc609385090a16 0x1e3a5d6c02b0f5a) (w 0x12e43c082df149a 0x1e9424b85730b5e 0x464099886701d6 0x142428587090a0e)) (q (w 0x20fe03c883e97c7 0x50c5d68be3160d 0x1eb42858509035e 0xea42b841438056) (w 0x123417c84fa975b 0x1ee2246c4c50902 0xf4421384450c42 0x130c16f878f17c7))) (q (q (w 0x142c284850d0b8a 0x2f9601587ad050e 0x16bc24e82d70cc9 0x3ac0788bc90f02) (w 0x166c24681330f4a 0x186453f86270f6a 0xc9418f85090a1a 0x142c28384fd0652)) (q (w 0x123638484c50eb2 0x172421588cb0f01 0x232c41b8bc49197 0xca4192831f0f6a) (w 0xb5c5ff48cb8f72 0x1e9446585a9093a 0x4dc07580f30072 0x131428585070266)))) (q (q (q (w 0x46424687b90e12 0x2f942598665035e 0xa1c0a1802b0f5a 0x12ce2e08a7e891b) (w 0x232e2e282f50985 0x50c24684f10282 0x1eb428583250a12 0x2e1427d41438056)) (q (w 0x7ac5b581270cca 0x1eb414381430e46 0x33c04c448d8056 0x58c2468289009a) (w 0x1eb4332808902d2 0x50e0a187230056 0x50c25c82df17c5 0x142428685c50f1e))) (q (q (w 0xac3d682870a16 0x16b420e86068057 0x14343da82930c52 0x50e2838329063e) (w 0x5a40b184f103b9 0x2fc42542878056 0xc3c1cc81e08513 0x16442d98780891b)) (q (w 0x142c28683a10746 0xacc15c8be69793 0x16b41034be38a0e 0x7ac5494be583d6) (w 0x5a40b181dc9527 0x31c39d4be78056 0xac443873a97f3 0x14342d585fe910f))))) (q (q (q (q (w 0x1fd424b4c018a0e 0x141c0b681690f4a 0x8ec13e47f58a16 0x130c14382f49807) (w 0x14242e2812716e2 0xa1e5f3850b064a 0x142c28485c517b9 0x159459186f896e3)) (q (w 0x6bc267852f0c12 0x182614387ad0b6e 0x1cec0d780c90505 0x3263c786090056) (w 0x6bc46b82e50df1 0xa1c3d6852f099e 0x1cec13180c88c13 0x254c3da40c98056))) (q (q (w 0x1e4046823b0f02 0x88c283850d040a 0x3242e187b88df3 0x7e40f1820e8193) (w 0x22b43da495381d6 0x125c2d785a90f02 0x8cc13e825912a6 0x3240d7850b0a0e)) (q (w 0x254e015873b0b36 0x2f7601582330e75 0x1cea602c1f50775 0x236a603c02b04c6) (w 0x109c3da823514f6 0x1ee430c86210c46 0x14242868259180e 0x1cec14387ad0b6e)))) (q (q (q (w 0x1cec0d78b3b0056 0x6bc5814b3b8056 0x2cec3cd802b0e76 0x301c4fd87b89607) (w 0x1e3c59d8b0304b2 0x142428689530f4a 0x254e0648329064a 0x2c0e0158b510e75)) (q (w 0x2c0c5a8c1eb041d 0x3264a987230192 0x1fd63d285b10fe9 0x1ed2581c8c90e75) (w 0xac39d85ad0476 0x7ac5724c078e46 0x1c8c0648223180e 0x2fd43b840c992a6))) (q (q (w 0x254e26484d50f4a 0x196a572c19d100d 0x83a603c2250462 0x79c4074c098af6) (w 0x16bc24b4c0b83ca 0x1e045fa87a4981b 0x11325fac5990b2e 0x102607c329064a)) (q (w 0x303c31040418c66 0x1144284850d0b86 0xac5fc888704b2 0x34454186648c67) (w 0x78c2e1820e910f 0x96404c807903f6 0x8d4142827d0176 0x5142ca88870e46))))))) (q (q (q (q (q (q (w 0x188c0f081dd0f6a 0x1cec0d7816902c6 0x18cc3cd80c90056 0x2fe612c8bfa910f) (w 0x1424286823504fa 0x2fee015873b035e 0x1f3a607c0890cc9 0x1c8c5fd87b504a6)) (q (w 0x5b40b18099181e 0x5140f080d10056 0x324015816902c6 0x326319879b110e) (w 0x516284850d17f1 0x5a40b180c903b9 0x6bc60140c98056 0x221c015873b028a))) (q (q (w 0x15cc59d87228f9f 0x9f4111860117e2 0x5140d785070a1a 0x221c3c7802b0e76) (w 0x3243d286330f36 0x1822064c7cf0f6a 0x5a40b181e100c6 0x1e3c06487b90056)) (q (w 0x32609f812a80c7 0x141c0a0813b092d 0x77409fc0630a16 0x58c48c87a50b5e) (w 0x18c08c802b02d2 0x1dc43c782870f5a 0x18ce2d7813e8c13 0x58c37582df0919)))) (q (q (q (w 0x5a406481190056 0x1eb403181410c12 0x2f9c31987a5050e 0x1a4632d8690891b) (w 0x88c403825b0501 0x117c22e87fd07b6 0x6bc3ac84fd0a1a 0xddc477853306b6)) (q (w 0x121c2898515061e 0x237c3da85ab17ea 0x324304830d0566 0x1e6c37582df02d2) (w 0x254c015873b091a 0x16dc03181190282 0x2f9c31987a508f2 0x1e6c06382870f5a))) (q (q (w 0x1236015873b091a 0x18260a0813b0931 0x5a40b1812d03b9 0x2ec04c46338056) (w 0x8cc1dc828500f2 0xac39d81af0746 0x166414381690192 0x1824159848d0f02)) (q (w 0x141c03186330e12 0x5043fa87230f1e 0x1e9403186330e12 0xe640a0830e8c67) (w 0xac0b181e103ba 0x1bac16f81690192 0x18c08c82870f5a 0x1dc4172878e83c3))))) (q (q (q (q (w 0x46431986eb03c2 0x78614387ad00c6 0x5a40b1814103b9 0x1e6a187c0630056) (w 0x3ac0fc41e183c2 0x2dd42b48be30c67 0x1ed41fe82350bda 0xb642d885a90e46)) (q (w 0x1e042cc8771061e 0xac39d81e1091a 0x12a417589788f9f 0xce42b285cb1522) (w 0x17b42f9801900fe 0x13f411a863916ea 0x16dc03181190eb2 0x12042cc82870f5a))) (q (q (w 0xac39d87cf05f2 0x784246878107fa 0x1c24424849685d7 0x142c28387f50b62) (w 0x12040318119035e 0x16a409f89568953 0x12a439182eb0f6a 0x8d45ba42eb861e)) (q (w 0x1c8c2d482b30f6a 0x1c243fa813f0c12 0x120418782eb09ae 0xa1c3d680630a0e) (w 0x78424687810b32 0x201a09fc02b0e76 0x2f745ae42eb8a66 0xac39d81e1035e)))) (q (q (q (w 0x1cec06381e0861f 0x32440844a98056 0x1bac16f848d02d2 0xa1c3d6813f0f4a) (w 0x1c8c10081410232 0x326031813b061e 0xff43da85ad0c0d 0x3243b88ac107da)) (q (w 0x141c286820100f2 0x4fc3d2848d0f02 0x4ec187872303c2 0x12a4142406380c6) (w 0x1cec0d780630446 0x5a40b181dd0056 0x3cc561402b8056 0x3262e485ea80c7))) (q (q (w 0x201a09dc43108a9 0x243a09fc5150a26 0x170c45041418566 0x12720eec5090a1a) (w 0xa408941e181d6 0x122c5358486850f 0x88c20287d0861f 0x12a60f281f8891b)) (q (w 0x141e08e82ed0dd5 0xdfc15b8a3d08bd 0x182612e8a50856f 0x18e61a98561079d) (w 0x17a2375c1c904f9 0x17aa3e7c5cb07b6 0x3002408c5cd045a 0x14dc32b4849882e)))))) (q (q (q (q (q (w 0x22860ba8806910f 0x237a0eec62703b9 0x29724a9c4790572 0x1f224abc7b90b86) (w 0x1f26284850d0c46 0x153a51ec1b9100d 0x297628b85e90662 0x51a535c5c30c41)) (q (w 0x123414b4a918c66 0x98412e8658891b 0x14342e18a089583 0x155c37c4a098a12) (w 0x16b405f8987128e 0x1be639d878f03d6 0xa4e3da86290525 0xa4e14986f90f69))) (q (q (w 0x1e9237cc78f1606 0x88c33288db170a 0x17240158943052a 0x1be43c781eb01a6) (w 0x2ccc1e142938526 0x19943c084170116 0x1be63cd87b51282 0x34435a81cd1095)) (q (w 0x1e6c39d86f90176 0x8e01183c28df3 0x1be63c78b030df1 0x2ffa581c0a904fd) (w 0xa5259dc6291092 0x5b40b1894304ae 0x2cec3da80d30056 0x1e6c37c878f0526)))) (q (q (q (w 0x19945c6878084af 0xb62149c1eb1282 0x13e44a987a50b62 0xb663c087710f5a) (w 0x16b40f585c311a5 0x1b6237cc6231092 0x13dc23c88df008e 0x83426187ad05b2)) (q (w 0xebc52686e105be 0x2f2428585090a1a 0x19945c287a50b86 0xb660f586f90f6a) (w 0xb643c085b31309 0x1ed45f6816d02c6 0x80216cc1eb0df2 0xb64332810704aa))) (q (q (w 0x1ed45f6816d02c6 0x1e6c12b87b90df2 0x95c3dc879b03ba 0x109c3e0878082db) (w 0x95631187c91092 0x19941b98a670d69 0x18842318461039a 0x9fc1428259028a)) (q (w 0x9543da8235017e 0x5a4284850d0b86 0x1e6c391873b0056 0x7740b682570f72) (w 0x51612b87b90f36 0x1e3a0b4c2350dd5 0x7244264145828a 0x7760a287b902db))))) (q (q (q (q (w 0x177c1268b550285 0x18ac5ef848c8287 0x114401581430f6a 0x77439d81450f72) (w 0xa4c3dc41438e12 0x159425341438286 0x201a0eec52f06c6 0x285c5da825586ae)) (q (w 0x2acc3098bd50462 0x98c5dd884d018e 0x16e43ac84fd1476 0x1c8c0a287b90862) (w 0x3cc55b42578286 0x1d6427e84ed0f4a 0x18d43c042938b36 0x18ac2fc8bdb0182))) (q (q (w 0x11440158295053a 0x21f435a42d9828a 0xdce0a280bb019e 0xb661b982d90cc9) (w 0xb643b88b9f0289 0x1cec3dc81450862 0xa4c25c42d984ae 0x20a429b87ad0b8a)) (q (w 0xa4e309850b0a12 0xc7c0b1839b003d 0x514228802b064a 0x171426181a7019e) (w 0x2a844c086b50f5a 0xb7c1ad82930ee2 0x184442e85650ba2 0x9643e2861317aa)))) (q (q (q (w 0xc94284870905b2 0x1ee421885b90a16 0x1cec0a18723028a 0x15cc261402b84ae) (w 0x2dc441487ac8287 0x9643e2885d05be 0x1ee4218802b05b2 0x9644fd402b828a)) (q (w 0xca419285090a1a 0x514228802b0b86 0x1c24063887282c7 0x69e0b1873b028a) (w 0x255c318869d0cc9 0x514228802b0c16 0x31c59b41a7834e 0x5140d3872302c6))) (q (q (w 0x113450441638e76 0x1144194832502c6 0x51a015c02b028a 0x1564437416381d6) (w 0x1f9a0d3c0f30572 0x15bc43642578572 0xac3c7429395d2 0xb6626c87f48057)) (q (w 0xb6218fc4e70055 0xc7c384802b098a 0xe8c436872285b3 0x5163c782d9028a) (w 0x1e045fb84d90f49 0xc7c384802b028a 0x1962015c02b0516 0x4da0a2c67501de)))))))) (q (q (q (q (q (q (q (w 0xa2e1788033006e 0xb661af83550aa5 0x155218fc2371581 0x15c2192c7c30a2e) (w 0x56628281590c76 0x11041e7835b0fd5 0x56628181588653 0x4d409c81930241)) (q (w 0x118601b813486e7 0x123612686291119 0x7a227ec5b9175d 0x18320a9c0ff02a6) (w 0x17aa284c6070b8e 0x544090450b8b9a 0xdcc5b680ff026e 0x15662e985708a1b))) (q (q (w 0x7da2e9c1cd0aa9 0x7a231ac0f30466 0xb845e3463b800e 0x18a414f42bb8576) (w 0x7244f04665849a 0xba408d88068d6b 0x85e10b85708db3 0x1be630188050531)) (q (w 0xf5c51b850f149d 0xfdc2048bc68e13 0x5c09c47238106 0x140c2b840118022) (w 0x16c450f40178a0a 0xd4c1ad854e8e77 0x6ce0d986568eb3 0x1bba3b8c5d113e9)))) (q (q (q (w 0x97c13e46ef8572 0x1e3e33a847a8f03 0x15623cdc2e105ca 0x1e96170879b0cea) (w 0x1b123d6c6b50e71 0x170c4528a7504de 0x1b1440a47b58056 0x195a3dcc02b04de)) (q (w 0x6ca3e1c1c1036a 0x10409a41b3837e 0x18dc32b81b30326 0x8b42544193967e) (w 0x96c12f86568367 0x173411785f0837f 0x7ac4ae82048953 0x203c0c981328f93))) (q (q (w 0x194c0904193967e 0x1f9e17082e5062e 0x1e7c38d87df0f39 0x1e9410b81fa8feb) (w 0xe8c3cd82bb03ce 0x1e6e5178726842f 0x1eea3d2c8eb0401 0xb9c10b479b8f36)) (q (w 0xad417382ba842f 0xaee03f83a307aa 0x175c4f84805887a 0xf5401984609093) (w 0x1d7c05b827c8067 0x1552230c1c90466 0x25e4426c32f0672 0x10f404382d9100a))))) (q (q (q (q (w 0x1274013818690bb 0x61e23087c0804f 0x11862e1826f13e5 0x3c44bc821707a9) (w 0x1b1a10bc3a303ee 0x1edc39c87b301a6 0x21be01586e70f32 0x11ec09981f30ae1)) (q (w 0x6d42a885330336 0x8f432d867b0d16 0x85c18b86630456 0xcdc1d18443132e) (w 0x85e314879e83e7 0xedc1dc83dd03e5 0x7ce4378b3f0746 0x11ee31286230e65))) (q (q (w 0x85e23d82170e7d 0x1664219808503e5 0x61e0c387c10b72 0x7da0f9c03b0609) (w 0x61a11ec0ed047a 0x18f20c3c7c1088a 0x7f416089e703ce 0x3cc1db83b90e26)) (q (w 0x21459f83a30886 0x16640c380f30066 0x61e3e083a30b72 0x7f61aa835f1651) (w 0x198e2e1826f0c35 0xee173803b0605 0x61e1d188e1030d 0xf5449782fd0a19)))) (q (q (q (w 0x1d8a286c2c505fb 0x111433dc68f124a 0x4d408c80ad017e 0x540f48219042a) (w 0x3c001801b0026 0x192432886670a1a 0x2cfc2dc86750caa 0xee419b83dd03c6)) (q (w 0x110c1d18599076e 0x2b632481528007 0xb141ac835503e5 0xcc056866b0cea) (w 0xcdc00180050002 0x16641db83b907ba 0xe59f83a30b72 0x1e743998a350e35))) (q (q (w 0x61c00187c0815b 0x1ad4222886e8007 0xe8c2cc83b707fe 0x1da001c0030f82) (w 0x27452040778136 0x4e408d81bd14ae 0x4c00a8373026a 0x2fc03b863d0036)) (q (w 0xcdc33a83170ca2 0xa0a00acb3f0886 0x5c00a409b863e 0x1f041ee85b90006) (w 0xe8c2cc83b70772 0x27617383d4802b 0x7ce000815392f2 0x40a9835907a9)))))) (q (q (q (q (q (w 0x1c3c137885082a7 0x160c10b81eb0e4e 0x8540f58724842b 0x4c09a81190cf6) (w 0x1dc31e800f0036 0xc5c2228427167e 0xedc19b8153002a 0xc00b83b907ba)) (q (w 0x2cfc3e081870b32 0x1f0422185b90746 0xa2a001c7c10866 0xec5b683d505da) (w 0x1f404187230066 0x19d433086490cde 0x1ad420483b30746 0x16e459f83db0886))) (q (q (w 0x7ac4a58692802b 0xbf210ac7250f4e 0x54c4bc86490ca2 0x10f42218019132e) (w 0x1ad40e4884d02a7 0x541da8b3f0b72 0x198a00ac5990746 0x866393870f0baa)) (q (w 0x28bc36287c90e7d 0x5410b82190b5a 0xac03c8427042a 0xb1603e8722802b) (w 0x5217eca650065 0xc0c387c1088a 0x1c3c31282188007 0x10cc00140158e4e)))) (q (q (q (w 0x34c10540038f82 0x85c378879f0e7e 0x34c47482988417 0x1494089431f8056) (w 0x14360e4855487bb 0x1c9a335c0ab1605 0xac135420b8416 0x5be015816e84d7)) (q (w 0x215a33dc02b1015 0xac42947238056 0x202e01588928f93 0x204a374c02b0dd1) (w 0xac40a48138056 0x2136015896c902b 0x2572124c02b0491 0xac46c48538056))) (q (q (w 0x2e015800a90af 0x60a0b0c02b02c1 0xac0ec41838056 0x21be01588e883b3) (w 0x27f2363c02b0d8d 0xac48f48938056 0x23660158b7691a7 0x1fea474c02b14e9)) (q (w 0xac5eb47fb8056 0xae015812491d7 0x28e05180a70171 0xc7c14e81a31015) (w 0x1874053c62701a6 0x218248fc627024b 0x1e8c2f881e30b62 0x13fc2828721002e))))) (q (q (q (q (w 0x218620587b28be3 0x170c13789151691 0x3fc019494183d6 0x288c3e186450c6e) (w 0x16e42cc83a3064a 0xce42548b3f030e 0x2cfc0c385b902a6 0xed4041807d0f82)) (q (w 0x3fe2cc83a30816 0x17c2092c86f0249 0x16641d180ff0816 0xc03c81870b72) (w 0x6bc14a40ff9252 0xc96005869a82a7 0x1e52001c0ff0005 0x23cc2f940ff8e76))) (q (q (w 0xa2a254c5111386 0x141c05183d5032a 0x201c338863700ba 0x15c202ec5b90cf2) (w 0x121424180330c76 0x17ca051c3df0f9e 0xcc077848500ba 0x16e450886790c6e)) (q (w 0x2cfc0c380a30886 0x20bc041807d0f82 0xe8c1da800310fe 0x26942cc85b91422) (w 0x102c505405d8816 0x23aa02ec59900ba 0x102c2f940a3929a 0x28bc38d43df8b32)))) (q (q (q (w 0x1f41db45f18f3a 0x1eba31dc5990746 0x191651787a512e6 0x189c32282190e49) (w 0x1cf2056c0ad0f36 0x3ac056870f17ca 0x19e431b80330a0e 0x109c59f8443087a)) (q (w 0x1114056c5b90866 0x1f0416082bf0c76 0x1e402e8003030e 0xed41d18599076e) (w 0x58210cc5990746 0x18ee12685ad14be 0x1c92322c7f50e65 0x24d43494015802a))) (q (q (w 0x1236069848d0c3e 0x1cfc10b88531119 0x2b239dc6c50e7a 0xee403c807d0106) (w 0x5439d848d0812 0x109c2cc83a30c8a 0x17410c843307da 0x1f040c380030902)) (q (w 0x20e3e08445025a 0x141c1ea81c90515 0x19c403e863d015b 0x110c21e8679062e) (w 0x21fc59f87c10b72 0xed415f82c1076e 0xc2cc83a30106 0x23ac4a682488433))))))) (q (q (q (q (q (q (w 0x170c2ea889b040a 0x16b436d879f03d6 0x19161bb8b28891b 0xa2c05c825b14ad) (w 0x141c33883d5006a 0x29405489970cf2 0x16e41d18409058a 0xf6c0418003167e)) (q (w 0xb1201ac7c10886 0x2cfc1d980350076 0x13da01ac7c10886 0xb7c5f7830d0942) (w 0x1a4c1ea8047014b 0x2e42dc80ac8173 0xafc30f86790ce2 0xd41dc82b30572))) (q (q (w 0x16e42cc83a30886 0x20c0018481167e 0x1f0402e821907b6 0x22434c4035825a) (w 0x24c23740ad891a 0x1f8c44980e3040e 0x2e60f585ad0c46 0xe8c03c82fd0589)) (q (w 0x29215fcb3f0b72 0x1d6c07583d50066 0x1d8a052c12d040e 0xae43ba80a50112) (w 0x102415f83b90566 0x2b40f581fd0172 0x16641d180350b5a 0xc2408b3f0b72)))) (q (q (q (w 0x8641f683db0106 0xd63e084271512 0x2c6c296864508d5 0x1c9439386230b86) (w 0x109c0c380350e36 0xfb4544808300ba 0x1f0422287c10432 0xe541c789f0806b)) (q (w 0x29600586968107 0x58406984330f31 0x1edc3d686e70c4a 0x1c8400184810f82) (w 0xd43d9812d030e 0xe3e0844500ba 0x1af4380886f123d 0x22f443f8774806b))) (q (q (w 0xc38683a300f2 0x22dc01a405d934a 0x16641d1870101a6 0x21fc34340358006) (w 0x5862cc84a8815b 0x1bb4092418780f2 0x61c3ce862701a6 0x92c135418780f2)) (q (w 0xa620fec29d053e 0x7440ea880b04d6 0x61c4d241fd83fa 0x1c2c47086f2830f) (w 0x205a10cc0030746 0x220a15fc43311a2 0x270c31f85f303ea 0x166403c88bd0a22))))) (q (q (q (q (w 0xafe15f89a50902 0x1e445e887f0ee5 0xafc3ce80d3076e 0x61c10c85990746) (w 0x1720c3c433084e 0x10cc0c3879f01a6 0x2a5c0b0873c80bb 0x5845f9870e82c3)) (q (w 0x48c405405d80ba 0xa7c0ea826a82c3 0x10cc01a41878532 0x2143794035884e) (w 0x1c341db80350433 0xd600185990746 0x39c0718b570dbd 0x189c0698124857f))) (q (q (w 0xed41598742824b 0x16c456e893b0446 0x10cc3ca879d0212 0xafc09285990746) (w 0x205a092c42700f2 0x171c33142bf810a 0x189c0c382230bda 0x166439286c10e36)) (q (w 0x9bc14a42c5884e 0x6bc2f982958446 0xed415d885d0d96 0x21c2dc85990746) (w 0xed217ec43d0886 0xbf445e87730576 0x16e42cc83a3087a 0x10cc15f82c5167e)))) (q (q (q (w 0xd403c805d024a 0x24ec1118742824b 0xaee08485b115ba 0x1dd415d88050e4d) (w 0x10cc3cf80d3117a 0x1eec3d483b50566 0x16641d18079024a 0xd459f805d0b72)) (q (w 0x39c0728924806b 0xd601a89a4824b 0xaec162c0850e1d 0x1e41d183b50566) (w 0xc37a873d0e6a 0x269402e80350b32 0x19ec0f687fa806b 0x93452f8201040a))) (q (q (w 0x91c3fd405d8b5a 0xbf6005867e8577 0x24142398411071e 0x34c43f86fb161e) (w 0xee600183a30e02 0x91c13587fb0539 0x18fe3128187049e 0x18fc00488bd0159)) (q (w 0x2b603c805d057e 0x20c42a184b1028d 0x185c0ae81d50202 0x107419189cf0a52) (w 0x61c1a480d3012e 0x1f7c02e8a5f1432 0x18942ea85ad049a 0x1b0440b863e80bb)))))) (q (q (q (q (q (w 0xee405683b6812f 0x18942cc83a30866 0x862056c427006a 0x18741db8079014e) (w 0x1c0c380834504d6 0xc2cc83a30d7a 0x9ac14b40a78c4a 0x91452f83450ff6)) (q (w 0x18942d6824d00ba 0xedc042809680bb 0x2b421980a700ba 0x109c2cc83a3075e) (w 0x2141054097806a 0x176409e40a780f2 0x1a7c3fd8183048a 0x16b4126866503a2))) (q (q (w 0xa6413487fa815b 0x1fec4dc413d853e 0x61e09e8247109a 0x25c5d080a7076d) (w 0x25e01a85990746 0x287a053c10b0295 0x1b1410cc5ad10a6 0x1cfc4d282c500f2)) (q (w 0x25c2198035042e 0x25e11a85f2806b 0x2c7214bc56903f1 0x2c34942bf89de) (w 0x8941188658858b 0x7cc03e86368773 0x8ec2f941f38cf2 0xa5c2f646458672)))) (q (q (q (w 0x166411d88388ccb 0x16e41d181f28cf7 0x10f432281f38032 0xed433d8a150886) (w 0xd44d285990746 0xc6409385428c8b 0x23ac02c820f129a 0xbc100818b102a)) (q (w 0x17743498009020e 0x7ac2e188bd01a2 0xacc30f8a97009e 0xed4001870b04ee) (w 0x109c2cc83a30902 0x19143ce87bb006a 0x2a5c5af418b8866 0x1914385818b0f4e))) (q (q (w 0x21ac392418b8006 0x16641d186450316 0x39c07182068317 0x17542e180a28c3f) (w 0x188c55e88928147 0xe8c35e870d0e02 0x7ac2d680030b32 0x187c31182188c8b)) (q (w 0x1d8c54b85ad091a 0x109c21986450d3a 0x7a42ac42198316 0x1a2c2418227132e) (w 0x154c2a88281065e 0x344351807d039a 0xed44d28b3f0176 0x110c2cc83a30b72))))) (q (q (q (q (w 0x2c6c29685df087a 0x214440a817104b2 0xd4219871b0c46 0x1b04213818b0b86) (w 0xad40f940358432 0x22f444187150902 0x1bcc221843d006a 0x1e410c8b3f0006)) (q (w 0x16641d183b5134a 0x1c9a01ac9a5010a 0xe8c10c803510d6 0x28c12440358b32) (w 0x1c2c45e877280fb 0x16c408482be8147 0x7a631381fc8317 0x11ba0f9c40b0069))) (q (q (w 0x41c34c42198c46 0x2224128807c8907 0x120c205879d0b5a 0x109c00187010db6) (w 0x1f60f58433006a 0x802241c81514d1 0x2054080848d9712 0x170c0f5820f012a)) (q (w 0x404022848c8ab3 0xc05c870a891b 0x1b84296890a8c8b 0x1ebc08c85c3041a) (w 0x17741d18559024e 0x24c376821501a6 0x1f40f980b90c8a 0x1566213803507da)))) (q (q (q (w 0x83c40a848d0d25 0x123637685c303d6 0x46409389190f5d 0xc10a80a3091a) (w 0x28c04486928147 0x7cc32280b90ab2 0xd41f6842700fa 0x11ac1bb8abe80fb)) (q (w 0x109c06886a307da 0x14b423787250c46 0x1c9400a86231636 0x170c219871b03e6) (w 0xd41f6842700fa 0x1f612d8806802b 0x201a051c1250d8d 0x9fc0f2817304be))) (q (q (w 0x21457481f7050a 0x1ccc246c0bf0466 0x109c221840908c2 0x2cfc00a803507b6) (w 0x15660f984330f3a 0xa744b781d510e9 0x189c137813d0cc6 0x27bc05083ea8c8b)) (q (w 0x1cb4235838f072a 0x21c233dc57901a6 0x23642d4867b05f2 0x170c30d827504e6) (w 0x1cf436285d50c46 0x2141f684270746 0x34c01a840b002a 0x110c24642738ab2)))))))))) (q (q (q (w 0x9ca33dcb3f04eb 0x5459f83db04ea 0x1bd2139c0350812 0x1cf213ac70b08c2) (w 0x9d410c86ed0c8a 0x7c41f684270006 0xd420580150ab2 0xf6c204867b04e6)) (q (w 0x222200ac015006a 0x61a10cc5b10212 0x10cc3cf821701a6 0x1d8a139c6f10e7e) (w 0x1eec001870d0d3a 0x12322acc01503e6 0x1d841ed84430812 0x1eec13985590e4e))) (q (q (w 0x54001870d03e6 0xdc42264015806a 0x1f0201ac851114a 0x2d7c3ca4015802a) (w 0x172c1f041f38e36 0xf8634e869884e7 0x1d7a204c26902dd 0x10c44fc448d839a)) (q (w 0x1f0422280148ab3 0x1a5c2788906802b 0x19ee0938b6a8c8b 0x1e72056c6290159) (w 0x28d4376469f945e 0x6cb81c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(3,1823994134176776196),(5,119860593524869),(6,9664757776),(8,468400752277233669),(10,58281096306773),(11,531488534885449778),(15,62871669684270893737582734),(17,990909025943101573),(19,604186074244249544311061151885),(21,1040433780048076967),(25,35667148993257142550298631),(26,77380661434359819741642942),(29,3837314620635906121735),(32,21763099804354644795244548),(45,553999385324347465),(46,77078356052849585382924457),(49,4280131070491999248425),(53,7674566190327676371077),(55,69827377815646),(59,45083332345875),(62,2150158270771006118245676999884844),(65,9371959419221405409406),(75,4612208495363965329461),(77,122106193731489567594643488),(78,531472590289051655),(81,140204712665248),(82,1035947774888738918),(83,8560320667435773526149),(86,76472859994752709825937568),(87,2150163222531163259764026676248593),(92,9408979012007554154677),(100,572025879938302012),(108,172883050658942744867023392294504266973228),(109,38387748641262869798314016),(110,69826371108951),(111,1071984270167023791),(112,1098994319703179412),(125,10773132750418941878276),(126,10773348923201055662084),(127,8264988121267560022112),(137,810742502202318980),(138,1026915284316102788),(139,1026919682631049348),(143,1324083581899038726),(144,1324114368627269638),(146,17114341539),(149,126455515512999),(157,572010485164728400),(158,9445602263832808669344),(159,269902968825080357342314709038),(160,117107921231941),(161,9039976579837755703462),(162,17614319690372888063741565640026431525),(169,869299194304921649),(172,120896935915540699075215378),(173,1751958533056086060),(176,7121294492298605027490),(177,792726454290939941),(180,562985691710398505),(182,69825498456105),(183,102266259734690),(193,633901773675207329297907171490),(195,9445872482559229968544),(197,1040457421158785193),(201,144297005627689582487645614026992335765508),(203,35667149065325183559393312),(210,77379812613877415105822880),(211,3726625148993387438100),(217,563013729055580196),(219,4362461201),(223,1783483730917580844),(236,869296994543485073),(238,4686004476659773456422),(240,9003074083391570214949),(244,77077322904560024413290656),(249,8264902534729476866100),(251,32988905898004),(254,77380661164108104280064160),(255,900801844728102964),(256,103366241058964),(261,76776124264632270153318452),(266,1134988478280138804),(267,1157564200911634496),(268,125906699329705),(286,29140078370836),(290,1031430430090764457),(292,1139514621721690274),(298,2251609936497483573855380341899308),(299,35062686146501874832449572),(309,1148524020670759074),(313,4612109407376003186714),(314,9408839369076446330920),(323,810742502202318997),(324,8523358256),(325,807168341448865030987638505513),(329,53332018733109),(330,1148524019664027709),(331,554006529867948068),(336,1081411),(340,224307217989731),(341,13221773444),(342,13355991172),(343,14161297540),(344,1859716),(347,287233524912201913119432843296),(349,9334921799940844101794),(351,9003051565391419875492),(353,11953868503918762827780),(354,1135026966690889852),(355,11953940565911115702276),(356,990909029768831124),(364,57180980633648),(365,1026932878649892996),(366,125359158239381),(369,531481387455864905),(373,2251609940426824538008949281472556),(375,12027664488512367419431),(376,12027736546106405347334),(378,13826064583),(379,15436726471),(382,981897982156013608),(387,3837283095438514528273),(391,5922750837791199965689772211765252),(395,15053020595190753755202),(397,13758644356),(399,633902377437019264621860896916),(400,13892862084),(402,981897982156111924),(403,14698168452),(404,4686036009552672604239),(405,119860593524899),(418,1148557008569901229),(430,69824827482185),(432,9335178524913699397813),(433,69827176489054),(441,88859885123832280323784710),(470,14631469267),(476,14905446628856040955950),(477,50583239688212),(479,9408911461862038323398),(481,120960574849172),(485,9445872501804441968788),(488,6308945990),(491,1153060608667254972),(494,76473302878739515617616004),(495,68726725189692),(496,1139533863175135328),(503,53332421550112),(509,53332018831392),(516,869299743121309858),(527,138553499295956),(530,7859218307238809895077),(533,1013427027099844741),(538,7859258830834329436192),(539,53331683303456),(555,995348850271715360),(560,140204712902849),(573,1157565308946088000),(575,15436906723),(577,77078097600253827470401698),(582,35737684934673),(583,633901773896676369315980345541),(584,2535571103424878000936832075251758),(588,1062977070777794724),(591,1071984270166614182),(596,54709354136821520258605148),(599,1076488417872240814),(601,9408979019154983493822),(603,131404995559591),(606,1071984270166769830),(608,69825901404230),(617,13355434071),(621,563005483657994257),(638,69826371084375),(643,463926292795170823),(644,5132053815797784654234915712122974),(645,563013732343971899),(646,486445939729899561),(654,4612154448320548937801),(655,563007134804353069),(656,13429788191944442740780),(659,73752924623204367514050724),(660,130307430383788),(661,138554371571884),(668,13503584176538181550126),(673,131407076245678),(674,139654017433774),(684,69825498636373),(685,68725651431484),(686,1004356049392238624),(688,69825297277007),(689,6308945971),(713,69827377815649),(745,486445939729899537),(750,1148555906575147156),(753,309522188570411273565680205885),(760,8265010621122144370740),(765,8781690634855623934039),(770,56631157776457),(772,572022031244599355),(777,69826371108926),(778,68725987065921),(782,1153061708313116862),(783,134152566628500),(793,743157714217508914),(794,454899300049428500),(795,1787965337157812228),(796,4686004471161141469263),(797,77380587534764394274947232),(798,1842008532686258180),(799,9408978994411810865312),(800,32038674249289998237229062),(802,8338833653704812429414),(803,3285285),(805,15089670863666976956420),(806,3252519),(807,3285287),(809,3350823),(810,14352044320389790793794),(811,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(815,3350833),(816,14499618272979467206722),(817,1153061709118423233),(818,4612208486565724725284),(820,3252549),(821,51131653275669),(824,3252551),(825,3285319),(826,14942340130748496445506),(827,76171071275208273185276037),(828,14610298737421724516418),(829,127006345150633),(830,140204713033921),(831,11275370536),(834,15301902436),(835,13422854216),(836,14228160596),(837,307042076661112988414421516332),(839,12885983296),(840,1652879341253935148),(841,16912515196),(842,1081430),(843,15436120166),(844,15033466976),(845,12080676916),(846,139100369002629),(847,8265010639265697071200),(851,40136738152465),(858,58830851940393),(861,9335097462319832539309),(863,8523251537251001966679),(865,1044945627622998087),(867,1148557006153728160),(869,106115020120188),(870,122603466055762),(872,1153027620096835729),(874,122602056654880),(876,144296839210555928168030771995941166981159),(878,8560104498502420471974),(880,77078245480485827631571026),(882,1153061705090981983),(884,77078356084364336608592032),(885,35738289143849),(887,633901768398830479986183807017),(892,42540427918928269018173440490214441054),(900,42540427859497475283016244316735316036),(905,3984965149811403989012),(913,76170886956420413016080517),(917,9003042556542897651821),(931,567040920524460993512635007036),(933,3984965149812410720297),(935,3837377668281373466665),(937,9335065928324670046356),(939,19275956037725488262696618095085256710),(940,59380607868999),(943,35737685065760),(945,17046732926),(952,69826907979835),(960,35738154827823),(967,262474119626695511910847709250),(978,7121258459652959666300),(986,9445881522748464136256),(988,140200551743552),(990,4353895523839958990921),(991,572025880072405054),(992,6308946005),(993,1783483730447704105),(994,69825297276990),(995,9408852908468268966048),(996,76171329691790631067287748),(997,1153061708313116883),(998,9445881522748330311893),(999,563013732344258651),(1000,69827377725500),(1001,9002970490153102114949),(1002,959382182841196677),(1003,4353927054535982620742),(1004,9408979022452780179644),(1005,120960574963893),(1006,9408979022453115945148),(1007,1148557007965921461),(1008,9408852909568585900192),(1009,9408979012007419617453),(1010,60480052396080),(1011,17614096576439003086086871210206224390),(1012,73753182891143743537709225),(1013,572025880072536158),(1014,959377233696596128),(1015,9445872513898734166197),(1016,9003024534998502449353),(1017,9445881522748867313852),(1019,1026943867390058592),(1020,69827377872958),(1021,869296994543542434),(1022,5132068673494926748087891515539488),(1023,139104663273524),(1024,1143996227424780340),(1025,69827176415294),(1027,262470492037476332793191841836),(1028,47834460618772),(1029,869298644079460514),(1030,4280113054991763529764),(1031,2150190453584585897409895756611588),(1032,563013732343963701),(1033,105015844151461),(1034,140200551743650),(1035,810736450055700532),(1036,954851638131720256),(1037,123705863356480),(1038,88517129191488),(1039,127554691555464),(1040,1153060607592603709),(1041,572022030171070526),(1042,522464290582978580),(1043,1148557008301629628),(1044,69825901346878),(1045,1153060608667254963),(1046,4686004476659773489222),(1048,8560158544446727987336),(1049,572022030171037758),(1050,563017031415988277),(1051,69827377766453),(1053,563017031416029244),(1054,88515048603696),(1055,10737590281),(1056,436900847076114449),(1057,35738154696721),(1058,8560320698775009566884),(1059,522463190534496276),(1060,9372085538152712339582),(1061,69823350833184),(1062,1139516821281816738),(1063,9445881522749001547998),(1064,9445881522749001416894),(1065,9445881522745175875746),(1066,9298226493818341236872),(1067,77378373754332164943773841),(1068,11990861078954968186946),(1069,37783211994028203464687652),(1071,76473561146694288360972484),(1072,138545646510165),(1073,9224471042172615540923),(1074,3837377660034230853670),(1075,454892702644117542),(1076,572025879938302044),(1078,53332018872373),(1079,631417429234200762587020525716),(1081,35738288988192),(1082,1148555905367113890),(1083,562985691106377760),(1084,563017031415767085),(1085,97311141625888),(1086,53332622442513),(1088,4280059002999135305748),(1090,4612100396326712680468),(1091,14610393324560650289196),(1092,134153036538020),(1093,554006529867948052),(1095,4612208495363965493268),(1096,4612172464368527114300),(1098,563013731270418492),(1099,563000536661000252),(1100,454899300049428518),(1101,1098977826827509908),(1102,9335097462319832473764),(1103,4280081520999218651204),(1104,2150158270771006118243477641109550),(1105,887272904441110610),(1106,9445881522749001547966),(1107,8560320698775009263749),(1108,68727664844892),(1109,563013731270230067),(1110,563013730800468021),(1111,1031445275242299525),(1112,1144006670839177256),(1113,1040437078246555688),(1114,53332153114677),(1116,6510329948),(1117,563017031415668781),(1118,110512261300372),(1119,76171329511625752231428244),(1120,572024230804963375),(1121,9003056068993060806820),(1122,120960573808661),(1123,130299510718512),(1124,69827377684545),(1125,8781690634858309157030),(1126,4280131071041755045924),(1127,563005482785480745),(1129,1139534413736198289),(1130,4353927054535982473286),(1131,495453140528324678),(1132,633901773896676362166604251298),(1133,68727664844860),(1134,1044962122311188646),(1135,68726255534148),(1136,68725181661237),(1137,9408915964908889538722),(1138,77380070868302693309612176),(1139,572013782424223761),(1140,9445881522748464136354),(1141,77078245480485829779751074),(1142,9003074083391569952837),(1143,4353927054535982620710),(1144,69827377668156),(1145,99515734925349),(1146,604186074354943536044875022504),(1147,139654017376430),(1148,4353900032387120152614),(1149,12147925076),(1150,68723839320096),(1151,1098977826827403397),(1152,4538430527368699109446),(1153,9445746396615486808224),(1154,9445872500153832251552),(1155,1044962122311188649),(1156,9076870067985174544455),(1157,60480052568102),(1158,4612208493165546078244),(1159,117111142907997),(1160,468414497984487432),(1161,77380587633871627382128813),(1162,9445840957362442461344),(1163,127006345150639),(1164,463926292795432998),(1165,8818075149170713051206),(1166,4353900032387388612646),(1168,69827377741886),(1169,69827377684542),(1170,140200686010534),(1171,9076843046387409870919),(1172,68725315903508),(1173,126457260343401),(1174,1035944471051493460),(1175,56630687973449),(1176,68725181661204),(1177,117112082825397),(1178,110513066606725),(1179,69826907922514),(1180,124807187701924),(1182,9445809432165856174240),(1183,59378527240209),(1184,77380661330747888367894688),(1185,105011884302423),(1186,35667370430758768689618982),(1187,69827176357953),(1188,1135012671898640556),(1190,135255970693295),(1191,1153061709319389359),(1192,896281203341713490),(1193,563006585048834121),(1194,571992890830880800),(1196,9408965512753543889007),(1197,1031445275242807497),(1199,633902378211985178799935684770),(1200,1134986279256465449),(1201,954842291477291049),(1202,900799095143538729),(1203,1026899886588960809),(1204,9445872500154369015956),(1205,1153045214430232671),(1207,138551150149807),(1208,77380587633871626778149068),(1210,9002970490149545255045),(1211,62871559093858649999335506),(1213,864796143695265936),(1214,9261364533069014925476),(1215,125355601207437),(1216,463922444504809545),(1217,8389402718),(1219,69823350931488),(1220,117109263867944),(1221,59380540940324),(1222,8523358261),(1223,15302557813),(1224,157908300264026684373581145366796356141092),(1225,8486403092793753395252),(1226,119990241451739539671891972),(1227,14942340133497879494722),(1228,1035926878865449012),(1229,35738288914449),(1230,8560194581489345691780),(1231,1044945625341296772),(1232,1153060607123661005),(1233,1098977826223325317),(1234,50583374045204),(1235,125356406022196),(1236,139653278580841),(1237,15302459497),(1238,138553766936681),(1239,16913301571),(1240,990909026882715780),(1241,15302295669),(1242,9408979013657022865618),(1243,454896551270432809),(1245,9003002017000365129797),(1246,103908211294240),(1247,1098981675319574661),(1248,14315051745353585434628),(1249,4612172464368527310884),(1250,69825498669088),(1251,527417167196472924055941169220),(1252,6678284360167790911561),(1253,130307430383781),(1254,130307430523045),(1256,382843355748802580),(1257,69825498677280),(1258,572022030372397118),(1259,15053020599039849799746),(1260,495453140394049613),(1261,53332488708128),(1262,9445881521099733065823),(1263,35738154770464),(1265,16040657095),(1266,1139527817807634633),(1268,130307430523052),(1269,617050326775963684),(1270,9445872510600199241915),(1271,981897982156210240),(1272,1144034165945630846),(1275,69826908004411),(1276,6510329941),(1279,1157564206750924981),(1280,138546250604604),(1281,69827377799228),(1282,4612154448320481894436),(1283,123314344747334449425301536),(1285,68727262240860),(1286,53331616145440),(1287,563013731270271035),(1288,68727262117947),(1289,572024230804594735),(1291,572022030170726447),(1292,9408979022453853921468),(1293,1013427027637182597),(1294,25390246441303524251942918),(1296,522476387627212836),(1298,563007134804615245),(1299,126459138875433),(1300,4280131071041889673252),(1301,990909028157898884),(1302,35667149065323536439697440),(1303,139101174407316),(1304,11953868506667541897220),(1305,4280131071041889673284),(1306,139101174407332),(1308,69826908086366),(1309,69825297129531),(1310,2150158270771006118245676664365100),(1311,134702322122836),(1313,9445872513900345000045),(1314,1031427681311695017),(1315,1026940575633997924),(1316,1613989),(1317,68723839295520),(1318,5839167558),(1320,572022031244574779),(1321,76171329655755785862004884),(1322,563013731270484028),(1323,14905446628855839596585),(1324,119860593524822),(1325,77078245480477032680317118),(1326,4612235521360984342605),(1327,134153036538019),(1328,562985690770808864),(1329,4353900032388126875727),(1333,1148555359906676926),(1334,8523620444),(1335,4612235521360849805365),(1336,14966915271),(1337,463926291520200745),(1339,1139534415078654100),(1340,4612154448318535573557),(1341,67627884724311),(1342,125355600715816),(1343,9408979023553499766974),(1344,53332622778400),(1345,99516540919941),(1346,88517196365909),(1347,4612154448320481591313),(1348,6510272597),(1349,32988906012692),(1350,3837386685927331012676),(1351,6308946002),(1352,435805977069264160643717963826),(1353,1026937825176912004),(1354,73752887527039391577047172),(1356,88517196365916),(1357,69826236964912),(1358,123160269398222),(1359,6510329936),(1361,103912372183072),(1362,8523620425),(1363,53332488675408),(1364,959370086871089300),(1365,103912372674652),(1366,53332018855968),(1367,53332622934089),(1368,53332153073696),(1369,53332153073729),(1370,572025878461734974),(1371,157908632631880289472034510006674132418596),(1372,8523620437),(1373,9003042553245503996105),(1376,14905541226988472623148),(1377,522476937315917860),(1378,563003285842878496),(1379,4612208486566060204064),(1380,563005483121025065),(1381,74357498236005667636306086),(1382,1098999269653364869),(1383,6510329873),(1384,6510313559),(1385,8389402711),(1386,43985364631620),(1387,74357719601440902302261449),(1388,9408884439714182586569),(1389,55529833930793),(1390,1031427680908943508),(1391,69825498636355),(1392,69823350833169),(1393,69823350775825),(1394,2251609936497372893390938420232236),(1395,9445881514501254799550),(1396,46733606690866),(1397,70126147096801536703266948),(1398,567040920708928434249730523196),(1399,604186376475677435718452682900),(1400,73752924596187168735658117),(1401,1031441426750709908),(1402,14610321265866765189166),(1403,14647165178680061501444),(1404,1139534415078768788),(1405,121502545141792),(1406,1098995421161300116),(1407,53332622934081),(1408,1013427027905642644),(1410,1153045214429700177),(1411,1071984270166999206),(1412,671100120179580978),(1413,4280099517803394138117),(1414,1153045214430617760),(1415,1139534415682830529),(1416,69827377815614),(1417,1031445275242733716),(1418,1031445275242733749),(1419,1044949476249731241),(1420,35738154827793),(1421,9408979023553500029150),(1423,9408852908469007302810),(1424,1153061706366836926),(1425,35667370430758769427931209),(1426,495453138514878481),(1427,9335097462319832506541),(1428,495453138984640553),(1429,4612208471721847963684),(1430,1062977070777794597),(1431,53330676457520),(1432,53330676531260),(1433,108312633966725),(1434,1031445275242807492),(1436,1044962118485704840),(1438,35738289086505),(1439,67),(1440,626473226745130336671731679280),(1441,105007723020336),(1442,4362567728),(1443,4362567721),(1444,9076834016644946051240),(1445,1139534415078768836),(1446,1148557009039925461),(1447,117110136520868),(1448,135252682383526),(1449,51682885648454),(1450,139102516682933),(1452,125906229428372),(1453,1787985130246430726),(1455,125906229469332),(1456,8523301078498788278405),(1457,981901280825409620),(1458,35667370430758769629257801),(1459,139654017433777),(1460,9408979022453182972082),(1461,127006345150630),(1463,123708011348104),(1465,127008962560169),(1466,4612208489316181639228),(1468,4612208486565254938669),(1469,16040902799),(1470,9445863504498644082848),(1471,53332153016352),(1472,8523538497),(1473,135252682432678),(1474,125906229543045),(1475,53332153016385),(1477,1107991623152033961),(1478,959366238378991749),(1479,1008923427472842921),(1480,53332488560657),(1481,4362584124),(1482,68725986893841),(1483,1153027620231053457),(1484,5111771404078734273024585582575749),(1485,14295728309),(1486,56631359103049),(1487,6510329929),(1488,17046446175),(1489,6510272585),(1490,121502545141840),(1491,563005483657854993),(1492,139644487041056),(1493,631419243840446821342454792354),(1494,36876591452319023966339091),(1496,2576128491667288936085707345477676),(1497,77380587633871626241147053),(1498,53332622811168),(1499,17614238560735380151456110419145769004),(1500,8560248627436069126277),(1501,69825498456124),(1502,109957673042001),(1503,130857387729065),(1504,1026913079789002789),(1505,9298059812248247607377),(1506,1008926177124515936),(1507,262470492037476332790507159556),(1509,4280099517803394310164),(1510,1044931881915957381),(1511,4686022498755199959119),(1512,4353854987594686390345),(1513,105565801316527),(1516,563003286044188737),(1517,120960574890117),(1520,4612208489316181753876),(1524,3837377660034230853640),(1525,117111143178419),(1534,117108726890629),(1538,3394583752918373408805),(1539,15089914069593136472110),(1540,135256373444774),(1541,2150190453584401461496005454520324),(1542,8707908163813708046500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91427987fb029d 0x9b4204473b8212 0x16b452f80ac8813 0x1d6e05d89868e87) (w 0x191615886450d0d 0x183a3cdc1730509 0x5e40fc47ad8a6e 0x2016509827c8feb)) (q (w 0x522417c5370aa1 0xc0241ccbcd022e 0x2dcc3d543318662 0x288416f82ed0f46) (w 0x1114306485d87aa 0x5428085050b72 0x49c25387aa90d7 0x21c628185010232))) (q (q (w 0x2dcc3d182b9090d 0x16e42cc8b230f56 0x1c1c281850109fe 0xbc243fc003002a) (w 0x193c339811f094e 0xfb405c886085e3 0xbc40ac8075134a 0x10cc16f879910fe)) (q (w 0x16641d1857107aa 0x55c18a85050b72 0x1edc00185030a02 0x109c00a872110d6) (w 0x191c07d885c8173 0x2e4002800102b2 0x5542dc85990746 0x1f0400a80030e0e)))) (q (q (q (w 0x11aa002c0850007 0x11141bb87b70c46 0x109c28084ff0a9e 0x26941f684330f32) (w 0xc47087b3000a 0xe3e080150746 0x12ea002cacb097d 0x19dc24c401591ee)) (q (w 0x3ee5c5880a8173 0x3ea0aac1011029 0x41444e40fb83d6 0x5662198afe82af) (w 0x5ba178c52f1201 0x34c0564315913a 0x291449c8314815b 0x52c0a7819f0492))) (q (q (w 0x67e084804f09e6 0x11aa18aca990131 0xc6418e8341089e 0x20ba281c9710bfe) (w 0x6440b746479426 0x19ce2cf8be08c9f 0x2ada248c5170921 0x170458d46778aca)) (q (w 0xf8c20e485d8a76 0x2012430c349083b 0xd9417b480584c2 0x21fe186831110d7) (w 0xbd2441c2e50981 0xb4424c488d8a76 0x201a449c4f30216 0x2bdc0df489d8a6a))))) (q (q (q (q (w 0x234631b81be916f 0x23de17682e9178d 0x2dac0f788e3093d 0x238e1318828893f) (w 0x60a3dec5bd0f79 0x16f41e949018342 0x24e61a2826a923f 0x175430c837110a1)) (q (w 0x1d5e11e87569277 0x20860fb88210e25 0x45a4a5c5bf1645 0x6140894957849e) (w 0xa7c59384088227 0x24f406f495d8532 0x2574127884d0812 0x14d433b493d88fa))) (q (q (w 0x1dc430986110a6e 0x12541ee849a8cef 0x139c53e43dd8b52 0x25b627386fa92bb) (w 0x1c044b9c0d31279 0x156427386bd12f3 0x2616001895d098a 0x4f24d2c1ef16d5)) (q (w 0x26e6262804f103e 0x1e5459c810b133d 0x207c4dc80d309b2 0x4f24dcc4c5009e) (w 0x1b3c3b489cf81a6 0xc4c285591372 0x207c3fd814c9373 0x22d44b9876893c3)))) (q (q (q (w 0x278402789ab0d9e 0x26e412782470056 0x25ce00184c5130a 0x1c12436c86d0f2d) (w 0x34c436498589ce 0x1b8c4c2818710db 0x25ce00183a312e6 0x1af24dcc4e70e19)) (q (w 0xaac1ee49e789ce 0x214449d83e30016 0x1fcc1a489e71272 0x11f44dc85c10fb2) (w 0x27ce262895d0b52 0x2134259c53d0965 0x25744dc89e71272 0x13643ca49f393e6))) (q (q (w 0x34c4fdc8b513eb 0xd24fec9a90c7e 0x24e43ec885107c6 0x1e7a504c5a90b82) (w 0x34c50449cf939e 0x22d44e78a098c7e 0x13c40f49cf93fa 0x14f425d481f8d9e)) (q (w 0x11f43ba85c113fb 0x5240a68117009e 0x21343fd802b179a 0x207c4e7824f048e) (w 0x273e0f884c513e6 0x139c382886d0c7d 0x25cc4e787b10dc6 0x1bca436c0030746)))))) (q (q (q (q (q (w 0x139c4bc497389ce 0x297c4ae84c50ab2 0xc4ae85a912e6 0x9344b9497990da) (w 0x25e6436800312f2 0x4f654488170279 0x55c3fd802b0291 0x55e23e82450212)) (q (w 0x55c056855913e9 0x207c43684c5027a 0x4f600184c512f2 0xac38a804f13c1) (w 0x4f41278247049a 0x21b400184c512f2 0x2b42ac8796827b 0x1b8c38f84e70e0a))) (q (q (w 0x4f64368003027a 0x214449d80d31539 0x24e42e087df0dd2 0x16b452f895d1372) (w 0x26144f9824d13e6 0x1c9c50489a68dd3 0x17443087f292f3 0x2b40ab89a90fbe)) (q (w 0x13141d789790b5a 0x67c26c87a080bb 0x532430c76d0e3e 0x1fec0158715009e) (w 0x1741278247049a 0x4f4374881f10c2 0x139400184c510da 0x1564380405d8006)))) (q (q (q (w 0x18944dc862909ce 0xafa09ec05d0006 0x1a6215fc2d10216 0x16a431482bf116a) (w 0x156445a87688ab3 0x1c6a2acc62913f6 0x156631485591512 0x1ba64df84d90d09)) (q (w 0x7b4430c02b13c1 0x26ac02788310dd2 0x1742ac85ad02ae 0xc262813d103e) (w 0x1cec45a871e82af 0x13643cb804f0f42 0x1566262881f0eda 0x13c3b488b50e29))) (q (q (w 0x91c126802b029a 0x15640ab824f0522 0x18a400184c5027a 0x17600184e500ba) (w 0xa09ec04f10c1 0x17602e8157899e 0x2ba148c81f0d79 0x12fa029c0b100a6)) (q (w 0xbcc25e40af802a 0x93c13584b28163 0x15941b142f3909a 0x156600586868967) (w 0x1e82091c1231071 0xafc34746e9899e 0x5bc01589fc8e77 0xb2c42f402b8b82))))) (q (q (q (q (w 0x1cdc2d4873a8597 0x1cb426c84cf0e6a 0xc27386f509ca 0x1334514405d80ba) (w 0xf9e1f383ac899b 0x227239dc5431149 0x161447a48318a6e 0xccc34548398bfe)) (q (w 0x21860f2880690bf 0x1cea436c34112e1 0x874129473b9276 0x17543ee8bb312f3) (w 0x21b643685fe939f 0x37a4f9c1b90771 0x2d6c0df40df8a7a 0x14c417541bf84be))) (q (q (w 0x8c401881be85d7 0xa1414188990272 0x6fe26e80f30392 0xeb24fdc0ed03f1) (w 0x7bc431822107d2 0xeb60f58b848443 0x21a21f4c5b50fd5 0x139c35a48698b2a)) (q (w 0x27f62d28b0a8d6b 0x23aa504c5bf16c9 0x2cfc02048eb8b86 0x22ee2d088ba8083) (w 0x243203bc3a900ed 0x1684537490d8b3a 0x25e2d08096942b 0x2b3a09ec4f10279)))) (q (q (q (w 0x167c5ba4a1f8872 0x28a62d08b789447 0x22b2440c5a71101 0x189c18f48ad8b42) (w 0x124627f8490863f 0x23da09fc4ff027d 0x16ec0ee48f7854a 0xbae28082ea83bb)) (q (w 0x1f9a51bc5950bd9 0xa9436c47e785ce 0x18e61aa86388db3 0x2ada254c5970951) (w 0x16f406c4a419442 0x132e2658a0881b3 0x22b23a1c24d0e85 0x16940314a098482))) (q (q (w 0x1f9e15287e680c7 0x12a231cc5bd0c71 0x111447144a989b2 0x175c208850291c7) (w 0x14e63488538948b 0xb7604c82dd0615 0x161424e82d10555 0x102440985250c02)) (q (w 0x16a414f829904d2 0x15fc2c689148d23 0x249e49386128aff 0x13b42618a7111d5) (w 0x5bc06f81290a7a 0x20542e1847d0442 0x293e042871e8443 0x196a532c0d30c75))))))) (q (q (q (q (q (q (w 0x1c12533c1c30372 0x289e51387030992 0x29a638084d70f2d 0x279c06f82490441) (w 0x1aec2d689b90baa 0x2574267898508fa 0x139c38040df898a 0x1aee272896c8443)) (q (w 0x184a4b6c5c7128d 0x273c4284a6f84c6 0x139c17e84490822 0x2b6445a82210c46) (w 0x11f4165805d04ee 0x25742d484c50d76 0x25cc26789850b8a 0xb7c52648b58006))) (q (q (w 0x111449383ce939f 0x249e1d185c504c6 0x22d44dc85b9098a 0x2574267898508fa) (w 0xebc06f800300ba 0x11f449340df8006 0x13144ae84cf130a 0x1742dc80df0006)) (q (w 0x1ea426487b080bb 0x1c74264871e81bf 0x1fde3fb8796916b 0x562493c43107a5) (w 0x128c1e74a7587da 0x9244f6816e8947 0x132437149ed8b5a 0x137c40f4a7d8dbe)))) (q (q (q (w 0x1ba226fc4c50dbe 0x15dc30146e989b2 0x273c1864a898b0a 0x5340bf8117005a) (w 0x26ac02784c51672 0x17400186e9024e 0x1a741568644952f 0xbe402e84df152e)) (q (w 0xc37484a11356 0x293415986c289bf 0x1a7600184c51012 0x2dac2c681ef0055) (w 0x1b7a015c127102a 0x133c38f46c389b2 0x137c4e78b729013 0x133c3cb49cf80ba))) (q (q (w 0x1db4027869c949b 0x273c272805d099e 0x133c527469d8006 0x1a7600189cf0d3a) (w 0x67c527c4cf0ed9 0x13144e784e5103e 0x1a7426f805d0006 0x67e079882080bb)) (q (w 0x17fa090c0310241 0x106c17e44df8bae 0x9bc49d469d8826 0x273e17987d89043) (w 0x229c014c0290785 0x74c0c14a9785ae 0x244c3e641838536 0x2b9214dc5ab0baa))))) (q (q (q (q (w 0x3741d387c506b6 0x28ec5da83d307a2 0x14221adc5b90862 0xa0a284c50f0a8e) (w 0x1c4a489c27f13e6 0x28ee28789f389c2 0x2d8a1b9c0f106e5 0x211254cc4110832)) (q (w 0xa7a550c47d09da 0x29ea480c2991202 0x45a55bc947088a 0x2af60a48bcd0312) (w 0x2b020d0c1a102dd 0x42c4534abf8386 0x134c25e48a788fa 0x249c2b3860d0a5a))) (q (q (w 0xab448344bd8862 0x8dc32c44d38562 0x2afc1424907844e 0xaf4406492784fe) (w 0x2d02406c0f913fa 0x2daa13dc22304f6 0x14b412c84c30b1a 0xf4406e87c505be)) (q (w 0x2d8a06ec5c507a6 0x1e6c0fb4abf8726 0x16945e5479b8462 0x2b2e1b484c29583) (w 0xb5c169832b0555 0x16f409384bc95cb 0x2a0438a84f1097b 0x20ce2de883295ef)))) (q (q (q (w 0x26e49381c90135 0x1132463c19d118d 0x94a226c319063a 0xe9c1e94aff843e) (w 0x221a21dc43b1607 0xe042aa85530a36 0x2cba28dc6790f86 0xddc28647c38392)) (q (w 0x221e2ff84750a1e 0x200c3e285cf01b1 0x139413d82790702 0x16e455b876284f3) (w 0x9645c9427b8116 0x1d8a401c12716d6 0x7343504ab7931a 0x3443af8b0b8392))) (q (q (w 0x2ccc55b4b1b8176 0x8cc40183c31636 0x16ac20b83c50b1e 0x171c11882789007) (w 0x98c4a3884b04fa 0x26343cf4279888a 0xc9a13dc27b1006 0x2c3406e844f01ca)) (q (w 0x1d8c5878629088a 0x22c2dc80930d1e 0x1cfa401c41704f6 0x2ade2138b0f088a) (w 0x200c57c83a107a6 0x9ee13d85b9082e 0x146a401c08b0d31 0x2c761e983a7132a)))))) (q (q (q (q (q (w 0x88458e87d30ed1 0x49c1d085610e02 0x1dc400780dd07a6 0x1e7c4018699088a) (w 0x16ac59f827b0f32 0x724144427b8b72 0x2b341d089368513 0x1c9c38d84170d36)) (q (w 0x1f4e2dc85ab04f6 0x180a480c6291201 0x2ec4c3822312da 0x233646689b6926f) (w 0x1e44dd4b1d81e6 0x16ac0cf874f1647 0x1d3c46281f6964f 0xb6c5a548c581e6))) (q (q (w 0x1f4c5c08784965f 0x11144194b3380ba 0x88c314829904b2 0x17436981869067) (w 0x20fc09c4b378c52 0x143c476483f83ee 0x13b43b2893f0d4e 0x1dec2d4847d127a)) (q (w 0x258c41f80eb01e6 0x18a436988d30d56 0x1bf441984e70ef2 0x17438b8779166e) (w 0x1f4c3c28b330e5e 0x263440c46a780ba 0x1f4c3c287170d4e 0x170c41046a780ba)))) (q (q (q (w 0x20ce04089fc9043 0x113401a841312e1 0x16ac2e1846104de 0x79c50e444d8baa) (w 0xeac1e0483f83ee 0xaaa476c5ab0826 0x104c1d588ed159a 0x163c1074b338b56)) (q (w 0x2cee1e38b378b02 0x1d2a5a0c079033d 0xeac2c84b239646 0x2d5e07380e90656) (w 0x5245e689570c01 0xd1c1e14957957a 0x17542d587cd12e2 0x16244e58600957b))) (q (q (w 0x18c3cb49cb8402 0x18e38d87010f2a 0xf025adc2b30e95 0xa1c1e44b5d8b0e) (w 0x2342f84b65893a 0x8122f8c1f10bbe 0x26ec3844b6d811a 0x29dc0168b4e8e13)) (q (w 0x26ee04681eb1526 0x122e07a82bd0915 0x2f125b8c5870fb5 0xb6a5bac4130836) (w 0x23453b858f171a 0x2cba16dc4170fb6 0x2cbe20b85ab159a 0x1f343ef850f00c5))))) (q (q (q (q (w 0x1ccc36d85ab139e 0x13d409140638f3e 0x21340e889cf0fbe 0x48e36d85ab0fb2) (w 0x48c01a858113c9 0xa6c18e826b00c6 0x175436d85ab12e2 0x1e92031c7330f3e)) (q (w 0x15ac4a54123811a 0x1ed4213852d1302 0x1b6c4e7879708c2 0x23b23d2c5ab0e66) (w 0x1e943b48b77859a 0x148c5e28733068a 0x20843cf8b750f9a 0xd16399879f0442))) (q (q (w 0x2f141d588030789 0x16ac5ba87cd0a46 0x208439947a58f3e 0x1f1a5c2c79f16f3) (w 0x17544368b8981a6 0x2af25c5c4170b56 0x2d2a5c6c417011a 0xcac0058baf855e)) (q (w 0x105c587844915ca 0x2bfa5d9cb4d0a46 0x1f741d58b1f0fb6 0xf0257fc5ab082e) (w 0x22c4d0832b0556 0xf2c23a8a450b0e 0x105c2d580d30a06 0x29160698b0c8a07)))) (q (q (q (w 0x1f6c4bc4b1f882e 0x11ac1b48b210f96 0x2ecc43647cb8896 0x175420b85ab1712) (w 0x2f1e29688d6978b 0x11d2527c4e5149d 0x17544368abd0126 0x140a55ec4170b56)) (q (w 0xe725e4c417148a 0x161c5974bcb91a6 0x105c2d5886d1342 0x175c24788ec965f) (w 0xcac157448f8b56 0x25e45e9873a979b 0x105c2d587dd0536 0x2176225885c97ab))) (q (q (w 0x2bd2366c6cd0c35 0x18dc26589190336 0x1d40f28019143a 0x286411189b703ee) (w 0x29cc24483390a1e 0x2b6c23c80f30a0e 0x1ae203ac59b00ba 0x100c22f4adb819e)) (q (w 0x261c1118b6c95eb 0x23325ebc0bf03d6 0x180c3e682230a1e 0x23362ea80f30b56) (w 0x1e5a5eecbdb1525 0x17c438d407580ea 0x1334097890a8be3 0x16e406d4bdf8b2e)))))))) (q (q (q (q (q (q (q (w 0x2f861f688b881b7 0x117451883f310b1 0x9d42138a8108b2 0x262c516848701f2) (w 0x1bcc4e7870508f2 0x1af438386f50e1a 0x1742ef86f70e06 0x26cc4ae85b90b56)) (q (w 0x634294832d0a1e 0x1dac026806c90b3 0x153c2a8838512ce 0x273c2968b7b0346) (w 0x1cd43d487b5109a 0x88c2d58b1d0dbe 0xd341a0850f12ba 0xf020d1c18d0a52))) (q (q (w 0x1c3c1358a7f0b02 0xd3639385ab0d82 0xd342968bdf0aa1 0x1b0439389cf0e3e) (w 0x21640d1871d0e1e 0x143c4d9895d0b56 0x3040c68529068e 0x1af42048b968347)) (q (w 0x1a840ec834d8dea 0x1af437a887d048e 0x2f6c34248598862 0x2c7454089678ed6) (w 0x273e4ae84310446 0x48609c81210265 0x196c07781c11586 0x1944077ca390ee2)))) (q (q (q (w 0x6444e28675062e 0x1c7438786c1109a 0x117406d8859139e 0x14a4196850f1366) (w 0x257451c8adf031a 0x3042dc81a30862 0x1c3459387268347 0xbd425c432d8f52)) (q (w 0x21664f284fb0ca3 0x28b617e83630e0a 0x10c422e8547139d 0x2a044f28714939f) (w 0x28b44d989cf064a 0x10c42dc860d0a5a 0x171c2eb8223065a 0x17fc2be85850b0e))) (q (q (w 0x25740d187cd0b56 0x1cd448a884c94ff 0x24561118b270dbe 0x245419288591331) (w 0x14b45168a7f0176 0x175c19684310c1a 0x15f42c285870b8e 0x68c3e685ff1056)) (q (w 0x257411185b90b56 0x20ae04683c28347 0x17543e68971068e 0x2f7a42cc5ab0e7e) (w 0x3ba516ca9b0a5e 0x271422e89d70ca6 0x165c39c87290b72 0x304077c4310322))))) (q (q (q (q (w 0x1cd436289ed0a1e 0x93412886f510b2 0x151c077472992ba 0x1834060843108ba) (w 0x1ca42ff85c701df 0x1bd44f688590862 0x93412887350d8a 0x25742dc85ab0346)) (q (w 0x17c067801e8347 0x1a841bb872983b2 0x1af418c887d08ba 0xe4427d84b890b3) (w 0x76402f801f06ca 0x2ec06586a114ff 0x93c426870510b2 0xc6435e86f506c6))) (q (q (w 0x1ca435148598862 0xddc1c5824f109a 0x273c22e870f0d82 0x183429688591366) (w 0x161c19684310b72 0x171c2ec85d50446 0xc644b8857d0b0a 0x1a8a394c95d0b56)) (q (w 0x93c42680cb14fe 0x245438786c11332 0x14b442c87290176 0x16e419684310c1a) (w 0x16142be895d0446 0x17642e385890b0e 0x16ac18c89710baa 0x27b421880ee865b)))) (q (q (q (w 0x1cd436286f50e7e 0x1754196824d04a2 0x68c18c89710b8e 0x3be4ae85b90b56) (w 0x150430e84271171 0x17c00f41a384e2 0x32c1bb86a103b2 0x22c422c84550176)) (q (w 0x91c127884d0346 0xfb435e86f50d3a 0xfb4568401f8836 0x1f62077c0ef00bf) (w 0x60a0d1c5ab00be 0x2b3c3504183819e 0x96435e85ab0306 0x16ac30185c70c22))) (q (q (w 0x68c458870d0b72 0x1bd40d188b117c2 0x16ac591819e8347 0x7645b6872683b3) (w 0x1ea428785870b12 0x16ac3ec83d70c06 0x91e4ae81a300be 0x17e2ea805f0c05)) (q (w 0x91e2d582470e7e 0x1b7c43e81830d61 0x60c35142718862 0x9c40ec86c110fa) (w 0x9642c383d70a1e 0x10c42dc895d0c22 0x9c62d586030b8e 0x16e413880bb0df1)))))) (q (q (q (q (q (w 0x16245b685ab0862 0x91c0d185ab0c06 0x2ec14c427181de 0x5c41c180d8865b) (w 0x1f142e386010a52 0x28e456f861113aa 0x96419640d98862 0x16e422c845501b2)) (q (w 0x9c41f6841b0862 0x36607782470b56 0x764387808d0e11 0xf5c301850f0b0e) (w 0x2f8439a85970b56 0x68c123843101b2 0xc2a06cc95d01de 0x279402683a112a2))) (q (q (w 0x1f3437d8971068e 0x1c345408b0b0baa 0xddc14285b90b56 0x170c30d40ef88ba) (w 0x1c3407785d5084e 0x9fc12c82850392 0xdf41f9807c81df 0x36411180ee8347)) (q (w 0x36453a80d9018e 0x152c27e867481df 0x2ed406d8285124e 0x16e451c8adf08ba) (w 0x88c07780c70862 0x29d430140ef81b2 0x9c62d582478baa 0x4a40b7817106b5)))) (q (q (q (w 0xd8c29687050bf6 0x2a242e385d90c1a 0x16e422c83ed0c06 0x33438386bd0dee) (w 0x16ac138870d1162 0xfcc33a890684e3 0x17542a88761033a 0xdf41eb86030a1e)) (q (w 0x116422e8bb507da 0xa0c14286b50b56 0x6742a8432d8392 0x2574219832c868f) (w 0x19d2196c0c704e2 0x36c5da809b138a 0x28e456f827108ba 0x31c19684310b72))) (q (q (w 0x7da04dc0d901de 0xeac0b983c900f2 0x15042a882fd039e 0xb3432f87b50a5a) (w 0xfcc1c586fb13ae 0x16ac22c845d1502 0x143c0c887070dee 0x9d206cc7cd0a46)) (q (w 0x133c00f80d9084e 0x93417986f30e0a 0x1bd4386884d049e 0x7e11185df0d7a) (w 0xa6c2a8852d0f69 0x36627387cd0a1e 0x33c01a8b7712c9 0x201a077c5c30146))))) (q (q (q (q (w 0x84639c82530422 0x84414d87b901dd 0xa9c1e740ef8536 0x7040774211854a) (w 0x2a045da80d9036a 0x16e4108845d06fa 0x1cb206cc45907e6 0x2a0406c824d162a)) (q (w 0x3be5ed876281b3 0x2a0406c82538eea 0x2bec04d801f0866 0x16ac02f401f8182) (w 0x2d74301405f803e 0x1dd41f682cd01b3 0x16ac2198a8108b2 0x7c02f80c104e3))) (q (q (w 0x74c1a6401f8136 0x2134218887d0d42 0x30437a824f0d7a 0x1ec018804080bf) (w 0x8f409c81330102 0x271440380ed0382 0x36c5da8a3915be 0x2a04273877108ba)) (q (w 0x9d621885b910fa 0x20a2152c84d0322 0x2a8413a86e304ce 0x2a0415280e30d9e) (w 0x9b45cb42758862 0x213443e86a303a6 0x17c21882750d82 0x74c5cb405f849a)))) (q (q (q (w 0x9d62e38a4283a7 0x26c00f80c100bd 0xa965ed868e80bf 0x159c48f42a78e5a) (w 0xfb4153432d86c6 0x3042188a8108b2 0xf4a02fc01f00be 0x159c3de434d8742)) (q (w 0xfb406c435b86c6 0x1bec16685ab08b2 0x2db22a0c4311502 0x60c35445d997d6) (w 0x180c2c38abb0d9e 0x171c30882590b56 0x116443e83ed0c06 0x26c2dc85ab1502))) (q (q (w 0x60e02f801f0862 0x3622fdc1cb0aa9 0x3040c140d98b56 0x184652f86c08307) (w 0x1cdc29684ed15ad 0x175c1b1860d13de 0x2a24291857d0b8e 0x1cb41f683d70c06)) (q (w 0x10c40608a8108b2 0x17c0c185ab0b72 0x19fa00fc09b003e 0x1bec1f6805f97b6) (w 0x10cc0c1ca8108b2 0x31c111801f13be 0x91c386457d803e 0x1b9422c42478b56))))))) (q (q (q (q (q (q (w 0x180c28783ed0aa2 0x96413885d50fe6 0x31c0e485ab0506 0x15f400f809b048e) (w 0x11f456c869c848f 0x1aec2ea89850c06 0x131427389b9099e 0x15f404d85ab048e)) (q (w 0x5b40668540848f 0x26c00f857d048e 0xbcc03a871a803f 0x1d638086db049a) (w 0x1e5403a8b470e65 0x7c11087010b56 0x2fc4de40758446 0xd1438081c90137))) (q (q (w 0x1d600f879f00ea 0x10241b189170f2d 0x15a40f285151762 0x26dc58e833903c6) (w 0x1b6c3cc874d0e9e 0x9d454d416d8322 0xb345b2424786c6 0x20e42c2858709f2)) (q (w 0x128454d850f0bfe 0x9640e942718b56 0x72c35784451052 0x1f4c3cb827103a7) (w 0x166c0b687950c16 0x1b6c426824d0e36 0x8841118075049e 0x18f213ac01f0e02)))) (q (q (q (w 0x4cc03d8081023a 0xc5c34580ed047a 0x2a6c27e85530666 0x1e5c0e985418a5e) (w 0x9d45ba83510fa6 0x213438d859b02da 0x1d342ef824f049a 0x88438086db0f32)) (q (w 0x1d43058223003e 0x5b65a3870080eb 0x177c12384410a81 0x1d40b6873283a7) (w 0x290a03ac01f0446 0x16ac5938b1d0b0e 0x9d63e9879682db 0x1e5458e823316f1))) (q (q (w 0x2fc3af457d8a1e 0xd1432fc1c90b0b 0x884380859b0afa 0x17543018b750fe6) (w 0x7c03a85ab0f3e 0x177c09187328afb 0x23410441238e36 0xa0c12c893b0b06)) (q (w 0x62409181c9017e 0xd24380852902ba 0x17543018b750fe6 0x7c38d80750b56) (w 0x154429688e88247 0xd1429281c90db6 0x884380857d0246 0x16ac3cf87f30a1e))))) (q (q (q (q (w 0x1c6a091c01f00ea 0x161c2c481d916da 0x16ac1eb86030a1e 0x8843ca80750e02) (w 0x203c13a41d9803e 0x14540f281e70032 0x2c744db874f03ee 0x219c0f887990e9a)) (q (w 0x290200cc0f30b2e 0x14bc23c811b09fa 0x641158275068b 0x165c305874d10ce) (w 0x8ae07981f106a2 0x6bc0e586d10d5d 0x8ae399822b0afb 0x16ac04689cb16d9))) (q (q (w 0x106c5ba822b0e36 0x884380879503b2 0x8ae00f812300ea 0x1f4c3cb844506c5) (w 0x7c2d586030b8e 0x160e091860b00ea 0x48c305801f0fa5 0x1e5c2be85408d3b)) (q (w 0x160c5ba83510d3a 0x1e643a685df03e2 0x1d400f82210e02 0x1a7a2bec4810246) (w 0x17c43994583811a 0x7c399822b0afa 0x182c11980188457 0x1c0411581c90246)))) (q (q (q (w 0x222200cc01f0442 0x18022bec5290312 0x76420d857d12da 0x16ac3ca80190e36) (w 0x7c115812300ea 0x143c54d82748033 0x8ac0e481230c16 0x76600f81f10e02)) (q (w 0xd4434e85410f2d 0x7c40ec83d716ea 0x8843cc874d0bbe 0x8ac0e4812300ea) (w 0x64240801f0e02 0x3fe04680fe8247 0x1d4091871b0902 0x1bea00cc019003e))) (q (q (w 0x22c454f838500be 0x1bd431288b117c2 0x117200fc4510032 0x17e5da84590346) (w 0x10cc06687070dee 0x1d7c13f81b90386 0x1d606686f30466 0x2f742198a810df5)) (q (w 0x1d600f80cd00ea 0x1d2091caa30409 0x2bd200fc01f14ea 0x20451840758706) (w 0x68e079874f03ee 0x1c520ecc3ed04a5 0xf12110c1ff145e 0x2f6c34d422b869a)))))) (q (q (q (q (q (w 0x1741108b5504eb 0x2ac28489f28443 0x19a411081a30446 0x1740ec8a390cf2) (w 0x2cfc4ae85b90b56 0xdf44b3862507da 0x7c22880191502 0x11641f983ed176a)) (q (w 0x28ec30341d988ba 0xfb40d182230156 0x68c5ee870e8347 0x175439686790cd2) (w 0x1ce43178a8106fa 0xfb41f981d90e6a 0x1745da845908ba 0x7c22880190b56))) (q (q (w 0x1d3a0d1cb3f12ba 0x76607989b7107e 0x68e21980c10345 0x8861c1840308a9) (w 0xf5e29882e90fad 0x201a06dc0db08b9 0xa0c2ea8607118e 0x18bc1118237044e)) (q (w 0x277c0e486b506fa 0x116422e83ed07e6 0x642d580cd176a 0x13840d1827708a2) (w 0x1eda284cb3f003e 0x10cc284457d9472 0x17c621880da8a13 0x1dac0ac83ed17b9)))) (q (q (q (w 0x1c7411187fd070a 0x16ac06687c313be 0x6413b862f0baa 0x68c28481c908a2) (w 0x60a00fc95d003e 0x6437a86251162 0x2f6c1ee418388a2 0xf420d1c2cd162a)) (q (w 0x159c306854b0516 0x1984337832d07a6 0xa9c312857d04a6 0xfb41f98a8106fa) (w 0x2cfc2dc845908ba 0x114400c81830866 0xa2c2198bb48517 0x12542fb81a28517))) (q (q (w 0x1aec4c282cd08fa 0x135c0d1c4c50b56 0x114400c81830516 0x13e20c1c0c1003e) (w 0x3ac24e849908fa 0x155409c82b30a1e 0xbe40e5803f060e 0x6426781a28517)) (q (w 0xfcc22c41a388a2 0x1a2c1a343078852 0xa0c11b82270cb6 0x7244ef89d706fa) (w 0xc1c2ef8bb508ba 0x2dfc37d84330ede 0x60c59f801f0902 0x1341c5800c844f))))) (q (q (q (q (w 0xe841e782df0616 0xfb41bb8bdb1576 0xb342dc845908ba 0x7c2d582270866) (w 0x2bc20c1c183018e 0x68c00f42278742 0x2d5438f401f8306 0x340ed81468307)) (q (w 0x394367838b009e 0x275a006c00901c6 0x68e22e845907e6 0x13f20edc0811019) (w 0x113456d43478a5e 0xf76228838b030e 0x341ee862504a5 0x117422c83ed1502))) (q (q (w 0x184a006c0c1003e 0x151c24343dd84ce 0x15ac419860d0586 0x199c1e9856f0ace) (w 0x117451c89c50caa 0xfb45408967176a 0x2cfc2dc80db08b2 0x3042288b8f1366)) (q (w 0x36e006801f00ba 0xcb40c180c115ed 0x11445c7800d01b6 0x13c0b1400d803e) (w 0x1dbc3d18a2110e2 0x96c1be81c3100e 0x1d7c13f81af032a 0x36e59f859b0466)))) (q (q (q (w 0xfb42dc85ab0455 0x22c34d416388b2 0x36c0b18183811a 0xa9c5da85b9060e) (w 0x117422c83ed1502 0x36060801f001a 0xb3402784f30621 0x1a1c11383d281b7)) (q (w 0x58c045868682c7 0xfb41bb80db0b56 0x345cf845d08b2 0x3606085b9003e) (w 0xc141808013058d 0x36219800c8027 0x6e413f825b0cb1 0x1d7c11986750386))) (q (q (w 0x944241824882c7 0x2112113c5c303d6 0xb344ce422b89e6 0x1dd2124c8a7009e) (w 0x38c12442a789ca 0x132439a42499542 0x21ac18642c38e6e 0xc16166804f01b6)) (q (w 0x7c241c6e9149e 0x120a243c00d098a 0x13543964483898a 0x2c15745098e6e) (w 0x184e26787368bef 0x19be4f082691349 0x26a234ec4d90e69 0x134c081802b097a))))))))) (q (q (q (q (q (q (q (q (w 0x131400f804f1672 0x3436189ab090e 0xdb412482f4897b 0x121c25e8bbf16e6) (w 0x3600f800d098a 0x7e4a3844500b5 0x2d3c4ff889b0849 0x16e0f585ab011a)) (q (w 0x85c124c44506b5 0x121e00687690032 0xa1413e80b70c09 0x1e5c0e48233097b) (w 0x1c043b4871b001a 0x1a7e0068797090e 0x7ac5b483a1125d 0x3fa368c79708fe))) (q (q (w 0x12040e4800d0136 0x9dc317869f0da2 0x643808769090e 0x121e00685ab0f2e) (w 0x1c0c5c588830e19 0x109c1ad469f8c52 0x29145d9846f0e1a 0x1a7c314841701a6)) (q (w 0x121c38286fb0dea 0x1b465c58bc88d3f 0x1c3c44188cd0e7d 0x26cc20b86d10e6a) (w 0x1b94368872c8dcb 0x1b4439b46e58d76 0x1a7e34f84870dca 0x260415983a11695)))) (q (q (q (w 0x11bc1bb84270602 0xb9420b80d308ea 0x1be658f8bb28dcb 0x153c2ac850f09bd) (w 0x291423a83771342 0x1b943ba852f01a6 0x1be420b86bb0b56 0x1f2c57f89ee89bf)) (q (w 0x2d343ee829b0a46 0xd6a372c4170b56 0x1b9439f8709956e 0x137c3968729882e) (w 0x11d44d08bca89bf 0x1b8c20b80d3148a 0x1a7c26f87370f7b 0x92439644df890e))) (q (q (w 0x137c31482170e6e 0xd82124c487001a 0x924243841716e2 0x14b43f187b486c3) (w 0x137e44184cb0e7e 0x1cb426f87290e69 0x121c20b83610e6e 0xb9446b42498492)) (q (w 0x1cdc39683618a5e 0x341248629042e 0x23a2124c4870d76 0x132c386852d0536) (w 0x1af437d87031106 0x181226fc487082e 0x2cbc235869f884e 0xd143ba4729882e))))) (q (q (q (q (w 0x5b446683d7044a 0x1c543b5889901e6 0x26cc20b8b3f0e52 0x121c35d84df0b72) (w 0x2341e5416d8492 0x5b6243816d044b 0x148c3e58aff05f9 0x16ac5a687dd0536)) (q (w 0x24dc4b544df882e 0x16ac26f870d06b6 0x20f226fc277082e 0x17543ee88870446) (w 0x268442447298392 0x16ac5868475110e 0x1c9c58d87b5882e 0x5c60b8885e8f8b))) (q (q (w 0x9c454d8b2909fa 0x1ca43e2852f06ba 0x105c2d585df0392 0x1f1659f84df0902) (w 0x2ca427e844102e1 0x14bc12382711536 0x1bec0e487290eea 0x16ac2ef8b3f0f8a)) (q (w 0x121c24084170d76 0x1ed20b8c16d0492 0x25a43948223107a 0x72420b85ab011a) (w 0x11c40bd883c84e3 0x109c19983770d16 0xd6c54d8b2909fa 0x724138852f06ba)))) (q (q (q (w 0x105c2ef8b3f09be 0x2ec4aa44718902 0x2b943e58b0d0eea 0x29dc1d5822304a2) (w 0x105c04687db12d2 0x11c437d81c904ee 0x121c35d816d02e2 0x1304386416d8492)) (q (w 0x1e456041718e06 0xacc28a8a771816 0x3cc539848b099a 0x1ea4393889908f2) (w 0x26cc35a801f167e 0x188c12482e502e2 0x5c624386bb02da 0xf5c1a2852f0c11))) (q (q (w 0x1dd40e4886501e6 0x1bec3a087150ed6 0x1aec2dc89b302e2 0x121c0b686230492) (w 0x1b620b8c4871376 0x14bc46b43458c12 0x2d2a238c2e50e1a 0x143c15984950b16)) (q (w 0x122e2d5850d0602 0x1ae4068869f08d9 0x105c24583770712 0x22c575448b85ca) (w 0x11c400f848a89bf 0x4e200fc6230d76 0x5e41c6828500ca 0x1984345868302f6)))))) (q (q (q (q (q (w 0x2a6c59483330c72 0x1dd429781c909fa 0x7c37d87410ede 0x5b431181710902) (w 0x13e435d800d0bbe 0x1c7a00fc249090e 0x1ec431188cd04e2 0x2d0438f4065882e)) (q (w 0x1e8420b82250796 0x105c2d5827882db 0x1940e487ab0eaa 0x1963b687a10b2e) (w 0x1c1403289bb0e3d 0x1aec2438249003e 0x16ac311872880cb 0x9e438f4171882e))) (q (q (w 0x1eac3aa84170b56 0x1db40b887b10392 0x7c35d82490e0a 0xb5c5154171890e) (w 0x105c0b8808d14ee 0x194243801f0dc6 0xbf45bb8502803f 0x34c5228905178a)) (q (w 0x2f52032c4170c52 0x188c4da8b8d0b02 0x5c4471870c82e3 0x3438080650dea) (w 0xabc4ad4065803e 0x105c35e8bdb00ca 0x19600f800d0e02 0x1c6c528821303b1)))) (q (q (q (w 0x14542898b550db2 0x28b426088ef09fa 0x17439982170a5e 0x64283879905f2) (w 0x133c2dc800d003e 0xce40ec417980ca 0x3cc5398233099a 0x92402d871a8493)) (q (w 0x1e542cb850702f2 0x6426782f900ba 0x5e6006801f00ca 0x154c22084b314c5) (w 0x92629785b90a82 0x9c60068bdb0d31 0xe44185836f00e1 0x72c357804d019e))) (q (q (w 0x176438d8249035e 0x16ac2ef8733042e 0x9e600687990e9a 0x72407f85850e35) (w 0x9c45ba85f904f2 0x7c0bc8481059a 0x3400c8065099e 0x9e631486d082f3)) (q (w 0x1c3a19cc6d10e69 0xce40cf86d1044a 0x105c26783cb00f2 0x84c0ec870e8673) (w 0x13f436c89bb14a2 0x144c28384c111de 0x1cd42978a2d0a2a 0xce431482170e72))))) (q (q (q (q (w 0xbe400685b900ba 0x89434d4339899e 0x1e40cf841717b6 0x1ea21b7c4170796) (w 0x8940b8871d03a6 0x16ac0e4836f0f46 0x9dc59f8417099e 0x7c03281790672)) (q (w 0xc341c782f683a7 0x4e415980390622 0xd12112c0f314e6 0x23bc27e85150a26) (w 0x1c9c4cc8a9b0982 0x16c35a81c90b72 0x188c267801f044a 0x16e03281c902f2))) (q (q (w 0x8963d181c90491 0x2f6c1128a2b0e39 0x188c02d86df0f52 0x177c59f833903a6) (w 0x5e420b8065099e 0x154a02dc4f7003e 0x74e2978247160a 0x27c2112c6f90dc9)) (q (w 0x72123c73f148a 0x201c0c98335065e 0x15942e8807714c6 0x47409781310ad2) (w 0x109c2be81dd06c6 0x13f42a7837708d6 0x7042978b3f0b72 0x89412381d3036a)))) (q (q (q (w 0x16ac2ff850f0a46 0xb3447684cf05f2 0x2c4c03c895b0b0e 0x18a4152401d882e) (w 0x2f5200ec417003a 0xc9203bc27703e2 0x23b403b8b150f96 0x3640c682770b02)) (q (w 0x16ac2ff8523059a 0x1de20b895b0b0e 0x20c4008b1b08e9 0x1740e481d300ee) (w 0xb344768b13099e 0x7c2d58065003a 0x1de02d8179082e 0x12743038185050d))) (q (q (w 0x7c40778a9b0a1e 0x20e0e482cd0b56 0x3665ed8b150d35 0x2c4c04180ef882e) (w 0x105c4ad858b0b0e 0x16c03b8623003a 0x7600f806502f2 0x2614382862902d9)) (q (w 0x16e006801d0f2e 0x1c7a032c6e30ea5 0x19403c8635011a 0x7c3d0805b0e6e) (w 0x3400e87970e0a 0x148c52280a480b7 0x23b42d586290bfe 0x16c4ad8587059a))))))) (q (q (q (q (q (q (w 0x3400e8797082e 0x16140774065803e 0x16c03287370392 0x7c00e87970e0a) (w 0x14a43f9401d801a 0x106c4ab81d5051e 0x1e7c03185d50c7e 0x24644418119042e)) (q (w 0x742d584f50ed2 0x343ca87330db6 0x190407b8a40803f 0x20a43b882ed0332) (w 0x111426088ef09fa 0x11e42cb85b90a5e 0x16c410879e80b7 0xd443ca8799025a))) (q (q (w 0x345ba8b8f0e36 0x18c02d821680c7 0x7c1388b7506a2 0x1e543998b8f0e36) (w 0x4b400687990fee 0x16a00fcb3f003a 0x1ce409685b907ae 0x16e13c873f0e6a)) (q (w 0x20ac2c782b3138d 0x11e402d870f0fb6 0x9e439a81710b2e 0x7c20b8b3f003a) (w 0x8cc5c9401f8dd2 0xd4031c25900b7 0xf842e1871b1666 0x1e7a01ac00d0db6)))) (q (q (q (w 0x7400f803511c6 0x1a7c3104035801a 0x132c29680630b86 0x1c6c2ea87950ed2) (w 0x25da031c01f001a 0xf1c06b83a10722 0x22f45ed82cf16ea 0x16e42d588030d32)) (q (w 0xf84031804f001a 0x3413b80350c5e 0x2b3201ac01d003e 0xb943b183d50742) (w 0x5c420b85ab04a6 0xd400f82770b72 0x1e9200fc01f11c6 0xd60068217170a))) (q (q (w 0x1bc448082bb0539 0x105c112873f01a6 0x3410b85ab006a 0x1ccc49c879e806b) (w 0x124c2ff40638db6 0x175c24788ed034a 0x2c3c480844f109a 0x1cfc37880d3148a)) (q (w 0xd40318417044a 0xd600685ab042e 0x1882031c4f30609 0xb943028427178e) (w 0x16c2ea85c304b2 0x343cf80630ed2 0x19600e801f006a 0x1f2c57f8ae514ed))))) (q (q (q (q (w 0x105c2d587dd0c46 0x2eba03bcb4d0a4a 0x2bfc0458ae50656 0x1f7431180770f96) (w 0x149429184170b56 0x22c3b14077969a 0x20e02580d10132 0x2960e680c30ebd)) (q (w 0x9dc03b80830d72 0x19400e801f006a 0xcb201ac01d0906 0xd601a8065888a) (w 0x120438d808d03e5 0x3400e801f006a 0x894400820a8107 0x30e006805d042e))) (q (q (w 0x1c5436780ad0e59 0xd4061860b0e12 0x7c0318083082e 0x42407040ad803a) (w 0x16ac400872715f2 0x42407087da8187 0x30c1b0871503fe 0x18c056827700ee)) (q (w 0x120c01a85ab00ba 0x7400f8083082e 0x8c43fa8a9a803f 0x18c3de40358386) (w 0x7439b82790c52 0x18e00f800d0f2e 0x1ec4041c6231579 0x2b600f800d0f2e)))) (q (q (q (w 0x30e056898d00c5 0x29dc070c2d50635 0x30c38f808d05b6 0x1e5c371801d05f2) (w 0x48a077c01f001a 0x1f6c3f6858f0176 0x1db4061871f011a 0x742d580ad01de)) (q (w 0x3400f8797082e 0x26343d840ad80c6 0x9dc006879700ee 0x18e00f80ad00c6) (w 0x4243ed858f169d 0x7405680630e3e 0x3400f8797082e 0x7e006827b003b))) (q (q (w 0x177c00f85830e35 0x1ccc00c847b001a 0x85c226401f801a 0x18e00687330f3e) (w 0x2e3c031860b0fa5 0x7c0068733003a 0x1e6405f81be803f 0x26c10240638f2a)) (q (w 0x18c38d808d03d6 0x72400e84a10b56 0x18e0068701003e 0x1a640f180451521) (w 0x9643af8b6b035e 0x8cc093805b017e 0x1e542cb8063003e 0x26e006871b003a)))))) (q (q (q (q (q (w 0x89c101815516d5 0x16ac3cf812703d6 0x18c00686db003a 0x7c2d58bd70136) (w 0x20c3e9401f8136 0x18e00f801d001a 0x38204dc01f1376 0x23416d8a770c3e)) (q (w 0x26c031801f0b56 0x49c2e28b508137 0x16ac30f8752815b 0x7c031809b011a) (w 0x1f4c32f847a803f 0x1c0438d8019003a 0x2bbc3034063801a 0x2db410085890b1e))) (q (q (w 0x164204dc24d0b56 0x17140f585f5055e 0x12042d580ff075a 0x6403186db08fa) (w 0x66006801d003e 0x6427788a70d31 0x6600e801f001a 0x343e9847b0449)) (q (w 0x1a3a031c01f003a 0x23404d8a7705ae 0x7c00c8063082e 0x26e16b849c80c7) (w 0x7400680770fa5 0x187c155400d803e 0x16ac0468a7705ae 0x1de088809a803b)))) (q (q (q (w 0x18c13b801d0019 0x1972006c019003e 0x208c33b401982b6 0x7e1fe8a36803b) (w 0x18e3908a150e71 0x19e204dc847076d 0x30e59f863707f2 0x3861e184df0781)) (q (w 0x298c1aa856b079d 0x144426e855081df 0xc74191839c81ff 0x48c4ad886c8247) (w 0x48e1d584110bae 0x48a097c9bd0c05 0x1d7c38c41238b56 0x282098c05d0b5a))) (q (q (w 0x4c42eb8603043e 0x4ba050c0bb0822 0x73405083eb0af2 0x104423780bb0bae) (w 0x104440d846e8143 0xe64356805d0142 0x28602e841108d6 0x4be042823313a1)) (q (w 0xc7419180d10739 0x4c6208846f08d6 0x3439840a18142 0x210c39741558e5e) (w 0x11bc58786ab0176 0x4c405083990246 0x1044301822308d6 0x123440c416d8bae))))) (q (q (q (q (w 0x1aac23780bb08a2 0xe64091816d0ffe 0x284208846b0262 0xc741918bca8143) (w 0x1c5c02e87188247 0x5b62b98c088263 0x1a220b8c4490cc5 0x24f20bcc00d00ba)) (q (w 0x4fc3c5878909da 0x155429b85350a5e 0xddc09187710aa6 0xf642378475084e) (w 0x5c43c987490822 0x61c37f81cb0bae 0x1b5c46986ad0c52 0x5c43c985b509ce))) (q (q (w 0x18a40c386ff0bae 0x1df2091c0d30dae 0x343c286a7065a 0x48c050842700ba) (w 0x5c420887ef08a2 0xa62091c6290bae 0x28d4126810d0812 0x21340c88052830b)) (q (w 0x99c3d640538446 0x2f404280528327 0x296438c86ad06a2 0x2cfc09188d30d22) (w 0xfb40698629120a 0x17436b805d0f1a 0x1df427688f480a7 0x17f442682490afe)))) (q (q (q (w 0x1a443bb8963049e 0x1dfc37e871711a6 0x28c2ef87850da6 0x105c0698629167e) (w 0x14e02985a90902 0x177c02986cb0309 0xb72029c0d30c52 0x2f6239836b13d6)) (q (w 0x1ab41c78bc10396 0x17437f8a590e32 0x3cc05e41a5920a 0x1bf43bd8963071e) (w 0x4c446981a516c6 0x18ec20b8123120a 0x14e069862900a6 0x2f636b805d0da5))) (q (q (w 0x1bf2029c41700a6 0x139c37f41a589ce 0x14c0d2805d037f 0x240484053882e) (w 0x14c45e81870e86 0x14e0698629082e 0x6965b1805d14b1 0x2c15582af1696)) (q (w 0x24140298b0d0656 0x14e06981230c52 0x18a42378b0d089d 0x48e06980a30246) (w 0xae43c485a90515 0x1d9c1c4803f1222 0x17437f81bf0d5a 0x2f40c388d300a6)))))))) (q (q (q (q (q (q (w 0x34c3148123082e 0x61c0c28a64837f 0x18a40918417017a 0x239c3be418581a6) (w 0x1bf44b186ab0d4e 0x74e02e87850eca 0x6140e981bf0eed 0x2f4314818711a6)) (q (w 0x28c0298123082e 0x1f92029c45101a6 0x17ca05ec52f0396 0x2a32091c5ef0aae) (w 0xf94210418589a2 0x61e2d983c3078e 0x2bf20dfc23f13f5 0x48a0e9c57b0b1e))) (q (q (w 0xc39841f38a1e 0xa2a0aac15503ff 0x1a3429042038712 0xe0c4ec420b8cb6) (w 0x87e218835a842f 0x1242112c2351775 0x28442f682278b96 0x17341134247880a)) (q (w 0x235c4ee83d0844f 0x94e28e88068493 0x49c0a5804509a5 0x174006877884e3) (w 0x9ee2ca8b2a84f3 0x1e42c581e103ed 0xfb42878b131576 0xb342d785ed0bd6)))) (q (q (q (w 0x39407484be83c3 0x1c640068130850f 0xfb41de83148263 0xa3e11a827c8517) (w 0x171407480e50009 0x156c1ea40058dc6 0xb7c0bc86ed0b72 0x243b185c10986)) (q (w 0xa9607280e90dc6 0xaee1d383db16a5 0x28f216dc3370661 0x1af427786850a3e) (w 0x19d4262800914ae 0x4a176c6e70d92 0xbb428585110a9a 0x19a4001823b04fa))) (q (q (w 0xaec36482db0cf2 0x1d8c2e084c305be 0x165407280e90dc6 0x240bc86ed098a) (w 0x2dc1e843058dce 0xc1412d82ed050a 0xb7c15282bb05b6 0x3943b185c10986)) (q (w 0x1bb411d86e301d2 0xd44262800902f2 0x1bb400286871192 0x232c004868f02f2) (w 0x1b8c07480e50dae 0x144427786de816f 0x1314594854f0d7a 0xaee2ed8b56854b))))) (q (q (q (q (w 0x143c24e8ae505a6 0x16bc33f81c90aa2 0x3a4071800909de 0x172c1764305898a) (w 0x144446d85510a16 0xe041bd83050d0a 0x1314004853b054a 0x1bc2152c4ad0a5a)) (q (w 0x8ec2ca82a51192 0x5e400186ed0d12 0x1426280b70dae 0x1b8c004868f0d0e) (w 0x19fc0e480fe800b 0x2427684f10d0a 0xddc58b86bc816f 0x15442a782b30392))) (q (q (w 0x2a8434285111122 0x1b5c00186890476 0x2de0718009016e 0xbe4152c81f13cd) (w 0x1a3c37180b7098a 0x1a5205bc0050012 0xc1637682ed82f2 0x2de004852d016e)) (q (w 0x2a8418ac8db0d09 0x38c00186890476 0x5e437685c90dc6 0x39458384c50012) (w 0xcc637186d701d2 0xcd61e183ed0245 0x2b2428886c111f6 0x1a1433f86890476)))) (q (q (q (w 0x13b427883090006 0x170425d84c3098a 0x5e437683310ec6 0x1b8c00280b70dae) (w 0x2434780e901ca 0x15a40f08314800b 0x1e4046869b03f6 0x39c5a740b78012)) (q (w 0x504091430981c6 0x2bb4342851114f2 0x8ec05b83090d36 0x38c26280030d12) (w 0x1a3c0bc86ed0b2a 0x26dc34d40b78012 0x19fc2f685690612 0x21fc1e1804f07da))) (q (q (w 0x38c42286850476 0x1434784a101d2 0x240bc86ed0b2a 0xc5607982908283) (w 0x50415985111465 0x38c422868514fa 0x165400284a101d2 0x2dc00481790dda)) (q (w 0x5040ab86d28283 0x135c1484141800a 0x7da148c2f90006 0x211434d8685062a) (w 0xa44344823b11f6 0x38c05b814100f2 0x5e4376800501d2 0x2de17c80090d1e)))))) (q (q (q (q (w 0x30320a0c0030da5 0x1bb2148c0e901c6 0xc5600481790a22 0xc542f58567125d) (w 0x5e437685950476 0xb4c29543158012 0x1b7c2d782910936 0x3a4071815f062a)) (q (w 0x5e426a80030d12 0x152c25e42918012 0xd7c32a86670026 0x172c16d894b16a6) (w 0x17ac09185650ace 0xc17286e70d92 0x5e437684d50b2a 0x135446b40138012))) (q (q (w 0xacc180854705ca 0x16bc009850f093a 0xb9407480e30dbe 0x135400186890476) (w 0x2dc34381790dda 0x4e004868f000a 0xa44009848109e9 0x2434780b70d0e)) (q (w 0xcd2002c0050942 0x1a52009c2b3090a 0xcaa002c009000a 0x11cc2078415071e) (w 0x105448140b788de 0x2dc22584490656 0x111403740b78c4e 0x1b5c0bc86ed0523)))) (q (q (w 0x1409286f10012 0x9342d68610824b 0x38c46143158d82 0xcc624b852b01d2) (w 0x1bc219ac2770009 0x2dac4928697043e 0x1b14072800901ce 0xc1210fc6d7066a)) (w 0x1bc421c82591242 0xcd410f815f0f72 0x57c198421f8012 0x182c0e901c6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,1573027),(3,1823994134176776196),(5,119860593524869),(6,16980287575),(8,468400752277233669),(9,64380760693730304969900069),(10,628947897455209185316324098214),(11,531488534885449778),(12,1373656164356964396),(14,21103888044652899865263656882756108324),(15,563017030140862524),(17,990909025943101573),(19,604186074244249544311061151885),(20,990909029164556421),(21,9408884439710558396578),(25,35667148993257142550298631),(26,38387674881296076217139245),(29,3837314620635906121735),(32,2656412220204165152772),(41,16980385985),(45,4362584117),(46,16979255381),(47,2150175606766890452641867815551008),(49,7084360440965059412075),(50,8523669591),(53,7674566190327676371077),(55,69827377815646),(58,6510190624),(59,73753182891143744342892677),(62,2150158270771006118245676999884844),(65,1148557008503054549),(75,563009333223759925),(77,4280059002999605207060),(78,531472590289051655),(80,1153060607929073883),(81,140204712665248),(82,4362510353),(83,8560320667435773526149),(86,127006345175209),(87,76775866388575340004229286),(88,8781695141206782714022),(91,77077322994643013687599264),(92,623991905946860888497117528197),(94,572013782893928465),(97,309517049787010576661472133124),(100,572025879938302012),(108,1031445275242733620),(109,1031441426616492201),(110,8523143429418864328791),(111,1144040764491153513),(112,604184865318402917431044898984),(119,35667149065317488052002886),(125,9076667382909178814626),(126,10773348923201055662084),(127,563010433339228201),(137,851279296895164548),(138,1026915284316102788),(139,1026919682631049348),(143,1324083581899038726),(144,88859885123836129285840932),(145,68726725247036),(146,1335399),(149,126455515512999),(151,46733808115765),(152,16980017204),(157,572010485164728400),(158,8523301091694270054569),(159,32946955232168386186657838),(160,116559172141143),(161,9039976579837755703462),(162,17614319690372888063741565640026431525),(169,869299194304921649),(170,139101106667584),(171,6912925781),(172,53332488675393),(173,1751958533056086060),(176,7121294492298605027490),(177,262470492037476332793661661216),(180,562985691710398505),(182,16443228326),(183,102266259734690),(184,9445881521098324664513),(188,16979624023),(193,14295408692),(194,463918595744276548),(195,76170591736445543856382100),(197,1040457421158785193),(201,69827176611887),(203,35667149065325183559393312),(207,633901772789241148365995319316),(208,860289795288826018),(209,15053020599040118112288),(210,1139530566720929996),(211,3726625148993387438100),(217,563013729055580196),(219,4362461201),(223,4612208465124576829481),(233,117111747141780),(236,2109620688057955812204622354128902),(237,4280113054992099090437),(238,572014334193680422),(240,567040920708752779570007474229),(244,77077322904560024413290656),(249,130300517253180),(251,32988905898004),(254,77380661164108104280064160),(255,105560096284736),(256,103366241058964),(257,73752924361940055533887505),(261,307042076882518952194490089516),(264,64877494984771),(266,1134988478280138804),(267,495453140394188877),(268,125906699329705),(271,10939539529),(272,6510329933),(274,572025878662881333),(275,4612240021110173220910),(277,8449626716386238996644),(286,29140078370836),(290,1031430430090764457),(291,309520072691940993088767885358),(292,633902378359595112902865641542),(297,1393940871913751135491817438233121715793543212),(298,2251609936497483573855380341899308),(299,35062686146501874832449572),(309,1148524020670759074),(312,1044962118485704866),(313,4612109407376003186714),(314,990909029500223540),(316,139103254085719),(317,562985691106394148),(323,1108013067185733795),(324,8523358249),(325,8154420263307856060510),(327,562985691710398512),(328,69827377815639),(329,53332018733109),(330,1148524019664027709),(331,554006529867948068),(333,9445881522747256512685),(336,1081411),(338,127554288427080),(339,139651399532649),(340,224307217989731),(341,13221773444),(342,13355991172),(343,14161297540),(344,1859716),(347,287233524912201913119432843296),(349,631423777976447753293267566755),(351,9003051565391755419781),(353,1035953271506542656),(354,1135026966690889852),(355,11953940565911115702276),(356,990909029768831124),(357,76473561146694288360972489),(364,57180980633648),(365,468425493705203782),(366,68916926115773679280586888),(369,531481387455864905),(373,33551491928950896100589612),(374,2072708),(375,12027664488512367419431),(376,4686027002354558885958),(377,9408979015304142626978),(378,13826064583),(379,15436726471),(382,981897982156013608),(386,1135041262087086243),(387,53332421566496),(388,14295670947),(391,5922750837791199965689772211765252),(394,139101174259764),(395,15053020595190753755202),(397,13758644356),(399,77077322904563873509294228),(400,13892862084),(402,981897982156111924),(403,14698168452),(404,4686036009552672604239),(405,119860593524899),(406,69825901346903),(410,1335361),(419,69825901322327),(422,116006396346455),(429,572013783833829449),(430,69824827482185),(432,572014334193623113),(433,69827176489054),(441,727940178934488086356751859717),(470,15369412741),(476,14905446628856040955950),(477,50583239688212),(479,9408911461862038323398),(481,120960574849172),(488,6308945990),(491,4353900032388328251471),(494,69826371108911),(495,68726725189692),(499,14967013587),(500,69827377872990),(503,53332421550112),(509,53332018831392),(516,106115691282594),(526,1008928926910283980),(527,138553499295956),(530,7859218307238809895077),(533,1013427027099844741),(538,7859258830834329436192),(539,53331683303456),(541,69826907955287),(555,995348850271715360),(560,140204712902849),(575,15436906723),(582,35737684934673),(584,37782953658532082238308398),(588,1062977070777794724),(591,77077581330118790190776482),(593,35667407328750516205969490),(596,815232904803950684),(599,1076488417872240814),(603,131404995559591),(613,495452590638293065),(614,4280131070491999150116),(621,563005483657994257),(644,1035937878343753792),(645,563013732343971899),(646,486445939729899561),(653,65799361919847723191458143597205340201),(654,4612154448320548937801),(659,73752924623204367514050724),(661,138554371571884),(668,311994441502579288907440308268),(673,131407076245678),(674,139654017433774),(684,981897982156275784),(685,68725651431484),(686,1004356049392238624),(688,69825297277007),(689,6308945971),(702,139645896450142),(706,4362510384),(713,69827377815649),(745,486445939729899537),(748,1098995420221636789),(750,1148555906575147156),(753,309522188570411273565680205885),(760,572010484829118496),(763,981900731069595810),(765,486445939729702929),(770,56631157776457),(772,572022031244599355),(777,126456722956352),(778,68725987065921),(782,1153061708313116862),(793,743157714217508914),(794,454899300049428500),(795,1787965337157812228),(798,1842008532686258180),(800,32038674249289998237229062),(802,891805643811110984),(803,4686022498755199959087),(805,15089670863666976956420),(806,3252519),(807,102266125434927),(808,74357719601440902302253256),(809,3350823),(810,14352044320389790793794),(811,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(815,4362510377),(817,1153061709118423233),(818,4612208486565724725284),(820,3252549),(821,51131653275669),(823,8560329687829369372808),(824,3252551),(825,563003285440184340),(826,14942340130748496445506),(828,14610298737421724516418),(829,127006345150633),(830,140204713033921),(831,11275370536),(834,15301902436),(835,13422854216),(836,14228160596),(837,307042076661112988414421516332),(839,12885983296),(841,16912515196),(842,1081430),(843,15436120166),(844,15033466976),(845,12080676916),(846,125357211328576),(851,9372085527155850346583),(861,13423149161),(863,8523251537251001966679),(865,15302156393),(867,1148557006153728160),(870,633902378359595160182872268882),(874,122602056654880),(878,8560104498502420471974),(880,77078245480485827631571026),(884,15436906601),(885,35738289143849),(887,633901768398830479986183807017),(905,3984965149811403989012),(913,76170886956420413016080517),(917,9003042556542897651821),(925,77380661434359820144066734),(931,567040920524460993512635007036),(933,3984965149812410720297),(935,3837377668281373466665),(939,2353021977261412141442458062061574),(940,59380607868999),(941,88519209394236),(943,35737685065760),(945,17046732926),(952,69826907979835),(960,35738154827823),(967,262474119626695511910847709250),(973,292763115857379348),(991,572025880072405054),(992,6308946005),(993,53330676457513),(995,9408852908468268966048),(996,76171329691790631067287748),(998,9445881522748330311893),(999,563013732344258651),(1000,69827377725500),(1002,959382182841196677),(1003,4353927054535982620742),(1004,9408979022452780179644),(1005,120960574963893),(1006,9408979022453115945148),(1007,1148557007965921461),(1008,9408852909568585900192),(1010,60480052396080),(1011,262470492369517729969126883367),(1012,73753182891143743537709225),(1013,572025880072536158),(1016,9003024534998502449353),(1017,9445881522748867313852),(1019,1035953273654026336),(1020,69827377872958),(1021,869296994543542434),(1023,139104663273524),(1024,1143996227424780340),(1025,123159597719648),(1026,4686022498752313917487),(1027,262470492037476332793191841836),(1028,126455917649972),(1029,869298644079460514),(1032,563013732343963701),(1033,105015844151461),(1034,140200551743650),(1035,810736450055700532),(1036,954851638131720256),(1038,88517129191488),(1040,1153061709319626945),(1042,522464290582978580),(1043,1148557008301629628),(1046,4686004476659773489222),(1047,572016533283668015),(1048,314470321581096005162735452204),(1050,563017031415988277),(1051,69827377766453),(1053,563017031416029244),(1056,436900847076114449),(1057,35738154696721),(1061,69823350833184),(1062,1139516821281816738),(1063,9445881522749001547998),(1064,9445881522749001416894),(1065,9445881522745175875746),(1066,9298226493818341236872),(1067,77378373754332164943773841),(1069,37783211994028203464687652),(1070,1148557008704381135),(1072,2150158270771006118239079124811820),(1073,9224471042172615540923),(1074,3837377660034230853670),(1075,454892702644117542),(1076,69827377856604),(1079,631417429234200762587020525716),(1081,35738288988192),(1082,1148555905367113890),(1083,562985691106377760),(1084,563017031415767085),(1085,97311141625888),(1087,1044961570877636744),(1088,414377898519330836),(1090,4612100396326712680468),(1092,134153036538020),(1093,554006529867948052),(1094,1148549312122781895),(1095,4612208495363965493268),(1096,4612172464368527114300),(1097,1062975419631083653),(1098,563013731270418492),(1099,563000536661000252),(1100,454899300049428518),(1101,1098977826827509908),(1102,2576140874392338474293128824471596),(1103,4280081520999218651204),(1104,2150158270771006118243477641109550),(1105,887272904441110610),(1106,9445881522749001547966),(1108,68727664844892),(1109,563013731270230067),(1110,68725181481013),(1111,1031445275242299525),(1113,1040437078246555688),(1114,1035953270701236276),(1115,262473513872351464558688509956),(1116,6510329948),(1117,68727664451629),(1118,110512261300372),(1119,76171329511625752231428244),(1120,572024230804963375),(1122,66498778860209895488528425),(1124,69827377684545),(1127,563005482785480745),(1128,262463238002884740209226858500),(1130,4353927054535982473286),(1131,495453140528324678),(1132,633901773896676362166604251298),(1133,68727664844860),(1134,1044962122311188646),(1135,68726255534148),(1136,68725181661237),(1138,77380070868302693309612176),(1141,9408965508355497230498),(1144,69827377668156),(1145,99515734925349),(1147,262474421489161483201370275844),(1148,4353900032387120152614),(1149,12147925076),(1150,68723839320096),(1151,1098977826827403397),(1156,9076870067985174544455),(1157,60480052568102),(1158,563007134804508708),(1159,117111142907997),(1160,468414497984487432),(1161,14905446628856108064800),(1163,127006345150639),(1165,8818075149170713051206),(1166,4353900032387388612646),(1168,69827377741886),(1169,69827377684542),(1170,140200686010534),(1172,68725315903508),(1173,126457260343401),(1174,1035944471051493460),(1175,56630687973449),(1176,68725181661204),(1177,117112082825397),(1178,110513066606725),(1180,9408979014204631015586),(1181,9445881522749001294014),(1183,59378527240209),(1184,77380661330747888367894688),(1185,105011884302423),(1186,35667370430758768689618982),(1188,1135012671898640556),(1189,4058752127208774099017),(1190,135255970693295),(1191,1153061709319389359),(1193,563006585048834121),(1196,9408965512753543889007),(1197,1031445275242807497),(1198,15302197353),(1199,633902378211985178799935684770),(1200,1134986279256465449),(1201,954842291477291049),(1207,138551150149807),(1209,98967321649204),(1210,9002970490149545255045),(1212,864796144500637868),(1213,864796143695265936),(1214,9261364533069014925476),(1215,125355601207437),(1217,8389402718),(1218,126455112343654),(1219,69823350931488),(1220,117109263867944),(1221,59380540940324),(1222,8523358261),(1223,15302557813),(1224,157908300264026684373581145366796356141092),(1225,8486403092793753395252),(1226,119990241451739539671891972),(1227,14942340133497879494722),(1228,1035926878865449012),(1229,35738288914449),(1231,1044945625341296772),(1233,1098977826223325317),(1235,125356406022196),(1236,139653278580841),(1237,15302459497),(1238,138553766936681),(1239,16913301571),(1240,990909026882715780),(1243,454896551270432809),(1247,1098981675319574661),(1248,14315051745353585434628),(1249,4612172464368527310884),(1252,6678284360167790911561),(1254,130307430523045),(1257,69825498677280),(1258,572022030372397118),(1259,15053020599039849799746),(1261,53332488708128),(1263,35738154770464),(1265,16040657095),(1268,130307430523052),(1271,981897982156210240),(1273,486444288650321940),(1274,125359358812256),(1275,69826908004411),(1276,6510329941),(1278,454892702778163205),(1280,138546250604604),(1281,69827377799228),(1282,4612154448320481894436),(1283,123314344747334449425301536),(1284,8389304373),(1285,68727262240860),(1286,53331616145440),(1287,563013731270271035),(1288,68727262117947),(1289,572024230804594735),(1290,563017030878896181),(1291,572022030170726447),(1292,9408979022453853921468),(1293,1013427027637182597),(1294,25390246441303524251942918),(1295,8523620369),(1296,522476387627212836),(1297,563003285440069692),(1298,563007134804615245),(1299,126459139391593),(1300,563000534513369133),(1302,572016533216993321),(1303,139101174407316),(1305,4280131071041889673284),(1307,68727664771132),(1311,134702322122836),(1315,1026940575633997924),(1316,1613989),(1317,68723839295520),(1318,126458870440032),(1319,15436677225),(1321,76171329655755785862004884),(1322,563013731270484028),(1324,119860593524822),(1325,77078245480477032680317118),(1326,4612235521360984342605),(1328,562985690770808864),(1331,1842030526073356337),(1332,1035951070872674400),(1333,1148555359906676926),(1334,8523620444),(1335,69826371108929),(1336,14966915271),(1340,4612154448318535573557),(1341,67627884724311),(1344,53332622778400),(1345,99516540919941),(1346,88517196365909),(1347,4612154448320481591313),(1349,32988906012692),(1351,6308946002),(1353,1026937825176912004),(1354,73752887527039391577047172),(1355,8560320698775479427205),(1356,9335065932723455115348),(1357,69826236964912),(1358,123160269398222),(1360,1040457422299799716),(1362,8523620425),(1363,53332488675408),(1364,959370086871089300),(1365,103912372674652),(1366,53332018855968),(1367,53332622934089),(1368,53332153073696),(1369,53332153073729),(1370,572025878461734974),(1372,8523620437),(1375,68010121088617062100770900),(1376,454892702778335252),(1377,522476937315917860),(1378,563003285842878496),(1379,4612208486566060204064),(1381,74357461319990176701268134),(1383,6510329873),(1384,6510313559),(1385,8389402711),(1386,43985364631620),(1390,1031427680908943508),(1392,69823350833169),(1393,69823350775825),(1394,1031444175731146949),(1395,9445881514501254799550),(1396,46733606690866),(1397,70126147096801536703266948),(1401,1031441426750709908),(1408,1013427027905642644),(1409,64877495017559),(1412,671100120179580978),(1414,1153045214430617760),(1416,69827377815614),(1417,1031445275242733716),(1420,35738154827793),(1424,1153061706366836926),(1426,495453138514878481),(1428,495453138984640553),(1430,1062977070777794597),(1432,53330676531260),(1434,1031445275242807492),(1435,14161526950),(1437,9002970482455782670484),(1438,35738289086505),(1439,67),(1441,105007723020336),(1442,4362567728),(1444,9076834016644946051240),(1445,1139534415078768836),(1447,117110136520868),(1449,51682885648454),(1452,125906229428372),(1453,7268503610982702424105),(1455,125906229469332),(1456,8523301078498788278405),(1459,139654017433777),(1460,9408979022453182972082),(1461,127006345150630),(1463,123708011348104),(1465,127008962560169),(1469,16040902799),(1470,9445863504498644082848),(1471,53332153016352),(1472,8523538497),(1473,135252682432678),(1475,53332153016385),(1476,1148541614803255489),(1479,1008923427472842921),(1480,53332488560657),(1482,68725986893841),(1483,1153027620231053457),(1484,5111771404078734273024585582575749),(1485,14295728309),(1486,56631359103049),(1487,6510329929),(1488,17046446175),(1489,6510272585),(1490,121502545141840),(1491,563005483657854993),(1492,139644487041056),(1493,631419243840446821342454792354),(1494,36876591452319023966339091),(1496,2576128491667288936085707345477676),(1498,53332622811168),(1499,17614238560735380151456110419145769004),(1500,8560248627436069126277),(1502,109957673042001),(1503,130857387729065),(1504,1026913079789002789),(1505,9298059812248247607377),(1510,981900731069595780),(1511,4686022498755199959119),(1512,4353854987594686390345),(1513,105565801316527),(1516,563003286044188737),(1517,120960574890117),(1520,14831853662),(1524,3837377660034230853640),(1534,117108726890629),(1538,3394583752918373408805),(1539,15089914069593136472110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127200cc019039d 0x153c29d850f15ca 0xc8c18e82ba839f 0x38c29681ce8577) (w 0x117a0e7c5af01d2 0xce61c283318182 0xbbe25382ef0949 0x1b5a176c00905d9)) (q (w 0x5060718aa10282 0x88c10082410d35 0x1e417686ed01c6 0xff425443458012) (w 0x233c3608b4f0da6 0x139c0a08685068a 0x494371813d0cfe 0x38c073815f000a))) (q (q (w 0x2410f86cf02d6 0xd1603c82ed0dda 0x223a1afc72b0bd1 0x139c33f436f8b2a) (w 0x494371813d0282 0x5ac0af86df000a 0x506004821f0d9e 0x2d3c36983fd06dd)) (q (w 0x4f433f89f30d82 0x57c00281250dc6 0x5ac071800901ce 0x1bb41a281410a22) (w 0x4f610f86cf05da 0x7c419a83150d89 0x131418286c28283 0x5ae36185b102bf)))) (q (q (q (w 0x5ac00183090d11 0x2434a80090282 0x15cc00a82868283 0x1314267815f0dc6) (w 0x560b280e901ca 0x250c07280e716d5 0x240bc86ed0de2 0x39c1b0869681cf)) (q (w 0x16bc24e82cd0d0e 0x236c2f586df0a1e 0x1a6c2cd80e901c6 0x1bb437885c90282) (w 0x5e400a80030d12 0x50434d82410012 0x5600481790dda 0x1b7c2d782bb039d))) (q (q (w 0xcaa073c54f0a22 0x57a0a0c415081e 0x11ca0afc6c30b5e 0x189c5c481410896) (w 0xd94565414181a6 0x39a0b2c0e901ca 0x59417a84c30a5a 0x1b8c2e0814106ee)) (q (w 0x57c06980b7024a 0x4f436d80e901ca 0x1400481790dda 0x13941524015802a) (w 0x543698003098a 0x17a2004c0090d2a 0x6a42a240158a2e 0x22a205bc4bf0972))))) (q (q (q (q (w 0x204c14f40e58b92 0x16cc1e040e78532 0x13643e48a4681d3 0x16c45234125898a) (w 0x782092c4d9024a 0x2bcc03c82411116 0x243a09ec6890b42 0x3cc4f989c300f2)) (q (w 0x1a2409e86850a22 0xabc15584e70006 0xc9c18d832114b2 0x29640bc86930012) (w 0x24193831b0642 0xc6c19083270ab2 0x5e43e4413d8012 0x50615885af09e6))) (q (q (w 0x22ec11f80f7052d 0x1034175415f8b4a 0x48c2a780f70b96 0x1694561881111b6) (w 0x1a5c07bc2410a22 0xc2c186837709e2 0x16ac34984d9009e 0xa840a086850782)) (q (w 0x296415782ad0556 0xc6c19083270ab2 0x50609e867f0012 0xc9c52c81790841) (w 0x504004831b0642 0x13cc07b86848283 0xc2c1868377098a 0x5045a58693009e)))) (q (q (q (w 0xabc15682ab0542 0xc8409e867f0ab2 0x3de00483270636 0x1a5c278804f0619) (w 0x156415682ab01ee 0x2418d8321064e 0x191207bc13d0cfe 0x19fc1568003099e)) (q (w 0x3dc52c8689027a 0x24190831b064e 0xc499868881ef 0xaac1588179024a) (w 0xc841938a59055e 0x3dc34d80090636 0x496295849c81ef 0x4f65458569146d))) (q (q (w 0x8bc1218647100d 0x236a0a0c40d07f2 0xf042d786850482 0x24cc34d81790d26) (w 0x13940018689055e 0xc6c1908a5901ee 0x59600482ab064e 0x1a6c0b283ed1069)) (q (w 0x165415782ab1266 0x1a4c27280030d12 0xc6c1908a5902f2 0x59607b8009064e) (w 0x291c2d786330939 0x904091850f0a22 0x1a242ca82ab0562 0x5e434984e50006)))))) (q (q (q (q (q (w 0xc9c18d832114b2 0x5942b480f70012 0x5ac499869a82d7 0xc34482af0556) (w 0xc8452c80f709ca 0x5ae00483270636 0x13940018689121e 0xc6c1908a5901ee)) (q (w 0x2c2400482ab064e 0xfb42f280e90d36 0x1a240b2856902d6 0x139434980030b2a) (w 0xabc52c80f702f2 0xc9c15583210636 0x34c3f040e98012 0x157c2b383d481ef))) (q (q (w 0x28631180a082cb 0x196c24882430bd5 0x5e604583c682d7 0x21a45e7814111b5) (w 0x1a520a0c5110b92 0x23455441cf8112 0x87e20589c883c3 0x26da117c0430d29)) (q (w 0x71c58c42879156 0x1741fe87ba838f 0x168c12b83b4853f 0xdfc200845e84af) (w 0xa601680288543 0x236a016c33f073d 0xfb433242a58ad2 0xaae2cd80eb0052)))) (q (q (q (w 0xa420a840f0015 0x5ec0bb82848563 0xbb623e88dc8577 0x90e12185190245) (w 0x201c4cb82e9079d 0x5dc19d83f90cb2 0x19ec2f58a370f62 0x1edc0f185690ade)) (q (w 0xc162dc85950ec2 0x9ec39381070ec5 0x9640758a4b060a 0x8ec142827f032a) (w 0x1e4c3c2800d0f76 0xc144ef870c860b 0x1e4c00687bb0476 0x260a182c0bf0f0a))) (q (q (w 0x1e1400687bb1742 0x1d8a18ac79f0f26 0xc544008b6f0042 0xaaa182c3050e7e) (w 0x343dd87630482 0xaae3c283050f26 0x30e33c80c314a9 0x5e2182c23b1631)) (q (w 0x15942f14179859e 0xc441ca8854862b 0x108218dc2d11126 0x2c02193c3190646) (w 0xe4c192432b85a6 0x6b40304335872e 0xcee4728618835b 0x145454d81731585))))) (q (q (q (q (w 0x2c8423943458b2e 0x13a40e0855486c3 0xdee272871486df 0x1c5a0d6c3750359) (w 0x8aa1bac7190006 0xddc198422b8216 0x4c420f433187da 0xe0e0e6830486ff)) (q (w 0x13c18d80911179 0x4c41bd8973134e 0x2461bf8467098a 0xb342d7847d0f91) (w 0x4c419f84c5134e 0x246404809106f6 0xe3c1bfcaa70e35 0xcfc1f68377064a))) (q (q (w 0x103c1bf439d8e32 0xfb41bb8719073a 0xe76001871886ff 0xdfe048837f06e9) (w 0xcfc192840f06e9 0x50c10143bd8122 0x464242871d08fa 0x4dc09c89110aaa)) (q (w 0x50e37981cb007e 0x17340dd81c504a5 0x22a42aa85650b96 0x2efc38e42538a22) (w 0xddc390871104a6 0xe4c351836906a2 0xd941c986a30286 0xfb41bb83bd06d2)))) (q (q (q (w 0x1c5409887250122 0xddc553414386fe 0x1c640a1871b07da 0x103c59083248287) (w 0x9bc5d2871b08ca 0xc38b833f06ee 0x94e38780910e32 0x103c19a83830d45)) (q (w 0x4c439283310e36 0x24438c80030e2e 0x6ec5d8425384a6 0x1a8c1b185170aa6) (w 0x103c19a89991422 0x21a40bd813b0e36 0x94c39385c90fa2 0x1c7c38c80030e2e))) (q (q (w 0x1c942ca80910286 0xddc39087110262 0x1444286409187da 0x1a8c28885d28277) (w 0xddc4ad83990e3a 0x192a0a1c4cf0122 0x155400d83170386 0x28cc28e82e30276)) (q (w 0x4ee23c85111586 0x2b82129c47911bd 0xe2c4204331839a 0xe4e21c8a6e86ff) (w 0xaba15fc2bf01d1 0xad444f43bd808e 0x4c45698724856b 0x11cc048846e8797))))))) (q (q (q (q (q (q (w 0x29e02480a687c3 0x8a1f2c08b12e9 0x189c1f040238116 0xfae216880687c3) (w 0x32220fc4150649 0x6ac42740c98b2a 0x6ae2ea861b11b2 0x83a20fc40f083d)) (q (w 0x11362e186210b12 0x682077c35301dd 0x6fa0d0c21d0302 0x8762d088790ad2) (w 0x2a4a013c027069d 0x2340f882150902 0x8540f589be842b 0x1c2c2d989df0446))) (q (q (w 0xbd41b58a5a842b 0x1d740068744869f 0x113e11d872e86a7 0x3a2232c41b0c0d) (w 0x17437f4467875a 0x8ec4ef44718dfa 0xe941fa827288f7 0x9f42a4860e87eb)) (q (w 0x8d42e48a150b6a 0xc8604583208907 0x121e207841505f9 0x17cc0ca8333100d) (w 0x2b1c507828504fe 0x123e004826a8917 0x116422e83f1176d 0x188c0d54493976a)))) (q (q (q (w 0x159448d86208357 0x11dc48444978b8e 0x1c94464871888ef 0x5dc2f5449b8262) (w 0x1faa256c23904fa 0x2612259cab5033a 0x189441044b9899e 0x130620b8a98897b)) (q (w 0xb2a050c4490141 0x16c403b42cb8b52 0x5c62ed817080ef 0x1192268c5a11021) (w 0x16fc1eb44658b56 0x134e2d985d887af 0x6fa105c4ff0415 0x155c18a41bf8b42))) (q (q (w 0x3be2df80ee862b 0x95a26fc5a10cc9 0x8444ca42578572 0x76e2d281da8423) (w 0xa1a070c5af01c1 0x12418d42878b3a 0x50626c81408637 0x146a06ec5bd01b9)) (q (w 0x288400e44e989d2 0x122e505848a803b 0x1eba101c12d0405 0x1e9a27bc77309aa) (w 0x1b72264c7af0992 0x2b413484090ff6 0x269a056c009024e 0x3a418d89ad11c2))))) (q (q (q (q (w 0xc26283a300ba 0xc6e273870a84d3 0x17413489731412 0x24d407442698006) (w 0x1eba134c0d304d2 0xab45b944f9899e 0x119c4b944fd8012 0x2cb2281c00312ba)) (q (w 0xecc04b84df0a1e 0x140a283c2350566 0xc1d1831b11c2 0x3ac138450380ba) (w 0x1cf4119808503ee 0xc3416f83d48a37 0xe8c20583b50566 0x16e42cc8003098a))) (q (q (w 0xafa1dac503009e 0x13e428d87250b62 0xc26283b5135a 0x140c02e82690012) (w 0x18e27f806284d3 0x2e0a15fc4a30fd5 0x1440a43b5902a 0x13943b94005891e)) (q (w 0xdec451818a891f 0x293c4d586bb1412 0x2c074418b8816 0x1740c5848e86f7) (w 0x62e00183a30b32 0x1e3c2b8426984d2 0x119c38a4017802e 0x13ac23386f28947)))) (q (q (q (w 0x5d406444a38946 0x17242ca816a89d7 0x5744a4416b862e 0x172c1ed85ec89ff) (w 0x146e02e877a8a07 0x1cc228ec1730911 0x115228fc72f04d2 0x1df2290c3e90a8e)) (q (w 0x14963c5805d001a 0xfa200ac3370029 0x262294c35706aa 0x2ac2026c04d011a) (w 0x1bf2062c38b018a 0x12aa29bc70b001a 0x2fa20ccc199033a 0x103c4ad44ab89c6))) (q (q (w 0x1fec0a444e38756 0x13f20a4c109048a 0x123c18d8127014e 0xc26289ad09f2) (w 0xcec5be81de814f 0x9bc14e82990302 0xc6e078863c848b 0x28fc19dc9a30d25)) (q (w 0x2a043b9448f814e 0x7842c7843489f3 0x29c3c184330176 0x1a4a21ac0d30f3a) (w 0x13f605387830faa 0x81c212828b0785 0x10d412584fd0b1e 0x28fc2478433012a)))))) (q (q (q (q (q (w 0x34c3ce80a70f06 0xe8422b87da8517 0x16e41458bc307a6 0x34c067879d0866) (w 0xa2e05387830176 0x28fc0f588ff0d25 0x23fa145c28b014e 0x1a4a1f2c3e50b1e)) (q (w 0x103c3ed44358086 0x123c54a44fd8756 0xcac1e1879105aa 0x16cc046841503a6) (w 0x1cf405f821483a7 0x189c4378360842b 0x1bb4225821501a6 0x13f40e982c5011a))) (q (q (w 0xf9434941d38f3a 0x8562d9808d0132 0x34439e8ae30d6d 0x74c3dd821501a6) (w 0x1e420e9c79d0e16 0x74e04681d3091e 0x18419f887b00d9 0x35c27f81870e7a)) (q (w 0x25fc01483270516 0x1e445a78a490446 0x1a4c0f583ad137e 0x11442d9808d0676) (w 0x85404a80bb03a6 0x1b61ff878280c3 0x2363c180a70f21 0x49c337406180c2)))) (q (q (q (w 0x61e0de8a6081af 0x17a20dec4050e49 0x16542dc81bd14f6 0xbac4a541bd8e4a) (w 0x48c2b285cb0a2e 0x205c1f041d38bda 0x188210ac71b0e1e 0x6e42e0853b1686)) (q (w 0x74c2e382270e3e 0x90c50885ed0246 0x74e1a885950e22 0xe342a9819d04f9) (w 0x19540dc8681060a 0x48c2e58517044e 0x165438887210bda 0x107c1a881d30487))) (q (q (w 0xe7438b871907da 0x4c439241d38e36 0xb1632a89c08517 0x48c07a85cb062a) (w 0x144426e89c31152 0x6740a2848881eb 0x236c13e85650b96 0x3fc1ab859d0a16)) (q (w 0x14442868a250392 0x1c84145823b09ba 0x16f419441458e22 0x1c443908140833b) (w 0x21a213ec28b0b72 0x854236872707da 0x3d2182c71b102e 0x109c182838508a6))))) (q (q (q (q (w 0xddc28887110e42 0x13741458145144a 0xc5417d8b52860b 0x22a409180f50ace) (w 0x137451280030a22 0xbee159890c81eb 0xfb43e381410e4d 0x6f438d881701ea)) (q (w 0x15541ab8377060a 0x1c842dc800301fe 0x14442ef84dd0e22 0x1c6414581450e1e) (w 0x6f62da814081eb 0x21a409182950e4d 0x1a8c06781af0a22 0x51438780f50396))) (q (q (w 0x101414542958516 0x112419a4305852a 0x3de06787c701ee 0x1c6c07b827d0e4d) (w 0x1c6414a83ed060a 0x1c3c07a81cb0d46 0xb541e140f5828a 0x5160818b6081ef)) (q (w 0xf1a13ec0f50e39 0x1a6c04582d7069a 0x9a438b85af088a 0x1c9c38d85b50e32) (w 0x25cc1ba429584fa 0x2f841e442d5825a 0xb5c2188a8f0742 0x9f404587190b5e)))) (q (q (q (w 0xb5439382950d36 0x1afc12c8ab484fb 0x1bcc09387190862 0xa2e145872704fa) (w 0x2dbc14ac8c90e1d 0x1c9434d80450116 0x1c6c38c813106ea 0x9f437987270516)) (q (w 0x1c9406b82948517 0x1a6c38c8131008a 0x1bcc14584c50e4e 0x41413840d784fa) (w 0x9c6277802b09de 0x1a8c0988ba70e49 0x49c0a381af03ae 0x1b0406b82710e3a))) (q (q (w 0x9c4022869a84e3 0x40c34d42718e2a 0x29c4310427184e2 0x7bc0b78bab0a7a) (w 0x205433d85890b1a 0x35c2e286c104e2 0x51434d4271824e 0x1b0413884f10056)) (q (w 0x1bca015c12701ae 0x5c20a2c02b01ea 0x149c19242718c4e 0x218a13ec5af15ca) (w 0x1f22145c16f10ea 0xb3407084950692 0x4c44b983750b5e 0x1c7423e802b09da)))))))) (q (q (q (q (q (q (q (w 0x1c8c34d40e1828a 0x35c1df82f50632 0xac251837508fa 0xdac22642958262) (w 0x51438e8295096a 0x38417a80d701c2 0x9f6087827c852b 0xb5636085db10ea)) (q (w 0x9f414583a10dc1 0xb5436085af0e32 0xa5426181290d36 0x38425183750b8a) (w 0x51438e847d0056 0xf8c1e4427d81ae 0xb54310827d0756 0x35c34d808b05ae))) (q (q (w 0x38425183750b5e 0xa5426181290056 0x51438e847d0b8a 0x112c5cf871a84fb) (w 0xfb41af42d5884e 0x171c43a83c9021e 0xb5c16a86210b0e 0x1a6c2d785950d82)) (q (w 0x130c094827d0642 0x35c2e286c1052a 0x1c5423e81310e4a 0xac07084a306ea) (w 0x2a5a13ec1450e3a 0xb5c2d784950692 0xa542588b6a852b 0x11f42c783ab064a)))) (q (q (q (w 0x51438e84a306ea 0x9f429d869b0056 0xb5c1e380e101ae 0xdd42d7869b0116) (w 0x51438e80e10946 0x2fc38740e18056 0x51606b80e104de 0x9bc38788730de5)) (q (w 0x35c01580e104b2 0x20241ba402b828a 0x1c9206bc3af0056 0x1c6421981310c2a) (w 0x516245845e81c3 0x1c6a13ec4050476 0x256426540e181c2 0x16bc47e871d04b2))) (q (q (w 0x1c641f683c10aea 0x1a8a14ac1310e4a 0x8ec068828500ce 0xc04181837708da) (w 0x1c9c2e182950566 0xfb421380e10936 0x1c6417281310e4a 0x1c7c26a80d70e2e)) (q (w 0xacc59a40678056 0xddc09d83010e3a 0x16dc388872108da 0x2ec09dc59509aa) (w 0x4c4172872500ce 0x1c5c1f683db0e32 0x1c7c21380e101ae 0x8ec28140678056))))) (q (q (q (q (w 0x1c5c38c82e50276 0x1c7c21380e101ae 0x4ee2ca80bb0056 0x1c9c09d823b03a5) (w 0x109c07084510936 0x4ee015871f09aa 0x6ae3ff84170355 0x125a0e9c9930e31)) (q (w 0x8ec47e85ed04b2 0x1354033813b03a6 0xac38f85b705f2 0x109c0d587250b2a) (w 0x126c39385c301c2 0x19e36080d70e2e 0x8ec38c81650bd9 0x6ac392859507da))) (q (q (w 0x1c9c2e180e1084e 0x1b0406b87170936 0x1c640b280148277 0x1f3c561801b058a) (w 0x1f5c46f85110a62 0x256c38e88b508f2 0x1c5438887210276 0x6ac392859500ce)) (q (w 0x1c9c2e180e1084e 0x1b0406b87170936 0x6e015871f0b6e 0x1bcc159804f0615) (w 0x11e407a88df0286 0x89a07ac95b0e3a 0x1c44142827f032a 0x8ec2f68123017e)))) (q (q (q (w 0xb7c1ac80f507da 0x1c7c03387150036 0x6ac39285950056 0x1c9c2e180e1084e) (w 0x1b0406b87170936 0x19e15982528037 0x107c1a8823b0485 0x9d438b40f587da)) (q (w 0x202407a871501ae 0x1c9407084510056 0x181406b87170262 0xac38f87190036) (w 0x1c7c2db83d48037 0xac00d87190742 0xb3c048830a81c3 0x264c1de869b17b6))) (q (q (w 0xac36080e105be 0x35c38b801b0e32 0x115419985e88037 0xf2c38c40918802) (w 0x6042a1895e81af 0xa6414e844b12de 0x170c1378627042a 0x1c6c029802b0d82)) (q (w 0x35c00d88170e1e 0x201c275855081c3 0x111c13282670922 0x26645888a5d087e) (w 0x1c7c38887210b92 0x1c3c02987250b2a 0x1c6c01588090036 0x38439340f581ae)))))) (q (q (q (q (q (w 0x38207ac0f501c3 0x1c9438f80f500de 0xac00d870f00a6 0xdba00dc0d70e36) (w 0x10bc22a402b8a32 0x33413e40d786fa 0x154c0bb801881c3 0x2e844fc40198a9e)) (q (w 0x4c61d6869481eb 0x2ed422e817504a9 0xe4c50b89d50ee2 0x98c0638283130e) (w 0x50e405801a8277 0x29620bac24d0035 0x146a0d5c4490896 0xbc41b141d3801a))) (q (q (w 0x3de20a80f6842b 0xf92121c5dd0035 0x2d3a04ac5b3012a 0xfb4143425383d6) (w 0x179c5ad83c284ab 0x1054164427587da 0x1f7c4e68200850f 0x522126c24d1432)) (q (w 0x2b4374414982c2 0x2eb2056c4c512ba 0x904064416183ce 0x16e42db878a83cf) (w 0x1e4c1348784852b 0x1e2c134877c8593 0xbc628781e685ab 0xff443484390a41)))) (q (q (q (w 0xc161d488f68607 0x86218ac4d1100d 0x9e43c341498292 0x1e245e084cc84f3) (w 0x3cc23843258dfe 0xc9400681d31316 0x1e22192c59b0a4a 0x3b409a41d383a6)) (q (w 0xca61b4839a826b 0x9d2195c5691429 0x3cc4e1871300f2 0xca61a1832884eb) (w 0x196a19ac8c1100d 0xfc25542398472 0xd0e19581fa8677 0x245a12ac2551189))) (q (q (w 0x33c035426d84da 0x26402180e880d7 0x14442ce885a869b 0x9f6281827c86af) (w 0xc521acc4291605 0x14ec57343159176 0x106420b81a486bf 0x22440098356834b)) (q (w 0x23cc09140138a22 0xdbe1fe8511140a 0xdd61ca838f0bed 0x1c2a1c6c00b1799) (w 0x1cc21c9c6f50476 0x174398439b8476 0x106c1bd439d8e5e 0xe541bd43a18826))))) (q (q (q (q (w 0x1d2c1978554877f 0x1ce0d78072865f 0x11bc1cb844906f5 0x48a06ac0d508ea) (w 0x168444881fb0766 0xafa152c511054a 0xb3c43f42bf8b76 0x121c57283c08767)) (q (w 0xf865cd801a8797 0x11c2033c0670e05 0x1c2a1f1c6ff001a 0x6a1f1c3e3080a) (w 0xf8c56843e5937e 0x161c1e343e38dfe 0x112c24344138aea 0x9a437e847308ea))) (q (q (w 0xf8c38086270dfe 0x9a437f44198e1a 0xbf220dc3e30e02 0x25741ca838f09c6) (w 0x170c12242fd8d76 0x1c34313848701aa 0x106c37e83e30e02 0x3541378b2081ab)) (q (w 0xf8c38086270832 0xf8c38080d30e1a 0x14a41fa880681ab 0x2440bd82670166) (w 0x1efc51b845908aa 0x1dc41fe85c910d2 0x2462da84390b32 0x352059c83701a9)))) (q (q (q (w 0x5ee20280c113a6 0x5ec3808a1b0cfd 0xe5628881e682f7 0x2a8418880210cfd) (w 0x257425c82fd059a 0x14dc37f42fd898a 0x4ea0bdc17b075e 0x14da09dc5b50872)) (q (w 0xbf435d43e38006 0x1e6c43081fa85fb 0xfd613f8285032a 0x25f220cc3f108b1) (w 0x22c07b441f8aea 0x1ecc006877e81ef 0x114e12c801c8853 0xa1450a8173052d))) (q (q (w 0x5ce118859b0576 0x6a14bc397157d 0xaee1118b9b0482 0x6a1cbc5950bda) (w 0x81c00d41018202 0x816102801a840f 0x6a125c24b0035 0x80400d42098412)) (q (w 0x226044801a8403 0x6a047c08f0035 0x16cc00d446f8b5a 0x11ce2d8801a88e3) (w 0x6a083c1070035 0x7b400d41eb83d6 0x426084801a83db 0x6a086c10d0035))))))) (q (q (q (q (q (q (w 0x7c408b41118222 0x946128801a822f 0x6a244c8890035 0x22fc00d448b9136) (w 0x1256429801a891f 0x6a24bc8ff0035 0x7c44b7449b90ae 0x12ae51f801a8947)) (q (w 0x6a25aca2f0035 0x2b7400d44b9926a 0x132e47d801a8987 0x6a266c1f115d5) (w 0x2d6400d44e396be 0x142e5c7801a89d7 0x6a286ca830035 0x7c45e943ad875a))) (q (q (w 0xc7e18f801a8a37 0x6a254c4a90035 0x3ec00d45219282 0x86610c801a81f7) (w 0x6a0f4c1e90035 0x78400d41fd83fa 0x149e0f8897883c3 0x6a294c1f10d4d)) (q (w 0x1dc00d44d389a6 0xc26184801a80ef 0x18a089c1f10225 0x7c4013406383e2) (w 0x7c6233801a804f 0x6a233c4fd0035 0x18400d404d809a 0x87e10f801a80c3)))) (q (q (q (w 0x6a098c1310035 0x73c00d425384a6 0x5260a4801a839f 0x6a056c0ad0035) (w 0x93400d4095812a 0x6e1b7801a849b 0xb06160882513f9 0x4e21b7c8f10591)) (q (w 0x86227ec4e70396 0x3943c445419556 0x126c12240e58a82 0x189c50485c304de) (w 0x14c04687770dae 0x28243bb424581a6 0x81224dc053011a 0x1ddc1b78223039e))) (q (q (w 0x11cc0f58053011a 0x91424d821f0f12 0x14c0468777025a 0xb2420580e4843f) (w 0x2343bb86d703d2 0x87c37f80d300a6 0x14c04687771412 0x1d9c25c869481cb)) (q (w 0x39606980e50936 0x112c137862706c1 0x8c1f6839683d3 0x39434a808b16de) (w 0x8e02987910b92 0x1a5210fc49103cd 0x1e1a122c37b01ee 0x284c45040238046))))) (q (q (q (q (w 0x2f3c2a887cf0426 0x29743f587f90192 0x84e2e485950b6a 0x189c0f481710489) (w 0x5c4011879282e3 0x1e1c13b881d01ca 0x5c61c783be8047 0x8e2122c0eb0401)) (q (w 0x44c24e42298452 0xf041e1858b0116 0x8e604588ae8227 0x1472164c5a10685) (w 0xa34310417782ee 0x90426f428d8c2e 0x29e02e80a68687 0xd8620a840f13dd))) (q (q (w 0x64a1b7c0d10a19 0x11c5dc41938b6a 0x1dc4259889c871f 0x26a1cbc4450fd6) (w 0x108c586409b8b4e 0x1e1a191c3190646 0xefe1d783fd01ca 0x1ab21e0c3390ecd)) (q (w 0x2ec067845f070e 0x1ab2207c767070f 0x103c04c822f1722 0x8be3b3823907da) (w 0x12dc5a484b1071d 0xa341378925129a 0xe2c22d84271742 0x26405d80cf0d5a)))) (q (q (q (w 0xfb411780470456 0x163c2c084130472 0x16bc16b83c70b16 0x8ae34a87310046) (w 0x221411a85071445 0x2ef422f422f87fa 0x1a540888252851b 0xf1e2fe852a871f)) (q (w 0x43c24e818f005d 0xf8c11a87d0831f 0xf8e37f86f50e1a 0x7e43d7856d1059) (w 0x14ac24e80eb09be 0x103e2cd85af001a 0x98419980350415 0x2ca4304856d1536))) (q (q (w 0x12940e486eb0fa2 0x103c3c587310a5e 0xd614a859b0902 0x1cf2105c2330e61) (w 0x127407582330686 0xd4105800d0a56 0x49201ac3ed0b5e 0xd43c982ab001a)) (q (w 0xfb42d783af07c6 0x2c4c18c82df098a 0x16bc2c5818f11d6 0xdb41b58321055a) (w 0xb34185831109da 0x242c383bd01b6 0x286c0068326806b 0x2c4c01a82770456)))))) (q (q (q (q (q (w 0xef41858321055a 0x82201ac2cd0012 0xd40888077078e 0xc841568b13031e) (w 0x162c2c785af0632 0xb3400483bd0616 0x1164217827c806b 0x165437f87010726)) (q (w 0x13b401a82f680ef 0xef416683110616 0xcfc21040358012 0x2e1b2800a81b7) (w 0x1e4435b80c50f39 0xd41ba80da8223 0xaba092c3ab0012 0x496004812517b6))) (q (q (w 0xc341a083650719 0xb342d784f30fd2 0x241de83ab0b16 0xb2c005418f806a) (w 0x2e2c5830d099a 0xe841a0811308c9 0xeac2c385af071a 0x189429782aa8227)) (q (w 0x72c3af87310aa6 0x9e437f86ad0196 0x12741d7800d0a4a 0x1ab2065c58b0b5e) (w 0x3429286ff017a 0x1274065884f0556 0x162c2c085af075e 0x1bfc2fd86ac817b)))) (q (q (q (w 0xd9c05e850f001a 0x13b408983690722 0xb34092800b098a 0xd41ba8377077a) (w 0x2e0c783ab0012 0x3641c7800d01b5 0xeac01a83750016 0x5e4074400b8012)) (q (w 0x9e2005c5af0016 0xeac1c64035882e 0x32e0f98498817b 0x186206cc5950bd1) (w 0x23541e740db902a 0x44e217853105d2 0x33437b80770e15 0x1c2c20287010dea))) (q (q (w 0x29c29b407788a2 0x289c005892a824b 0xf0c2d78066831f 0x1af41904067878a) (w 0x19fa0f9c0d10132 0x1bd2021c1f30086 0x14641cb41f38706 0x1f44064840d07f2)) (q (w 0x1c1c0f980d50576 0x1bfc2dc81250dee 0x11c2021c0430d42 0xacc38183c514f2) (w 0xa1c1e18b13017a 0x26240bd86f5090e 0x1bfc092804305fa 0x29e42d787028193))))) (q (q (q (q (w 0xdec05e8467078a 0x26241e182b3067a 0xbf402186f5090e 0x2da0bdc6ff024a) (w 0x15cc2bb85af09f6 0x2f416f8705078a 0xacc19e8301030a 0x35430589890786)) (q (w 0x10c243837702f6 0x1bfc06486fb05fa 0x19442968212816f 0x16bc38184fb0a22) (w 0xf1438285730aee 0x49437b870700ce 0x50438140678dfe 0xf0c03383ab15ca))) (q (q (w 0x10c24386f70e0e 0x1bfc2dc812505fa 0x502033c0d50192 0x49406a86f70e0e) (w 0x9a05ec6ff0b72 0xf2c2c5818305e2 0x2f438185af05a6 0x4940218487063a)) (q (w 0x19c06a80b70dfe 0x79c28b8396804f 0x1bdc38381831176 0x49406a85c90b72) (w 0xdec1ec80670dfe 0x19fa013c043004e 0x18b4224837b01ee 0x121c068847508da)))) (q (q (q (w 0x1a8400680b70086 0x49401386f50706 0x9dc03b40278dfe 0x10e0138701001a) (w 0x1bd406a85c91075 0x7ac0f082230086 0x9c38081250b2a 0x10c05980768087)) (q (w 0x9c3808125001a 0xd5430a40278dfe 0x17b42e5845f01c2 0xdc3204043880a) (w 0x1de11a8b1880cf 0x2ce21f8447062d 0x9e013841b0df9 0xde422a81b905b1))) (q (q (w 0x3f4321815b0caa 0x8bc26f82b5098a 0x7c2b385cb0b9a 0x21c11a859f0902) (w 0x15a451440b7910a 0x7e11a801f016e 0x25c511848509bd 0xb0205bc3fd046a)) (q (w 0x301412b4087810e 0x32620881a4817b 0x94c0c180291361 0x3562978b248053) (w 0x175439d851b0c05 0x18044f4860281c3 0x24659f809081fb 0x9a092c2350549))))))))) (q (q (q (q (q (q (q (q (w 0x28341f541418432 0x1014036415b8926 0x1e1402e879280db 0x12ec44684be82f7) (w 0x1aac02e86ac830b 0x175431185fe834b 0x198c25e8a9c83e7 0x82631280530baa)) (q (w 0x109c22e80a908a9 0xe142a7852d0c3a 0x82e03c8b130ece 0x474253852d0cf9) (w 0x1e340fd87570ada 0x21340c882230e92 0x1b5c17982950a4a 0xc9208ec59b09ce))) (q (q (w 0x1ddc3e6850f0416 0x9ac104811d010a 0x4b436b824f05e6 0x139c02987870c4a) (w 0x1f6425e83a0823b 0x11820fdc11d0b56 0x28643ec8349083a 0xffc4408bc10b52)) (q (w 0x1ddc08e8787025a 0x1ddc042805303f6 0x6bc425411d83f6 0x1e440e58a8683f7) (w 0x60c285824d004e 0x4c43c484d908e2 0x82455687768413 0x207406786ad0716)))) (q (q (q (w 0x1cc43c980bb01a6 0x22420284a88413 0x8c05186950f22 0x82439881310f12) (w 0x2b3c35642098f26 0x82e30580cf1742 0x3d43b3804d0eed 0x1ab4105860b154a)) (q (w 0x8c13b8209143e 0x53e0a78026809b 0x82e23781750409 0x12a2084c109004d) (w 0x84e3bc877b00da 0xc4fa806d15a1 0xc7c02682138426 0x1840f0820101c6))) (q (q (w 0x38e10284730416 0xf22105cad30f29 0x86625483ed05f6 0xfc3b4842509a5) (w 0x139c00184fd0ef2 0xfe02680eb025a 0x177c3bc806d1171 0x2c56786a880db)) (q (w 0x864060820b1502 0x1b6273800300da 0x1de201fc03f0d5d 0x7ac071422b8866) (w 0x93625a806081c7 0x25742c782190415 0x84c238850b03c2 0x9342ef820101d6))))) (q (q (q (q (w 0x10c403641e1809a 0xc06782ab007e 0x163c0f684e701ce 0x130c0868205004e) (w 0x177c31581e108e6 0x804075804d049a 0x84074403f81c6 0x34c10080218132)) (q (w 0x139c001403f807e 0x38e18486d280db 0x101409180d7048d 0x5243fb40d78b2a) (w 0x1b6c00184c514d2 0x1b6c3bc814304da 0x39e0f5803f009a 0x38c3c285c301f5))) (q (q (w 0x138c05680030fa2 0x5d40308223009a 0x64406b40ad807e 0x88c59f80e30286) (w 0xfc0ba8061009a 0x1014056802700da 0x5d4030804d01ce 0x253437040ad807e)) (q (w 0x17b415585c70b86 0x16540f587d10ab6 0x10241d78223080a 0x18402682530496) (w 0x2b4184814302ea 0xeb434c40d7807e 0x3ac11183570f2a 0x9b4285818f04a6)))) (q (q (q (w 0x7ac05683090286 0xfc0ba806101ae 0x189c0fe8520815b 0x3a404a8b6e81af) (w 0xa440304095815a 0x1e14026803f02ea 0x9b406b80950efa 0x34c13480e30286)) (q (w 0x13401f81eb015a 0xfc03c8930807f 0x13602683a3014e 0x132a04ac2dd08e9) (w 0x48a01fc03f009a 0x9a026c241080a 0x2f43a740ad8296 0x1bbc15c81a70762))) (q (q (w 0x35e16b8746817b 0x201a071c1890911 0x31c1188c07140e 0x3ee053835281cf) (w 0x29a086c0a70851 0x131c1eb41439252 0x18e28280628293 0x12ca0a5c5a10365)) (q (w 0x140429c41758b7a 0x36e2e180da8313 0x21a0c7c2a30589 0x16fc08940878b4e) (w 0x69e11a82c88227 0x20120c2c5c10309 0x16ec10a41b38b92 0x7b6289832e83c3)))))) (q (q (q (q (q (w 0x9a0fec27504a9 0x75c01341d583aa 0x40e081802683af 0x9a080c101004d) (w 0x13bc01341d183a2 0x84e27980268417 0x9a10ac4f1004d 0x13c013404b8096)) (q (w 0x1160228026809f 0x9a083c107004d 0x4140134127824e 0x42e0858026820b) (w 0x9a024c049004d 0x5340134147828e 0x4ae096812a804f 0x77a08ac12d0229))) (q (q (w 0xfc44ed412d825a 0x1cb4005872e829b 0xcac13d41df8e6a 0x8c62d7849c8433) (w 0x7e40ec856f0065 0x7660c7830e8067 0x2b20fcc04f004d 0x40c2044247809e)) (q (w 0x2e2125c0ad16d6 0x249205cc10b05a2 0x265c32c424d824e 0x1f441fc8490849f) (w 0x11421541e783ce 0x98647c892e84af 0x111406ec12701b9 0x401e837284d7)))) (q (q (q (w 0x13a201ec64d0422 0x1dc42be803d0876 0x2cfc135860b088a 0xf627285b506ba) (w 0x1fac29a8b3f043d 0x5d6222877102ea 0x1d9400687730b6a 0x11142da8b030316)) (q (w 0x9040f3403d807a 0x994133835d167e 0x1ebc222876d1242 0x1d9201ec03d0a4a) (w 0xd6c3b9818b801a 0x11140ab852f07d2 0x40c0a3403d807a 0x7f628881fc83cf))) (q (q (w 0x7f210fc2630905 0x294a136c79509c2 0x15d42c385db0126 0x13fc095820e84eb) (w 0x170c0f583e1091e 0x4ae2388183007e 0x236c03c888b0305 0x41c129427d8026)) (q (w 0x1e540758356850f 0x9e43ce800b13ea 0xc2c2578a6a8547 0x1641cf815d0622) (w 0x9d4193834b153a 0x2f6c167802f019e 0x9bc40180e90132 0x1e74120804f0546))))) (q (q (q (q (w 0x92a02cc03f04f2 0x74408b816f03de 0x49c01380ad03aa 0x2ff40744099842a) (w 0x2240838200822f 0x9e4148879c8113 0x7be08484ea82df 0x5be0b7826b0f2d)) (q (w 0x1e7401f88c90e65 0x1de40fe820184f2 0x1e740b784e10006 0x2c01e416f84f2) (w 0x111410087c10ef2 0x8c20b7c16f0f2a 0x27d400141fd85ae 0xf84102877908e6))) (q (q (w 0x50c3bc420183d6 0xa020a1c0790306 0x50c10082230372 0x1e020c1c25f017e) (w 0x1ccc0c182350372 0x1da20c1c2790f3a 0x2514100c7950016 0xc3bc85b91216)) (q (w 0x3fc0cd88648463 0x43c07440ff836a 0x4cc08c8b370516 0x6d40c886db01d6) (w 0x7f4074410f88fa 0x66e0cd85510a1e 0xe44018b9901d1 0x11f40da819b026e)))) (q (q (q (w 0x3fc3ca85af021e 0x9bc01f84e70f3a 0x1e7c13c806d0ef2 0x8c201cc18302de) (w 0x1e5c08d84d70a66 0x5e43b440398072 0x5b446b80e905ca 0x14cc1188119166e)) (q (w 0x1e5c26780030ef2 0x60c0b7879f04de 0x75402281e681ff 0x16342c7828b01d2) (w 0x43e12681270af6 0x6440c1803901fe 0xe60b7879f0db6 0x297207fc241007d))) (q (q (w 0x1444100411b8312 0x110c1e8875905c2 0x1e74036877909ce 0x2c136413784f2) (w 0xc5a0c1c7790ed2 0x124428b814b0636 0x134408d83148323 0xe9c0df82e70322)) (q (w 0x158c1e885670752 0x6242a7411b87a6 0x1f9c09a402b8056 0xac1c082ff100e) (w 0x140a015c4d10f9e 0x16543a6849101fe 0x794281801681ff 0x144428b80ff045a))))))) (q (q (q (q (q (q (w 0x1d341e6802b044e 0x139c25080390f32 0x5bc03681830b2a 0x16e413c879d007e) (w 0xec33482c6802f 0x145c0c886790002 0xb6c18a40018a22 0xea41d3800101b2)) (q (w 0x46c00b83d502ca 0x1b427381370306 0x16542dc87990e9a 0x1e74250803f0072) (w 0xd3a000c16f04f2 0x16345d584bb042a 0x5740b3853d0b12 0x1704087824d024e))) (q (q (w 0x1b6c000801784de 0x60a000c16f0f3e 0x135c00185b9123a 0x1e740008797007e) (w 0x14b4226402b84f2 0xb941e888d7084e 0x5b40bc80ff8ed2 0x1a640158119166e)) (q (w 0x135c001877904de 0x43cb816f0f3e 0x9bc02c80fe8057 0x43cb816f0f3e) (w 0x46400187790056 0x3fe0008797099e 0x1de2087c0011499 0x1da4087800300b2)))) (q (q (q (w 0xae015816f0f3e 0x135407f85b904c1 0x43cb802b05ca 0x49c48e87968003) (w 0xed2015c5b90232 0x24bc15440598b86 0xec00383a902c2 0x196c32c866d058e)) (q (w 0xe42ca87990e9a 0x16e40368183043a 0x145c000873309ce 0xee13c879d0bc2) (w 0x9e43ce816904b6 0x3c607880010e66 0x277c07880a9034d 0x1e740008733046a))) (q (q (w 0xb645e840a984f2 0x156c04b8a37044e 0xea078c5b9046a 0x8640a581f70022) (w 0x139c0c180f10152 0xe43a681c900da 0x1ccc13c879d046a 0x93c2b140118002)) (q (w 0x146428b814b04f6 0x82c176403b8432 0x1d3401d40a9824e 0x9e43ce80390f32) (w 0x1da201cc0010e66 0x51c26282130056 0x1abc02581af029e 0x3ac0008733039a))))) (q (q (q (q (w 0xae3ca80110072 0x21e42e385670d99 0x3c45b403b8b86 0x96401d87990d32) (w 0x4401c802b051e 0x5bc3cf85950b72 0x9e4318879d0e66 0x50c0f740118002)) (q (w 0x11ea008c7950022 0x1ccc008802b817e 0x4613c879d0002 0x1364001827d0ef1) (w 0x9e43ce85950022 0x1e7400087330476 0x2c27b400184f2 0x14c39740118992))) (q (q (w 0xee12b80e88073 0x7a407480f706f5 0x1a2075c27101a6 0x1f940d780710652) (w 0xce2034c52d16f6 0x114074407187fe 0x3de15c812e81e3 0x1dda07fc1af0ebd)) (q (w 0x5541498765173a 0x43e527852504f2 0x3a208dc1010911 0x81a09ac1eb092e) (w 0x4d404980e9020e 0x46a09bc46f03d6 0x1e2208dc46f04a2 0xff405b8767003e)))) (q (q (q (w 0x2e1c3bb401f8006 0x293c59f801f0eca 0x2de0ff872e803f 0x2dc0468063003d) (w 0x43c3401f949e 0x7e087801f0287 0x125408d814101f9 0x4de00f8136821f)) (q (w 0x50600183fd0519 0x5043b28b7f0eed 0x18405b80bf0286 0x7e527801f026e) (w 0x242ea846f021d 0x4de5338316821f 0x4d20a5c11904c1 0x4d623981ef0126))) (q (q (w 0x2d12031c0630f65 0xcdc1fb82e3026e 0x4bc04d856d03ca 0x16dc119808515d2) (w 0x2cfc00f82690f1a 0x7c16a801f0a3e 0x26e1348766810b 0x43a042c01f010a)) (q (w 0x7c046810f8c46 0x4c43c44155810a 0x9a40aa82d512a6 0x7a042c085003e) (w 0x922042c0850136 0xb9431185d50b86 0xb8c248409b8eee 0x159c2b583a7142a)))))) (q (q (q (q (q (w 0xb940cc892f04b6 0x15244a541558b6e 0x159c2b5828f142a 0x1e0c0aac92f02aa) (w 0x1df43bb87450136 0x83a04dc765149e 0x7ac13f82590296 0x16dc39785c3017e)) (q (w 0x1cbc04d877d05ca 0x2143b28777003e 0x43c3c1823b149e 0x7c042872f0136) (w 0xc0388766803f 0x293c0018787149e 0x1de41158b9e80e3 0x1c603887650eee))) (q (q (w 0x7540e888750491 0x34c2e1826f053a 0x135417286270012 0x394134876501ca) (w 0x7e00f807105aa 0xa12038c37d086d 0x97c12d80e7026e 0xfec03886751226)) (q (w 0x21606383ef167e 0x39e3c3809b8f1a 0x8bc3d7414b8006 0x1ba426787970a4a) (w 0x4ba0a5c14b098a 0x2840b883110566 0x576504808c825f 0x1e24109804f025e)))) (q (q (q (w 0x253c39d412f84d2 0x2ba402d81e304b2 0x49404686230b86 0xb54267801f025e) (w 0x133c05b41258296 0x1a22092c1250e6e 0xa140d7814f0216 0x84c02780cd0466)) (q (w 0x17a097c77b003e 0x3343a2877f0456 0x65c0e1805f8ef2 0x3341198b31050a) (w 0x1de43be812f0ef2 0x49414a872f0eee 0x3440e681a4825f 0x96449d84c108ea))) (q (q (w 0x8cc05f805b050a 0x188c05081710b86 0x1d7c01280728297 0x3441a680bf01d2) (w 0x13c1c186ab0732 0x7c0a58783003e 0x133c09781250e5e 0x23aa012c1250efa)) (q (w 0x11bc08d8b6907ce 0x512039c1eb0baa 0x1cc04683fd0452 0x19e433882ef0a5a) (w 0x65c1f78071062e 0x4c423f878908f2 0x1d243c6878b0dae 0x7c17c80bf07f6))))) (q (q (q (q (w 0xc05b8787004a 0xf7a038c599052a 0x43c04685110736 0x1ce00181310f12) (w 0x19ca038c02500e2 0x1492092c3fd112a 0xacc065412f899e 0x234205823b112e)) (q (w 0x943748109025e 0x1c43098071098a 0x32e012813480e3 0x1a22084c0cd060d) (w 0x19240ec812f801e 0x44c03a81090cea 0x32c4c7877b08f2 0x7c17c8779019a))) (q (q (w 0x1d143bf872f004a 0x1c43be84cf0eee 0x172c206818e8197 0x41c34441138292) (w 0x8340d081468297 0x1864231862082c3 0x83c08c84a70a5a 0x22425c824302c2)) (q (w 0x11e40a586890996 0x170c0f581350ef6 0x9400f804f0196 0x1df426785b70da6) (w 0x6a4013402580e2 0x24e439d861903a2 0x1c600486250baa 0x32e3cb81570f0d)))) (q (q (q (w 0x19c08280590c9d 0x129c25284990232 0x5406c82eb0a1e 0xacc2b3856b074a) (w 0xeec339822d047e 0x16642db83fd024a 0x3a404680b900f2 0x170c004804f00e2)) (q (w 0x1e3401280cb167e 0x7c10980030f16 0x1b1c2138a84802b 0x7d41db405988c2) (w 0x144450281230ace 0xc2cc83bf1152 0x1c402c808c80e3 0x2400180150f12))) (q (q (w 0x21fa00ac0250196 0x13c34b805985a2 0x5426284cf0dd2 0x9a40724015803e) (w 0xfc012801500e3 0x1640744015804a 0x16600f8213009e 0xf441e983590609)) (q (w 0x16dc23084270442 0x366288804c8173 0x1dfc3bb80b90f06 0x1df401280e9001e) (w 0x543bc80590ef6 0x25419182f6801f 0x5c4313804f01a6 0x164007803904e2)))))))) (q (q (q (q (q (q (q (w 0x7c012801504ee 0x2da007c025007e 0x61200ac72d09ca 0x7e093847d0416) (w 0x7c4d580030135 0x9600780150286 0x1e2202cc01f001d 0x147c3b3805901ee)) (q (w 0x127a012c02504d2 0x91c013817f000a 0x1660938215009e 0x96004800f004a) (w 0x3c04ac009002d 0x2daa012c0250137 0x7ac093811b000a 0x2e6012800f011a))) (q (q (w 0x7c405f89ab0281 0x2405c8059002a 0x560a18025001e 0x5205cc1eb0499) (w 0x4c200ac025007e 0x3de00a8269004a 0x1e2426c802500e5 0xfc00a826901ee)) (q (w 0x14b423b4015804a 0x9610b82db056e 0x2402c8b870ec9 0x1de43bb8015001e) (w 0x1ce04d80150e5e 0x214432b84270421 0x96412d825f0386 0x8cc05f805b050a)))) (q (q (q (w 0x1704311812f0b72 0x1cbc02c87650efe 0x3c3bb8009002e 0x234202dc01500e6) (w 0x1ec33581db013a 0x236c0d380970ace 0x7c3bd851102be 0x16e402d8783046a)) (q (w 0x1cbc3b284e50eee 0x1dfc004801700b2 0x5e00780150e8a 0x1aac0eb804b028d) (w 0x40402c876509b6 0x1e0c3bd872f102a 0x49c0f880b916d6 0x3c00481eb021e))) (q (q (w 0x560398015002e 0x21200bc05d01cd 0xff411a8a370a0a 0x5e0658017011a) (w 0x17402cc11d0e61 0x5e0ae8015002e 0x214402dc2591679 0x5b40f9405d8c46)) (q (w 0x6a429685510a1e 0x188c0e4873b114a 0x170c02e844b0192 0x1cc400a82d509ae) (w 0x57400a873100b6 0x5e00b826900e2 0x16202dc0cf0145 0x1b43c3878d010a))))) (q (q (q (q (w 0x7ca039c15d002a 0x71a042c5a90a46 0x10400381b70772 0x67c09c803100fe) (w 0x3cc0438899017a 0x1740d580850f12 0x1b43c6874909ce 0x1cc406486230392)) (q (w 0x217400a806d00e2 0x1cc00b815d0b82 0x1b43058208800f 0x814237808c802f) (w 0x88c3c481cf0036 0x72405f828503e2 0x139c00381eb002e 0x5e00a806d0f0e))) (q (q (w 0x4640e782450265 0x88c12c81eb041e 0x72427389df0506 0x1c439880bf0b86) (w 0x3f200dc01500da 0x11bc24a87f301c6 0x6a020c6230baa 0x56a003c017000e)) (q (w 0x1f0c39740178542 0x314355878300b6 0x1c3bc8777002a 0x1c3bb877915a6) (w 0x8dc12f805e8037 0x1ddc05f89df0506 0x6c01f872f0392 0xe200dc015000e)))) (q (q (q (w 0x1c00d80150cbe 0x16c0f8804080b7 0x1c3c1801b0012 0xdec02b806a8083) (w 0xa5c3448371035a 0x21d409680db0c36 0xa6414e84a30302 0x2064313827104de)) (q (w 0x242e185850e5e 0x177c00d8451002a 0x2e5a02bc0070082 0x189c4b181af04de) (w 0x5402b81c90e5e 0x277a00dc01b000e 0x1cbc02080bf089e 0x54003801b007e))) (q (q (w 0x5601f8734800f 0xa140b98195002d 0x5e0638b3104b6 0x10a00dc0f30065) (w 0x42c0a740338476 0xca020c0490426 0x1e40d34033819a 0x12604580e88087)) (q (w 0x9fc12f865b13ad 0x53411a8a4b02e6 0x1d143bf813a80af 0x1e3459f813a80b7) (w 0x704076812080bb 0x1ae004884c80bf 0x23aa036c009133d 0x244d840718012)))))) (q (q (q (q (q (w 0xa6004802880e7 0x26203fc00902c1 0x100419a40098012 0x2162e4843107e2) (w 0x2bc0e8804101d1 0x1714093821508fa 0x49c10584ba8083 0x14540be408788fa)) (q (w 0x154c1f98830812f 0x72c1c5837f03da 0xb5c27a409989ba 0x51c0a7802f024e) (w 0x12c045810300aa 0x27c139402f83ae 0x14ec0584055887a 0x26e00587a68117))) (q (q (w 0x27e34581b5105d 0x12e068804b022d 0x2c63ba800b0f51 0x21a05cc09b0ee5) (w 0x14943d740878b8a 0x14e0298730817b 0x86a04fc09f100d 0x7943b88265016a)) (q (w 0x2d62e485b5045a 0x129a01cc0390f05 0x1e42033c4a500ce 0xbe401e405380a6) (w 0x32621c83dc818b 0x1de2065c0530f0d 0x2a43bd40d18072 0x38e086878c81b7)))) (q (q (q (w 0xe2073c00702f5 0x9e40658269001a 0x3de0c5876681db 0x1604070c52701c1) (w 0x5c423581ab0fe2 0x1f740508623031a 0x16ac01a879303e6 0x39c13c80f7001a)) (q (w 0x3de00387848143 0x3be21780ef08b9 0x672072c0e50e61 0xafa07ec4410ac2) (w 0x10c00941018746 0x1e22021c2350a22 0x2d9c013410389b2 0x1d9c005804f000e))) (q (q (w 0x49c04380a906da 0x1394081878b020b 0x26340654103898a 0x1e42087c789072a) (w 0x1c3c480430106 0x20e0a1810f0f26 0x1c041803b0e61 0x40c0a1810f0f26)) (q (w 0x40e11a8a028107 0xbd2087cb3f0379 0x414057853f05f2 0x171409380870152) (w 0x1e2c305847d0416 0x2c00f40af8106 0x1e2c0578793000e 0x14a4046401f8106))))) (q (q (q (q (w 0x12c19886b68107 0x7c000800d043e 0x41601d869c815f 0xb3c08dc16d1675) (w 0x5fc347809312f6 0x12c1238117004e 0x85402781270076 0x2bc000803d023b)) (q (w 0x40c04140af803e 0x22041c01f0c16 0x147c01e8103809e 0x9a4057877b0106) (w 0x1b2041c01f0002 0x13c04582470562 0x26a409384c51356 0x1ac40e68b18815f))) (q (q (w 0x1ada092c2350086 0x2bc09280a5814a 0x9a407b800d0096 0x2be00f80010106) (w 0x110c56a82bd0421 0x153c32b818905c2 0x24fc0dd81c509a2 0x1a9439685110712)) (q (w 0x47439a87390e7a 0x4142dc803b0096 0x9a407b80af001a 0x20e00f80010106) (w 0x2a604389e30151 0x2a203bc1cd00ed 0x41604180af8016 0xdb40548b6703f1)))) (q (q (q (w 0x120406d8127010e 0x20c08280070416 0x20e00f800104d2 0x1aca043c0bb1085) (w 0xb5405e804b00ee 0x1de00f80830002 0xb5403b803b0e6d 0x600f80010106)) (q (w 0x7e3c484d90085 0x45c01380bb03f5 0x1de10a804f024e 0x22c34a83a117b5) (w 0x1e4403b81270f26 0x58a00fc215003e 0x117422f842d004a 0x2cfc2cd80c7141a))) (q (q (w 0xe1409385c50f12 0x1e3400f87671356 0x7e2508001015e 0x13e40638b3f00ad) (w 0x18c06384331566 0x7c00684a10002 0x2ec07f401f84ee 0x13c0938117004e)) (q (w 0x1cb200fc01f042a 0x1284000801f1746 0x2540608ba8804b 0x12840008025080a) (w 0x14524811a804b 0x2b408b817f0126 0x13c39f88b3004e 0x2c0278009042a))))))) (w 0x12c01f004a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56081535901736),(1,6980034645),(2,17114325164),(3,2089172),(4,69823878703372083495608360),(5,15369674953),(6,16980287575),(7,140203169316904),(8,1135033564229763177),(9,7858979576871576707132),(10,125351036977204),(11,309517049934562005758608113717),(12,2231327531125035324546893402669072),(13,160632553102242524999815262751938297897001),(14,2576158208575719640092998600474660),(15,1040448616273453096),(16,11074273428),(17,12952797270),(18,69823324963242513472593960),(20,14765695028),(21,8389140521),(22,1008927826593300624),(23,7859213790443230765096),(25,563013731605823553),(26,139103053717600),(28,1013426472713093184),(29,123709353893928),(30,109959686316085),(31,1581108),(32,9371986446865946648616),(33,7858875982535073472565),(34,9195003944),(36,1745045),(37,123709353500712),(38,68726725287989),(39,13490004008),(41,123703380328512),(42,563000537063809106),(44,9408978935580891455529),(45,954832946501156929),(46,69825498628161),(47,88859885123838878064943145),(48,16912449588),(49,138551350878261),(50,8523669591),(51,19608344265358635009359050810507755560),(52,4848065415398045822954228358635600),(53,139101174472878),(54,127556838817924),(55,69827377815646),(56,1148555359906676908),(57,120960574455940),(58,6510190624),(62,2150158270771006118245676999884844),(63,860291443683557416),(66,172884213976857684589016645113229825490988),(67,88515048603665),(68,103363018915880),(70,16913170556),(71,117107988668468),(72,572025879267123285),(74,140203236270120),(75,3726512545258270916620),(76,172881056715544448323342345010323441131537),(77,1135024217575620708),(78,531472590289051655),(79,1416266117775067917329522599869760669913284649),(80,626467180197147490916214833205),(81,140204712665248),(82,1134986279256596533),(83,8322211925),(88,1144031411797000264),(89,15053115179580162408514),(90,572025876112646177),(91,116561118298176),(92,1135024212408041544),(94,15436054630),(97,539028040743222646325279454808432212754436),(98,69824827433013),(100,69826371133487),(101,68176164077632),(104,954831297166606400),(106,4685941425713220952081),(107,567040919343797306954848567356),(108,68726255525941),(110,1040401339219894312),(111,1144040764491153513),(112,348491518001465400756106920877851902574645),(113,1015915),(114,123709285908544),(115,16980279422),(116,132),(117,140202833780929),(118,139096543199296),(119,3837386691425358962720),(120,1122344),(122,17046446165),(123,14228111444),(125,8322211907),(126,69827377684559),(128,38388006931717495716503637),(129,8523422693282724356136),(131,90718635196456),(132,53332421566529),(133,125905155432488),(134,8322375767),(135,69827377840229),(136,138553498665084),(137,170161622491094888977211484550922311868420),(138,1026915284114505769),(139,14295498888),(143,1324083581899038726),(144,88859885123836129285840932),(145,68726725247036),(146,68916630679596336025182261),(147,15503515688),(149,9408974511156100497449),(155,262470492037476332793661702193),(157,572015433302425665),(158,563000534983155732),(159,32946955232168386186657838),(161,1835104),(162,20771540433841510343871323326378377248),(164,56631627538511),(169,869299194304921649),(170,309516445693076181571676414005),(171,6912925781),(172,53332488675393),(181,2576175536713438473953523349798958),(183,123153825923159),(186,4686036009552873971765),(187,4280113054993776779309),(195,562985690569449504),(201,8523825199),(203,35667149065325183559393312),(209,15053020599040118112288),(210,139102449172496),(217,4686036009551196028975),(222,572025879267156034),(233,16980410468),(238,572014334193680422),(239,864746109674258496),(240,572014334193680454),(245,1466420),(246,3837377673228705988649),(248,1876020),(257,9003042489464432959505),(259,1098976176620339252),(271,69827377504309),(274,572025878662881333),(284,125908847075461),(286,29140078370836),(297,14295531572),(298,64379912048927321551708201),(308,15100207189),(323,117106914263080),(324,8523358249),(330,1884279),(333,9445881522747256512685),(335,9371513496330056687701),(339,139651399532649),(341,139649050722388),(344,1013427027972497541),(353,1035953271506542656),(379,15436726471),(385,69827377766485),(403,138553499295951),(406,69825901346903),(413,3726571094802407170065),(418,69825901404205),(419,69825901322327),(422,10738630801),(427,563007134804443172),(431,9445881510652964102334),(432,8302030245798761463872),(433,69827176489054),(439,123704789999668),(447,53332622934033),(451,7121168345324382240841),(462,139102449565760),(473,8560325195227005517957),(480,109957673091158),(496,14295728180),(498,1098981675117879348),(500,69827377872990),(506,157908632347869603129126486432674708979732),(524,563003286044237856),(527,1130533264211607716),(538,138548197007484),(553,3874254706735039329250303535497252),(555,995348850271715360),(560,140204712902849),(568,16443416628),(581,1098976177224319028),(582,35737684934673),(597,134698496589876),(598,4612235521357964099629),(606,140204712779969),(644,1035937878343753792),(655,123709286776896),(658,16980426854),(685,68725651431484),(686,1004356049392238624),(713,69827377815649),(760,572010484829118496),(772,572022031244599355),(794,454899300049428500),(795,1787965337157812228),(806,3252519),(809,3350823),(811,1783483730447679532),(813,1842030525603495980),(815,4362510377),(839,12885983296),(842,1081430),(863,8523251537251001966679),(874,122602056654880),(884,15436906601),(905,3984965149811403989012),(935,3837377668281373466665),(941,88519209394236),(943,35737685065760),(952,69826907979835),(993,53330676457513),(1000,69827377725500),(1043,1148557008301629628),(1075,454892702644117542),(1076,69827377856604),(1083,562985691106377760),(1100,454899300049428518),(1108,68727664844892),(1110,68725181481013),(1124,69827377684545),(1127,563005482785480745),(1133,68727664844860),(1135,68726255534148),(1168,69827377741886),(1169,69827377684542),(1174,1035944471051493460),(1200,1134986279256465449),(1219,69823350931488),(1222,8523358261),(1224,157908300264026684373581145366796356141092),(1229,35738288914449),(1239,16913301571),(1243,454896551270432809),(1259,15053020599039849799746),(1275,69826908004411),(1280,138546250604604),(1281,69827377799228),(1286,53331616145440),(1294,25390246441303524251942918),(1295,8523620369),(1302,572016533216993321),(1307,68727664771132),(1317,68723839295520),(1319,15436677225),(1334,8523620444),(1344,53332622778400),(1362,8523620425),(1367,53332622934089),(1372,8523620437),(1376,454892702778335252),(1378,563003285842878496),(1383,6510329873),(1385,8389402711),(1432,53330676531260),(1439,67),(1461,127006345150630),(1472,8523538497),(1482,68725986893841),(1486,56631359103049),(1487,6510329929),(1488,17046446175),(1498,53332622811168),(1511,4686022498755199959119),(1516,563003286044188737),(1517,120960574890117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x943dd80950e79 0x1e4a012c01f001a 0x7c0128731012a 0x421880dc804b) (w 0x15e01280278942 0x12840008aa50049 0x1d9a012c0570ece 0x2c0814077954a)) (q (w 0x7c02b8731004a 0x9610f8730803f 0x15e071813b0739 0x1cfc3c9829f02b1) (w 0x128400080070f0a 0x940138083803e 0x96041801f011a 0x20c01285df00ad))) (q (q (w 0x7c2508001167e 0x260208008804b 0x1e4c00182a7009e 0x9400f80070f0a) (w 0x1c0044027807a 0x94013804f003e 0x2407a87768013 0x7c00384a10002)) (q (w 0x7e07881168013 0x4e00f80930025 0x1a3c049810b01ad 0x7c12080130e6a) (w 0x4e004859b0a12 0x1eac00080170ed9 0x9611a8009167e 0x106443b80ef026d)))) (q (q (q (w 0x10cc0638a4b176a 0x3403184cf167e 0x552013c013004a 0x21c3544041967e) (w 0x8d4020804b003e 0x940138143149e 0x292009c0090026 0x1dcc5ce81430096)) (q (w 0x2400980bd0e7a 0x3e40894013801a 0x237c1ab88db0246 0x77c120851108f2) (w 0x1cdc39c873d0586 0xbe400683af0012 0x1ca012c0130016 0x10045ed83f500f2))) (q (q (w 0x2cfc2cd814507da 0xdf422e4027846a 0x2b140318027085e 0x9e00f80bb001a) (w 0x50c025800b0249 0x1ba40098025004e 0x9e009800b0012 0x10602783b300d9)) (q (w 0x2cc403a817700f9 0x3bc11981090ebe 0x2ec0cb8479167e 0xa542cd8011017a) (w 0x1ada008c00d0012 0x440a1804b091a 0x38c04d801f0176 0x340098025004e))))) (q (q (q (q (w 0xec56981428023 0x33c08840138022 0x4c01d801f004b 0x5a008c00d0022) (w 0x443b3878d167e 0x21c3564013846a 0x4c3c3804b003e 0x1f2009c011046a)) (q (w 0x70c0dc83db141a 0x2cc403a8a8108be 0xe1406682330ebe 0x1cc43b3878d167e) (w 0xa6c07040178022 0x1e1c01a8623104e 0x4c3c885ab002e 0x1cc43c985c30012))) (q (q (w 0x157431040138022 0x2f6c296854b07da 0x96412d869500ce 0x8cc3af8b310386) (w 0x65c3c880a10baa 0x131405d84790086 0x2c020801f0f12 0xa54398801305f2)) (q (w 0x243c5878d075e 0x4e00887930b86 0xb5c20f842700e1 0x2abc01780690216) (w 0x1ab43c4850f070e 0x2e5406c804d080a 0x1e4c07886950076 0x4c0118767070a)))) (q (q (q (w 0x5e00480110f16 0x28c23080bb0da9 0x1e4c3b380170f22 0x5e00880130046) (w 0x9e17b802d0615 0x33c01384bd064d 0x5c1678bdb003e 0x4c01d869501e2)) (q (w 0x4e00480110f26 0x4a00bc4310659 0x7a013c01100ba 0xb600982350eb6) (w 0x243c585930025 0x4401687310046 0x12c06a86ac805b 0x135400980270f0e))) (q (q (w 0x24008878b0ece 0x9c55280ca804f 0xb400880130ece 0xbe4c68012804f) (w 0xe2c34a845717b5 0x32c0678ba10d5a 0x7c05d802f0e62 0x182c008802d004e)) (q (w 0x55c3d840118026 0x24008800f0f0a 0x7e048877c8027 0x40405b40278f56) (w 0x9c11284310e5e 0x9e00980110012 0x9c0a188c90a3d 0xe72013c0130022)))))) (q (q (q (q (q (w 0x44013808d131a 0x7c00040278026 0x4c00880090f56 0x403280128003) (w 0x29c00b80d08003 0x9c13b8001017a 0x600480110026 0x2cc05a84ad0cb5)) (q (w 0x2cfc2cd8263130e 0x101c3c682350b92 0x1ddc11a81b3146e 0x4400787930b92) (w 0x1bc0048001052a 0x4400787930f16 0x1e4a009c0010012 0x4c07281430606))) (q (q (w 0x40088777001e 0x26343c940138012 0x24008800f0002 0x47c32989d6802f) (w 0x32400c85cf006e 0x2b3c1b181e103ba 0x2cfc5d089f70a5e 0x1e340078793052a)) (q (w 0x5c06580090f16 0x133c00980110002 0x600480010f16 0x166c06140098cbe) (w 0x50a007cb3f0c6e 0x1524090401180ba 0x195c1b1860d0c9a 0x2b0411e87130ad2)))) (q (q (q (w 0x4e00080f30b6a 0x25a00bc0cf0699 0x2640e580510156 0x1e400b86ad06fe) (w 0x10e400e82670026 0x166c3c68b3f13ee 0x16d43e1873101e6 0x2c03b40138002)) (q (w 0x6400981d28033 0x162009c1430f22 0x50c00987930f86 0x4e3bb87910002) (w 0x4009865f00a5 0x50c50f80e68027 0x39c55c81428033 0x7600983af0f22))) (q (q (w 0x39c00e898d01c9 0x4e3c88013075e 0x233c3c4800b0781 0x243988023080a) (w 0x2e00982410002 0x90400588ad0eed 0x80c35b400b8026 0x2c00680010172)) (q (w 0x1e9a009c5af0902 0x44b086b70676 0x45c02380e8803b 0x15b40f28990803f) (w 0x3cc00d89b70626 0xcc3af80b90362 0x2cfc0848233019a 0x42cd85b90006))))) (q (q (q (q (w 0x7a00dc00b001a 0x3439e8773004a 0x6e0a1801b0016 0x10142ad843307a5) (w 0x50c2dc801b0482 0x4c00e401b8016 0x6c5cf81428027 0x6e0a1800b0866)) (q (w 0x4e4018807b1439 0x226431a874f03da 0x2c00182330392 0x7a00ec00101e6) (w 0x1dcc00e873d01a6 0x6c005800d0172 0x2c400f803c803b 0x240ef80eb01a6))) (q (q (w 0xc00e824104aa 0x7600d80010016 0x34c08b84350025 0x6c00680090e7a) (w 0x5a009c00b003a 0x5e39f86b90092 0x7e00580c50039 0x3a011c23901d1)) (q (w 0x20403d8517013a 0x4f4091855b06a2 0x280401183ed06c2 0x3ac00680130482) (w 0x16e4101801f002e 0x42d7800b0b36 0x3e00d8009003a 0x3c39a80eb0f51)))) (q (q (q (w 0x90412a8009003e 0x26000801b0026 0x24003898d0f09 0x17a007c00b0006) (w 0x68c04f865302a2 0x100c1f980c10be2 0x1dfc59f877114da 0x1e140688431065a)) (q (w 0xc00085b9000e 0x1204004800f0016 0x219c03581528027 0x149435f81190252) (w 0x1e140688431065a 0x6940678001000e 0xe4009877b0032 0x2dc00580030f06))) (q (q (w 0x3cc2298009001e 0x34421880130ef6 0x42cd85b9167e 0x2c00180070f0a) (w 0x5d2007c009001e 0x172412085ed07f2 0xc00480070f0a 0x3c2cd800b0b72)) (q (w 0x184000c00109ce 0x2e000803e8013 0x3e1d383f900a9 0x4e28b840d10d1) (w 0x4ac1f687d10555 0x94c1f082230052 0x5e00085df075e 0x5aa00cc00103e1))))))) (q (q (q (q (q (w 0x248c007819304ca 0x1cc2007c0130b92 0x81a009c001007e 0x4047401b8002) (w 0x7e0008470803b 0x122a011c00103d5 0x425540258002 0xb600083e4804f)) (q (w 0xdba017c00104a5 0x408340318002 0xa600080288067 0x22201ac00107c1) (w 0x414340378002 0x600080148073 0x1e4a00ac00b0e5d 0xcc00d403b800e))) (q (q (w 0x1cc200ec01f003a 0x3a2008c00b0022 0x3743d040398072 0x2201ec0190862) (w 0x1cba01fc011001a 0x44053803f00b6 0x1060128114807f 0x10e00c81d30f4d)) (q (w 0x10c41f485010379 0xac39a4047967e 0x4401c80470032 0x55c01e402b807e) (w 0x24b201ec0190ef6 0x136400183e901ba 0x1dea01ec03d0862 0x64218873517b2)))) (q (q (q (w 0x97404288a8808f 0xf43bf80bf030e 0x2f3c00180b71242 0x11c28889af09b2) (w 0xfc2ef85c90056 0x6400884310b7a 0x5bc008402b8016 0x3b400440118056)) (q (w 0xf6008802b88a2 0x6e00c80410035 0x266c356803101d1 0xc605f801104c6) (w 0x65c1a2860900cd 0xfe2da852f08f2 0x10601880530021 0x43c00c80310001))) (q (q (w 0x1fa000c78d0082 0x4fc51640318066 0xfc0a483470c12 0x43407d85bd032e) (w 0x2fc297804309b2 0xce008802b0002 0x9fc111802d01d1 0xac5b580bf04b2)) (q (w 0x441348027024e 0x401980bd0046 0x2013c03d0512 0x3f4007402b9702) (w 0x9c00087510f46 0xd400a400f8032 0x9c0078a030446 0x400882690056))))) (q (q (q (w 0x8c00e86948003 0xa007c0010076 0xe407b800701be 0x400c84a1001e) (w 0x1ec401c8006801f 0xc401b40118002 0x49c5b580e9008a 0x3e00780230022)) (q (w 0xd7a005c00b0e7d 0x4005401188d2 0xac400280108017 0x9400d80290042) (w 0x7c024802f002e 0xd2002c00f0046 0x2fc0e482850446 0x4600080f7001e))) (q (q (w 0x4c0068ad30011 0x4008814301ee 0x4c0068009000a 0x407b80110016) (w 0xea004c3af000b 0x143d484e10006 0x6400780010012 0x9000e)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h14 h15 h28 h44 h56 h60 h64 h75 h76 h78 h91 h92 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1335 u92 92),Z2343,Z3206⟩,⟨(R u14 Z476 14),(R (R Z1630 u64 64) u160 160),Z2541,Z3689⟩,⟨Z920,(R (R Z1839 u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z4025⟩,⟨(R u85 Z1104 85),(R u56 Z2023 56),(R u121 Z2937 121),Z4119⟩⟩,⟨⟨(R u65 Z64 65),Z1496,(R Z2379 u78 78),Z3263⟩,⟨(R (R (R (R Z665 u69 69) u73 73) u78 78) u79 79),Z1659,Z2594,Z3900⟩,⟨(R Z962 u27 27),(R u101 Z1894 101),Z2778,Z4044⟩,⟨(R u85 Z1157 85),Z2064,(R u57 Z2953 57),Z4141⟩⟩,⟨⟨(R Z163 u12 12),(R u14 Z1519 14),Z2399,Z3351⟩,⟨(R u15 (R u14 Z781 14) 15),Z1732,Z2645,Z3984⟩,⟨Z1022,(R u101 Z1934 101),Z2852,Z4079⟩,⟨(R u56 Z1195 56),(R Z2164 u108 108),(R u121 Z3036 121),(R u56 Z1195 56)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1562,Z2469,Z3559⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,(R u60 Z2662 60),Z4003⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R u57 Z2921 57),Z4101⟩,⟨(R Z1232 u120 120),(R Z2299 u173 173),Z3166,(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1339,(R u14 Z2347 14),Z3210⟩,⟨(R u76 Z499 76),Z1640,(R Z2563 u178 178),Z3774⟩,⟨Z924,Z1847,(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨(R u85 Z1109 85),(R u56 Z2030 56),(R u121 Z2941 121),(R Z4125 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1504,Z2383,Z3306⟩,⟨(R u14 Z684 14),(R u37 (R u1 Z1678 1) 37),(R Z2618 u179 179),Z3906⟩,⟨(R u91 Z980 91),(R u101 Z1901 101),(R Z2802 u120 120),Z4065⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2977 121),Z4147⟩⟩,⟨⟨Z183,Z1533,Z2411,Z3495⟩,⟨(R u14 Z791 14),Z1749,(R u60 Z2649 60),Z3991⟩,⟨(R Z1037 u92 92),(R u101 Z1939 101),(R u56 Z2863 56),(R Z4083 u107 107)⟩,⟨(R u56 Z1200 56),Z2168,(R u57 Z3106 57),(R u56 Z1200 56)⟩⟩,⟨⟨Z400,(R u91 Z1580 91),Z2477,Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R u56 Z2666 56),Z4008⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),(R u57 Z2925 57),Z4105⟩,⟨(R Z1256 u27 27),(R u101 Z2320 101),(R (R Z3179 u64 64) u190 190),(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1447,Z2358,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z510 u73 73) u78 78),Z1647,Z2583,Z3825⟩,⟨Z929,(R Z1870 u108 108),(R u56 Z2764 56),Z4036⟩,⟨Z1129,Z2044,(R u121 Z2945 121),(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1511,Z2388,(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R u14 Z697 14) u142 142),(R u101 (R u65 Z1704 65) 101),Z2627,Z3910⟩,⟨Z995,(R u37 Z1907 37),(R u56 Z2812 56),(R Z4069 u107 107)⟩,⟨Z1187,Z2124,(R u121 Z2981 121),Z4153⟩⟩,⟨⟨(R u14 Z261 14),Z1544,Z2435,Z3505⟩,⟨(R u76 Z821 76),Z1754,(R u56 Z2653 56),Z3995⟩,⟨(R u21 Z1044 21),Z1958,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4087⟩,⟨Z1213,(R (R (R Z2192 u11 11) u44 44) u171 171),(R u57 Z3118 57),Z1213⟩⟩,⟨⟨Z404,Z1588,Z2485,Z3645⟩,⟨Z897,Z1788,Z2683,Z4016⟩,⟨Z1076,(R u101 Z1998 101),(R (R u57 Z2929 57) u185 185),Z4109⟩,⟨Z1288,Z2332,(R Z3183 u190 190),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1464 21),Z2369,Z3259⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1655 u92 92),Z2590,Z3870⟩,⟨Z936,(R u101 Z1889 101),(R u56 Z2768 56),(R Z4040 u107 107)⟩,⟨(R u21 Z1140 21),Z2055,(R u60 (R u57 Z2949 57) 60),Z4135⟩⟩,⟨⟨Z141,Z1515,(R u15 Z2392 15),Z3322⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1726,Z2641,Z3917⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),Z2832,Z4073⟩,⟨(R u56 Z1191 56),(R (R Z2141 u44 44) u170 170),(R u60 (R u57 Z3002 57) 60),Z4161⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z830,Z1760,(R u60 (R u56 Z2658 56) 60),Z3999⟩,⟨(R u21 Z1057 21),(R u37 Z1969 37),(R u57 Z2916 57),Z4092⟩,⟨Z1222,Z2276,(R u121 Z3138 121),Z1222⟩⟩,⟨⟨Z459,Z1609,(R u57 Z2490 57),Z3665⟩,⟨Z903,Z1818,(R (R Z2698 u120 120) u124 124),Z4021⟩,⟨(R u21 Z1083 21),Z2016,(R u121 Z2933 121),Z4115⟩,⟨(R (R Z1310 u28 28) u154 154),(R u14 Z2339 14),Z3200,(R (R Z1310 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1336 u92 92),(R u14 Z2344 14),Z3207⟩,⟨(R u14 Z477 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z3690⟩,⟨Z921,(R (R Z1842 u44 44) u164 164),(R u37 (R u21 Z2719 21) 37),Z4026⟩,⟨(R u85 Z1106 85),(R u56 Z2025 56),(R u121 Z2938 121),Z4122⟩⟩,⟨⟨(R u65 Z65 65),Z1500,(R Z2380 u78 78),Z3293⟩,⟨(R u14 Z677 14),(R u37 (R u1 Z1666 1) 37),Z2600,Z3901⟩,⟨(R u91 Z967 91),(R u101 Z1895 101),Z2796,Z4045⟩,⟨(R u85 Z1159 85),(R u57 Z2067 57),(R u57 Z2954 57),Z4142⟩⟩,⟨⟨(R u76 Z178 76),(R u14 Z1520 14),(R u15 Z2400 15),Z3488⟩,⟨(R u15 Z785 15),Z1734,Z2646,Z3987⟩,⟨Z1028,(R u101 Z1935 101),(R Z2855 u120 120),Z4080⟩,⟨(R u56 Z1197 56),(R Z2165 u108 108),(R u121 (R u91 Z3038 91) 121),(R u56 Z1197 56)⟩⟩,⟨⟨Z353,(R u15 Z1563 15),Z2471,Z3560⟩,⟨(R u85 (R u65 Z862 65) 85),Z1771,Z2663,Z4004⟩,⟨(R u85 Z1064 85),(R Z1983 u167 167),(R u57 Z2922 57),Z4102⟩,⟨Z1235,(R u101 Z2304 101),Z3167,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1340 u92 92),(R u14 Z2348 14),Z3211⟩,⟨(R u76 Z500 76),Z1641,(R Z2565 u178 178),Z3816⟩,⟨Z925,(R Z1866 u108 108),(R u101 (R u85 Z2745 85) 101),Z4032⟩,⟨(R u85 Z1110 85),(R u56 Z2031 56),(R u121 Z2942 121),(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1506 14),Z2385,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1692 65) 101),(R Z2619 u179 179),Z3907⟩,⟨(R Z985 u67 67),(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120),Z4066⟩,⟨(R u85 Z1170 85),(R u121 Z2096 121),(R u121 Z2978 121),Z4148⟩⟩,⟨⟨(R u76 Z184 76),Z1537,Z2416,Z3496⟩,⟨(R u14 Z792 14),Z1750,Z2650,Z3992⟩,⟨(R Z1039 u92 92),(R u101 Z1940 101),(R u56 Z2869 56),(R Z4084 u107 107)⟩,⟨(R u56 Z1201 56),(R Z2169 u108 108),(R u57 Z3111 57),(R u56 Z1201 56)⟩⟩,⟨⟨Z401,Z1583,(R Z2482 u108 108),Z3639⟩,⟨Z883,Z1784,(R u60 Z2667 60),Z4013⟩,⟨(R u85 Z1069 85),(R u101 Z1995 101),(R u57 Z2926 57),Z4106⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2325,(R (R Z3180 u64 64) u190 190),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1449 21),Z2361,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u76 (R u75 Z592 75) 76),Z1652,Z2586,Z3854⟩,⟨Z930,(R u37 Z1873 37),(R u56 Z2765 56),Z4037⟩,⟨(R u21 Z1130 21),Z2046,Z2946,(R Z4132 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1512 14),(R u15 Z2389 15),Z3317⟩,⟨(R u15 Z727 15),Z1712,Z2629,Z3911⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1908 37),(R u56 Z2813 56),Z4070⟩,⟨Z1188,Z2135,(R u121 Z2982 121),Z4158⟩⟩,⟨⟨(R u14 Z262 14),(R Z1547 u78 78),Z2437,Z3506⟩,⟨(R u76 Z822 76),Z1755,(R u56 Z2654 56),Z3996⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4088⟩,⟨Z1216,(R (R (R Z2193 u11 11) u44 44) u171 171),Z3129,Z1216⟩⟩,⟨⟨Z405,(R u91 Z1592 91),(R Z2486 u108 108),Z3647⟩,⟨Z898,Z1797,Z2689,Z4017⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),(R u121 Z2930 121),Z4112⟩,⟨Z1293,(R u14 Z2333 14),(R (R Z3184 u64 64) u190 190),Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1470 u157 157),Z2372,Z3260⟩,⟨(R u15 (R u14 Z619 14) 15),Z1656,Z2591,Z3871⟩,⟨Z943,(R u101 Z1890 101),(R u56 Z2769 56),Z4041⟩,⟨(R u21 Z1142 21),(R Z2058 u120 120),(R u60 (R u57 Z2950 57) 60),Z4136⟩⟩,⟨⟨Z151,(R u14 Z1516 14),Z2394,Z3325⟩,⟨Z777,Z1727,Z2642,Z3981⟩,⟨Z1016,(R u37 Z1913 37),Z2849,Z4074⟩,⟨(R u56 Z1192 56),(R (R Z2143 u44 44) u170 170),(R u57 Z3010 57),Z4167⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u15 Z1556 15),(R (R Z2459 u64 64) u176 176),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,(R u56 Z2659 56),Z4000⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u57 Z2917 57),Z4094⟩,⟨Z1225,(R u37 Z2278 37),(R u121 Z3143 121),Z1225⟩⟩,⟨⟨(R u14 Z465 14),Z1620,Z2511,Z3666⟩,⟨Z904,Z1819,(R (R Z2699 u120 120) u124 124),Z4022⟩,⟨(R u21 Z1085 21),(R u56 Z2017 56),(R u121 Z2934 121),Z4116⟩,⟨(R (R Z1311 u28 28) u154 154),Z2340,Z3203,(R (R Z1311 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1337 u92 92),(R u14 Z2345 14),Z3208⟩,⟨(R u14 Z478 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,Z3756⟩,⟨Z922,(R (R Z1843 u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z4027⟩,⟨(R u85 Z1107 85),(R u56 Z2028 56),(R u121 Z2939 121),Z4123⟩⟩,⟨⟨(R u65 Z66 65),Z1501,(R Z2381 u78 78),Z3294⟩,⟨(R u14 Z678 14),(R u37 (R u1 Z1672 1) 37),(R Z2615 u179 179),Z3903⟩,⟨Z969,(R u101 Z1896 101),Z2797,Z4048⟩,⟨(R u85 Z1166 85),(R u57 Z2070 57),(R u57 Z2955 57),Z4143⟩⟩,⟨⟨(R u76 Z181 76),Z1527,(R u15 Z2401 15),Z3491⟩,⟨(R u15 Z786 15),Z1735,Z2647,Z3988⟩,⟨Z1034,(R u101 Z1936 101),(R Z2856 u120 120),Z4081⟩,⟨(R u56 Z1198 56),(R Z2166 u108 108),(R u121 (R u91 Z3040 91) 121),(R u56 Z1198 56)⟩⟩,⟨⟨Z371,(R u15 Z1569 15),Z2475,Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,(R u60 (R u56 Z2664 56) 60),Z4006⟩,⟨(R u85 Z1065 85),(R u101 Z1985 101),(R u57 Z2923 57),Z4103⟩,⟨(R u57 Z1242 57),(R u101 Z2307 101),Z3168,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 (R u75 Z1384 75) 91),(R u14 Z2349 14),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u76 Z501 76),Z1642,(R Z2567 u178 178),Z3817⟩,⟨Z927,(R Z1868 u108 108),(R u101 (R u85 Z2746 85) 101),Z4033⟩,⟨(R u85 Z1111 85),Z2033,(R u121 Z2943 121),(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1507,(R u15 Z2386 15),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 (R u65 Z1698 65) 101),Z2625,(R Z3908 u107 107)⟩,⟨Z989,Z1905,Z2806,Z4067⟩,⟨(R u85 Z1171 85),(R (R Z2112 u73 73) u107 107),(R u121 Z2979 121),Z4149⟩⟩,⟨⟨(R u76 Z185 76),Z1539,(R (R Z2430 u79 79) u107 107),Z3501⟩,⟨(R u14 Z793 14),Z1752,Z2651,Z3993⟩,⟨(R Z1040 u92 92),(R u101 Z1941 101),(R u56 Z2875 56),Z4085⟩,⟨(R u56 Z1202 56),Z2181,(R u57 Z3112 57),(R u56 Z1202 56)⟩⟩,⟨⟨Z402,(R u91 Z1584 91),(R Z2483 u108 108),Z3641⟩,⟨Z894,Z1785,Z2676,Z4014⟩,⟨(R u85 Z1073 85),(R u101 Z1996 101),(R u57 Z2927 57),Z4107⟩,⟨(R u121 Z1268 121),Z2329,(R (R Z3181 u64 64) u190 190),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1452 21),Z2366,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u76 (R u75 Z596 75) 76),(R Z1653 u92 92),Z2588,Z3866⟩,⟨Z932,(R u37 Z1880 37),(R u56 Z2766 56),Z4038⟩,⟨(R u21 Z1131 21),Z2048,(R u60 (R u57 Z2947 57) 60),Z4133⟩⟩,⟨⟨(R u1 Z101 1),Z1513,Z2390,Z3318⟩,⟨(R u15 Z728 15),Z1723,Z2630,Z3913⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1909 37),(R u56 Z2814 56),Z4071⟩,⟨(R u56 Z1189 56),(R (R Z2138 u44 44) u170 170),(R u60 (R u57 Z3000 57) 60),Z4159⟩⟩,⟨⟨Z285,(R Z1550 u78 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z823,Z1756,(R u60 Z2655 60),(R Z3997 u107 107)⟩,⟨(R u21 Z1048 21),(R u37 Z1960 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4089⟩,⟨Z1219,(R (R (R Z2194 u11 11) u44 44) u171 171),(R u121 Z3132 121),Z1219⟩⟩,⟨⟨(R u1 Z414 1),(R u91 Z1597 91),(R Z2487 u108 108),Z3661⟩,⟨Z899,(R (R Z1813 u67 67) u107 107),(R (R Z2694 u120 120) u124 124),Z4019⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R u121 Z2931 121),Z4113⟩,⟨Z1305,Z2335,Z3188,Z1305⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u85 Z1475 85),(R Z2377 u78 78),Z3261⟩,⟨(R u15 (R u14 Z621 14) 15),(R Z1657 u92 92),Z2592,Z3898⟩,⟨Z946,(R u101 Z1891 101),Z2770,Z4042⟩,⟨(R u21 Z1144 21),(R Z2060 u120 120),(R u57 Z2951 57),Z4139⟩⟩,⟨⟨Z157,(R u14 Z1517 14),(R u15 Z2395 15),Z3327⟩,⟨(R u15 (R u14 Z779 14) 15),Z1728,Z2643,Z3982⟩,⟨Z1019,(R u101 Z1932 101),Z2850,Z4077⟩,⟨Z1193,Z2150,(R u57 Z3011 57),Z1193⟩⟩,⟨⟨(R u15 Z317 15),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,(R u56 Z2660 56),Z4001⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u57 Z2918 57),Z4099⟩,⟨(R Z1230 u120 120),(R u37 Z2287 37),(R u121 Z3144 121),(R Z1230 u120 120)⟩⟩,⟨⟨(R u14 Z466 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3668⟩,⟨Z906,Z1822,Z2700,Z4023⟩,⟨(R Z1102 u150 150),(R u56 Z2019 56),(R u121 Z2935 121),Z4117⟩,⟨(R (R Z1312 u28 28) u154 154),Z2341,Z3204,(R (R Z1312 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1338 u92 92),Z2346,Z3209⟩,⟨Z479,Z1634,(R Z2562 u178 178),Z3773⟩,⟨Z923,(R (R Z1844 u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z4028⟩,⟨(R u85 Z1108 85),Z2029,(R u121 Z2940 121),(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R u14 Z1503 14),Z2382,Z3300⟩,⟨(R u14 Z683 14),(R u37 (R u1 Z1677 1) 37),(R Z2616 u179 179),Z3905⟩,⟨(R u91 Z971 91),(R u101 Z1898 101),Z2798,Z4049⟩,⟨(R u85 Z1167 85),(R u57 Z2076 57),(R u57 Z2956 57),Z4146⟩⟩,⟨⟨(R u76 Z182 76),Z1530,(R u15 Z2402 15),Z3493⟩,⟨(R u15 Z787 15),Z1737,(R u56 Z2648 56),Z3990⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R u56 Z2862 56),Z4082⟩,⟨Z1199,(R Z2167 u108 108),Z3105,Z1199⟩⟩,⟨⟨Z372,(R u15 Z1573 15),Z2476,Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),Z1774,(R u60 (R u56 Z2665 56) 60),Z4007⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R u57 Z2924 57),(R Z4104 u107 107)⟩,⟨(R u57 Z1245 57),(R u101 Z2313 101),Z3178,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1389 91) u92 92),Z2356,(R (R Z3233 u64 64) u191 191)⟩,⟨Z505,Z1646,Z2579,Z3823⟩,⟨Z928,(R Z1869 u108 108),Z2753,Z4035⟩,⟨(R u85 Z1112 85),Z2042,(R u121 Z2944 121),(R Z4128 u107 107)⟩⟩,⟨⟨Z87,(R u14 Z1510 14),Z2387,(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R u14 Z694 14) u142 142),(R u101 (R u65 Z1703 65) 101),Z2626,Z3909⟩,⟨Z990,(R u37 Z1906 37),(R u56 Z2811 56),Z4068⟩,⟨Z1182,Z2117,(R u121 Z2980 121),Z4152⟩⟩,⟨⟨(R u76 Z187 76),Z1541,(R (R Z2434 u79 79) u107 107),Z3503⟩,⟨(R u76 Z820 76),Z1753,(R u60 (R u56 Z2652 56) 60),Z3994⟩,⟨(R Z1041 u92 92),Z1957,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4086⟩,⟨Z1203,(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57),Z1203⟩⟩,⟨⟨Z403,(R u91 Z1586 91),(R Z2484 u108 108),Z3644⟩,⟨Z896,Z1787,Z2677,Z4015⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R u57 Z2928 57),Z4108⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2330,(R (R Z3182 u64 64) u190 190),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1456 21),Z2367,Z3258⟩,⟨(R u76 Z602 76),(R Z1654 u92 92),Z2589,Z3868⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),(R u56 Z2767 56),Z4039⟩,⟨(R u21 Z1133 21),Z2052,(R u60 (R u57 Z2948 57) 60),Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1514 14),(R u15 Z2391 15),Z3321⟩,⟨(R u15 Z734 15),Z1724,Z2639,Z3916⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R u56 Z2815 56),Z4072⟩,⟨Z1190,(R (R Z2140 u44 44) u170 170),(R u60 (R u57 Z3001 57) 60),Z4160⟩⟩,⟨⟨Z286,(R Z1551 u78 78),(R (R Z2457 u44 44) u176 176),Z3521⟩,⟨(R (R Z827 u78 78) u79 79),Z1758,(R u60 Z2656 60),(R Z3998 u107 107)⟩,⟨(R u21 Z1052 21),(R u37 Z1961 37),(R u57 Z2915 57),Z4090⟩,⟨Z1220,(R (R (R Z2195 u11 11) u44 44) u171 171),(R u121 Z3137 121),Z1220⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1606,Z2488,Z3663⟩,⟨Z901,(R (R Z1817 u67 67) u107 107),(R (R Z2695 u120 120) u124 124),Z4020⟩,⟨(R u21 Z1080 21),Z2011,(R u121 Z2932 121),(R Z4114 u107 107)⟩,⟨(R (R Z1309 u28 28) u154 154),(R u14 Z2336 14),Z3198,(R (R Z1309 u28 28) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1481 85),(R Z2378 u78 78),Z3262⟩,⟨(R u15 (R u14 Z622 14) 15),(R Z1658 u92 92),Z2593,Z3899⟩,⟨(R Z957 u27 27),(R u101 Z1892 101),Z2771,Z4043⟩,⟨(R u85 Z1156 85),(R Z2061 u120 120),(R u57 Z2952 57),Z4140⟩⟩,⟨⟨Z160,Z1518,(R u15 Z2398 15),Z3328⟩,⟨(R u15 (R u14 Z780 14) 15),Z1729,Z2644,Z3983⟩,⟨Z1021,(R u101 Z1933 101),Z2851,Z4078⟩,⟨Z1194,Z2161,(R u57 Z3013 57),Z1194⟩⟩,⟨⟨Z336,(R u15 Z1561 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u60 Z2661 60),Z4002⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),(R u57 Z2919 57),Z4100⟩,⟨(R Z1231 u120 120),(R u37 Z2290 37),Z3158,(R Z1231 u120 120)⟩⟩,⟨⟨Z469,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2537,Z3670⟩,⟨Z908,Z1825,(R u37 (R u21 Z2710 21) 37),(R Z4024 u107 107)⟩,⟨(R u85 Z1103 85),Z2022,(R u121 Z2936 121),Z4118⟩,⟨(R (R Z1314 u28 28) u154 154),(R u14 Z2342 14),Z3205,(R (R Z1314 u28 28) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
