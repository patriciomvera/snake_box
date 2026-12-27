import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2700448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 35738154827808) (lf 56631493189671)) (node (node (lf 9887797121271134789636) (lf 139649252048936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218125) (lf 876621) (lf 7382859856)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 14698586323) (lf 141304224768189)) (node (lf 279240770828025870) (lf 68723570810909) (lf 123709890977949) (lf 3326245))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (lf 26391030841380) (lf 565315) (lf 9076870067985174806694)) (node (node (lf 113261375774854) (lf 13087719478) (lf 113261375774854) (lf 113261375774854)) (lf 16040468655) (lf 6241787981) (lf 2007219)) (node (node (lf 10805764245) (lf 138553901154406) (lf 10805764245) (lf 10805764245)) (lf 1098981675319459988) (lf 9003002017000365523092) (lf 69827176415294)) (node (lf 123708011454609) (lf 139101174472861) (lf 8523604059) (lf 3326269))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 97926681115943859833552900) (lf 8389501029)) (node (node (lf 3025491222364862709779) (lf 126456722931776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288703017) (lf 7449747535) (lf 16443547829)) (node (lf 102265051635858) (lf 9076653868811560468630) (lf 122609976533143) (lf 141304224555201)) (node (lf 55528894341157) (lf 4362592303) (lf 17248821469) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 56630687883271) (lf 7449927759)) (node (node (lf 10182981046450943836164) (lf 16912449603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 864788446912544912) (lf 1712209) (lf 17114833147)) (node (lf 121508719730837) (lf 9224227824150620029082) (lf 14967087323) (lf 3244303)) (node (lf 8412490009117514285188) (lf 140200551866551) (lf 55531914428452) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 139647641436176) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 106115691323553) (lf 56631426072614)) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 1695949) (lf 7248412720)) (node (node (lf 3691175943) (lf 15436873830) (lf 3691175943) (lf 3691175943)) (lf 32988906012708) (lf 14698569875) (lf 9445872513900345131228)) (node (lf 4362346525) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3326247))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 97318121824421) (lf 1614019) (lf 15638249640)) (node (node (lf 2951695242168969035784) (lf 125356540198966) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12819226767) (lf 7315628109) (lf 2023603)) (node (node (lf 1237129) (lf 17046683755) (lf 1237129) (lf 1237129)) (lf 34638307581975) (lf 47834326425623) (lf 141304358756543)) (node (lf 417827) (lf 139100905906333) (lf 8523604047) (lf 3227973))) (node (node (node (lf 4764852231) (lf 14362632278) (lf 4764852231) (lf 4764852231)) (lf 483373) (lf 1026937276964839618) (lf 8389500973)) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (lf 4362477609) (lf 7449862223) (lf 17114783927)) (node (lf 1286173) (lf 4094124059) (lf 1843415) (lf 3162371)) (node (lf 88255274414894044026257412) (lf 69823216705591) (lf 1859683) (lf 3162467))) (node (node (node (lf 2751537157) (lf 100066832859176) (lf 2751537157) (lf 2751537157)) (lf 4094042157) (lf 127008023044231) (lf 69826438291535)) (node (node (lf 99516339626131) (lf 117661971955796) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 663569) (lf 17114816699)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 9224371956933029675162) (lf 3227925)) (node (lf 25841275035655) (lf 1144019871287689390) (lf 130307766132901) (lf 3277179)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 141300197728433) (lf 135805324288167)) (node (node (lf 112710479093893) (lf 125356405981236) (lf 112710479093893) (lf 112710479093893)) (lf 3154436111) (lf 1695939) (lf 811091)) (node (node (lf 12282159251) (lf 17047486590) (lf 12282159251) (lf 12282159251)) (lf 99517816152213) (lf 51132995510293) (lf 9335178535360133824700)) (node (lf 10805813393) (lf 103916399665309) (lf 139103053717709) (lf 3260715))) (node (node (node (lf 11074084997) (lf 12080930868) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 1613893) (lf 909419)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 15906480325) (lf 1859795)) (node (lf 1319049) (lf 34088551759894) (lf 47834259308566) (lf 9445881521099734106302)) (node (lf 1466531) (lf 9298010295745849426076) (lf 140202699612375) (lf 3162443))) (node (node (node (lf 10134560903) (lf 15302156388) (lf 10134560903) (lf 10134560903)) (lf 876603) (lf 5839118407) (lf 110016824868412175078228012)) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (lf 97318524493969) (lf 16040730831) (lf 2056315)) (node (lf 51131384569883) (lf 8254873627) (lf 6376104027) (lf 3252619)) (node (lf 99517145063557) (lf 8523341879) (lf 8634112179769926238370) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 4765294601) (lf 140203773452463)) (node (node (lf 14295474325) (lf 14227955796) (lf 14295474325) (lf 14295474325)) (lf 92484965266054652776169490) (lf 114912791199888) (lf 68727731888189)) (node (lf 6375612443) (lf 35738221977645) (lf 68725718605853) (lf 3326235)) (node (lf 56627600613383) (lf 35738356260897) (lf 9003074085041039229092) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1153027620231151776) (lf 9076870068535266394278)) (node (node (lf 1140973575) (lf 138550545711156) (lf 1140973575) (lf 1140973575)) (lf 4058562945784431820814) (lf 1925339) (lf 2023669)) (node (node (lf 14429905047) (lf 138553766936676) (lf 14429905047) (lf 14429905047)) (lf 1098981675319574692) (lf 50583239688212) (lf 69827243532351)) (node (lf 123708011454621) (lf 106115557138589) (lf 8265136760400524181660) (lf 3309875))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 5704818693) (lf 1958123)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 15906480269) (lf 16980549861)) (node (lf 6107144219) (lf 1107989974220161190) (lf 14967038151) (lf 9408965512754617893054)) (node (lf 55528357437477) (lf 69823350956091) (lf 15101321437) (lf 3293515))) (node (node (node (lf 13355835527) (lf 1925155) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 5839052807) (lf 1067481769849749676)) (node (node (lf 46731190509573) (lf 15302418532) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 13893165199) (lf 8523833435)) (node (lf 51131384569877) (lf 16845873339) (lf 6376087635) (lf 3350935)) (node (lf 125906229502117) (lf 140200686117051) (lf 55531981545509) (lf 3211631))) (node (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 4698177544) (lf 7449976913)) (node (node (lf 99516339626117) (lf 15034138710) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 5704933395) (lf 68727664771132)) (node (lf 6375858209) (lf 68723839311917) (lf 68725718491165) (lf 3195173)) (node (lf 88858040197222780681601030) (lf 35738289143856) (lf 9003074085041038983332) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 15033565200) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 106115691421873) (lf 61029808136231)) (node (node (lf 86321394720901) (lf 100067638165556) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 745551) (lf 7382859824)) (node (node (lf 3691175955) (lf 138552827412566) (lf 3691175955) (lf 3691175955)) (lf 33538661834773) (lf 14295916691) (lf 139105067180221)) (node (lf 423372451980984334) (lf 68723570745373) (lf 139103053766869) (lf 3211559))) (node (node (node (lf 4630585349) (lf 10469859356) (lf 4630585349) (lf 4630585349)) (lf 22542538801160) (lf 581699) (lf 128108608659625)) (node (node (lf 44533509398543) (lf 116560447045686) (lf 44533509398543) (lf 44533509398543)) (lf 12819226791) (lf 7315529805) (lf 2056439)) (node (node (lf 1237141) (lf 139653412798566) (lf 1237141) (lf 1237141)) (lf 1499191) (lf 1761367) (lf 69826371108926)) (node (lf 1335331) (lf 103915996946589) (lf 69825364418639) (lf 3244351))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957384) (lf 125908377247941) (lf 7315693645)) (node (node (lf 10134659219) (lf 12885778496) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 6375989319) (lf 16443416757)) (node (lf 119857237680274) (lf 1531963) (lf 9076798001593970114710) (lf 141304291885280)) (node (lf 55528894275589) (lf 69823350956079) (lf 17248821457) (lf 3293533))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 98531217821735768159698950) (lf 7449927727)) (node (node (lf 10537312403) (lf 16913031292) (lf 10537312403) (lf 10537312403)) (lf 1466419) (lf 663631) (lf 16980599003)) (node (lf 6936696433977169445004) (lf 1548349) (lf 14832853147) (lf 3293455)) (node (lf 8412526040113556504708) (lf 140200551833775) (lf 59380406452260) (lf 3162491)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 141300197744817) (lf 60480052314150)) (node (node (lf 112710479126669) (lf 116560312827956) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 1679555) (lf 1007715)) (node (node (lf 5838659591) (lf 1835115) (lf 5838659591) (lf 5838659591)) (lf 32988906012692) (lf 8043744303020015894674) (lf 9445872513900345131196)) (node (lf 4362346513) (lf 106115557187765) (lf 139103322218701) (lf 3162411))) (node (node (node (lf 4630814725) (lf 11274616867) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 1630403) (lf 15638233256)) (node (node (lf 114908697059469) (lf 126456051843126) (lf 114908697059469) (lf 114908697059469)) (lf 16040583343) (lf 14027432133) (lf 2056419)) (node (node (lf 10805747849) (lf 17047576702) (lf 10805747849) (lf 10805747849)) (lf 34088551858214) (lf 52232641372183) (lf 140204578824383)) (node (lf 811043) (lf 7084401006900703232156) (lf 140202833862875) (lf 3342661))) (node (node (node (lf 2617434119) (lf 1835043) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 954875284410613892) (lf 7315497005)) (node (node (lf 14161240211) (lf 14227767363) (lf 14161240211) (lf 14161240211)) (lf 3288670225) (lf 7449731087) (lf 16577781975)) (node (lf 33537319477275) (lf 8254890043) (lf 1843413) (lf 3187075)) (node (lf 99517413531813) (lf 8523341883) (lf 6913040483) (lf 3228003))) (node (node (node (lf 2751602697) (lf 105564391079976) (lf 2751602697) (lf 2751602697)) (lf 7315267629) (lf 963883583311200390) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 15034122324) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 123709085573265) (lf 2072701)) (node (lf 8117414157133615890572) (lf 33539064504349) (lf 1810525) (lf 3277077)) (node (lf 56628003282983) (lf 1144019321196298414) (lf 128108474179749) (lf 3309947)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 141300197728417) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 1794255) (lf 811059)) (node (node (lf 14429642899) (lf 126459138850916) (lf 14429642899) (lf 14429642899)) (lf 103915996881045) (lf 50583239802948) (lf 9445872510601273245884)) (node (lf 12953329821) (lf 139100906021045) (lf 139103053717661) (lf 3309867))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (lf 128104447402121) (lf 5704884293) (lf 876643)) (node (node (lf 7674638256168252850312) (lf 139650191573046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 13758931085) (lf 1859763)) (node (lf 87970997764232) (lf 100617327796375) (lf 51682885550102) (lf 9445881521099733975230)) (node (lf 1859747) (lf 1564735) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 6912860231) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 1835075) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783057) (lf 14027448463) (lf 8523849851)) (node (lf 33537319477269) (lf 4501284810151336230938) (lf 6241869907) (lf 3260675)) (node (lf 125906229469349) (lf 8523341871) (lf 1876069) (lf 3244397))) (node (node (node (lf 11342520455) (lf 117659019165736) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 5436399625) (lf 131407143362735)) (node (node (lf 12147925125) (lf 15772319828) (lf 12147925125) (lf 12147925125)) (lf 12282405043) (lf 1728595) (lf 68726792364093)) (node (lf 2214780943) (lf 35738221977629) (lf 68725718556749) (lf 3244321)) (node (lf 30239724199943) (lf 35738356162593) (lf 8707908163813707907236) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 9445602264933595480224) (lf 8781695141208057757862)) (node (node (lf 9961593105863934074886) (lf 139650057355316) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702695) (lf 1053962173398220994) (lf 2056437)) (node (node (lf 118209782145171) (lf 139653278580836) (lf 118209782145171) (lf 118209782145171)) (lf 1098981675319574676) (lf 14295916693) (lf 69826438225983)) (node (lf 12953329809) (lf 139101174472885) (lf 1826911) (lf 3178813))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 128104984289417) (lf 6778560517) (lf 1925347)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 4362477615) (lf 1695823) (lf 16980549845)) (node (lf 10404369013426366930962) (lf 1107989974220161174) (lf 14967038103) (lf 141304359002337)) (node (lf 29139809902597) (lf 35738356211759) (lf 15101321425) (lf 3342667))) (node (node (node (lf 11208417415) (lf 1335403) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 6912794631) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 15436636262) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 16040845519) (lf 8523833403)) (node (lf 2213753419977885646860) (lf 12819325083) (lf 8255168603) (lf 3178761)) (node (lf 125905692565637) (lf 106115691372719) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 11342585993) (lf 11275165736) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 5369282568) (lf 7449976881)) (node (node (lf 117110136348821) (lf 125358687682646) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 6107619411) (lf 563017030879117372)) (node (lf 4228079639) (lf 68723839311901) (lf 12839352759550854397980) (lf 3227941)) (node (lf 88859811084653856798556166) (lf 35738289143840) (lf 1892455) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 15771762704) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 106115691421857) (lf 60480052543558)) (node (node (lf 95117487743109) (lf 105565196386356) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 876635) (lf 60480387940400)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 29140480991253) (lf 14698602707) (lf 141304224719085)) (node (lf 1318945) (lf 95507501207548606221221916) (lf 139103053766813) (lf 3227943))) (node (node (node (lf 4630618117) (lf 15771861020) (lf 4630618117) (lf 4630618117)) (lf 26391030841352) (lf 680003) (lf 15638249700)) (node (node (lf 44533509529617) (lf 117659958689846) (lf 44533509529617) (lf 44533509529617)) (lf 11745419407) (lf 6241755205) (lf 2023651)) (node (node (lf 10805764233) (lf 16912449643) (lf 10805764233) (lf 10805764233)) (lf 34638307680279) (lf 52232641470535) (lf 572024230268092478)) (node (lf 303139) (lf 139100905971885) (lf 6376054863) (lf 3350935))) (node (node (node (lf 2617319431) (lf 14228414548) (lf 2617319431) (lf 2617319431)) (lf 1044931881915941000) (lf 125907840311429) (lf 7315693613)) (node (node (lf 14161191059) (lf 15772155968) (lf 14161191059) (lf 14161191059)) (lf 4362477613) (lf 7449731143) (lf 17114783975)) (node (lf 119859250954395) (lf 4228358203) (lf 15101255893) (lf 141304291655872)) (node (lf 88253503491431971867082756) (lf 8523358271) (lf 17248821409) (lf 3342685))) (node (node (node (lf 1140924423) (lf 17046986878) (lf 1140924423) (lf 1140924423)) (lf 1417261) (lf 127008023109831) (lf 8523735119)) (node (node (lf 12147925139) (lf 17046683715) (lf 12147925139) (lf 12147925139)) (lf 3691421747) (lf 663629) (lf 16980598971)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 14967070875) (lf 3326223)) (node (lf 1368103) (lf 864796144299327662) (lf 128108474425509) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 141300197744801) (lf 135805726957799)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 1794253) (lf 1007699)) (node (node (lf 5838921751) (lf 1925344) (lf 5838921751) (lf 5838921751)) (lf 29140413874196) (lf 1744981) (lf 9445872513900345000124)) (node (lf 35736342732817) (lf 106115557187741) (lf 123709890863261) (lf 3195179))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 1728707) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 12214689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14832771277) (lf 2056403)) (node (node (lf 1319061) (lf 139654889193596) (lf 1319061) (lf 1319061)) (lf 34088551858198) (lf 51682885648454) (lf 140203773386943)) (node (lf 1351843) (lf 9298023808194401697964) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 4764917767) (lf 1835171) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 1026932878448541828) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477585) (lf 4058707078566841466894) (lf 16577781943)) (node (lf 51129505521691) (lf 8254906427) (lf 15034138836) (lf 3195139)) (node (lf 95119098552453) (lf 4228309039) (lf 106993846205060452603936802) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 11274838056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009381) (lf 1035941177349128326) (lf 110621361574202983892762670)) (node (node (lf 10537312389) (lf 125358553464916) (lf 10537312389) (lf 10537312389)) (lf 3691405331) (lf 123709085556881) (lf 68727732019293)) (node (lf 2214813719) (lf 68723570860085) (lf 68725718605909) (lf 3326229)) (node (lf 30239321546759) (lf 1581121) (lf 130307497435301) (lf 3342715)))) (node (node (node (node (lf 1597575) (lf 105563585773596) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 869299194305052832) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 1925327) (lf 679987)) (node (node (lf 12282159239) (lf 15301697636) (lf 12282159239) (lf 12282159239)) (lf 134702322458773) (lf 50583239802900) (lf 2089087)) (node (lf 15100813469) (lf 139100906021021) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 6778626117) (lf 1007723)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 15906611405) (lf 1728691)) (node (lf 1946378259) (lf 105015642742935) (lf 14430134471) (lf 9445881521099197104318)) (node (lf 1351717) (lf 35738356244535) (lf 1008928926708973774) (lf 3244363))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 5302181895) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 1835203) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 14966972615) (lf 8389615707)) (node (lf 51129505521685) (lf 12819341499) (lf 8255152219) (lf 3293443)) (node (lf 125905424130181) (lf 96114251527134608856891438) (lf 59930162520133) (lf 3309933))) (node (node (node (lf 9731907717) (lf 15033761832) (lf 9731907717) (lf 9731907717)) (lf 12685025453) (lf 5436383241) (lf 1076488969238724782)) (node (node (lf 14295408773) (lf 138552693194836) (lf 14295408773) (lf 14295408773)) (lf 12550840499) (lf 5839167571) (lf 68727664902236)) (node (lf 4228128791) (lf 68723839311925) (lf 51132995575837) (lf 3326241)) (node (lf 56628540203047) (lf 35738221944865) (lf 9003056068993060733092) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 15033663516) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 1153027620231053472) (lf 9076843046387410583718)) (node (node (lf 113809185431687) (lf 105565330604086) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 1679437) (lf 2007267)) (node (node (lf 118209782145159) (lf 15435915366) (lf 118209782145159) (lf 118209782145159)) (lf 1098977826827436180) (lf 117112149942421) (lf 69827176546398)) (node (lf 15100813457) (lf 106115557073053) (lf 69825364451415) (lf 3244349))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 55531042086981) (lf 2056427)) (node (node (lf 3422724115) (lf 15033958464) (lf 3422724115) (lf 3422724115)) (lf 35737416605737) (lf 5436465223) (lf 16980549813)) (node (lf 102814874558611) (lf 1107986125593821334) (lf 16577650887) (lf 141304359002305)) (node (lf 55528894308389) (lf 4362592311) (lf 17248821471) (lf 3227987))) (node (node (node (lf 13355901063) (lf 1925283) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 56630687948871) (lf 1957999)) (node (node (lf 46732801122309) (lf 1925187) (lf 46732801122309) (lf 46732801122309)) (lf 864788446912544936) (lf 14966972559) (lf 8255135803)) (node (lf 103914386186381) (lf 16845889723) (lf 8255135771) (lf 3211529)) (node (lf 125906229436549) (lf 140200686117047) (lf 59380406698052) (lf 3309935))) (node (node (node (lf 756683911430455428) (lf 15771959336) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 5369266184) (lf 7449747505)) (node (node (lf 117110136283269) (lf 126458199326806) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 5839151123) (lf 68726725247036)) (node (lf 6375858203) (lf 33538661785629) (lf 12839492372788972978204) (lf 3260709)) (node (lf 88859811120685952352403462) (lf 292768064666468384) (lf 61029808365639) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548129792016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 141300197744829) (lf 60480052543526)) (node (node (lf 112709673787525) (lf 12080144436) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 12175328519692063703106) (lf 7382630448)) (node (node (lf 47832446984211) (lf 15302656100) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 14430134419) (lf 141304224653501)) (node (lf 2214830097) (lf 95509714830349899919622172) (lf 139103322218709) (lf 3309863))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 26391030824968) (lf 811075) (lf 128108541542568)) (node (node (lf 2951695233922430500872) (lf 15033876534) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040452263) (lf 7315497029) (lf 2023635)) (node (node (lf 1319063) (lf 16913358972) (lf 1319063) (lf 1319063)) (lf 30239992635415) (lf 52232641470487) (lf 141304358887647)) (node (lf 319523) (lf 139100905971869) (lf 8523604055) (lf 3178821))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 125908377182341) (lf 8389501005)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 5302181903) (lf 17114783959)) (node (lf 119859250946194) (lf 4094124083) (lf 1761493) (lf 141304157438144)) (node (lf 88255274378863047984037892) (lf 4228341815) (lf 9445746397716005126304) (lf 3318163))) (node (node (node (lf 2751537159) (lf 98967321215016) (lf 2751537159) (lf 2751537159)) (lf 3288703013) (lf 127007486173319) (lf 8523735087)) (node (node (lf 14295408787) (lf 17047249022) (lf 14295408787) (lf 14295408787)) (lf 3959857203) (lf 5436448785) (lf 17114816731)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 14698569883) (lf 3178773)) (node (lf 30239724216359) (lf 9371810785588751548590) (lf 130307766132933) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 106115557105825) (lf 131407277777063)) (node (node (lf 95118293049477) (lf 15033860148) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 1925325) (lf 1007667)) (node (node (lf 47832446984199) (lf 16913268860) (lf 47832446984199) (lf 47832446984199)) (lf 32988905898004) (lf 51132995624981) (lf 9445872513899808129212)) (node (lf 1297071879269613584) (lf 139101174472891) (lf 139103322218653) (lf 3244331))) (node (node (node (lf 10000343173) (lf 12080021539) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 1859779) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 15772074038) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 15906513101) (lf 2056371)) (node (lf 1220745) (lf 30239925518358) (lf 51682885648406) (lf 9445881521099734106334)) (node (lf 1368227) (lf 9298023808194401632412) (lf 140202833862863) (lf 3342663))) (node (node (node (lf 4765048839) (lf 15301640227) (lf 4765048839) (lf 4765048839)) (lf 483363) (lf 1630279) (lf 68726792429613)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 14966989007) (lf 16577650871)) (node (lf 51129237069845) (lf 3959840795) (lf 1794139) (lf 3227907)) (node (lf 125905692598437) (lf 69823216672815) (lf 15504023779) (lf 3342691))) (node (node (node (lf 9731907719) (lf 13087604776) (lf 9731907719) (lf 9731907719)) (lf 7315234853) (lf 5436399685) (lf 140203773452495)) (node (node (lf 12147990677) (lf 126458065109076) (lf 12147990677) (lf 12147990677)) (lf 3959840787) (lf 123159329751244) (lf 68727732019261)) (node (lf 4228128795) (lf 68723570860061) (lf 51133398294557) (lf 3244315)) (node (lf 56628540153895) (lf 35738356260913) (lf 9003074085041039229124) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1153027620231151792) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 1794243) (lf 67076786634802)) (node (node (lf 14429642887) (lf 15772450916) (lf 14429642887) (lf 14429642887)) (lf 846776247694688404) (lf 46734747664404) (lf 69827243663455)) (node (lf 106113677893777) (lf 106115557138605) (lf 9298167940976811344076) (lf 3277107))) (node (node (node (lf 13221601413) (lf 12885426211) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 6778691653) (lf 1941739)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 14832738445) (lf 9224480056518695862450)) (node (lf 3959660571) (lf 855784546461073558) (lf 14430134423) (lf 9445881518900173848766)) (node (lf 29140078370853) (lf 4362592315) (lf 1144036915530088654) (lf 3260747))) (node (node (node (lf 11208351879) (lf 876579) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 6912925767) (lf 139104127393965)) (node (node (lf 29139004465157) (lf 15301640259) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 16040714439) (lf 8389615675)) (node (lf 51131384602653) (lf 12685107355) (lf 6241869851) (lf 3326211)) (node (lf 99517413499013) (lf 106115691405495) (lf 59930162520101) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 5369282628) (lf 1144045712696787118)) (node (node (lf 14295670933) (lf 139652204838996) (lf 14295670933) (lf 14295670933)) (lf 12148170899) (lf 6107603027) (lf 68727664902204)) (node (lf 6375612439) (lf 35738221912093) (lf 68725718556701) (lf 3178789)) (node (lf 56628540137479) (lf 292768064666468384) (lf 9003074083391570215076) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 1153027620096835744) (lf 9076870068535266164902)) (node (node (lf 113261375783055) (lf 12214362166) (lf 113261375783055) (lf 113261375783055)) (lf 11879702671) (lf 5436448837) (lf 2007251)) (node (node (lf 963870385950048390) (lf 15772467302) (lf 963870385950048390) (lf 963870385950048390)) (lf 9002857884217955877012) (lf 14832804037) (lf 69827176546366)) (node (lf 15101075617) (lf 139101174472877) (lf 6376087639) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 1335363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957412) (lf 55531042021381) (lf 1941613)) (node (node (lf 3422740499) (lf 125357211287616) (lf 3422740499) (lf 3422740499)) (lf 26941055115281) (lf 6376005711) (lf 16443547861)) (node (lf 120407060603027) (lf 1107989974220062870) (lf 14430036119) (lf 141304358772929)) (node (lf 55528088969221) (lf 69823350956087) (lf 15101321377) (lf 3178845))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 56630151012359) (lf 8523735143)) (node (node (lf 10182836931262867980292) (lf 1925315) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 797232803100295312) (lf 16040714383) (lf 114248139091603012690067514)) (node (lf 103914386137229) (lf 16845856923) (lf 4501428942933745877018) (lf 3244301)) (node (lf 6641602578041397330052) (lf 140200686117039) (lf 59380406698020) (lf 3342703))) (node (node (node (lf 42333143965709) (lf 138549740404776) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 647245) (lf 7315529777)) (node (node (lf 7822230220957683957892) (lf 14362173526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 102157552558725185994768402) (lf 141304224768237)) (node (lf 6375858199) (lf 68723570810925) (lf 139103322218715) (lf 3309861)) (node (lf 100617059377319) (lf 35738289045536) (lf 61029808365607) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfea36fc6350dbd 0x24c60c4892f877a 0xcfa499c4570a59 0xc8219bc3370d52) (w 0xe8c18bc3170d42 0xcea19fc0f903ae 0x74418b493585e6 0x1b4c390493781f2)) (q (w 0x14ba49dc3d11273 0x9ec0b1493d89ea 0x1a34289493f84f2 0xf7c13149418dea) (w 0x1a3439043d987b2 0x251625980949287 0x1c3e389869b0e1d 0xcba389c3990635))) (q (q (w 0x14ca4a3c6090d26 0xa9c1a0494988ae 0xea413183e30e62 0x17e24a5c70f072a) (w 0xcaa2f9c5f30d3a 0x71c12983cf03ce 0x1d2c3a887770f1e 0x17e600387490e9e)) (q (w 0x1862117c22f0829 0x1c7a4a6c6a90d66 0x1b241f2494f8cbe 0x1cba4a8c72f0e6a) (w 0x51a4a9c6a70d5a 0x25560b2816b06ae 0x14ba4abc68f0659 0xb9419649598d2a)))) (q (q (q (w 0x1c224aec10d12b7 0xf9a4afc6bb0dc2 0x145217ec2fd05f6 0x1b4c37c43e789ea) (w 0x13d4086853092c3 0x2596351870892c7 0x1c324b3c5cb0c09 0x21d24b4c6e10e7a)) (q (w 0x25b6438896b8a96 0x25a24b7c6e10e19 0x1c324b8c39b0d7a 0x25ce39d86e1074a) (w 0x1c724bac6910bc1 0xb9418649778da6 0x25ee346871c92f3 0x1b4c38f497d8a5a))) (q (q (w 0x2606370870a92ff 0x72c0e9891704c5 0xefc3904983835a 0x25be39d896e930b) (w 0x261e40880f71031 0x98a4c4c6a90635 0xf6447b498b85aa 0xcaa4c6c84511e6)) (q (w 0xffa14ac2950522 0x18fc388498f8766 0x79419549918ad6 0x1af435d888a9327) (w 0x265e3688720932b 0x121c3c987c70f71 0x81419e499984a6 0x267617b831a9337))))) (q (q (q (q (w 0x131e26384cb12f9 0xcea265c1cb062d 0xe6c386497d8766 0x1e524d0c6bd133f) (w 0xcea3cac2530eb2 0x81419b49a38d92 0x269e27a8516934b 0x105a4d4c0e30265)) (q (w 0x26ae1cd81cb07b2 0x17824d6c2fb0675 0x1af438649af8d26 0x1b9413149b1874e) (w 0x3bc078888a9367 0x9cc1314987930e 0x81c366861e936b 0x26e61d3831a936f))) (q (q (w 0x98a4ddc1ff066d 0x67c44249bd87c2 0x67c45c49bf911e 0x172c2f049c191d6) (w 0x6540c988bc9387 0x6b40d78240938b 0x272631f870e938f 0xcf24e5c6d90e41)) (q (w 0xcf24e6c6a70d6a 0x1a5428b49cf8d92 0x1e4e3c9825293a3 0x26c24e9c65f0e45) (w 0x1a8438449d58b1e 0x15a24a5c94b13af 0x181209fc509027e 0x27662e585098cbe)))) (q (q (q (w 0x276e16a81cb0489 0xcf24eec9430a5d 0x6c441a89df8d9e 0x1af44dc49e1835e) (w 0x44400d49b985e6 0x278e47388b3022a 0x27960c983a1083d 0xfe24f3c1bd061d)) (q (w 0xefc19549e9877a 0xa8c14d841493d7 0x27be34a830a93db 0x1cba4f8c3c507fd) (w 0x1f843a749f38dc2 0x27de003878f13eb 0x17bc2fa827d0cb5 0xe4c1d2826293f3))) (q (q (w 0x1c4fa87b493f7 0xb9418449f5890e 0x27fe34585de93fb 0xc6a500c6530be1) (w 0xb941954a0386c6 0xe541d48262940b 0x1d5e3ac8756940f 0x17723acc2f70199)) (q (w 0x282e2898a098d22 0x2672506c2f90d6d 0xecc4cb499d81d2 0x283e0de8220932f) (w 0x1bd2508c2f904c5 0xefc5024a138da6 0x285e37186b6942b 0x178250cc1b50619)))))) (q (q (q (q (q (w 0x10dc45f4a1b837a 0x287e32088a8943b 0xffa510c4f50a59 0x1ba41314a238592) (w 0x28961ba84008dd3 0x1bda513c6490ded 0x10dc2894a298cf6 0x1d443a780069457)) (q (w 0xa8c14d84168e9f 0xc3434a85148ea3 0x28be21b8890945b 0x1bd2518c4371151) (w 0xac41ff4a33894e 0x834508833a946b 0xbcc18c4a37835e 0x28ee10182629473))) (q (q (w 0x28f620a83b30e3d 0x94a51fc2db0169 0x76451c49f793ee 0x1e3e3c782529483) (w 0x1bd2521c6930655 0x1772522c5150d1a 0x1ed42434a478d16 0x29261c582628f6b)) (q (w 0x292e1d1839104c5 0x1be2526c8c5102a 0x29462898a4f8d1a 0xc7a529c43708ed) (w 0xb245074a558d5e 0x29664e8830c94af 0x5aa52dc2790635 0x19542f84a5d8106)))) (q (q (q (w 0x2986347872094bf 0x1d263a58749000d 0x14ca3a5c3dd0e61 0x18f43744a638202) (w 0x299621885128dd3 0x1cc2533c3bd0661 0xb941974a698dc2 0x29b622385f494d7)) (q (w 0x1bd2537c6950a61 0x2240584a718c82 0xc2c34786f894e7 0x140c17d86b694eb) (w 0x29e603a80ae94ef 0x4ca09ec13d07d1 0x36c1854a7b8202 0xef45024a7d8702))) (q (q (w 0x2a06067851494ff 0x1bd2541ca1d0a25 0xdfc37b4a858ad6 0x18c0994a878c92) (w 0x2b2545c1011513 0xd5c1d64a8d854a 0x2a3e080853086af 0xeba524c3971491)) (q (w 0x3242854a9184f2 0x17d425885f09527 0x2a5e31f85f0952b 0x169c54cc3c50e41) (w 0x2a762bb86f89537 0x1a4c2ef4a9f8702 0x282551c30d1543 0x2a4c35b42a5854a))))) (q (q (q (q (w 0x18f424c863b11be 0x14c434886049527 0x10641698a48954b 0xb641ec4aa7883a) (w 0xc62554c419083e 0x9dc38586af04e6 0x2ab632f871c9557 0x2662557c5770a29)) (q (w 0xfa209bc1370272 0x98a558c25504ae 0x9d416f4ab38ce2 0x2ad620e84190542) (w 0x106413a838d04c5 0x197c3434ab7883a 0x10dc4ba85169573 0x107c13983169577))) (q (q (w 0xe6c4938a48957b 0xe341ce8262957f 0x2b0e21885f69583 0x145a562c4e90fe9) (w 0x172c3034ac7943a 0x2a763698a9c9593 0x95c17a81e10631 0x17402f833c9597)) (q (w 0x2b3e0da8316959b 0x5aa568c4d70ced 0x19ac4cc4ad384f6 0x1a4430446698cd2) (w 0x2b5e2e7861895ab 0x24ea56cc65f0c0d 0x1a2c3024adb8b4e 0x2b7e237851295bb)))) (q (q (q (w 0x13d4570ca2f0a2d 0x278608c89e095c7 0x6bc14d81150429 0x1bda572c3390676) (w 0x113c3104ae78c82 0xce2575c65d15d3 0x2bb61ee87310c1e 0x24b2577c6410bc5)) (q (w 0x2a42578c9030b4e 0x2a4618e831b06aa 0x1882579c0ef062d 0x13a423e4af580ba) (w 0x107257cc06b15ef 0x1abc18d4afb8536 0x145c2b580cf0e1a 0x83419c4afd8a26))) (q (q (w 0x2c0622b860895ff 0x2b542984b038b96 0x2582582c45715ab 0x113c3044b078ad6) (w 0x2c2e1eb82629613 0xce2586c5a71271 0xc5a587c6c907ba 0x2b3a588c02f0062)) (q (w 0x15dc1f34b13819e 0xcd402d8212962b 0x1c2c4934b178546 0x2c6e22b85309633) (w 0x18724dac29d1369 0xbd44da4b1d80aa 0xc8620f831b0642 0x188258fc65f12ed))))))) (q (q (q (q (q (q (w 0x18843144b218b9e 0x2c962d3893c9647 0x1b1431086ab0e61 0x1a743598318964f) (w 0x2cae3388b269653 0x2cb634e86b30639 0x1074597c2a10e61 0x12e404b4b3187b2)) (q (w 0x1d5e3ab80069667 0x11f259ac2770bed 0xecc20c4b3780d6 0x2cee27486889673) (w 0x2cf61ed8afb0671 0x40408c8b251201 0x2d061d98b0c967f 0x240a5a1c2110679))) (q (q (w 0x40408c8af1127a 0x2d1e22b860a968b 0x26f25a4c35507d1 0x77418e49bd87c6) (w 0xa9c19c4b4b8d82 0x1b841f18731169b 0xa8c19e4b4f8d92 0x2ae25a8c2f3126a)) (q (w 0x1b3457f4ab989d2 0x2d4e366893495ff 0x2d56030844f0a59 0x2d2649a8b511691) (w 0xc725abc56b07cd 0xecc19b4a5b94b6 0x1a0a5adc1e516b3 0xd8c5674b5d8cbe)))) (q (q (q (w 0x2d7e22b88c0959f 0x24d25b0c29b066d 0x172c3044b63937a 0x2d9e368871096cb) (w 0xc6a5b4c6d31535 0x2d8a5a4c2f31692 0x9f43874b638d92 0xf74364893496d7)) (q (w 0xbcc5a789fa96db 0x2dc616587fe96df 0x2dce02980570159 0x182a5bac05b0671) (w 0x2de622b8b778cbe 0x98a4f0c32313c1 0x2aba5bdc39f071e 0x96c1d84b7d81b6))) (q (q (w 0xa8453443b184aa 0x1abc3984b7f96f6 0xf6c5b0841c9703 0x2e0e32e862096c3) (w 0x22c25c2c3b30e65 0x1aac2fb4b87821a 0x1abc31b870a9713 0xe6c20c831b0642)) (q (w 0x1cd435187368643 0x1cde21b89188e6b 0x2e2e17982f7023d 0x2e3601a827b03c1) (w 0xa924a2c0371289 0x6bc58b405780ae 0x2c5e0d68b8c854b 0x11b233ac6390ce9))))) (q (q (q (q (w 0x10bc2e8446d8856 0x11ae215846a885f 0x142a224c4290891 0x10a4225450b885a) (w 0x1136214844c8897 0x85a109c1af0425 0x6bc10a4217835e 0x174631c8676842b)) (q (w 0x196a32cc6370cb1 0x6b40f0465b8c6e 0x77e0d681de83c3 0x26d20f1c1ad03c5) (w 0x18e45684677835a 0x1c4e0778712936b 0x7e2328c62f0ca1 0x69c0fe41f9834e))) (q (q (w 0x7ee0d381fa83fb 0x13fa178c1a905e1 0x108422044ff884a 0x118e21184628883) (w 0x19b20e2c1a50389 0x18cc2e6466d8c62 0x71e0d281c68b9b 0x25ca0e4c1a50391)) (q (w 0x21944f149738d7a 0x280635c8a0093c7 0x297a526c8391499 0x1afc5364a5f8d72) (w 0x299e0868a6694db 0x28da555c3a51555 0x97c5654a378d9a 0x131e2d184c684bf)))) (q (q (q (w 0x2bb2208c41116fd 0x18c43344acb8d92 0x26ae0d689aa8cd3 0x2bf24a5c6e11295) (w 0x6942fc4ad18d7a 0x1d563aa80068bf3 0x1a3a6c74d000d 0x1e2c12940078ea6)) (q (w 0x1e2e3c682528ea7 0xbc2129c79104a5 0x1e64178478d8f2e 0x1e463d8848685e3) (w 0x121a3cbc7b3090d 0x1ee424347998f6e 0x121e3dd84868f63 0x173227fc7bd09fd))) (q (q (w 0x1f3c2e647b38f96 0x1ee63e685cc8f6f 0x1b7a2e6c7c90b99 0x1fb436f47bb8fd2) (w 0x1f263f586de8f7b 0x1d4a36fc7e30dbd 0x1f943c847538fca 0x17363f285cc8f23)) (q (w 0x1de236fc7e50dbd 0x1f9c3a647798fce 0x1e2e3f3878a8e9b 0x1da23cbc7e70f2d) (w 0x1f843bd47698fc2 0x1e163f087848ef7 0x13fa3d4c7e10f51 0x1f843d944ff8fc2)))))) (q (q (q (q (q (w 0x1df63ed877c8f67 0x94a003c7db000d 0x1f6c3cc42538fb6 0x1d8e3e387628f33) (w 0x1d523e1c7c70f85 0x1f1c3d847558f8e 0x1d963d287648f63 0x1dc23c0c7a50f01)) (q (w 0x1e943c447718f4a 0x1db63d2876c8f13 0x1dd23d0c7a50f41 0x237c00d47758f4a) (w 0x1246248801a8f4b 0x6a216c42d0035 0x20f400d44298852 0x10ae215801a8f8f))) (q (q (w 0x6a245c48b0035 0x21bc00d4497892e 0x1f3646c801a8f97 0x6a3e7c8cd0035) (w 0x238c00d47db916e 0x1f8e473801a8fc3 0x6a3f2c8d10035 0x236c00d47e79142)) (q (w 0x1fae46a801a8fd3 0x6a3f6c8890035 0x205c00d47fd8ffa 0x6600c849a8037) (w 0x126a40bc8410935 0x5424d400f801e 0x126e42e8816802b 0x10ba3d2c85d0f49)))) (q (q (q (w 0x68c3e3442f8366 0x1ede0d587b68f8f 0x17323dcc1ab0f71 0x6ac3d945cd8356) (w 0x1f2e41687ca8f67 0x1f3a3e6c8510f99 0x20e43ed47cf908a 0x1f8643087e08fb7)) (q (w 0x1f923f1c8650fc5 0x20d43f347e59092 0x1fa642a87e88fcf 0x1fb23f5c84d0fd5) (w 0x1fcc3fe47ed9062 0x6e406801a8fe7 0xcda3fec6bd1555 0x100c2084817946e))) (q (q (w 0x20f6364894a8823 0x2a8a420c6930619 0x4443ed486f837a 0x18fc2fb4889822a) (w 0xef44ae48a18dfa 0x23360de85e2916f 0x6f4468c9af0611 0xba417389f691ab)) (q (w 0xc3c18581bb11b3 0x237e01881e091b7 0x10a2471c31d14b6 0x1002473c1150222) (w 0x434196494b86e6 0x1872551c3bd146f 0x2bb61038aab8d9a 0x196457ec27f0e19))))) (q (q (q (q (w 0x2e361e8895c96ff 0xc725c7c2e50615 0x268a5c8c1d305ee 0xf141fd4b93937a) (w 0x2e5e08a89a2972b 0xb345ccc6411675 0x2e761b98b949737 0xf925cfc4571125)) (q (w 0x1b844f987330556 0x13f422c874e9743 0x1ec25d1c52f0a66 0x246a5d2c5a50b3e) (w 0xef44594ba7886e 0xb341ff4ba9878a 0x2eb60e8831c9757 0x1c225d7c6bd05e6))) (q (q (w 0x4443e54b7f96fe 0xdec4984bb1822a 0x45408887ec9767 0x2ede1b98930976b) (w 0xc225dcc2070c31 0xf7c20e4bbb837a 0x2c2a208cb7b0822 0x107c20c82d305b2)) (q (w 0x2ef61ed841c9617 0x2c2e5858b7b05a6 0x10625dfc4310a41 0x1a3c5dd44118822) (w 0xb8c1964bc195ce 0x2f161b184009787 0x2f1e14e82a90159 0xbd45e4c0390631)))) (q (q (q (w 0x1ff414e826304be 0x97e190841f0832 0x2f2e18b8b1702d5 0x2f362ef868b0de9) (w 0x27d627c84f713e9 0xc5c5e7c1b50bc1 0x146428980cf0d22 0x2f4e13e865897a3)) (q (w 0x1c3418c8bd5896a 0x2f5e35186a90e16 0xc2a5ecc59b0a85 0x9dc4d94bdb93a2) (w 0x27da4d9c70f0e1a 0x1cca5eec1eb03e2 0x1af412f4bdf8dc2 0x9f40f0425f8736))) (q (q (w 0x1abc18c831b0072 0x98a5f0c70f0e1a 0x10525f1c2d905a6 0x7bc3034be58766) (w 0x157a5f3c5cb0cbe 0x7bc5644be98db2 0x19742cd872e97d7 0x2fbe368870c97db)) (q (w 0x1a0a5f8c2c90801 0x8825f9c62f0c62 0x19425fac1a7034a 0x14623eac7b10faa) (w 0x13dc28a4bf7894e 0x2fee176832c97f3 0x19625fec56b1391 0x1a541964bff896a)))))))) (q (q (q (q (q (q (q (w 0x300e372870c9803 0xe261c482530f3d 0x25a602c27303c1 0xef41ff4c078966) (w 0x302e0f786089813 0x1f6a606c4b50e19 0x303e00780150032 0xcaa608c0830169)) (q (w 0x7b41974c138d1e 0x305e39e8bde982b 0x1a0260cc56b0a29 0xf2c3904c1b8c7e) (w 0x307e0a38168983b 0x2492610c6410bb9 0x308e31786350dee 0xe12612c6d315cd))) (q (q (w 0xd2c3a98c278f36 0x30ae3c88c269853 0x1bf437a86351851 0x12cc01b844c9853) (w 0x1b0c07d816b0a42 0x30be31a86f4985b 0xffa618c2eb0d2d 0x1b5c37c4c338782)) (q (w 0x1ce261bc36f186b 0x7ac3034c398d8e 0xa3438f4c3b8cc6 0x10842894c3d8512) (w 0xa343914c3f884a 0x1cf44c04c418512 0x145434a832a9887 0xa1c6098c3c988b)))) (q (q (q (w 0xa42f14c138512 0x3126179831a988f 0xcc2625c6330bbd 0xcaa626c289050e) (w 0x18bc6174c4f8512 0x31462e58696985f 0x282a629c2690df9 0x30d262ac64d087a)) (q (w 0x291c37a4c5786d2 0x1936326849f18b3 0x2b2262dc04d0c11 0x177a62ec28d050e) (w 0x13243024c5f8b96 0xe644134c618986 0xe6c6244c638736 0x12c62d4c658d7a))) (q (q (w 0x319e2e585dc98b7 0x28e2623c1bf188d 0x178a634c6bd0736 0x1c32635c4a50952) (w 0x1c72636c31f0d5e 0x1c82637c6350c62 0x31ce1dc8c718db6 0x249446189711251)) (q (w 0x31de25485dc98eb 0x23d2636c6bd18d9 0x172c62d4c798d86 0x31f61b3815a98f7) (w 0x178a63fc63f0e11 0x18bc6254c818c9e 0x193c13486f69897 0x1bb42eb86969907))))) (q (q (q (q (w 0x291e52386f68baf 0xfea642c03d0851 0x320a643c369076e 0x1a5a641c64f13fe) (w 0x9c1114c898a1e 0x6400a87cc9917 0x9ac6294c8d801e 0x323e3a3873298a7)) (q (w 0x24d263cc6bd18f1 0x218455f4c918d9e 0xecc3904abf8736 0x32160d68c849927) (w 0x178a607c8c5181d 0x128c5054c95836a 0x18cc2ee4a0b893e 0x1b6c38f4c978c5e))) (q (q (w 0x326e0f283409933 0x327624f84a31281 0x327e39c83350a85 0xa9639c82a50a85) (w 0x1e4a650c6d50df1 0x1f92651c2b3057a 0x240400c800f002a 0x329e0f28222994b)) (q (w 0x2612654c4f70a25 0x3122655c32d0d1e 0x32b6361839901f6 0xcb2657c1ef0445) (w 0x13143044cb185d6 0x32ce0f785cb17d6 0x150a65ac1e90449 0x19b43414b099612)))) (q (q (q (w 0x32e626b8738996f 0x32ee31e872f1255 0x32f60d881ad0631 0xc7265dc6391975) (w 0x65c20f4cbf8d5e 0x330e19286969983 0x33165e8836314a1 0x331e40683991979)) (q (w 0x10ba655c3bf1955 0x2f2418d442f8c76 0x33260f782209793 0x5aa665c2ab0ce9) (w 0x1b4437c4ccd8116 0x3ec525831a999f 0x334e26885d099a3 0x30ca66ac3e50e71))) (q (q (w 0x31341ff42b98572 0x6a41974c33877a 0x31741ff4cd7834e 0x336e258844c99b3) (w 0xeec66ec1f50655 0x33860fb832e99bf 0x338e26084bd0c09 0xc72672c44f08ed)) (q (w 0xf0466c4ce7836a 0x108c210847699b3 0x33ae0ff833899d3 0x181a676c26f0389) (w 0x1b4434587390cba 0xdd437b4cef8df2 0x13542a0846a99e3 0x324285454180ba)))))) (q (q (q (q (q (w 0x33d6080833699e7 0x2af267bc0ef0635 0x2af639f83d9072e 0x1d04190c6bd0641) (w 0x33ee3648a6899f3 0xb7a5abcb570e21 0x1b242084cfd84ee 0x33f4387441187ba)) (q (w 0x10dc6624cfd883e 0x2d0e3668b42998b 0x10dc67fc641148d 0xf745b08ab69a03) (w 0x10dc23c4ab78e7e 0x2c760298b1c9a07 0x1772682c37519fd 0x1cf42084d078c7e))) (q (q (w 0x342639e8a688823 0x2cc61ce8b311581 0x342e33084530c09 0xc6a686c10d1279) (w 0x17ac0f04d0f8d82 0x40449e4d11807a 0x345606783e69a27 0x131433386db1331)) (q (w 0x345e29687230e42 0x258268cc6c30635 0x10dc5e84d1b86c6 0x11f40678a889a3b) (w 0x173c2f84d1f8a2e 0x348e03a81329a43 0xaac5a64d2581da 0xce40f28b02969b)))) (q (q (q (w 0x34a626d86749a4f 0x8343388b81161d 0x34ae02d82149703 0x1332696c6650e39) (w 0x131e3328451098e 0x1cd43998b4d0dd1 0x10dc2f044cd937a 0x34c64b8887e9a5f)) (q (w 0x296a585c1a11615 0xe8c5204d33819e 0x34de07c8b4a9a6b 0x1002504ca090a2d) (w 0x145269cc37918a6 0x19da2acc5510ab2 0x34ee20f841906b6 0x1a5a5e0c3751781))) (q (q (w 0x28a438f4d3d8da6 0x34fe17286969453 0x233c465842312c5 0x227e44f85490a96) (w 0x25526a0c1d3062d 0x62c4f840918122 0x35161de8baa9a87 0x1cd26a3c2290c31)) (q (w 0xdcc1854d498b5e 0xb946a6c0db1a97 0x2e463608b909a9f 0x354621384211435) (w 0x18826a9c3a10e1d 0x34ec18b4d558cde 0x355e2f685209a77 0x356635d85930e21))))) (q (q (q (q (w 0x1ae4370839f0e15 0x1dec0e34d5b8caa 0x357e0cf84189abb 0x1cca6b0c2c707fd) (w 0x26121afc35f06b6 0x12c432c4d638da6 0x359e22585f49acb 0x332e3978ccb0e65)) (q (w 0xcc26b4c0730485 0x62c6a24d6b83ca 0x227e44f88d29adb 0xc726b7c65f12fd) (w 0x33c4d34d7183a6 0xbdc28380cc9ae7 0x196a6bac11301ca 0x173c2fa4d778502))) (q (q (w 0x267e3a0899e9af3 0x35ee210842308f1 0x15a26bec3bf07f1 0x1cd26bfc5ab0dce) (w 0x289a6c0c4cf09a2 0xefc1964a2786f2 0x1a1a6c2c2e51b07 0x36261668d8789d2)) (q (w 0xc226c5c2c90d0d 0x3bc0b34d8d86ea 0xbec19e4d8f8326 0x364e10382409b23) (w 0x40408c8531119d 0x365644f84250846 0x365e388863f0d11 0xfe26ccc19d11a5)))) (q (q (q (w 0x6242004d9b8766 0x4ca6cfc2c91b3b 0x18c27487fb1b32 0x269c0678d7b19d2) (w 0x15244678d950842 0x1fee469854b1196 0x166c674c4e10b8d 0x36562d3852c9af7)) (q (w 0x142621384230a11 0xcda6cccc93066d 0x81c19e4da187ba 0x3dc361831c9b47) (w 0xecc15883f89b4b 0x2e760c48b9c9b4f 0x1c426d4c0f718c9 0x1b0418e4dab8ad6))) (q (q (w 0xc726d7c2f31b5b 0x36c636081d301ca 0x1cba6d9c1950265 0x1e140fe4db58b5a) (w 0x36e60e98dae9b6f 0x1f3a6ddc959065d 0x23cc00a800f0032 0x39407987ce9b7b)) (q (w 0x38c07687ce9b7f 0xed405c89f69b83 0x370e1958cdf065e 0xc626e2c2a10ba1) (w 0x262a6e3c1d305ea 0x1b3419c498b859e 0x372e27a85309b93 0x11aa6e6c6c50c2d))))))) (q (q (q (q (q (q (w 0x373e30c861b0d96 0x37462548551090d 0x2662506c6cd1419 0x77a6e9c3c9079e) (w 0xe9c40a4dd5807a 0x182414981f89baf 0x173c5764dd98c0a 0x35406e87569bb7)) (q (w 0x140c07587589bbb 0x33ee4de8cfa8eb3 0x98a6efc9590659 0x1c2413f8de186aa) (w 0x1d5c6e84de38e1a 0x1be418586f7004e 0xb411e4de58612 0x2364185402d806a))) (q (q (w 0x379e1bf86f891b3 0x376a6f4c0f314b5 0x30540e34ddb8c46 0x1e3c3aa877b021e) (w 0x9bc37e4deb8f26 0xab426f86749bdb 0xdfc6f683089bdf 0x37c63578b3c9bdb)) (q (w 0x1cfc20c8ac11662 0x14c2598c6c907ba 0x37ce087832f009e 0x20bc0d281a91b19) (w 0x169c1e289dc9beb 0x37e627a8b1a9bef 0x1f1a6fdc44f0a65 0x2d2a6fec31b0186)))) (q (q (q (w 0x4443e38dff81e6 0x8f2700c2f3022a 0x34cc28a4e0384ea 0x6ac0d38b009a67) (w 0x381636a86969603 0x212a56ccad910a5 0x13d4703c8470a92 0x6a40d586d30d2e)) (q (w 0xd8c58385209c13 0x369418d85eb160f 0x1b04704884301ee 0x1b4c34b84f305e6) (w 0xc6a2f5c1a90356 0x2c1e36180f7160e 0x10c458384371085 0x13cc2f5884f0bc2))) (q (q (w 0x6ac0d281a90d2e 0x2eb22f5c6d305e6 0x266a5d6c6c301fa 0x296c5b1499b823a) (w 0x8b44de83389c13 0x21640d1831d14b6 0x3dc705c6c905e6 0x383636185eb10c6)) (q (w 0xdec707c18907f5 0x2d8c4de8b749c23 0x21640d180f714b6 0x2dd636186c905e6) (w 0x17942b58ccf0d6d 0xd8c68881e10a42 0x140c18d831d14b6 0xbcc5ba87c701d6))))) (q (q (q (q (w 0x1b0c2f588630d92 0x18aa2f2c8431c1a 0x3f470582f31696 0x218c42186c30bca) (w 0xb245fa45e58bd6 0x3cc10287c696eb 0x38046dc8db1067a 0x34bc4274ccf85e6)) (q (w 0x1b240d581a5199e 0x17962f285eb10c6 0x34460d581a51a5d 0x17962f28b751055) (w 0x179441b8e0116d9 0x37f2706c5eb10c6 0x8343134dfd9792 0x2c3c42c81a31492))) (q (q (w 0x218c2f2883705e6 0x357a313ce0d0bd6 0x357e1ee884b0e7e 0x2c3c3a88acb0429) (w 0x2b2e39f884a8ea3 0x189c6fe869b0ea2 0x2db41798b0f00b6 0x17ac43185e5106e)) (q (w 0x292456584168c4f 0x2c3c31381ff0462 0x218c2f2883707ba 0xbcc42c81a30bd6) (w 0x34446d488428bcb 0x217c63481d3109e 0x263c4d145eb8bca 0x81408a833c8c4f)))) (q (q (q (w 0x382c07280f30f8e 0x217c35e82f30d92 0xd8c5ca47518bca 0x1fc41658bf4931f) (w 0x21640d187411616 0x179442f85eb1056 0x2dd441b45eb9096 0x2b626d4c5eb1597)) (q (w 0x1d4443181ab034e 0x2eba6fecda91056 0x1b346fe4baf81e6 0x1f1c1028115067a) (w 0x20ac5d782f301ca 0x37f62f2885f1b52 0x202c1b181891729 0x218c6fe89b90636))) (q (q (w 0xbcc6d4882b0ea2 0x20dc2f2885f0d7a 0x4443e345e58bd6 0x2c0442345eb822a) (w 0x1d4636688530d9e 0x15dc49e859b19dd 0x292c592880b10c6 0xd8c429833503fe)) (q (w 0xc5c6c9824110be 0x74403c8baf1086 0x17ac4238bad01e6 0x68c0d381010232) (w 0x1d442f282f310b2 0x91413a8de099df 0x68c0e88079062e 0x15dc6624d9390b2)))))) (q (q (q (q (q (w 0x292c42f880b1b53 0xc7418b88430d7a 0x2d4442c81a31b4a 0x333c42782f319de) (w 0x1a7c0664ccf8ea2 0x98c1eb835b1692 0x1f1c66781cb16c6 0x179442c81a31b26)) (q (w 0xcf4102893516a2 0x333e3a882f319de 0x3946c9c0f30f8d 0xcf41028ccf1bc3) (w 0x1d46179875119de 0x2f32667c37b07f5 0x13d469e4cef8c82 0x1b0c35e884310be))) (q (q (w 0x212a69ec1ab0352 0x2a74421c8430a96 0x31941cc885f1016 0xc6c1b186c910c6) (w 0x20ac56582f30d32 0x169c4ee4acb8ea2 0x37f61d983e310c6 0x83442981a71605)) (q (w 0x38044278dfd0672 0x2d440808119108e 0x14ba565cacb05e6 0x380639c8dfd8b36) (w 0x364a56bc20d15ad 0x2d4430f80c300ba 0xbcc366820d169a 0x1822f2cacb0bca)))) (q (q (q (w 0x88c3048063089e 0x17ac3e383370552 0x6940d380e501e6 0x17944298acb0356) (w 0x37822f2c7511056 0x82e56585e50416 0x181c5b6865f10c5 0x20da2f2c1a70356)) (q (w 0x84442985e50592 0x1d444158bf51bc2 0x217a2f2c2f3067a 0xd8c1bd831b0d7a) (w 0x64441b880b07f6 0x1fc22f5c1850336 0x179409985eb00d6 0x18c17989350766))) (q (q (w 0x20ac0d281a70446 0x2b6443145e58ea2 0x6ac2f286c90d9a 0x357c43145e5834e) (w 0x20dc5248c491a7a 0x4646f088470592 0x21640d185e5022a 0x1d444158bf50416)) (q (w 0x17964bd852e8417 0xc722f5c3631261 0x43419747518d6a 0x1fc60d481a70f8f) (w 0x25ee105810d1065 0x25ec1058cd71065 0x162c32c870a8417 0x1524105884692f7))))) (q (q (q (q (w 0x211e0ec8a5e8417 0x1cd2105c20b1095 0x112a565c65d0b36 0x67c20e4ad98962) (w 0x6a427a869697eb 0xe2c6e34cd78356 0x135c2354d3d8d82 0x1cc0994d5f8c32)) (q (w 0x82c6fa4d93822a 0x2bb66af8aec9bc3 0x1b4c4318b311095 0x36c405819319ae) (w 0x6a46f0830d106e 0x20bc0d288590346 0x210c3f888330416 0x1fc62278dda8347))) (q (q (w 0xc22425c56b14c9 0x65441b880b06e6 0x20bc0d281a9033e 0x36c40548598416) (w 0x20bc2b5858f0a2a 0xd8c4e44a658416 0x69406d830c99af 0x3786105882f0352)) (q (w 0x20dc3a083a10831 0x168c39183b3078a 0x1efc36f87910cca 0x145c2aa84a50afa) (w 0x215c41d824f0a2a 0x6ac0d4869710b2 0x202c0d1885f09ea 0xa0432c424f9bc2)))) (q (q (q (w 0x5ac35c86df8972 0xd8c41dc70d0e1e 0x20bc0d281a90612 0x188c6af41a58416) (w 0x81c3668ddb0b9e 0x2c046888853109e 0x20cc5ba882b1b26 0x1cec41b8863142a)) (q (w 0x93c06781a50e82 0x21645328de11016 0x68c42f8523034e 0x6ac0d486970da2) (w 0x68e27a820b105e 0x14340d2c5230a99 0x10720d1c1a3034f 0x68c42141a98336))) (q (q (w 0x6ae36c86968347 0x3422105c6cd15ad 0x107a127c6c907ba 0xd8c5fe480b8336) (w 0x20be01e844a9057 0x2f7a419c2b113c9 0x12d432d48378766 0x213e031847c9087)) (q (w 0x25e20d1c1a31c0d 0x109c3dc4853819e 0x1ece21387b28f73 0x17323dbc4270f6d) (w 0x12e46bb4427884e 0x215e39e8d5a8b9b 0x34d242cc0f71b7d 0x1af44cf485f8d82))))))))) (q (q (q (q (q (q (q (q (w 0x266e367899a90c7 0x37424cfc3991b1d 0x1b046e34a658c5e 0x2c062b98c5495af) (w 0x26aa15cc18b0571 0x1a645eb49ab8e7a 0x1f5631787d496eb 0x2f825ebc6c319a1)) (q (w 0x1b345c04be18d7a 0x2c2e3a08b0a9703 0x320a598c1931661 0x1b3c64f4bfd84ce) (w 0xa9636382a49907 0x131a55bc199156d 0x1b2426644c78b46 0x323e3628c8e899b))) (q (q (w 0x186e30d86a50c3d 0x282a30fc2f71b61 0xf8c5c04a0b8942 0x1936250864c9703) (w 0x131a64ec5731939 0x6f44bc44c789c6 0x33460e58c68993f 0x355a688c5cb1435)) (q (w 0x1c343878c6d0d5a 0x3ec1d385931a6b 0x9f46b285209aaf 0x26c4636870f0d5a) (w 0x1aec2c980fb074e 0x28ac41588cc98db 0x1b7c0b5482b91aa 0x1cba6bbc70f1ab7)))) (q (q (q (w 0x1a6c34c866f0b5e 0x2e462d89f69b1f 0xc341848289068a 0xb94502832f0442) (w 0xc224fbc1a303de 0xb944fb822104d2 0x317411049f783de 0x27dc00f830c98bb)) (q (w 0x88c191889f05ca 0x18c40de85cb03de 0x19143c749f797d6 0x1a5a6d8c1a30c62) (w 0xc943ab8dbf8f6e 0x24e422c8457020e 0xc8c44f852d0a5e 0x13d421b84390346))) (q (q (w 0xc326e3c4f50a26 0x1cec4f94dd18386 0x37d60f7832e9bc3 0x2222703c58f1029) (w 0xd1c1954e0b81e6 0x290c3034e0d868a 0x384e14682891487 0x172c70ac4570c09)) (q (w 0x323648b8c8c9c2f 0x386637086c90d6d 0x3fa70dc6910a29 0x177207fc0110012) (w 0x387634884350c86 0x387e36385050a85 0x388608382ed065d 0x28ce2b98a330a25))))) (q (q (q (q (w 0x37a711c2930cd9 0x38960d187490ece 0x23e2713c2670391 0x80c48485471606) (w 0x29244c5823d03ca 0x1e4006890d120e 0x3dc0e8831705ea 0x2c0c4104e29975a)) (q (w 0x38b62e6803e9c57 0x38a4717c4470bee 0x74418b8b2d0736 0x38a607b86c300f2) (w 0x12342b1844d0a41 0x1b0c2818759028a 0x1d66338861a889b 0x105408f82ab15e9))) (q (q (w 0x169c6fd4af58266 0xf64154891100c2 0x38c6100884d121a 0x4342d383d113b9) (w 0xabc02c86209c67 0x38cc48886250ce2 0x103457a8624855f 0x107c0938e30881b)) (q (w 0x35a408682af081a 0x262c13180730402 0xbd445381cb0fd6 0xc5c35486b305ee) (w 0x1b0c6a0831b1892 0x21344868e2901ee 0x1faa157c54711f2 0x27fc573440d8222)))) (q (q (q (w 0x74c48389ff8c82 0x113257ac23d036a 0x4a403987eb0c3e 0x2d94483444d81ee) (w 0x1fac484861f08ae 0x2bd40f282010406 0x151c47c8e29089a 0x262c524839906c6)) (q (w 0x243c426890d0716 0x2aca157c2af0736 0x1b14310844d8c72 0x147c42185ee9567) (w 0x1a8434c8da28a3f 0x3c00c87f29087 0x389257ac805002a 0x27d26b4c107021e))) (q (q (w 0x191c28a85190872 0x1c42714c1a30de6 0xa4c3434e318b1e 0x1a346964e35850e) (w 0x1a1c13587d49a5b 0xde437c4e378d02 0x129c32289989c73 0x38ee0d185e10bbe)) (q (w 0x38f636c859d0e39 0x266271fc9570e3d 0x39060d1859d0b46 0x2dfc721c6550e11) (w 0x4de0d181369c8b 0x236a334c1a30cd1 0x68c5ee48db8346 0x1d260d1874897bb)))))) (q (q (q (q (q (w 0x1d32003c1a3000d 0x68c4fa474d8346 0x1d5e0d1875693eb 0x1d523a7c1a30e9d) (w 0x68c3c947558346 0x1e560d187948f27 0x1d4a3c7c1a30f1d 0x68c3c547538346)) (q (w 0x94e0d182528f17 0x30a25d1c1a31745 0x68c4cc4c298346 0x328e0d18ca29333) (w 0x345a1c4c1a30711 0x68c6e14d178346 0x374e0d18dd29b87 0x379246cc1a311b1))) (q (q (w 0x68c6ee4de58346 0x68e0d18dea9bbb 0x17722b0c5610b69 0x1fda6f5c999086a) (w 0x1e1c0fd4e4780f6 0x1d543c94e498eaa 0x393622d86089c97 0x14ba727c09b0305)) (q (w 0x253419e4e518216 0x81c3118618929b 0x6f44394e538b9e 0x79411e4e5591f6) (w 0x71c3aa877e9caf 0x1e3c3c281f89cb3 0x396e2e58d2e83f3 0x6400780150fd5)))) (q (q (q (w 0x1d5c2434e5d921a 0x10041da8ca29cbf 0x1a4c3034e6187f6 0x6f41864e63865e) (w 0x90c018823e9ccb 0x275e35789d69ccf 0x39a6140827f02d5 0xcea51dc1af1475)) (q (w 0x39ae35a86a70232 0x39b63c887bf0af5 0xc2418580271cb1 0x2f8c04280ac9cdf) (w 0xa4c5024e7180ea 0x15b46e9899912fe 0x39ce1bf836d0ae6 0x199438e84bf0d01))) (q (q (w 0x145c18385e29ceb 0x11442964e77886e 0x1eda73dc5a31cf3 0x39f622b84591bba) (w 0x187273fc1c10611 0x3a06365820908d2 0x2842741c0b91c49 0x284619b8b9303fe)) (q (w 0x29d62bb80db14e9 0x397a742c9bd0e71 0x3640698e878866 0x114427a8b150a26) (w 0x1b346d14e8988b2 0x2ba60f28ae89b47 0x163c41280db0a31 0x3a3610386209d17))))) (q (q (q (q (w 0x1c2a747c2130c41 0x3a4631b863d0d72 0x123c2f7882f0be1 0x3972417c63b0c6e) (w 0x3a4e24c848f092a 0x1c2a74ac6cd1ca5 0x3a5e31b863d0d76 0x3a661ee8b0d1255)) (q (w 0x394c0f28a05115d 0x188c41786990c32 0x14343448641122e 0x3a6e1d9863b0c72) (w 0x17bc30d843119c9 0x245c19586bf03ca 0x18e41728b3b0c82 0x3396274863b0c6e))) (q (q (w 0x339445786cd1771 0x32325dcc63b0c72 0x23cc5dc86231732 0x13a41d982b11d36) (w 0x126424a82db15ea 0x10dc7454bb9891e 0x15ac4798c8d1d26 0x1c3c38586bb1d22)) (q (w 0x18f45dc892719cb 0x18dc24c8495091e 0x33925dcc40b0806 0x126424a848f0c7a) (w 0x3396201840b0c6e 0x3a2e0de843715dd 0x166c29c8a211201 0x171a510c44f1976)))) (q (q (q (w 0x25fc2cd8679150a 0x138451086d31272 0x18e4310844f08f6 0xcb2510c3b30c76) (w 0xcc01d82e514f6 0x1b342fb88af0896 0x6d40f28a210d32 0x18dc2478227044a)) (q (w 0x288628683b30c76 0x40410e88530265 0x18c172832d140a 0x214c74c88ae90a7) (w 0x245c51085491202 0xecc1588e931d16 0x2ee443e840b0812 0x3972429cce5124e))) (q (q (w 0x12542478a218a96 0x214c4798a7b8932 0x1b3428d86b690a7 0x18ec31e82f31892) (w 0x2a2c1964a858d86 0x21f40da82e3044e 0x3dc15783170636 0x152c36184090562)) (q (w 0x225c54288af0766 0x351a542c40310a6 0x2a2e31d8639046e 0x2ee630c805f0c2d) (w 0x1882672c63b0c72 0x18ec31c8211159a 0x176c1c286f69a8f 0x249c28b81b9155e))))))) (q (q (q (q (q (q (w 0x1af4067879d191a 0xc6418b874f0d82 0xbac17681b50042 0x884112868f0d2a) (w 0x794118887d0656 0x126424a848f0562 0x3a2e457889711ba 0x1af44128b15124d)) (q (w 0x4cc35b80cf01de 0x15402e89010a16 0x351c745862108d2 0x18f4008804119ca) (w 0xecc31d84990c72 0x11da745c8f3112e 0x33142b5890d19d2 0x1af46468927086e))) (q (q (w 0x14e429a86b70d82 0x1254247863d08d6 0x14d6227863b0932 0xc6c35b80c50f49) (w 0x331631d863d1792 0xac416d8b9915e9 0x2e6624c8495091e 0x18ec31c85350c41)) (q (w 0x33a607788248a6b 0x2e641094e93962a 0x23cc12e83230a6a 0x1b0464686bd124e) (w 0x102c5428e8b198a 0x225c20183ed0812 0x1254247849910a6 0x24342a48ca48a6b)))) (q (q (q (w 0x125424789390b4e 0x22bc1ee892b0932 0x331435e89270a6a 0x10241d983ed1d16) (w 0x2a1442988970806 0x2e660678e928a6b 0x1c2c18d8901124e 0x18f429a86990d96)) (q (w 0x225c201840b0c6e 0x14d654288f310a6 0x98412e871507d5 0x11a44c98620998b) (w 0x264e457863b0c72 0x166c4c98d0d1201 0x23cc1d98cc51976 0xbcc45782e3150a))) (q (q (w 0x1aa42058853112e 0x14fc74749938a6a 0x3cc18b81331516 0x2c4431d825d0c72) (w 0x1e9420182f30d52 0x225c29a82f71326 0x1882204c40910a6 0xc5c545821308d6)) (q (w 0x264c3d2840901e6 0x14d435482f705e6 0x97431c8853112e 0x100e201863b092a) (w 0x2f22204c1ef1605 0xcf229ac6990d52 0x18a42f7453f8232 0x18f435e870a90a7))))) (q (q (q (q (w 0x152472e49938c6e 0x126424a848f150b 0x3dc5cc88f29623 0x33160f7832a9733) (w 0x3312745c1ef0449 0x3a5c4934cc585ca 0x44408a87a49d1f 0xf744b188ae9d27)) (q (w 0x3a5c6ca892a9d2f 0x29ec47984f508ae 0x36565428ca494f7 0x126424a848f14f6) (w 0x19a2201c403123e 0x332445746698b42 0x332619c88ae94f7 0x182a74bc1e503de))) (q (q (w 0x24ac32f868708e6 0x12542478e5d0e7e 0x1a8474b82250932 0x21f420182b10d32) (w 0x17c42fd86289d33 0x18ec31b8221036a 0xf47494e9b90fa 0x18ec31b86290be2)) (q (w 0x7bc45783370bf6 0x18dc42981e510fa 0x3a6474d85fb0c76 0x214e48b84030562) (w 0x166c4808d0d115d 0x3a6639a86c70d92 0x181a74dc6391a12 0xc2c17186931d2e)))) (q (q (q (w 0x2e3c65288af0d9e 0x3a6c495865f07ce 0x209444b856b01b6 0x1ae41d0839b0e12) (w 0x126424a848f0c7a 0x1cd274bc3630c6e 0x1be4369892b0b72 0x10641b186390ad6)) (q (w 0x3a643984e9b924e 0x1c7274cc6390c7a 0x197c36986871af6 0x249c74d8e991256) (w 0x24340d084191d2e 0xb7c20182b111e6 0x21f448b825d04b2 0x18a42f84d7b90a6))) (q (q (w 0x3a5e35f863b0c6e 0x18f439886c914f5 0x161c72e4e9b8c72 0x1254247863d0e12) (w 0x3a7635f86370932 0x13842e386290a3d 0x68438e86870b36 0x1b4c35f863b04b2)) (q (w 0x197c74e8e5d124e 0x3a5c0da8e9b1256 0x125424782b11af6 0xb7c2fd84030932) (w 0x21f448b825d04b2 0x19244cc451f90a6 0xc745cc8abe90a7 0x6d40de88970632)))))) (q (q (q (q (q (w 0x7bc12e82b10442 0x1b1c3648901115e 0x21f439886990d52 0x147c31e86390806) (w 0x3a5e39f8e5c9af7 0x3a6e24c848f092a 0xf441984d7b9af6 0x40408c88af03de)) (q (w 0x32445f388ae9d3b 0x23cc21b8a1b112e 0x172c2018e9d0a8e 0x35ec495851f10fa) (w 0x123c24a8499194a 0xce4695833a97cf 0xc745cc89269a57 0x23ca74ec2f318d2))) (q (q (w 0xd8c55f8a9d160e 0x3a740f0803d0a6a 0x1a643538713104a 0x102445782f315ca) (w 0x17ec201825d04b2 0x24ac43e851f0ba6 0x252201ecbe71af6 0xcdc08085358b4e)) (q (w 0x100c158822103ca 0x6f45f38d7b1256 0xf444b887d0a3e 0xf444b81bd14f6) (w 0xf643e851f0562 0x2404457810d1291 0x1cd436386c90b36 0x18e42018e9b0e62)))) (q (q (q (w 0x1cf44c9451f8c7a 0x29ee12e8927157e 0xb6c57a82b11b0d 0x197c2478499092a) (w 0xf628f892b007a 0x298a28fc6c50e61 0x1b343108341089e 0x249c6ac882494c7)) (q (w 0x17bc34c8a8a960f 0x2f9e31d86370be6 0x249c12e8abf1325 0x361e34c85f09af7) (w 0x6d40de8619122e 0x18e4112822703ca 0x17ba74dc63b0c6e 0x9646eac5f11baa))) (q (q (w 0x361a74ec63b0c6e 0x113c30d86170452 0x2f9c21884e908ee 0x247c31d86370c72) (w 0x125416d8af5007a 0x24025f3c48f0932 0xb9419786cb021a 0x294c2a388f29b0f)) (q (w 0x361c30b844f08d6 0x7941038209115e 0x18e431d803d123e 0x323416d8af509d2) (w 0x1254247849917ce 0x240f182409d3f 0x3a7c30d8dcf00aa 0x18ec24a863904b2))))) (q (q (q (q (w 0xbfc5f3803d123e 0x4046e588f280ab 0x1f1e17287c697cf 0x40408c8dcb1201) (w 0x23cc22782130676 0x1a8435f861719ca 0x6d448b85f10d32 0x9740f28221141e)) (q (w 0x18e431d887d0c6e 0x4cc02e8dce8427 0x18ec30d8063092a 0x323464f80cf0c72) (w 0x1a643668e9d115e 0x66c74d82130c32 0xac402a887d05be 0x123c12e863904b2))) (q (q (w 0x100c31d8499092a 0x15617f803d123e 0x3652109c4fd0d2d 0x10c1e485f91c42) (w 0xcbc19581b70376 0x123c1108225141e 0x23743168499092a 0x1c6434b4dcf85ca)) (q (w 0x123c7198d949d37 0x1cc26cac499092a 0x24ac3628e979d2e 0x123c31c863d1b2a) (w 0x247c2018499092a 0x1ce44954d95807a 0x3a76299859b0b4e 0x40408c844f1202)))) (q (q (q (w 0x22bc36683370c42 0x18ec31c863d1b2a 0x365601e891f0806 0x123c31c863d1d2d) (w 0x4ca74fc499092a 0x2cfc4128ea181da 0x1b4c2a588f3153e 0x1e9474989ac953f)) (q (w 0x249c54f8e5c935b 0x24ac24c8495091e 0x2cfc4794ea38336 0x17dc01d84470266) (w 0x66c48b8ea30d72 0xb7c0da81bd00c6 0x97412c8221044a 0x24ac43e863b0c6e))) (q (q (w 0x26b415881e51d3e 0x247c6ca86110422 0x26b62018055007a 0x18f46e78e971255) (w 0x126424a848f0c72 0x79430889ad115e 0x100c158887d1b2a 0x26b602a803d123e)) (q (w 0x11dc06785db0619 0x1884080844f0266 0x18ec31c8d87065e 0x1d0472e4d8785ca) (w 0xb9418483630832 0x373e083852e9b2b 0x1e5c48084fd0b3a 0x18843c186cb0e9a)))))))) (q (q (q (q (q (q (q (w 0x11dc032844f03f6 0x36540e185db08fa 0x18e433386651b0e 0x18b424c8495091e) (w 0x13a448f88dd0c76 0x361e32089270c86 0x39726cac6c51a11 0x8c410c8d87033e)) (q (w 0x365449586870476 0x13a43448641124e 0x323415882db15ea 0x126402a89ad0c46) (w 0xf448f8495091e 0x11aa57ac6390806 0x188408c8c8d822a 0x2bd445786cd066e))) (q (q (w 0x18e402a89ad0462 0x247c201863b092a 0x1ac1124055807a 0x3a4c6ff862a935b) (w 0x372410386cd126a 0x100c02a889705e6 0x3a7257ac03d123e 0x240457a8617089e)) (q (w 0x1b3449a81010232 0x100c31d86390c7a 0x15444b803d123e 0x1ce439f85b480ab) (w 0x38cc49586c50e62 0x126424a86390c7a 0x3cc3d24af58a46 0x2bd44574d8781ca)))) (q (q (q (w 0x247c201890100aa 0xf64868549007a 0xfe202ac18913e1 0x1b0c4794403878a) (w 0x18f427984f50d6e 0x38cc4804af58c76 0xbcc35e831c9d2f 0x3a7e08685329d3b)) (q (w 0x3a3a751c10d1955 0xb72747c36306ea 0x3a9601e825d04b2 0x18dc31e86bb0e11) (w 0x245c4c185f09d4f 0x18ec31b826104ba 0x3aa6530832a9307 0x33a644b8ce9062d))) (q (q (w 0x209407c80e90f49 0xfe41b1837b062e 0x378439c89270766 0xac431c863d0d8a) (w 0x824486803d118a 0xcc2074cea50452 0xefc75483ff02ee 0xac40f280e91256)) (q (w 0x24aa074c03d118a 0x186436286cb1d2e 0x3a631d863901d2 0x209430c86991c61) (w 0xdd41b981e5124e 0x18f41fc8a0506c6 0xac431d86370c72 0x1ce274bc03d118a))))) (q (q (q (q (w 0xecc1df892b0d8a 0x225a755c6390c7a 0x3aac48680e91d2e 0x2402074c03d118a) (w 0x10dc2a481331ae6 0x20940808d5911e6 0xdd41b9832d124e 0x61431b863d05ca)) (q (w 0x6244124d7386c6 0x35cc44b831701de 0xffc11d890d1516 0xfe41b18623122e) (w 0x3aac1588ea501d2 0x2092545c03d118a 0xdd41b989271c62 0xc6474bc8971ae7))) (q (q (w 0x2a2c11b86990d52 0x18f407483f906c6 0x243475282b10c6e 0x3a601e88c51d56) (w 0x225c1fc83631ae5 0xcdc35082f30766 0x2c44235805d1a8e 0x22bc36682070c42)) (q (w 0x18e431e890d01d2 0xac431d8637092a 0x3a6752803d118a 0x24ac1fc87291d1d) (w 0xbcc1d988970e42 0x23141588da3066e 0x3a42cd8ea5007a 0x2a2c55188ae9517)))) (q (q (q (w 0x1a5434684f511e6 0x166c01e88c50a5a 0x17c0748541089e 0x1e2a2a0c4691202) (w 0x7ec71d878304da 0x1994333868b0db2 0x31cc39189850096 0xefc7548cab1afa)) (q (w 0x17ec15888dd0c5a 0x245c074859b0432 0x3a9401e88c50c46 0x24ac1df8ea89517) (w 0x150429c846a9957 0x3a322a0c0e9092a 0x351e31d86390d9a 0x186c5598a8b1255))) (q (q (w 0x98442e863904b2 0x3a946a388af0c76 0x8c46e68caa9517 0x351c4578a8b03ca) (w 0xf4462863b0c72 0x1504074859b1d4a 0x15061b88e7e81d3 0x18f43a28d6f1631)) (q (w 0x3a448f803d0c6e 0x337c4cc4a8b8e2a 0x1b64251827119c6 0x1a1c64c868f0d16) (w 0x18b432f894f16ba 0x3a448f82b111ba 0x2c6601e88c5077e 0x2314655c2b11afa)))))) (q (q (q (q (q (w 0x1a2c70a4d73807a 0x247c73fc65f129e 0x3a3e4808e8d81d2 0x35ce6b988af0d9e) (w 0x247a756c4571549 0x35ca29ac0e90a6a 0x35ce01e88c5078a 0xdec4798b57124d)) (q (w 0xc6c41280cf01ee 0xd8c31b863d19ee 0x1b241de88ae96af 0x23146b9892b1d5f) (w 0x2d5c1fc4eb1807a 0x240435482b11d62 0x1a646b9892b0d8e 0x2c1a758c03d118a))) (q (q (w 0x18f41b1837306ea 0x22dc4624b078c6e 0x22bc7588897007a 0x24ac36386c91202) (w 0x212c3884d739ae6 0x23cc35c84f50bde 0xd8c1ba8b07124e 0x212e31d86370c7a)) (q (w 0xc2417182e51991 0x20c2254cc9836a 0x15ac412816b128a 0x269c5288a75019e) (w 0x10c44798927075a 0x17c42f986bf0d72 0x10041d981851992 0x98412c884b07f2)))) (q (q (q (w 0xac431d8637091e 0xf446282ff1ae6 0xeb45888900875b 0x25161838518875b) (w 0x24ac3a983c3129d 0x24342be873b0f7e 0x13dc2b584a90e1e 0xc1c28b85190d1a)) (q (w 0x18dc31685e10bba 0xd8c074891f0b96 0x249c1b2837106e6 0x231458388f306ea) (w 0x2c1c4798437007a 0xeb448b803d118a 0x18f42d68738960f 0xf144954b118c72))) (q (q (w 0xfe41d9890d1622 0x23146b982b1160e 0xf144624b07807a 0x5d42974cc9807a) (w 0xdd457384010d1a 0x1ce439d859b124e 0xecc664892b0e62 0x231415886390c7a)) (q (w 0x3a344954cc9807a 0x249c2c7870f0e76 0xd8c1b98375104a 0xac431b8cc907f2) (w 0x2434664c03d118a 0xeb448b8b071202 0x7443d243ad9ae6 0x121c0828756960f))))) (q (q (q (q (w 0x13047008e511d63 0x1a3436a802b094a 0x317c37e86890d06 0x249c3208c2115ce) (w 0x1ce42cd85b50e76 0x125431c863d0e62 0xac446e862d0932 0x247c2e589011ae6)) (q (w 0x23141588d9b01d2 0x369c4624499807a 0xbcc19c4d9b807a 0x366c6be88af1b4f) (w 0x231415884991256 0xeb444b8d73007a 0x245c36089828933 0x366e5b488c49307))) (q (q (w 0x4347004eb3807a 0x18e431e88af07ca 0x24ac01e826104ba 0xcf449b8e929d6b) (w 0xdec4128eb31d6a 0x1a8435e8af5124e 0xd8c44b803d118a 0x1adc28d8a9295eb)) (q (w 0x18f41798c49067a 0x2d5c462451b8c76 0xb8c5514a93807a 0x146c4578a931d67) (w 0x240424c836315ea 0x260c6b9803d118a 0x177a24cc3ad112e 0x243228dc26d04e2)))) (q (q (q (w 0x97449583e51622 0x2c6401e832304c2 0x266c58382409527 0x2a4c1fc499b85e6) (w 0xf446282b1077a 0xcf408d899a9527 0x35cc54988af05e6 0x266e24c83ad112e)) (q (w 0x2012549c2f30a7d 0x3bc412818d00f6 0xfe41ff8363062e 0x8d454988af077a) (w 0xeb444b84991336 0xf446282b11ae6 0xf41de88c4875b 0x266e08c83368933))) (q (q (w 0xfe41d98499115e 0x126601e88c50562 0x18e431e86c71b69 0xd941b887949527) (w 0x1e40e8824095eb 0xc7407783ae960f 0xebe13082590632 0x2f7258cc6a10671)) (q (w 0x34426b9c2e705d2 0x43c56a4db5886e 0xeb416e4eb588c2 0xeb612e8259007a) (w 0x1bd275bc77b0f1d 0x112a75cc6d50ada 0x4ca75dc48f0a96 0x2401d85491716))))))) (q (q (q (q (q (q (w 0x1cec0ce83af1d76 0x18ec31b86c10bee 0x152c5f343af807a 0x1b2419c4b8b8266) (w 0x2e3c18588af05c6 0x240422b8b8b019e 0xfe40c283b30932 0xebc44b83750802)) (q (w 0x249c11d82370c4a 0x96439d82e105ba 0xf446282b104ba 0x24341d680e9123e) (w 0x22bc3648730875f 0xdd41fc8b8f0766 0x231415886390c7a 0x3aec2fb4499807a))) (q (q (w 0x18ec31b86c101e6 0xeac0b0870897cf 0x12644938e910d72 0x2e2c0678be7112e) (w 0x18dc130863d04b2 0x3a448f8457007a 0xb840ce8a931202 0x97412c823b046e)) (q (w 0x24341d783ad007a 0xecc757873082c3 0xb72170c6390c7a 0xf412e825902c2) (w 0xdd41bd8ce882c3 0xb8415883f906c6 0x3a9411b803d118a 0x225a1d5c3af075a)))) (q (q (q (w 0x1c2c4c986991992 0x18dc31e83f906c6 0xf446282e10562 0x24341d78a931202) (w 0xeac4938161122e 0xeae4e6854282c3 0xeb634c86a90631 0x23140b08cab1255)) (q (w 0x3a5c54543af807a 0x18dc31e86a105e6 0x584495803d118a 0xfa419c449986c6) (w 0x9741e283f90932 0xf446282b104c2 0x22bc36781611256 0xecc67a43af875e))) (q (q (w 0x24ac74685350933 0x14d61d7890102c2 0x58449583af1d1d 0x24ac29a88af077e) (w 0x58601e88c502c2 0x18dc11882290be1 0x1cba114c1610c76 0x8a416e43af8d92)) (q (w 0x96458189170d7e 0x5840f2803d04ba 0x151c48080e9123e 0x264e3ca87de8a6b) (w 0xfe41d98b3f0675 0x285449388af06ea 0x225c34c86a10d72 0xac448b89830452))))) (q (q (q (q (w 0x231429a88f303ca 0x14d60b08231007a 0x2a2e2a484571201 0x79429a8a9396ca) (w 0xb74074891f02c2 0x14d601e825d04b2 0x97412c821905b9 0x16f439c42dd807a)) (q (w 0x212c1fc83b305c2 0x231415886390c7a 0x8c429a892b007a 0xb7443e82290d32) (w 0xecc588484b82c2 0x212c1ba890107f2 0x225c34c86b9124e 0x21f411889830452))) (q (q (w 0xf446282b105ba 0x245c29a892b02c2 0x247c0b081e51526 0xc2201ec90d01d2) (w 0x198c4cc40e9836a 0x8a60de8c5e82c3 0x1b4c37b42dd8c82 0x212e3aa87868a6b)) (q (w 0x26624c1c2cb1009 0x1c22549c6450c86 0x13943444b118b72 0x32ae1b183f897cf) (w 0x1d2a02cc05908d9 0x11b631c863d0d92 0x17723a5c3630615 0xc22664c5e119da)))) (q (q (q (w 0x15b46544ce985ce 0x10fc2f04ca9886e 0x11845b24ced837e 0xee464c4cf583e2) (w 0x190c50586889d1b 0x1af41d38e309d1f 0x2662748c6370c7a 0x7b43a74e978ab2)) (q (w 0xb241fc4ea58f1e 0x36ea75dc3b31d5f 0x154437a4ebd83de 0xdb437b4ebf8daa) (w 0x161c7534ec18dae 0x3b0e25186509d4f 0x2662762c6670f1d 0x1742354ec784d2))) (q (q (w 0x81c6a383371d93 0x1cfc2364ecb892a 0x172c21b8c2088db 0x3b3e16283f89d9b) (w 0x9ac3404ed186f2 0x1cec1d74ed38d0e 0x11da1d7c6390c7a 0xaec4cc4ed5886a)) (q (w 0x18dc35c85f69daf 0x351c48f4ed98c76 0x3b7602787569db7 0x1a2276fc78b0f05) (w 0x12843404ee18942 0x3b9632386f51dc7 0x11da074c0e90479 0x1a02773c4bf0986)))))) (q (q (q (q (q (w 0x3b7c0fd4ee98c82 0xf0c1dc87929dbf 0x32ae1648caa8773 0x2dde48f8a8b16ed) (w 0x2b7632f8add129d 0x1af40c48b571729 0x2d5e1798e91104a 0x1b3c08c83e91269)) (q (w 0x9744628b571202 0x35ea5abc71504c2 0x3a8a6bdc9270e82 0x3a8e4578e918b4e) (w 0x35ec462892716ae 0x24062a4890096af 0x7945bb4b5796ae 0x2dde49a83370d9a))) (q (q (w 0x2d946c38db9122d 0x2d5a6bdc1e5040a 0x13d45194d879b36 0x3bb656d88ae9dd7) (w 0x245a6c3cd871201 0xd8c7498ae71bfe 0xf45a0841516ee 0x2404179819f0da6)) (q (w 0x3a4e1b1831696ef 0x2d5c6c38b771dd9 0x279c48b4b579202 0xec4128ed906e6) (w 0xe606780ed0072 0x79448f86cd0c31 0x245c3158a0f1b6a 0x152c22588f31db2)))) (q (q (q (w 0x21f431d848f0c72 0x96410c82c903be 0x2d644a749e7912e 0x3854305868b03ca) (w 0x2a225bbc65f1516 0xb244f382250072 0x18846a381e510fa 0x11ac5bb891f0d9a)) (q (w 0x225c31d84950c72 0xe6462852316ae 0x188c03981e30479 0x21f4366821119ca) (w 0x9645bb89e7123e 0xe40048b57007a 0x152c4794039918a 0x24344938039167e))) (q (q (w 0x201416689f08073 0x3a8a4f3c185033a 0x243446289e70072 0x24046cd890d1202) (w 0x13142434039921a 0x15bc392875713cf 0x14b4347802b094a 0x414185830f0a2a)) (q (w 0x13d449e8bdb0216 0x36c46e862d0b4e 0xecc41283631202 0xf420e89e5083e) (w 0x23cc0cf8b57112e 0x354a392c7411d4e 0xcea544c7410b1e 0x17dc31486110d42))))) (q (q (q (q (w 0x96422581df0be6 0xcdc31d8637091e 0x1d44c18224891f 0x21f42478a9f00c6) (w 0x10541b18ae7122e 0x225c369819f007a 0x2cfc19b81e516ae 0x1c94493854b11e6)) (q (w 0x3b2c5bc891e891f 0x2cfc19b81e5091e 0x2d04291854b11e6 0x123e4808725124e) (w 0x22bc3928adb124d 0x243401c8901091e 0x113c5458eda8073 0xcdc0f2860a891f))) (q (q (w 0x1cec5888de08c23 0x18dc31c863d0d7a 0x260e16482248e4b 0x2a7e43e81e500c6) (w 0x2c462e285bf1975 0x123c6d18d7b123d 0xbcc19e8133153e 0xcd45594a9f8d92)) (q (w 0x2c6c700846b123e 0x2c4454f8101022a 0x1b2439289271732 0x217431c863d04b2) (w 0x24ac31d849504c2 0x152c47984f50a46 0x1c961f28e98892b 0x23cc130825d0e76)))) (q (q (q (w 0x1b044174a9f8a96 0x247c3148ecd122e 0x1b1466a482f91e6 0x18e431e85bd105e) (w 0x20be2a5826104ba 0x20bc130825d0e49 0x2a7c493854b11e6 0x187c5cd89168e4b)) (q (w 0x1ec03c88050f4a 0x16fc4a847a580e6 0x97431c863d0b8a 0x35ac55945bf84c2) (w 0x24f448f859b1d56 0x2e2c080844f1516 0x16fc39287a50266 0x22bc54f89271732))) (q (q (w 0x9642a588f3092a 0x24ac31d826110ba 0x7bc5334259918a 0xe412c890c892b) (w 0x167c744853084b3 0x13d446e862d127a 0x29ec2a588f30aee 0x209423688af021a)) (q (w 0xf439f841f0732 0x24ac4868259033e 0x18ac6e6403d8072 0x2a2c24786b9123e) (w 0x16e42968709089e 0x18e431e83af0b36 0x23cc27a863b0c6e 0x3a641f2873b0a96)))))))))) (q (q (w 0x23cc130825d0e76 0x3aec39c42598a96 0x97631c863d0b7a 0x24ac12e82e11d5d) (w 0x9860bb83fa84bb 0x372c29682e182fe 0x1b2412e887d091e 0x152c47984f51256)) (q (w 0x97445b88ae84bb 0x231412c892706ea 0xf444b80391256 0xecc4ae4259921a) (w 0x1cfc4578e9904bb 0x152c479825908da 0x225c01c892b121a 0x39807a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,792726454290980997),(28,1925207),(42,69823350833181),(43,13825794191),(44,126457663250575),(72,544759511306622050728527675525),(116,53198971810212906476675122),(127,954862087519248519),(155,262466865186185465618499870747),(158,76773873955536453938405523),(159,9224371956933029240979),(176,2251609940426824538008949281472556),(209,1182075622925584638699248678375628351238979588),(210,15034122327),(211,15033098325),(212,1153027620231053457),(213,572011034853392434),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(239,810742502202318980),(240,1026915284316102788),(241,1026919682631049348),(252,262460819745340580137078677510),(253,10847144907794660253702),(254,10847144912193109417990),(261,8781695141208258961583),(265,549493036447842323),(266,1035923583082487942),(267,1035927981531652230),(276,486445391383273513),(279,58337681405923517195878537),(295,1148557009173881015),(297,1806001728584532012),(302,105009199374389),(303,5192923326925279062997258722361504),(304,427877702889340951),(330,30239925592079),(338,5172633490890096238072543470485671),(343,1008923427472842921),(348,4362461201),(366,563006585048571945),(368,52231164887063),(376,14905230450026009223186),(382,9371810785588281720979),(395,103366241058964),(400,77380587377131808972079252),(411,104465886920854),(415,99517413433477),(427,9298023808193998979227),(431,9445881518899099820187),(452,307041168527758110209454997532),(469,74357129229051205103435926),(470,135802303979684),(472,1135011022027219100),(476,14905541226988472623148),(492,9408893426020367302818),(499,50583374045204),(513,69823350931504),(516,463926292795285545),(518,1008906931979468932),(520,77078356106882334879662240),(531,213861857525859),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,15436906723),(544,11953940565911115702276),(548,125358554316997),(549,116561924366468),(550,9408915964908889538722),(561,12027736550504854511622),(565,117661570228358),(579,15053020595190753755202),(581,923326993851793540),(584,932334193106534532),(586,463918594737496105),(587,986377388634980484),(588,100616454529047),(589,119860593524899),(611,8523538511),(613,846776247359185044),(614,633902377769191259588846256290),(639,14647120165776485146642),(644,8523669571),(645,981902380739747986),(653,55531914371117),(655,9445881521099197178046),(666,69827377856572),(671,1108003718115508390),(672,454899300049502253),(684,52232909922324),(688,1008928926910300366),(742,16913375373),(744,139654017433774),(747,37782953708079925550268453),(754,572017632124526614),(757,103908211351581),(761,1062977070777794724),(764,1416241616446957777358985134688689933623803908),(776,7010586989212193316934),(781,1071984270166769830),(783,125906229469331),(787,77075773310486788989911072),(806,68726255394893),(808,13429788191944442740780),(812,130307430383788),(813,138554371571884),(820,314470321470438058718614994988),(822,13503584176538181550126),(826,131407076245678),(827,1053947328648847525),(879,15906668685),(884,1148555905367113890),(903,1153060608667254972),(905,1098984424098644125),(922,1153061708313116862),(923,1135032458745126981),(932,1751936540138848260),(933,103907406004244),(934,1769950938648330244),(935,1787965337157812228),(936,1098994319703179412),(937,1751958533056086060),(938,1823994134176776196),(939,1842008532686258180),(940,9408884439712303276198),(945,3318031),(946,3350799),(948,3252501),(950,3350805),(952,3350811),(954,3350817),(956,3219749),(957,3252517),(958,3285285),(960,3350821),(962,3252519),(964,3350823),(965,1769972931565568044),(966,14757656497436332810258),(967,1783483730447679532),(968,14352044320389790793794),(969,1819512527466643500),(970,1842030525603495980),(971,14499618272979467206722),(972,14794766178158820032578),(976,3350845),(980,3252549),(984,14942340130748496445506),(985,218259904036963),(986,14610298737421724516418),(987,224307217989731),(988,222108194734179),(989,14757962780698666025018),(990,15053110685878018850874),(993,3318109),(995,47832447229990),(996,14905536733288342437946),(997,756685010740740136),(998,1026900988382969956),(999,954843394345042004),(1002,307042076661112988414421516332),(1005,864771401797632064),(1008,1134987379439861884),(1009,1143994578694602878),(1010,963850593599782998),(1011,819735405523927094),(1012,1035908187637710950),(1013,123155101302916),(1014,810728206269186100),(1016,1040457420286271559),(1017,657604719426961424),(1021,67),(1022,1153060604975915181),(1029,1153027620096835729),(1035,8634116662475879710870),(1045,633901768398830479985848262697),(1049,1153060605781057585),(1051,9445881522749001416767),(1053,633901773896568258181280800916),(1054,42540468506035234244706733728592011414),(1056,54429382639636),(1057,1103508914581086358),(1059,9335097462319832539309),(1061,1328598175166021636),(1063,9194569796),(1065,2535571103424878000936832075251758),(1067,1148557008569901229),(1068,99515802632276),(1071,1031424932129906845),(1073,9335178524913699397813),(1079,486444288650321940),(1092,864791743903596608),(1103,1491011),(1104,604183958513249628683049336892),(1115,47833118335029),(1126,486444289657053225),(1128,454900949786730532),(1130,454900949786730537),(1132,2150098844208105591415719610859524),(1133,2150098844208105591415721020260358),(1135,1026915284316102793),(1137,73752887527039391577047177),(1139,887309742778802308),(1152,15772426326),(1175,35738154885152),(1176,35738154885149),(1177,56631157776466),(1178,1107989974220185750),(1179,846776247090651269),(1180,69827377741886),(1181,69827377741879),(1182,51682885672982),(1183,6383316631413488566420),(1184,563009333223923780),(1185,69825297276990),(1186,3394583752918373408805),(1187,463909248217432086),(1188,56631157776406),(1189,292763116058705949),(1190,74357719601440899416244374),(1191,69827176489022),(1192,633902378359559148983006216366),(1193,1153061708313116883),(1194,66498963579883003948712076),(1195,67624126308374),(1196,51682885394454),(1197,34088551882774),(1198,47832917008437),(1199,9445881522748330311893),(1200,69827377725500),(1201,47834460635191),(1202,9445872512251077689564),(1203,60480052568134),(1204,9408979022452780179644),(1205,14295564328),(1206,11274977320),(1207,9408979022453115945148),(1208,1148557007965921461),(1209,9408979012007419617453),(1210,55530907795492),(1211,69827377872990),(1212,30240126828564),(1213,5192923331761572794916313897599148),(1214,1107986125593690175),(1215,69827377872958),(1216,9445881522748867313852),(1217,35736879677448),(1218,572024229194113079),(1219,81919253839900),(1220,1112523260997050516),(1221,8633945523490613698722),(1222,7822288786995836600404),(1223,103912372183072),(1224,9335178535356911689821),(1225,1652879341253935148),(1226,139104663273524),(1227,138001528119390),(1228,262470492037476332793191841836),(1229,118210252169382),(1230,1098981675319402643),(1231,990898033041580186),(1232,9445872513898734166197),(1233,1148522370866495638),(1234,855784545856962695),(1235,47834460618772),(1236,720662262109593736),(1237,631425893227580086235621040293),(1238,26391030841361),(1239,55529901023268),(1240,9445872513898734067869),(1241,5192923329947815094563755007525026),(1242,139654017376430),(1243,8781695141206178586793),(1244,1139511323186667668),(1245,855784546259771542),(1246,9408893424920318804130),(1247,98966851551284),(1248,116559037759552),(1249,56631627382820),(1250,10805813312),(1251,127554691555464),(1252,1153060607593250925),(1253,69825297342526),(1254,116010759012502),(1255,1148518522240155798),(1256,46733808001044),(1257,69825901346878),(1258,9445872513899069612189),(1259,1153060608667254963),(1260,69825901404230),(1261,8560158544446727987336),(1262,572008835561537558),(1263,968374537145335958),(1264,14429905059),(1265,1143997327339405366),(1266,1153060605781213341),(1267,123314529255307582965866562),(1268,35738154885168),(1269,571992890495352870),(1270,869298093920936096),(1271,45633759518740),(1272,69823350833184),(1273,9445881522749001547998),(1274,262468981064678267941168398340),(1275,463926290647785513),(1276,623995532908949338447685451972),(1277,9335106447525834768546),(1278,32989040255012),(1279,68726255222820),(1280,9335097462319832735908),(1281,1098977826827305021),(1282,34088551882790),(1283,9335106447525364908189),(1284,486444290798026772),(1285,55531042119757),(1286,75566866777478066511241399),(1287,454892702644117542),(1288,631420149206578397316054794390),(1289,69827377856604),(1290,571992890495377446),(1291,76473634987712128990462130),(1292,90713266470932),(1293,454917442998018089),(1294,1026926273861558336),(1295,1026920778988101686),(1296,119861063303372),(1297,35738288988192),(1298,562985691106377760),(1299,68727664549933),(1300,4686036011750017957937),(1301,55531511914578),(1302,414377898519330836),(1303,1026919676791791668),(1304,1026920776303419446),(1305,563017029335531597),(1306,97311141642272),(1307,47832917008434),(1308,1098981675453816996),(1309,8634116660276118233255),(1310,58337607564899076342235246),(1311,62871263824369476659413128),(1312,9003042535651304448173),(1313,495452588020785190),(1314,563009333223923732),(1315,563009333827764284),(1316,8633945525140149616802),(1317,8633927506343123763357),(1318,7084401004151520624668),(1319,68725651431484),(1320,563000536661000252),(1321,55531042111558),(1322,9261364506677514371220),(1323,454899300049428518),(1324,382843355278901268),(1325,1098977826827509908),(1326,66497856775238581375606917),(1327,9335097462319832473764),(1328,69825297104947),(1329,4827785482278566801817606686490711),(1330,15053034108739421585474),(1331,47833118335014),(1332,9445881522749001547966),(1333,30240126844950),(1334,8560320698775009263749),(1335,47833453846550),(1336,68727664844892),(1337,62870636653085369849487502),(1338,562996686692458525),(1339,75566940623001156706558099),(1340,7674566190327676371077),(1342,562996686222671901),(1343,35737819324454),(1344,81919790981202),(1345,8412580039323250475072),(1346,119861197521100),(1347,68727664451629),(1348,1139540463197888669),(1350,53199193175658590463164552),(1351,83018967040070),(1352,623995531359238162279860240532),(1353,269902968825080357342314709038),(1354,9003056068993060806820),(1355,9003056068993060470893),(1356,69827176415297),(1357,69827176357953),(1358,572025877857533981),(1360,59380406312996),(1361,47833118335026),(1362,495452589698629654),(1363,633896029395861152452834492561),(1364,633902377769060657947357741201),(1365,8560329705973257527462),(1366,69827176489054),(1367,562996688168656916),(1368,139650863194285),(1369,631419243840446821342454792354),(1370,77380070868302693309612176),(1371,631420150497895524518841262230),(1372,69825900970001),(1373,55531041751060),(1374,5172593872878760172897590335242388),(1375,869298644079460476),(1376,8633945525139679756445),(1377,9003074083391569952837),(1378,98965710839860),(1379,8412580035474758303764),(1380,60480052568102),(1381,1153061705090981983),(1382,1107994922022486151),(1383,99515734925349),(1384,77380587354613805667205188),(1385,66497856833789775383339156),(1386,463918595072901142),(1387,1031427681311695017),(1388,130306356584580),(1389,69827377684535),(1390,69825901150270),(1391,414377900465856583),(1392,8412525992279229759508),(1393,8412525993378942713876),(1394,74357424264358147099336872),(1395,68727664844860),(1396,9076870067985173766183),(1397,9076838540034976899143),(1398,4990047236500344315675665480597638),(1399,68726255288356),(1400,1144052858179518559),(1401,103366241058973),(1402,15089914069593136472110),(1403,4563542024),(1404,4563738641),(1405,9445602264932722991264),(1406,77380587633871627382128813),(1407,1040435979809603759),(1408,68726255427661),(1409,56631627538470),(1410,56630687612950),(1411,1044934630695026821),(1412,609133602644441497256705409062),(1413,76473192180267822683013265),(1414,69827377684542),(1415,1148524020133937318),(1417,103366240018453),(1418,562997787881611284),(1419,125355601207437),(1420,1108020211259728038),(1421,56630687973398),(1422,9076843046387410083975),(1423,69827377815646),(1424,9076870067985376133286),(1425,74357719605941751271194790),(1426,69824827531286),(1427,77380661366797577248817318),(1428,124807187701924),(1429,77380661335254237378371750),(1430,124806717800596),(1431,77380661420849018577494191),(1432,77077655090075137270366365),(1433,1067447680156934276),(1434,73752924623199418436657316),(1435,43985028849681),(1436,1153027620096704575),(1437,7248150545),(1438,77380329122715877623849120),(1441,1040432131183132807),(1442,9372080997165997981781),(1443,60480052453414),(1444,628947897897755379059177734292),(1445,1031423832416747653),(1446,1108016912255041711),(1447,9445881522744773197999),(1448,1107986125795221654),(1449,1040435979809628310),(1450,411041433000469680566739591250),(1452,100616455241791),(1453,100615380787239),(1454,69826236964912),(1455,1035933473250533440),(1456,9445602261084432236694),(1457,77077654900917355112841366),(1458,56631627399206),(1459,9335151509363249086587),(1460,69827377684545),(1461,9445872497403912102053),(1462,1148524020133961878),(1463,633902378470221580884208165026),(1464,954842291477291049),(1465,6494006103054195196039),(1466,9445872512250003554485),(1469,9335106449725394895010),(1470,562996688168853533),(1471,77380587633871626778149068),(1472,9445881510650816422063),(1473,9076838540037124833391),(1474,9445881521099733975103),(1475,1135007169977704471),(1476,9261364533069014925476),(1478,69824827285557),(1479,32989040254996),(1480,1031423831812767891),(1481,77077654900915705845399702),(1482,69823350931488),(1483,1148522370866495623),(1485,68726255263761),(1486,69823350874141),(1487,1035926876180766772),(1488,633902378470275642222282490038),(1489,14647138180723541983236),(1490,14942340133497879494722),(1491,1144039658134085701),(1492,139650191073343),(1493,35738288914449),(1494,959366238378991749),(1495,1139511323186765957),(1496,824251100920053800),(1497,68723839262749),(1498,824257697989820468),(1499,35737819324445),(1500,9076870068535266394247),(1501,454896551270432809),(1502,9445602261084499468448),(1503,9003002017000365129797),(1504,563005483121025065),(1505,98410451886102),(1506,103908211294240),(1507,7047444454062500708488),(1508,1098981675319574661),(1509,564567155771003225575670390932),(1510,563009333827960868),(1511,90716488089668),(1512,6936790978778857381956),(1513,130307430383781),(1514,130307430523045),(1515,70730019575680607756501149),(1516,9076766473646993752159),(1517,382843355748802580),(1518,2150190453584585897409895756611588),(1519,9445881522749001416894),(1520,77380587534779238151790760),(1521,8633945523490613641361),(1522,869298093987987519),(1523,7248388144),(1524,4685896383670841393178),(1525,495452590638030889),(1526,9445881521099733065823),(1527,9445872510600199241851),(1528,35738154770464),(1529,876592),(1530,1153045212618539184),(1531,490942942623146004),(1532,50583642480660),(1533,34088551628819),(1534,68726255132717),(1535,130307430523052),(1536,45633893752854),(1537,9445872510600199241915),(1538,1026918033095172228),(1539,887303695062114436),(1540,35737819283488),(1541,463924642386993193),(1542,77380587633871627382005948),(1543,981897982156210240),(1544,62870636594536924620849285),(1545,69822679752751),(1546,247725470047715335),(1547,9408979023552426025150),(1548,121501739794452),(1549,15905701968),(1550,69827176415291),(1551,544759510679549847462585974924),(1552,68726255534148),(1553,16912310332),(1554,69827377799228),(1555,117268165960611931365933084),(1556,309517654212963832241597022236),(1557,144294678971646624732480153884450944811036),(1558,564567156693471044646867304605),(1559,8389484636),(1560,549493036112371767),(1561,292764215503224854),(1562,68725651243067),(1563,68725651234845),(1564,9408965508355497582782),(1565,56631425884201),(1566,69827176046639),(1567,6174711875),(1568,69825296998447),(1569,9408979022453853921468),(1570,3394583749619435749396),(1571,486444287844851717),(1572,1098981675453816980),(1573,7181475876),(1574,30239858483222),(1575,247725470584791078),(1576,549495786166698034),(1577,68725651152941),(1578,563005484933226573),(1579,68725651284027),(1580,563009333827960900),(1581,56631425687559),(1582,3800484168587807080484),(1583,59380540940324),(1584,56631426277455),(1585,869298644079050780),(1586,1139516820879220884),(1587,59380540940356),(1588,1139516820879220900),(1589,55531578957860),(1590,9445872501803636400285),(1591,8523702366),(1592,69825297104955),(1593,69825297129531),(1594,8117382613242311696448),(1595,454917444675936324),(1596,134702322122836),(1597,56631627014151),(1598,19647221428669554555518988),(1599,9445872513900345000045),(1600,563005483322286116),(1601,5172633490890096238072543470608551),(1602,108312969494662),(1603,68723839295520),(1604,4501446957881608257557),(1605,184668476852469765),(1606,963883583311110295),(1607,631425591586592153365460287678),(1608,968378385771700374),(1609,105011884277854),(1610,90716957876292),(1611,7181475908),(1612,69826370846779),(1613,9076653868811560337447),(1614,68725181653069),(1615,454893802491289620),(1616,68725651497020),(1617,14905446628855839596585),(1618,981902380337037398),(1619,91811972677640),(1620,68726255476821),(1621,103908211408937),(1622,959372835784401053),(1623,463901000940683272),(1624,34088820334614),(1625,463926292258414633),(1626,216198623388565511),(1627,110621361560689984376537134),(1628,77078245480477032680317118),(1630,134153036538019),(1631,1130537659036631188),(1632,9445602263833278390417),(1633,4501446951832817950743),(1634,463904850171043881),(1635,1098984424098521116),(1636,88255311515560969450618884),(1637,77380661420849021262217422),(1638,66498484090639526938181777),(1639,562985691710226461),(1640,9334921796642577686697),(1641,139654017458350),(1643,1153060607592603709),(1644,463926291318824992),(1645,130307430326404),(1646,463904850171019311),(1647,463906499438460975),(1648,463901001544548359),(1649,56631426162767),(1651,1098977826827304997),(1652,32989308690468),(1653,9076653868811560542377),(1654,454917444138770437),(1655,68726255484964),(1656,563017030878896181),(1657,981902380739747991),(1658,463926292795170823),(1659,1098981675319574685),(1660,76472859994752709356159124),(1661,633902378470239620021729198242),(1662,5192923322692747399739050514710672),(1663,68726255288380),(1664,68726255427644),(1665,55531042029576),(1666,563005483322449973),(1667,130298906689604),(1668,9408979023553499766974),(1669,6913015887),(1670,51682885673015),(1671,1031427680909017236),(1672,463926291520200745),(1673,83019436843093),(1674,81919790997589),(1675,21103644601263457986108502108830941228),(1676,959370086871089300),(1677,103912372674652),(1678,846776242526715989),(1679,5903633690265909854276),(1680,9003074085041173471396),(1681,720658413684662405),(1682,720662262109577349),(1683,74355948493304299130757207),(1684,131407076384942),(1685,74357424264358147099312296),(1686,69825297277007),(1687,55531914567716),(1688,77077138437119287250354216),(1689,73751153519582910117224530),(1690,5192923329947630627136762545610900),(1691,1031423832416821381),(1692,563000535318634528),(1693,633896029395852145253445492884),(1694,1031430430090764457),(1695,549493036112338997),(1696,1031427680908943508),(1697,69823350833169),(1698,35737819152401),(1700,9445881514501254799550),(1701,292763116192899092),(1702,382841706011574301),(1703,382841706145816605),(1704,55529833930793),(1706,77078097838972647616594086),(1707,77380587606841781669765277),(1708,9335178530960543547549),(1709,71637267518359673010102420),(1710,14647165178680061501444),(1711,609136625549358436973200851078),(1712,292768063391268881),(1713,572025878461554743),(1714,130307430326444),(1715,604184865318429938479590047876),(1716,215421516141055859897210675204),(1718,4362526737),(1719,69827377815614),(1720,9003042531802678108308),(1721,2150190453584401461496005454520324),(1722,118209647952019),(1723,633901773084911518938060529812),(1724,9003056070092773687460),(1726,571992890830938160),(1727,9408852908469007302810),(1728,1153061706366836926),(1729,571992890495352854),(1730,571992890495377430),(1732,7382507537),(1733,60478508769321),(1734,562985691106394148),(1735,9445881518349948297423),(1736,1107986124788383891),(1737,824251651279978631),(1738,9408979019154983493822),(1739,76473782561661418050551856),(1740,6752256010987735302238),(1742,35738154827805),(1743,35738154770461),(1744,1148524020133838998),(1745,1040432131183288470),(1746,117110136520868),(1747,1107989974220185766),(1748,815220258809487389),(1749,9335178535360133562461),(1750,1031423832416878740),(1751,1031424932129833108),(1752,14610321265866765189166),(1753,1013396237888684168),(1754,463926292661051433),(1755,14647174191377277050886),(1756,1031424932129874068),(1757,423386197419933718),(1758,981901280825409620),(1759,15053092659383337893938),(1760,954849442665644116),(1761,144296838723723621971026709771024144056324),(1762,139654017433777),(1763,314474553411778489919564587063),(1764,1040435979809603750),(1765,47834460635158),(1766,9408911461862038323398),(1767,423386199232012307),(1768,454892702778163205),(1769,2576128490155799620174094440783916),(1770,604186074354943536044875022504),(1771,9334917296341484306460),(1772,88859848212345678522023942),(1773,1040457421293019305),(1774,15089819494550180372486),(1775,423386197889835030),(1776,9408979023553500029150),(1777,5192923331761572821935160869372066),(1778,170161456337575601869779096912309474443270),(1779,563017029805056045),(1780,1098977826827509893),(1781,17946728128607861300258957993254961196),(1782,563000534513369133),(1783,16040902799),(1784,77380513828852892863684768),(1785,391858251249369095),(1786,463901001544704022),(1787,69824827367446),(1788,56630687997974),(1789,109407715909654),(1790,122601385639958),(1791,125906229543045),(1792,631424986976139899957829845014),(1793,6973648475517619568776),(1794,563003835598651442),(1795,9335065932722111774748),(1796,5172618634399259994716884228554900),(1797,7084373982552213594176),(1798,33539064520742),(1799,35738289143837),(1800,68723839320093),(1801,463901001477644326),(1802,60480052543575),(1803,60480052568151),(1804,77078356151936474907336882),(1805,54432000286740),(1806,6778675277),(1807,9408839397120100843670),(1808,47832447107091),(1809,13503584176538181550119),(1810,19949194611137382822494212),(1811,10773348927599706152964),(1812,2535571103424693533490597085741062),(1813,8486204890979439525916),(1814,76171071275208273185276037),(1815,5111771404078734273024585582575749),(1816,76473782561670216627486877),(1817,8523538487),(1818,5369094183),(1819,307042378892567893171361120322),(1820,563017029805154349),(1821,2150185511497016057562679470309412),(1822,69826371084375),(1823,572017629976780822),(1824,2576128491667288936085707345477676),(1825,77380587633871626845257901),(1826,77380587633871626241147053),(1827,819748050108334096),(1828,252559716987521837668862312452),(1829,262463237744553761983627837444),(1830,56631425810439),(1831,5476483349289677751891024563798022),(1832,51682885648391),(1833,9076870067985376010409),(1834,8412679160296561352741),(1835,792726454156722215),(1836,247607956756593339174915981316),(1837,56631627522084),(1838,123159933731020),(1839,262470492037476332790507159556),(1840,122105418783588137889505312),(1841,495452587550883862),(1842,454892702778335252),(1843,1044931881915957381),(1844,8744747577974843482260),(1845,118211661512887),(1846,262471399174598936929398964252),(1847,2028404386586195586886435954900998),(1848,4746561748331088951190638287765637),(1849,21104029996757394931255398484823957557),(1850,69827176529999),(1851,3984951630218375176245),(1852,51682885648463),(1853,69824827506767),(1854,247617931981227830882779701269),(1855,69825901289534),(1856,8560329705974398263431),(1857,19949194611138482535448580),(1858,5172633493308538258687149508755618),(1859,2150158272886700103058918511525892),(1860,2535563671553401960541325353304093),(1861,463901001410486280),(1862,69826370871355),(1863,55531042086960),(1864,69824827367479),(1865,99516809379901),(1866,1071983720276615337),(1867,17614197983535865760865219207527497748),(1869,4685914399718014181426),(1870,1139511323186725012),(1871,51682885550135),(1872,720662262109503621),(1874,17613609726801645310645872814238875652),(1876,572008833883758630),(1878,60480052453398),(1879,35738289143849),(1880,2150158273491163044391430826016772),(1881,98412129689655),(1882,463918594066268167),(1883,1319612968828518444),(1884,68726725238869),(1886,3800452665381587591190),(1887,68726725271643),(1888,68726724976693),(1889,13429788191944442781740),(1890,14610393324560650289196),(1891,2150158270771006118243477641109550),(1892,117661570228375),(1894,68726389776469),(1895,35738289143853),(1896,68723839320109),(1897,7382630445),(1898,55530706542662),(1899,2150158270771006118245676664365100),(1902,15089756444154457636868),(1903,262474118076930293647676858374),(1904,59379869655088),(1905,60480388046925),(1906,68727664918605),(1907,6375989316),(1908,68726859538512),(1909,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2700448,get4 s2700448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2700448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240201ec3751d5d 0x235201cc90d0072 0x1a2c3034259886e 0x11b632f8aad075f) (w 0x3892247c0791d41 0x37ec55945bd83da 0x4344ac8aa28b7f 0x18b6087874e8b8b)) (q (w 0x326a31bc1f71d69 0x18e6184822105c6 0xfe4502821b0611 0xef4662463b85ca) (w 0x10dc4208a1a8c7b 0xb8c50c4725837a 0x201621c85188f4b 0x150a412c43712e9))) (q (q (w 0x1ae42f8482f8d6a 0x217606e874e9083 0x21f626484bf0d0d 0x225e20083770771) (w 0x14b4457c04d1d05 0x23163fd84f5127a 0xfe246ec1bf044d 0x2f7a479c3ff02a6)) (q (w 0x191c34449018e76 0x31dc289490d993a 0x1e3434b4917887a 0x1a5a3c6c63504a2) (w 0x13144bb491f8aaa 0x15f2493c5a30a5a 0x15f2495c7990f82 0x18cc3c649758906)))) (q (q (q (w 0x28662b68ca08f1b 0x1d5c53dcca9090d 0x38843188e5e9517 0x375a54fc1ef17d6) (w 0x2db440a4b118736 0x7f259fc8291026 0x2d061118227050e 0x1e425abc73f0831)) (q (w 0x13c1114b778986 0xe6c3a08be096f3 0x2f2c2b58cee9717 0xe6418b81b50332) (w 0x9241784b998ba6 0x1b5c37b4beb8392 0x89412381fc98ef 0x326e5a08e270392))) (q (q (w 0x131424387891681 0x229a650c6310c06 0xe9c4b74ca98e7e 0x22f446388c90d82) (w 0x60265dc8bf102a 0x26c1db83fb0692 0x1a5a1a4c2b31946 0x1dfc64d47c98f92)) (q (w 0x33563a687550f06 0x339645889711165 0xe640cc83dd16ad 0x207c45489071236) (w 0x88c713822496af 0xadc6298c289a8f 0xb343444d538d12 0x1b3436489229ad7))))) (q (q (q (q (w 0x225c1ff4d7b867a 0xc3a44bcc731946 0x1e7a6c3c1bd06e6 0x1c8a129c38704a6) (w 0x12142be479f8c06 0x375e3018b409b37 0x25dc63784c51331 0x1d541784dfb8846)) (q (w 0x1b4c77584869c4f 0x2d0274cc59d0b46 0x1e2c26487830c0a 0x88c11382871332) (w 0xdc40e0830e9d47 0x1c8c2aa89e69d4f 0x279e3aa83b90e42 0x25dc49c82971bf5))) (q (q (w 0x298e1088a629bf7 0x2274464897316c5 0x3aae01c8839118e 0xbcc6bd81af16c5) (w 0x34344534eb58072 0x12f42628d8a9d77 0x3b661d18bca9d97 0x2f2a76dcb8b0e6d)) (q (w 0x145a776c0ef0732 0x3bc627a8eef886e 0x1ed43bb87851935 0x180c0fe4ef38f22) (w 0xb241134ef58442 0x26e607789b89def 0xc9e34b83271a8d 0x1edc3bb87891935)))) (q (q (q (w 0x15547794ef9884e 0x335405f8ef90d2e 0x1dfc2aa83269de7 0xbcc70443278f6e) (w 0x2cfc44e86c101de 0x221441c88bf1192 0xda463b4e098072 0x8c0158ef69df3)) (q (w 0x10e42288e5e9df7 0x3bfe27a89329dfb 0x13d421c84511de5 0x3bfc238804d094a) (w 0x3bce49e84f50a5a 0x3bf43ab8755064d 0x115c23884f50872 0x3bcc252804d020e))) (q (q (w 0xc9e49e84f50a5a 0x244449686a310c5 0x33941798b6d067a 0x226c6d088829de7) (w 0x1d0420f4ef39de6 0x1fec1934eff8736 0x312465488b2864f 0x267c1cc86c11a76)) (q (w 0x2cfc5ab89c501de 0x2ada59fc03907da 0x20441ee89a30362 0x2cfc447889b1106) (w 0xc9c28b4ab78072 0xc9e77884f50a2a 0x19da59fc2c917e5 0x3bfc18c84190dca)))))) (q (q (q (q (q (w 0x24941cd88630e82 0x67c3898823155e 0x1b041718b3f1186 0x242c44a89150d2e) (w 0x3bc419386350c66 0xe427a85150ad6 0x279e3ab89e6864f 0x231c40a89b91139)) (q (w 0x11740f5899896af 0x3bc66db878e9953 0x3c0641489b91165 0x2212781c34b0d2d) (w 0x131460d4f0596ae 0x64c7764c1b897a 0x3c1e1ee833a9ddb 0x3bb441389711051))) (q (q (w 0x3c2e23882229e13 0x11b62368b5b13a5 0x18725adcf0916ad 0x3bb440f4f0d8422) (w 0x3c4608a801a9e1f 0x265e38689970831 0x1a8c3688c930675 0xf6c0d782629927)) (q (w 0xe419d833d07ae 0x15bc2ba8e5e9e27 0x7c6454f1581b2 0x3c5e686889c9917) (w 0x3c6600f8027044d 0x3c764628f1b8592 0xefc39184c51e2a 0x14b402680b90ff6)))) (q (q (q (w 0x3c7e637893d09ea 0x3c54366845d1181 0x1fec44e8b571692 0x1af437588c3019e) (w 0xc9c05c81011a1a 0x24f427a852d009a 0xca46eb4b578e2a 0x9c3d882230f0e)) (q (w 0x24e446284c5003e 0x15dc2b9856d12ee 0x1fec4618b57118e 0x13d4296804d064e) (w 0xf143cf4b57927a 0xaf43c787851682 0x9c78c82230566 0x2e523cfc04d003e))) (q (q (w 0x1e7c741815502b2 0x2d5c6378c731e3e 0x14b402683270ff6 0x329a5abc93d09ea) (w 0x23144e7801f004e 0x3aac44e857705e6 0x232449e81010ad6 0x27526ebc8bd1a1a)) (q (w 0x1b8445388130e76 0x3c8617989ce9e3f 0x3c52791c8b1125a 0x1c3c68f2588a2) (w 0x2e43fd8f1d01b2 0x24f427a852d009a 0x18d431986969e3b 0x375c6868f1c9e4f))))) (q (q (q (q (w 0x2aca5abc32716ae 0x1d044f24f298b9e 0x2422795c8a71026 0x1aa435987231706) (w 0x7bc568831b0e82 0xe6c6328f2b0652 0x13d4296844f0d7a 0x1b046244b8383ca)) (q (w 0x209c4588eed1e57 0x32844bb4f2d98c6 0x1fec79685730ada 0x88c026856b019e) (w 0xc9c462801f004e 0x24f427a852d05fe 0x88c1588b831a1a 0x231400f80271e32))) (q (q (w 0x24f41938511019e 0x1a025c1c2ff16ae 0x3c52650c4bd098a 0x1abc79387111836) (w 0x1af41cd831b05c6 0x14b42b580cf0ff6 0x24947924c1b89ea 0x1345c185771836)) (q (w 0x24f45ab80b90a5a 0xbfc19387fb09ea 0x225e0c4889696af 0x22745a486cd16bd) (w 0x1e3444b86bd0e2a 0x1c3aa810105fe 0x2e0e3fd852d009a 0x13d429684710a25)))) (q (q (q (w 0xefc65188f29837 0x121a792cc6f18e6 0x34345c14f2d8866 0xa474180b9019e) (w 0x1343fd8b570a26 0xc9c49e84f50a5a 0xa5c3c74b8385fe 0x24e461b83831e5f)) (q (w 0x231c798ca9d12ee 0x1d3c3c688971e67 0x14b402680070eaa 0x3cd63fd893d09ea) (w 0x3cd479288c31e65 0x1d543a78e831706 0x2e45ab85130052 0x1343fd82ff064e))) (q (q (w 0x2e0e49e84f50a5a 0x67c3a08cbd0641 0x31941cd86bd114e 0x3cce15a878e9e4b) (w 0x3c9279ac19f1dfd 0xbfc19380cf1a1a 0x115c5a04f379706 0x1cda79dc21b1e73)) (q (w 0x351c2e985db1426 0x4cc0318f3b0446 0x1342898101033e 0x3cee49e84f50a5a) (w 0x24e461b8c531e5d 0x3cbe79d890f12ee 0x2a745c38daf0e6d 0x89c0da831706c6))))))) (q (q (q (q (q (q (w 0x4040cf813300c6 0x3cc6798890e9e77 0xbfc3c68f2f1e76 0x1d343c180070a26) (w 0x1343a787550efe 0x1fec49e84f50a5a 0x3bf419489ca9e5f 0x1dfc21b84331a8e)) (q (w 0x13d4296804d0eaa 0x284c4924f3b927a 0x18c79d4f3d8c5e 0x24f4080819f0266) (w 0x3cc479e84f50a26 0x2e0c79b8f2f1e7a 0xa40268e830e9e 0x24f405c85130a5a))) (q (q (w 0xc9c06787fb09ea 0xc3a5abcb5705fe 0x29825c1c1b706e2 0xc34187822707de) (w 0x1e3a797c0230056 0xc1c1b882210526 0x328c1e283f90e46 0x37406a874f0eaa)) (q (w 0x3cbc4f34f318ff6 0x279e28b8b83094a 0x1e3c65183711af9 0x225a797c74f0eaa) (w 0x1fec3cf8e830eaa 0x343463980b9009a 0x2d5c1938895110a 0x1e7e49e84f50a5a)))) (q (q (q (w 0x225e0db8269061d 0x1e3a60ec6db1839 0x121a620c8971882 0x1c8c39084c50db2) (w 0x3cee23882269e6f 0x3cdc1e9878f036e 0x89a620cc1d1882 0x12946204f3d84d6)) (q (w 0x1d5c3a785150a2e 0x24f427a852d009a 0x3cfe6378c418ff6 0xacc1f787951e6d) (w 0x1b64262892a9e83 0x8927a1c7210e46 0x1e14238845703fa 0x3d047a183c30f1e))) (q (q (w 0x3cfa7a0cc731a9a 0x2d0279fc93d020a 0xa1c3c78785155a 0x88c34782e704d2) (w 0x25e4186830f044e 0x145c79f81bb0046 0x24f427a852d009a 0x199c3914f3f98de)) (q (w 0x3d1e3c783d31e8b 0x9c41c34f49836e 0x29827a5c5e311aa 0xe1c3c7830907a6) (w 0xb0477a4f4d8f3a 0x12a47714247848e 0x3d341238e3d0afa 0x13460e8f49048f))))) (q (q (q (q (w 0x1bac49e84f50a5a 0x89a771c0db18de 0x30747a48f4d0582 0x31bc3758ee31836) (w 0x31cc7984c1b81b6 0x1f143a78c6f1836 0x3543a687831bba 0x24f427a852d009a)) (q (w 0x306e3fd8f3f01ba 0x10cc77e8e7d0355 0x6ae06a84f5086e 0x6f42f1867f044d) (w 0x15f42aa86971cfa 0x6ac289847d0942 0x20544e2813300c6 0x1f1406d80cf09ea))) (q (q (w 0x79c7974ee39bba 0xb947718c73142a 0x14b402681010ff6 0x374637893d09ea) (w 0x3cfc60d879f01aa 0x335260dc6eb0f3e 0x3c62771c029086e 0x3c5446288111066)) (q (w 0x114422b8ee30a26 0x4043fd813300c6 0x225427a852d009a 0x1d0449e80b9019e) (w 0xc9c44789bf1a1a 0x20ce60d83ed16ae 0x3bd649e81051881 0x1d3c0db8c1d1e8d)))) (q (q (q (w 0x13406a80dd18de 0x3cbe49e84f50a5a 0x1e0c7a3c4711e71 0x35406e8f498e9a) (w 0x24f427a852d009a 0x144c60e82469e9b 0x1bac6378f2f1e9a 0x1f143a780db07da)) (q (w 0x3743a687831bba 0x24f427a852d009a 0x91e3fd8f3f01aa 0x31c2415c4371055) (w 0x6dc2fc4c718792 0x343412345f985ca 0x1532123c8331836 0x6f42fc48338a1a))) (q (q (w 0x9c5458cd48bf3 0x18c0f2822308ae 0x22544418133066e 0x1eda60dc19f019e) (w 0x17f464587571516 0x306c19483250d2e 0x25dc51983b3098a 0x2e43cf86d31272)) (q (w 0xc9c44a888f1132 0x1340808b570ff6 0x91c49e84f50a5a 0x1347a088c68bfb) (w 0x145c252893d0a5a 0xc2c63784f50a2a 0x15b41b68dfa8f3f 0x3104174830b0f3e)))))) (q (q (q (q (q (w 0x14b43fd81bb036e 0x13d428a8517094a 0xdfc6fd479f98de 0xb9c4f388c70ada) (w 0x1e7c186830f05d2 0x14b402687fb18de 0x145428b84a5127a 0x25dc492479f89ea)) (q (w 0x15bc1c349e78c62 0x2d043018ca912ee 0x1e3c3a987850f36 0x89c1738287112e) (w 0x8c186830f0446 0x24f4296804d0376 0x13d428a8517094a 0x1fec3cf83ed1dea))) (q (q (w 0x15b42af460393ce 0x28cc0bd84c50f6a 0x1e7e369893912ee 0x279c60e8f31118e) (w 0x13406e80d50e9e 0x1b643da4a8b8ff6 0x144c23e86970942 0x18c22881ab1cfa)) (q (w 0x13d4487819f0266 0x37406a874f019e 0x28cc6fd4b578ff6 0x2d5c3698a19183a) (w 0x6f40db8305060e 0x2a2c02689e70202 0x13d449e852d0c06 0x4cc0318f389467)))) (q (q (q (w 0x28cc3cf890f033e 0x1d3c3a687831516 0x180c06780dd01aa 0x14b402681010ff6) (w 0x34344f3893d09ea 0x2d02123c2470bfa 0x88c3c78ca90f0a 0x1b6c1a287208bfb)) (q (w 0x89414986848c07 0xf041fc4685856e 0xc043c78ca30f3f 0x1ee42aa869705ce) (w 0x1d3c3aa84571dfa 0x1fec27a81bb037a 0x3d224f3c04d094a 0x393a519c04d0ff6))) (q (q (w 0x17f43b184830aae 0x328c16383ef07ea 0x8c1118227050e 0xc3418782e71466) (w 0x12943fd8b8313ce 0x1b247834483809a 0xb9c342878e8ec7 0x15542b686970ca2)) (q (w 0x115c77e846f0f72 0x1d3c3aa84710fae 0x6ec0de81b70eae 0x1a1625287fb09ea) (w 0x14b40268f490a2d 0xe1a4f3c93d09ea 0x17f43cd856f0ada 0x89c44b82870ea6))))) (q (q (q (q (w 0xb9c4f380230446 0x120c342830d061e 0x145428b84a50ff6 0x24f427a852d009a) (w 0x1efc22887908907 0x1ee2342c4a50afa 0x114422b879b8f62 0x1bc44f3c697112f)) (q (w 0x1f22519c4a50d0a 0x1f2622888970f62 0x120a545c7b90d2d 0x230a241c93d020a) (w 0xb8c7838b57967e 0x22b44948f270d92 0xc9c49e81010906 0x1a5a193c24709ea))) (q (q (w 0x1fec27a85551cfa 0x1ef2241c305037a 0xc2434b83650aaa 0x12062408d9a9837) (w 0x2272620c6c90681 0x20e266ac8130742 0x1b245348cfb07ba 0x20e44de4d9b8072)) (q (w 0x1e3a6fdc03907ba 0x1ed277ac2c1056e 0x3cca797c5730ada 0x2cc446142bf857e) (w 0x242c45689291046 0x22f2798c03910b6 0x2cc445f4e079c0e 0x22a44838851103e)))) (q (q (q (w 0x63c7274f338072 0x33a61b68ce89e73 0x92c1a58c5103f9 0xedc1e0878e98a3) (w 0x115c2388ee29e7f 0x3c167798f049dc7 0x1bea6ebcdd71109 0xc6a7a0c6d706de)) (q (w 0x11f27a4c2f316de 0x15f41fc84a1043e 0x6dc18384831e7e 0x1fec6ee87c501b6) (w 0xf040fe44838a22 0xc0c651822107f2 0x13d42418c1b05ce 0x39f422b87fb1bba))) (q (q (w 0x1fec6ee87c50902 0x11fc4ba448181b6 0x1d543a7848088ff 0x13406e874d0f06) (w 0x121a240c7fb0172 0x28642b98c231d96 0x377424086eb06ea 0x295a240c7fb009a)) (q (w 0xd943c784731c6a 0x344446a8b4106e2 0x144424081bd192e 0x3743a687830e9e) (w 0x12063fd80b9009a 0x3cfc36e8ca307f1 0xc1c79386971dfa 0x10cc7a381b7060a)))))))) (q (q (q (q (q (q (q (w 0x1d543a784f51cfa 0x2e406e874d0f06 0x144c515804d0ff6 0x3ce2240c4f50902) (w 0xd34250847d00d6 0x1ef41a8857d0496 0x60a1a8c7c50aaa 0x60a148c28f0522)) (q (w 0xa44110828b0512 0x120c1ea8e4e8907 0xf542ab813a87ab 0xc145a0806b031e) (w 0x3cbc1a8869705ce 0x14b422884571cfa 0x1d843d18ddd09ea 0x1e0c3a787730ede))) (q (q (w 0x3cc43fd80dd0e9a 0x60a1a8c51101b6 0xafc1458289031e 0x63c0b980a68307) (w 0x2e41a840a78522 0x13d42968481009a 0x29c1124173927a 0x157436e878f0306)) (q (w 0x6dc18280810d2e 0x39f42198f471dfa 0x36c27a847108de 0x1e0c3a787730ebe) (w 0x2e402680dd0e9a 0x3cc40b985130ff6 0x24f427a852d0902 0xd1479c408181b6)))) (q (q (q (w 0x3d2c03585570496 0x3cbc5a08c6b0afa 0x115c21b8a2b04b2 0x1d843fd84f508a2) (w 0x2040de879d0ee6 0x1f143c184811e62 0x3746ee874f0e9a 0x2e412387fb01b6)) (q (w 0x13d4296804d064e 0x3c742894081927a 0x2e43fd84f51dc6 0x13d4296804d064e) (w 0x144a053c081127a 0x13d42288ee31e2a 0x1fec46280070f1a 0x13d4296804d0172))) (q (q (w 0x1e240fe4173927a 0x60e2288457090e 0x3c1455b8641188d 0x144c0f2856b1bae) (w 0x7c01480270446 0xc9c123817301b2 0x20449e84f50202 0x1ee448f4081814e)) (q (w 0x145c0de84a51dfa 0xb9479389790a2a 0x11f2053c45709ea 0xa620b9ca05043a) (w 0xd2c3de4247852a 0x6ec4bc42598aaa 0xd340b9428b81ba 0x15542be87bd0942))))) (q (q (q (q (w 0x5ce06d87c50a22 0x79c50282890449 0x10cc24386dd0346 0x6dc0b9851308e2) (w 0x5ce22882e509ea 0xe1c28982691e75 0x5cc184834b04b2 0x5ce06d82e509ea)) (q (w 0x1b54148cf2d0a25 0x39f434b81731e5e 0x1e7427a82e51e4e 0x25c4487417388a2) (w 0x225215fc911111e 0x1a3c37a432798ea 0x20668680808697 0xba43e48f030615))) (q (q (w 0xd3627a88971dfa 0x144c2968029115d 0xd463fd84f5127a 0xe1e44d8c651165) (w 0x24b21eacabf062d 0x11641a64387870e 0x10cc22c8efc869b 0x14c40858ddc8903)) (q (w 0x13d42198481090e 0x16942cf848381aa 0x14c40238b788aaf 0x121c6ee855d8216) (w 0x1b7627a85a50b3e 0x4f4066475f887a 0x252c0bc83f8827b 0x1564252892b06e6)))) (q (q (q (w 0x21f459f85150a2e 0x129c34447618592 0x12a4770476f893e 0x155c28987739256) (w 0x36c43e84f50b3e 0x21f42a887728f1b 0x2cfc3c687608ee7 0x2043fd84f50592)) (q (w 0x1b241ee8c168ec3 0x1e7645488bf0f1b 0xd343d1c10b0a61 0xc2c0dd82e90eae) (w 0xd3624384f5061e 0x1b843ce86b90e19 0x22be3578f068f3b 0x2494456819f0821))) (q (q (w 0x216c48589291186 0xc0434b48c58072 0xa4c3dc822112eb 0x1f5415b86830cc6) (w 0xdac1be87950f76 0xd34243892b0f32 0x129427a85a5174a 0x2de63a08910869b)) (q (w 0x145428b85590699 0xd3646287fb09ea 0xf746fd8e071c89 0x306e37086c917be) (w 0x204c3ce858f114d 0x155a3cecc1b19aa 0x6bc19c4c1b8ff6 0x1b245988c758362)))))) (q (q (q (q (q (w 0x22c4487882707ba 0x375e01c892d118e 0x22f2727cf331235 0x2322765c73d0e76) (w 0x20225bccecb16f2 0x22cc4888b0b166e 0x12843ce88c910ca 0x167c289892b093a)) (q (w 0x1ae45bc8c1b0b4a 0xd3406d8dd71c9e 0x166c3fd84f5118a 0x22bc39c434d8072) (w 0x22be03182248f3b 0xd363b0834d0101 0xc3a3b0c06708f5 0xd32770c1b706fa))) (q (q (w 0x1d5a1a6c0810b4e 0xc3421f8a6505d2 0x6f428a851710de 0x29963fd84f50b4a) (w 0x1fec5328c4b0ebd 0x1d7e27a81bd0aba 0x3b8e63585510af9 0x37743e2875f0a26)) (q (w 0x6f42ae8a6501b6 0x2043fd84f5069a 0x14c40838748869b 0x12942be86850f7e) (w 0x3c0e08380c08ebf 0x1a5c264860b0f71 0x1eec053848703ce 0x1d543ab85f90346)))) (q (q (q (w 0xdac0a88f03000e 0x15646f98f270516 0x145c25282e50616 0x25e40db84f50a2a) (w 0x29e0838530800f 0x145c2ac80070ebd 0x37cc793828b0a2a 0x17d2003c4f505ca)) (q (w 0x3c9c2ab475f8d72 0x1eee3fd84f505ca 0x13d408681730a61 0x5ce06a874f1bba) (w 0xcb40f787191b7d 0x169c0b94719865e 0xa2c0408007116e 0xd3427a82e51be6))) (q (q (w 0x1eec28940078ff6 0x36c0de84f51dc6 0x25e43fd8ddd0f8a 0xb946f98007037a) (w 0x1e04084f5069a 0x1d5c159887d090d 0xc3c0dd8b8311b6 0x32d20b9c30b05d2)) (q (w 0x1ec44cc80671946 0x12fc2648d8a869b 0xb9c0b9834d0f77 0xdd45c1830b1846) (w 0x169c79841738dd6 0x32d62d28486869b 0x1fec1748757069a 0x182c10e847a869b))))) (q (q (q (q (w 0x16947584dbf8f6e 0x3c9c1858a330a62 0x15cc0b98b7d069a 0x1fec28b85590a2a) (w 0xadc112434d89ea 0x7a64cc806703d2 0x11ea771c6eb1845 0x3c1625f85310086)) (q (w 0x3b8c0f48f078986 0x6dc3fd82e70602 0x3c140f443018aba 0x3c9c185836d1466) (w 0xd342ae81b70602 0x156428a857316fa 0x7a627a87fb0a2e 0x3cc40cf8be512fd))) (q (q (w 0xc06318890b1186 0xa1c18085fd1d45 0xb9c1b1837f0562 0xc3c11182270d26) (w 0x40dd8023061a 0x15642b9817303d2 0x2df43fd85150a2e 0x129c36e417389ea)) (q (w 0x1a3c28886fb0c5e 0x7a63fd83050606 0xc062b987fb0db9 0xc0c0f485131846) (w 0x5cc27a86eb060a 0x13d47938c1a83d3 0x1b241ee8732860b 0x5cc0f48304869b)))) (q (q (q (w 0x32d2182c081000e 0x11e22fec7fb1bba 0x100265ac45900ce 0x3a8e16483f902f2) (w 0xad4144818f0301 0x1a5c36b89990276 0x118402482250f66 0x42c2988047009e)) (q (w 0x1fec24387750ee2 0x3c9c3fd8f2f1e4e 0x16942b9855109ea 0x6dc18385fd1d46) (w 0x144c2a885730602 0x3540f48f27060a 0x1c5be808102e6 0x1b74532404789ea))) (q (q (w 0x6f45808c4b0aba 0x2043fd84f5008e 0x1d5c6df4047800e 0x3ac408384bf0992) (w 0x1bc451986970a62 0x25e42ac830b0ae6 0xa2c5be85150a2e 0x13d41728df31e4e)) (q (w 0x4ee0f7860a8093 0x3c9c0b9c5a51e5d 0x37cc02480d50e9e 0xa2c3fd84f505ca) (w 0xad62ab851283d3 0x2043fd804903d2 0x13d41728f27000e 0xa245024049808e))))))) (q (q (q (q (q (q (w 0x1d543c981e7141e 0xc2406a836d06fe 0x37cc02481bd12f2 0x11c172828b1e4e) (w 0x1e3fd84f5000e 0x14c458d84711935 0x1263ab80bf008f 0x22744648889139d)) (q (w 0x2c3c672888283d3 0x7a60f48ef313c6 0x15f40ad81890b4e 0x1fec3cc87c10ad6) (w 0xd3c1a3822303ca 0xac011802505e2 0x1e1c024801d0006 0x1fec3d884870efe))) (q (q (w 0x145c252855905c6 0xe2d284f50a2a 0x1d820adc77f17d5 0x56c3d884c3097e) (w 0xc00280010aba 0x145428b8559094a 0x223a001c7fb09ea 0x243c45388bd18d2)) (q (w 0xbc608a87ea82b7 0xe00380030101 0x20459f85a71189 0x41406040038006) (w 0x4dc63e40c1826a 0x89c0f582bd1946 0x8c0128b410446 0x62406087570056)))) (q (q (q (w 0x1ec4243892b0f0e 0x963fd85a5094a 0x4d638b865f1515 0x15640018f270049) (w 0x13d428a85170102 0x4de22c87a2804b 0x19c6a3804b0a61 0x1ec43bf8459057b)) (q (w 0x2f7a180c0011e0e 0x226c441888507ba 0xbcc4d0889c860b 0x1abc3548b79060a) (w 0x226417988b0860b 0x88c0f281e9060a 0x1d5c00e802b0046 0x169c2cd87fb0182))) (q (q (w 0x942b584871256 0x156428a84a50602 0x1c0018f270a2e 0x169427a87fb0102) (w 0x32d478a40038102 0x96288892b01a6 0xb2401285750ee5 0x1fec2a885a5167e)) (q (w 0x44408a87e083d3 0x2d2c52d81ad16c6 0x24b436082f31b5e 0xe444c89191162) (w 0x16941808e5e860b 0x1e1c023434f8b3e 0x2e9418080b90efe 0x11e2cf8029069e))))) (q (q (q (q (w 0x2cfc230c2c90ede 0x13d40f485130ff6 0x2214370834c83d3 0x2322238c89b1106) (w 0x3c9444e88391e92 0x7a45bc84710d7a 0xe4067859b060a 0x36bc0da855c83d3)) (q (w 0x3c9c48a80bd1c4e 0x94606787fb04a2 0x157225fc0d31e29 0x169c0f446dd99ce) (w 0xe00180070102 0x226c442873d08e1 0x14c41768efc83d3 0x1c5e27a810d1546))) (q (q (w 0x35f40abc15707fd 0xd3c17680c08ec3 0x7b459f87168edf 0x145c252855914ce) (w 0x1dba3b8c4f50a2a 0x1dc4193892b0872 0x15ac2ac85a70b4a 0x13d428a8517094a)) (q (w 0x1b143388de0864f 0x2fea3ccc9fb0edf 0x1e6446047a3820e 0x1af44b8896f1072) (w 0x3a6c3d147998072 0x10e43ab47c185da 0x1f0627a87b90f82 0x1d5c01580230445)))) (q (q (q (w 0x1fec19348c59c42 0x3c644798e24864f 0x11f2532c7fb0592 0x7b45324a8b803e) (w 0x29961de8a670f46 0x20445f5c0d30901 0x225438683a117f7 0x31f42c78bfa98fb)) (q (w 0xe844084bfb912a 0x15ac012870d0aea 0x1ae43708bfb0a26 0x2254448889b110a) (w 0x2de43fd84f5111e 0x23240cf832097f7 0x31f65bc88651222 0x2f43d183c70f91))) (q (q (w 0x14c42cf85a7069e 0x10623e4c029021a 0x339e01c819f157a 0x305a6a3c2cb1d15) (w 0xe6c1ec831b0d52 0x241c42688bd10ae 0x1f226dfc0390d7a 0x13d43fd87c98866)) (q (w 0xe6c6734e27864e 0x32ea74dc85b1186 0x15ac01289710aea 0x36fc74d8e270a26) (w 0x29945bc8bfb18fa 0xc9c067859b0ff6 0x14c42cf85a50b4e 0x1f225fdc4f5021a)))))) (q (q (q (q (q (w 0x339a3e4c92509ea 0x942ba8c63198e 0x231c39f87c90a26 0x243c57886c114ca) (w 0x2fec49288991232 0x13d429185a50b3e 0x9619380cf0ff6 0xfea3e4c2c90d11)) (q (w 0xa532c15902aa 0x2040038af1804a 0x318e63e889a97f7 0x98a1ecc03907b1) (w 0xe441e42638072 0x26ae01c89aa907b 0x281a40bc039102d 0xe45254a078072))) (q (q (w 0x27e601c89f89497 0x2b02524c0391491 0xe433b4ac18072 0x26f601c89bc8cef) (w 0x27ea5bdc03916f5 0xe45b749fb8072 0x2d8e01c8b6296df 0x2e4a553c039154d)) (q (w 0xe40074b938072 0x97e01c825e801f 0x26ca554c0391551 0xe45f149b38072) (w 0x5601c801497c7 0x2f5a00cc0390031 0xe455e4bd78072 0x104601c8410957b)))) (q (q (q (w 0x34ea266c0390999 0xe45854c7d8072 0x2cc601c8b309617 0x33ea65dc0391bc5) (w 0xe44c54cfb8072 0x34ee01c8e849317 0x28ea6dfc0391ce1 0xe45084a3b8072)) (q (w 0x28462508a8a8073 0x378e10c86eb17f5 0x37a146c28d0cd9 0x722713ce211916) (w 0x4441784e7184de 0x225412888ac9d0b 0x3a6e524831684a3 0xa41288433008d))) (q (q (w 0x1c04087fb09ea 0x130c15e4eb18432 0x1d9c3b587910efa 0x1400080df04a2) (w 0x34dc44442bd8ff6 0x227440a82f31c12 0x19b415b86888ed7 0x1bb4239877d8d02)) (q (w 0x326c05e85310d2e 0x1ec43ee8e251d06 0x2d0264dc7fb1e62 0x1ecc64d801f004e) (w 0x3cc4797877b0f0a 0x15cc15e85a70b4a 0x3ac428985770aa2 0x1fec00384f50006))))) (q (q (q (q (w 0x1a1a64dc2190102 0xa845244e098582 0x1cfc0cf8ce7083a 0x1cfc771c7351d63) (w 0x382670487929de7 0x11bc71181e7078e 0xd3c3ee8e210f46 0x169c01487fb174a)) (q (w 0x86404080070b4a 0x13d464d810d0a62 0xb8c3608a029dfb 0x3c9c48a86fb1e0b) (w 0x3c1e3178635112a 0x167c3fd8beb1aa5 0x129c24f810d0a62 0x2040128f071dfa))) (q (q (w 0x1c0678c9b0a22 0x1a0a5f5c4f50432 0xf1c37687930582 0x354e05e87a30d2e) (w 0x3c62618c6d71861 0x354c06f4efd8582 0x79c61887931dfa 0x1ecc3ee8e271c46)) (q (w 0x15cc7978ba50ed2 0x169c2d280250aee 0x2fac28987fb000e 0x86404084f51936) (w 0x15dc3898822804b 0x230c64dc2e30d82 0x22547938915124a 0x13d45f58513004a)))) (q (q (q (w 0x966f18219000e 0x1db458d80b901bd 0x2fae01487fb090e 0x34aa3b5c76b117d) (w 0xbcc36483dd167a 0x1d3c0e4855c9aa7 0x24346298ef50ef6 0x8643fd800709ea)) (q (w 0x1c02384a71e82 0x34c10c80810ff6 0x13d42bb851301b2 0x314e1cc8c48921b) (w 0x2072713c8b31052 0x207277ec193033e 0x3b8a629c8a718a6 0x1cfc77e8ee3957a))) (q (q (w 0x331c7138c531e3b 0x314e727876b0d82 0xd3420e86af15c9 0x226c39f86c907ba) (w 0x223c4418885137e 0x1c48685a718a6 0x33c10c80810b36 0x2c6a486c0250bf6)) (q (w 0x9448684f5021a 0x230c64d8f06804b 0x9444a8f27122a 0x33c10c800709ea) (w 0x864003808115e2 0x13d4557876a804b 0x8640038885004a 0x2042d38de3118e))))))))) (q (q (q (q (q (q (q (q (w 0x30c4704476b8432 0x7bc71187b908de 0x121c3ee88c503ce 0x4342d28ba50a62) (w 0x231c28a85730602 0x156428b88c31bc6 0x204003876b004a 0x243627a82190ff6)) (q (w 0x1ec446281ef0f81 0xc0448685a31d32 0x145428b85590ae6 0x13d446188c70ed6) (w 0x8643fd80070102 0x20723b5c0251bc6 0x1b041798b150e26 0x1c483888f114e))) (q (q (w 0x1f06012876b0432 0x3cc0728f111025 0x23166298ab701de 0x2adc598800d1769) (w 0x2314441889b1022 0x1f0428a8b150ad6 0x2042cd800709ea 0x1f06012876b0432)) (q (w 0xbb4781817d0f45 0x23163fd848082fb 0x24a441180ef1e39 0x14c40be88c51216) (w 0x3c3c3608cc7021a 0x156428b876b0b36 0x15ac58a82190102 0x9427a87c10a2a)))) (q (q (q (w 0x10e40be834e8ed7 0x145c2b9876b112a 0x1c27a87c10a2a 0x9410c80810ff6) (w 0x5f4193800282fb 0x9410c80070102 0x9636087128007 0x86404085a70005)) (q (w 0x1bf425380468007 0x15dc1bd82510a26 0x1c04084f501b2 0x11e00182190ff6) (w 0x5f64838f2b114d 0x1fec00384610101 0x13d410c80030a26 0x2a445cb801a84a3))) (q (q (w 0x20a417986c11bfe 0x1ee2193c813103e 0x72434b82210c02 0xda41bc86f11946) (w 0x3cbc3d8877b1d46 0x3a0c05e85310986 0x1fec00384f51c4a 0x86404085510006)) (q (w 0xaf478d84618ae6 0x13d412885510ae6 0xc10c80070102 0xb8c5014047808e) (w 0x24547828c2284a3 0x13d402388951e4e 0x33c10c8de3000e 0x11c5d98002808f))))) (q (q (q (q (w 0x299c3d185bc857b 0x13d42898029077a 0x86400187fb000e 0x299a2dec2bd008e) (w 0x11c001846103da 0xc78d85bd057a 0x14c2023c003167e 0x1e1c08280491466)) (q (w 0x2e941a784870efe 0x3a8c3fd83010b4a 0x2042ac8517000e 0x11c28a8573162a) (w 0x12610c800309ea 0xc0238efb0a2d 0x33da024c04909ea 0x208c17186c106c6))) (q (q (w 0x225479389151846 0x378c00384f50092 0x12610c8047162a 0x12215ec3bb0f25) (w 0x2043fd80470ee2 0x8645fd82190006 0x11e58787e68007 0x19045e68acf0df9)) (q (w 0xc066548c5c8093 0xc1a7c4f51455 0x144467f800288c3 0x26c0c045bd88c2) (w 0x2940c0409b831e 0x2cdc03582250146 0x92c1a28c510136 0x1e243d08775070a)))) (q (q (q (w 0x14c42618a7b0eca 0x13d400280b90176 0x1a4c2b980810ff6 0x1bcc2f181b90bba) (w 0x1c23085770a22 0x1e4204dc0030432 0x26c06f87670b4a 0x1fec2de86f3188e)) (q (w 0x15dc2b980810aa2 0x118410c80070006 0x89423986888137 0x29633e847c8147) (w 0x9c67685cb1681 0x63e06f8001003e 0x1a5c17783010f25 0x172c2ef86ed0c9e))) (q (q (w 0xc063a98c2685df 0xc27a809b1ddd 0xc5c0da8c4a8137 0x30ba1c2c0ef0732) (w 0x230c1c288230aee 0x864003809b112a 0x2d3469d409b8006 0x1a6c1d18a4b0b7b)) (q (w 0xbcc077831d062e 0x2444453881d0d92 0xa389c84d111e 0x175c2ee476b886e) (w 0x60a177c5cb05de 0x1dc611083f9051e 0xd24651817906a5 0x1bb4379806b0ee2)))))) (q (q (q (q (q (w 0x1e143d885e31682 0x130c24387650f6a 0x87405143498aa2 0x89471186828147) (w 0x291c1b48ca30146 0x1f7417783490bae 0x2ec29884c30f62 0x154400280b9017a)) (q (w 0x1da43c2818e800b 0x1dac28b800502e6 0x2c043fd800709ea 0x20404d84610006) (w 0x86404085a70432 0x26e2bb8a2a800b 0x1600184f5000a 0x15dc1b18af31045))) (q (q (w 0x312c6178c23036a 0x8640038005112a 0x2662002c6eb0006 0x6e464040a3878e) (w 0x79c26184370146 0x41c71087a30a62 0x1458087fb09ea 0x86404085510006)) (q (w 0x5ce3a781728177 0x2043fd84f50aba 0x10fc23080bb0432 0x1fec0b9418f8006) (w 0x118405d82190102 0x28a0b9c003087e 0x14c419884c3079a 0x6e40b9810f03da)))) (q (q (q (w 0x2c043fd84f5031e 0x11842a88003000a 0x28da0b9c2190102 0x1458087fb0146) (w 0x322c0f385a50006 0x157432786931c4a 0x1fec00385e30bc2 0x2ec10c80810aa2)) (q (w 0x13d40b9851708c2 0x1d9a0c7c003000a 0x35a406f853116ee 0x5cc28b818f004e) (w 0x13d423085510176 0x8643fd80070102 0x26c00180051602 0x3a4a002c00309ea))) (q (q (w 0x15dc55786fb019e 0x312c0da83851046 0x18bc31a88951186 0x86400384f5000a) (w 0x1a4c551409b8006 0x26c59f80048177 0x243c792888e800b 0x22c45c089208137)) (q (w 0x22620b9cf2507aa 0xe1c39f817308e2 0x3a7444e415b82b6 0x6d40ad8885118e) (w 0x1ed43a7855d19ea 0x166c3fd85a50b3e 0x1af465e825e82b7 0xafc45e41738736))))) (q (q (q (q (w 0x7a60f48898831f 0x23245bc8b6f17c1 0xafe41c88c7113a 0x33c06980d902b5) (w 0x2d6c76d85750a2e 0x13d40c781e9057e 0x14230856b0b36 0x20400380030ba6)) (q (w 0x86404085a70432 0x7a625f851682b7 0x1694298873708b2 0x13d47848b8b021a) (w 0x56c04085d30ff6 0x11842b5818f0006 0xafe10c8007000a 0x12fc40883a11aed))) (q (q (w 0x32d457185a5019e 0xafc44c8b79145e 0x174c04087fb033e 0x11842b5818f0006) (w 0xafe10c8007000a 0x33d448b8ced153d 0x1fec27a85cb1966 0x1e6446442ef8006)) (q (w 0x63c15f8885118e 0x15ac002859b000e 0x11842a8815b05de 0x2042d382190102) (w 0x39a432c415b8432 0xafe0b587110972 0xc6c69d8b4d13f5 0xbcc36486e114b6)))) (q (q (q (w 0x1af4453884d1222 0xd2608887e085df 0x282c23e821f1d1d 0x32d425f892b18d6) (w 0x154400187fb0a22 0x86404085a5000a 0xe1439b8516870b 0x118400185d309ea)) (q (w 0x4543134385800a 0x20743f581890592 0xbcc4dc80e501e6 0xe1e453891105de) (w 0x22ac2e58a310bb9 0xe4c31f8ba10d8a 0x1cec370896f0e12 0xfb42e9859b1166))) (q (q (w 0x273a238c6bd0ad6 0x6b40d7831d0246 0x1af439d8973099a 0x1b7425f455d85e6) (w 0x3bbc3fd84f5019e 0xbcc3dd855d1e02 0xe1435e838708e2 0x15ac0ad800309ea)) (q (w 0x864040859b08c2 0x19745058d8a870b 0x32d425f8ae2870f 0x37841c3892b145e) (w 0x220c44d86c90b4a 0x1c1c2888f1132 0xc2e9859b0ff6 0x11842a8815b000a))))))) (q (q (q (q (q (q (w 0x4ca1c2c2190102 0x55c1fc4387909e 0x2042d3838482af 0x2ec48b43858432) (w 0xc3fd84f51256 0x15441c2815b000a 0xafa05dc2190102 0xafe1d386e10d7a)) (q (w 0x15d478a87170a2d 0x299c05d87a303da 0x1fec27a85a5077a 0x11842a8838502b6) (w 0x242a05dc2190102 0x216c39e825f033e 0xc2e9892916ae 0x249410c8007112a))) (q (q (w 0x2042d380050176 0x2af477940038432 0x37ca002c82d10ea 0x2066ee800785ca) (w 0x21d40cf8a810009 0xf6205dc00309ea 0x107420f815b872e 0x29241ec841884bf)) (q (w 0x97e12f82cf05aa 0x107420f839d07b1 0x11862278a8e870b 0xa1436b84a710a5) (w 0xd8c56086f90dfa 0x107c16a83d888e3 0x166c05d45d78832 0x193e032847a8177)))) (q (q (q (w 0x1a5c3dc81f50c15 0x1a1c34186ef08de 0x1cd420d865d0562 0x1e4c12e83630eaa) (w 0x37b43aa8e6f06da 0x2cc443482e5000e 0x203c0c988750e7e 0x2ec43380db01aa)) (q (w 0x21fc28a85130052 0xc27a882d1102 0x2ee3fd834f0b36 0x6c40d68dad10a1) (w 0x1cfc0cf8ee28dbb 0x144c21888a08df7 0x1b046a08b2d06c6 0x13d4483890f03a6))) (q (q (w 0x166c06786dd0df6 0x1c5e06d8efc8df7 0x3a244084765937e 0x220c2d2896308e2) (w 0x1be4368855b069a 0x1cfc2eb836314a2 0x166c44c8831111e 0x257445344718ff6)) (q (w 0x144a3b5c3dd0ed3 0x167c2d284f50906 0x1bec3b284710ff6 0x2282238c0bb069e) (w 0x1b046a08b2d06c6 0x155c44d448383a6 0x246c28984310906 0x13d40678471125a))))) (q (q (q (q (w 0x2ee05d87fb069e 0x3400981af008d 0xf9a023c0170362 0x2c6c46040bb8176) (w 0x22fc435862308e3 0x221445a85568df7 0x13d428984310906 0x21ac46388bf019e)) (q (w 0xf9c1a780bb0006 0x26ac17a898a8177 0xe6c65e83170636 0x262c20e47718d7a) (w 0xe7c1c7877587b2 0x8f23c3c73d0bae 0x72c4ed86750c1e 0x1964397825505aa))) (q (q (w 0x4ac2cc849316ea 0x3bc2eb84b5033e 0x25c43b88cbd1886 0x1cf437086bd0736) (w 0x20c44df87868257 0x1dc60cf87868c1f 0x1e261d0858f12d1 0x3ac443380db101e)) (q (w 0xf6439a8515019e 0x21dc43a86b910ae 0x1cf400184f5105a 0x262c1ec84168f43) (w 0x4ac69e8cbd10ae 0x4ae39e86bd0736 0x214400d86b90f11 0x5c0068013109a)))) (q (q (q (w 0x183c3b280db0f0e 0xd3c3d0812b0a2a 0x2ec2cd84f50a1a 0x59c1ad898a8257) (w 0xe842c789e50832 0x33c63180db1052 0x24440cf8b7910ca 0x34f4372897a8ecb)) (q (w 0xb3c3fe898b1366 0x1e2635e839b1dfe 0x107c20c83d71315 0x2dec4c58bbc8f43) (w 0x14521c7c7a1071e 0x13d409588810eca 0x3122095c0bb0006 0x2e823ddc6bd16de))) (q (q (w 0x23023e0c6a905ea 0xe4c5d086c51bf2 0x166c08687c10636 0x20e43dd889d0d7a) (w 0x1af43e0831a9047 0x33c411484f8f76 0x20ee370883a9047 0x2e8408686c508e1)) (q (w 0x37ec3994471913a 0xe541d484710d92 0x205470389c51076 0x33c411888501b6) (w 0x11c6370859b09ea 0x13440918da30ce9 0x11c41f348238b8e 0x4ac05d8b791192)))))) (q (q (q (q (q (w 0x4ae34c89888177 0x1e4a040c4f50101 0x3762238cc571a72 0x20c01f48a198b6) (w 0x100414483fa807f 0xdd437e447188e2 0x231644188b1116b 0x120e45884831151)) (q (w 0x120a486c68f0611 0x33c00188690092 0x13d4289843107ce 0x1db43d180de8907) (w 0x1db624383bd1766 0x13c3a983bb0661 0x37e06f8e250ece 0x175430087950f6d))) (q (q (w 0x1e8c71086970776 0x35a429880df017a 0x3afc50c8e3906f6 0x37e2d2876d0ab6) (w 0x227c05d8c570906 0x13d4289802905fe 0x3b74298455b87ce 0xef40868a670f46)) (q (w 0x16942cf85d5890e 0x2ec2ad88b10edb 0x13d42898029113e 0x1a3c551455b87ce) (w 0x10cc289497b9dd6 0x35e22adc55b09ea 0x155c44149898c46 0x26ae2898515113e)))) (q (q (q (w 0x39ba4f2c4f50ab6 0xdd46f683090bb6 0x35400382e5116a 0x37c27a85130a2a) (w 0xa444f800313ca 0x315c27a85150a26 0x25ec46240df8176 0x156c28980df094e)) (q (w 0xfe206fc4f50176 0x23161848e6f04ce 0x1e4a300c60103f5 0x22624bdc36506e2) (w 0x156c06f88b1116e 0x2ec45c940df8176 0x21dc6d78b4b03b2 0xc41688810092))) (q (q (w 0x37c17983e7019e 0xf9c06780488ab7 0xce419f89bc93cb 0x244c6c982070f9a) (w 0x34c1938beb032a 0x1ed409b874f016e 0x246c48386c90b4a 0x156c6dc89e50dba)) (q (w 0x30fc067832307da 0xf9c27a85130052 0x37c17982ff0176 0x167c27a85130866) (w 0x176c48686f8864f 0x28ba2adc8b506ea 0x219a2adc55b0ba6 0x144c1938c3f0aae))))) (q (q (q (q (w 0x176e00183e709ea 0x2fac29887f11125 0x4dc3a780d30172 0x224401484f50f6a) (w 0x16942cf87f18866 0x144c193855b187e 0x176c05d83e709ea 0x144c61f855701be)) (q (w 0x144a193c4f507ce 0xc9c27a85d30e6e 0x246468a8db88aaf 0xc9c43f80df0aae) (w 0xad428a40df8006 0xc9c47080df1132 0x116429840df89ea 0xc9e1d38d40856b))) (q (q (w 0x155e0d881ad0639 0x2ec27a876d1461 0x174c21e843f0ff6 0xc7221ec4f50a26) (w 0x156e0e986bd0f82 0x229c454873b1a2a 0xfb400188b310d2 0x1a1c16286508bb7)) (q (w 0x1b146f0865d0d02 0x115c3a788790fa6 0x258c375846f08b2 0x34c21980030ff6) (w 0x1b8439d89d5101e 0x166c001888110ea 0x1c1c2fb47d38052 0x74c6a0855b165a)))) (q (q (q (w 0x17ac40f48938d7a 0x241c39d89d5109e 0x155c1f686e11126 0x3acc18e484f8d7a) (w 0x1f4c427891b03a6 0x10c406786bd0b36 0x10f42ed85150a26 0x37c05d859b09ea)) (q (w 0x1b8436485bc887b 0x1cec69984cc8b7b 0x13d4416888110ea 0x133617986bd0006) (w 0xbbc2ab873b0f75 0xbbe68a83230d7a 0x13d46dc8a2b1235 0x10f426682ef1a2a))) (q (q (w 0x196206fc0df0b36 0x5ac38880890116 0x13d406f89aa887b 0x176e6a287f4899b) (w 0xad23e9c65d0e69 0x10cc3b642b5821e 0x14542898029113e 0x2ee26684f50176)) (q (w 0x167c51785d30fe1 0x1fec00188670b4a 0x144c1f380df0176 0x2eac3f740bb89ea) (w 0x37e0c28195033a 0xf9c2898c1b0175 0x16f44fd40bb89ea 0xfe43798682899b)))))))) (q (q (q (q (q (q (w 0x266462682930b7b 0xafe19382be8fe3 0x31f2002c00510d5 0x3bc4cf83990e7e) (w 0x213e698886a864f 0xfec15c83790f25 0x200a449c573174a 0x6441de89ab9756)) (q (w 0x224a4f2c185138a 0x120428b48938316 0x1db43d1853101b2 0x287c64a476d877a) (w 0x280e6a083171152 0x2cc35582a90e71 0x28ec16886711566 0x280c1c883a31496))) (q (q (w 0x13a423787f70252 0x654077883509c2 0x280a505c6c5089e 0x22a2501cd411462) (w 0x1d6433686231dd2 0xe8c5258a3b050a 0x20d45058a030722 0x2c6c455844f01de)) (q (w 0x21a427a81010a62 0x2e6c4544a038006 0x1cc3fb87e70c3e 0x280c099807900f6) (w 0x3bc0ca8327113a 0x280e00188691026 0x2a8c1758ed10fe1 0x16942a883bd14ce)))) (q (q (q (w 0x654002810d0ae6 0x166c001880f01de 0xda41fd40058aee 0x20543f783bd1126) (w 0x6140cf8195033a 0x6d457747f18aee 0x350418b88bf1127 0x1bec2e48c209417)) (q (w 0x293451d87591566 0x3bc50583910746 0x1bee298844f1072 0x262636081d31311) (w 0x1bec505c431143a 0xc27a8b1b1182 0x1bee2b58577064e 0x388c0fd8c4d0b79))) (q (q (w 0x3cbc3c2800308ae 0x299c6e5804f0176 0x43437d81fb877a 0x1f7450187f1000a) (w 0x16942bb8573174a 0x227c0d3859b0ad6 0x1cfc12f45bd8176 0x1bec0fd88148df7)) (q (w 0x143f885bd101a 0x2e943ee8a03021a 0x15ac2cd85770ae6 0x69c2d2889f0176) (w 0x5414e8d80800b 0x35fc10084af047a 0x28c40da89c28b7b 0x21a42ad831d1152))))) (q (q (q (q (w 0x1b1445587c10006 0x1af44b783931742 0x1cec2cd80bb0ad6 0x171c03985bc8ab7) (w 0xc4c09687e70282 0x1a9c2ad80e501e6 0x1c241c989fb1742 0x3c7c39d896f0292)) (q (w 0x22c467286e10d7a 0x166c0018869106a 0x140d380bb0ad6 0xd8c498880e8283) (w 0x1af439d896f1362 0xc43f884f0dc2 0x1fba2adc0bb0ad6 0x1e622dec8151a8a))) (q (q (w 0x67c3ccc8c71bf2 0x6742de85750eda 0x13d40c2819f032a 0x2ec2a8856b0b36) (w 0x231a2dec89f021a 0xafe0778327057e 0xafc41389711029 0x13c5458e24857f)) (q (w 0x299c3d185170a62 0x128425282bf077a 0x227c2b584f51256 0x218437d42bf821a) (w 0x15d43b6879912e2 0x4342ad85bd057e 0x16940d380050282 0x15ac2cd84f5113e)))) (q (q (q (w 0x2d8a002c0bb0aa2 0x21340e581d11d0a 0x28e41d284cc8283 0x1c4c2bb890f0d7a) (w 0xc43a884d0282 0xbcc19180bb0b36 0x217c76c42bf800a 0x3b341068878864f)) (q (w 0x34dc43b8bcb1496 0x2d8c4de8bb10672 0x203c0778195064e 0x1b241798003105a) (w 0x156e4de8cea899b 0x1b2417983a3149a 0x8143ed45bd9072 0x2d8c4de80c70672))) (q (q (w 0x5ac0b3831704f6 0x1c4e49b86c905e6 0xf8c4de8a4b0995 0x20e42de87128997) (w 0x24dc22b87e88b7b 0x7fc10385311496 0x24d419c81010222 0x3bc36482f30996)) (q (w 0x10dc1b18cfe8e27 0x1c4c0d686dd062e 0x13d407781951b26 0x1c4e70183168dbb) (w 0xce409289bd0396 0x49636482f3139e 0x1db60f282071c55 0x20346dc881f024a)))))) (q (q (w 0x1f0610289ce8f33 0x39407981210036 0x1c4a3ccc2f30f32 0x6c389c1cb00f2) (w 0x273c19c8111137a 0x1db440686c905e6 0x1db66dc8d93103e 0x6c3f4c1150f81)) (q (w 0x1e643b680e501e6 0x15ac2bb84cd0dba 0xafc00282f30176 0xc2ae887e899b) (w 0xedb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5839167529),(2,5172465113814018231028950464372788),(3,391858251249393671),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1031430429688086685),(22,792726454290980997),(28,77076031587433920668647574),(30,562985691710398505),(31,59243416400319521383055493),(35,140200685887542),(36,815232904803950684),(42,69823350833181),(43,13825794191),(44,126457663250575),(64,123615875171906914477318165),(72,544759511306622050728527675525),(77,8265010621122144026676),(81,2150158270771006118244576951386156),(82,61027459145736),(83,391858252256043027),(93,4649056940368285327445),(96,3210102791484643377171),(111,1013398431206981660),(116,53198971810212906476675122),(127,954862087519248519),(146,631404735070273863773517521044),(149,135802303979668),(154,122106193754026809466961970),(155,5839142919),(157,495452588557656105),(158,42207248647614553676782130088520089747),(159,9224371956933029240979),(160,9408848384525864345765),(171,418870503634501661),(173,9408708777335999340706),(176,2251609940426824538008949281472556),(185,77380587534764394274947232),(190,8264988121267560022070),(193,17614096576439003012277370320161398790),(199,8265132206217455206452),(209,1182075622925584638699248678375628351238979588),(210,15034122327),(211,15033098325),(212,1153027620231053457),(213,172881056431560996360063363657586268348422),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(239,810742502202318980),(240,1026915284316102788),(241,1026919682631049348),(244,2150165700527083429826656962060294),(252,262460819745340580137078677510),(253,4081207894415369792678824312980399497478070294),(254,10847144912193109417990),(261,8781695141208258961583),(265,549493036447842323),(266,1035923583082487942),(267,1035927981531652230),(276,486445391383273513),(279,58337681405923517195878537),(291,33247747683392912806502438),(295,1148557009173881015),(296,1098977824813326387),(297,307041168638452088749129302044),(300,15053110685878018875453),(302,105009199374389),(303,77380661164108104280064160),(304,427877702889340951),(305,102266259734690),(325,382836208453361669),(326,13503584176538181550129),(328,1010191111985696372254583668802),(330,30239925592079),(338,5172633490890096238072543470485671),(343,1008923427472842921),(346,47834259185671),(348,4362461201),(350,122105418783589787358388268),(351,5172569100777318202972041990807604),(366,563006585048571945),(368,52231164887063),(375,5172640913693189672689352888213589),(376,1008906931979567236),(382,9371810785588281720979),(384,262462633392378466706752110620),(386,76167787439489185514700852),(395,103366241058964),(400,77380587377131808972079252),(403,544748932320315260028465684628),(411,104465886920854),(415,99517413433477),(420,9297983254903544381564),(421,68726725247027),(422,9445881521098123124919),(423,55531511930965),(424,28413151353713248478396437),(427,9298023808193998979227),(431,9445881518899099820187),(450,77380661164105355031216285),(451,720658413684129860),(452,307041168527758110209454997532),(455,77380587377132908953485472),(469,74357129229051205103435926),(470,135802303979684),(471,67627347927078),(472,1135011022027219100),(476,14905541226988472623148),(490,7121258459652959666300),(492,1148524020670759074),(499,50583374045204),(513,69823350931504),(516,463926292795285545),(518,1008906931979468932),(520,9408978994412750389408),(531,213861857525859),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,15436906723),(542,42041906573282533458586650241534165137),(544,11953940565911115702276),(548,125358554316997),(549,116561924366468),(550,9408915964908889538722),(560,109411541114962),(561,12027736550504854511622),(565,117661570228358),(566,824241203704553566),(568,122106119944528116431945760),(575,1567320846287626268),(576,262470492369558261266127536146),(577,623976792602908479396260782134),(579,15053020595190753755202),(581,923326993851793540),(583,761196308493156485),(584,932334193106534532),(586,463918594737496105),(587,986377388634980484),(588,100616454529047),(589,119860593524899),(607,262471398990104467994314973190),(611,8523538511),(613,631407152995754114171500994708),(614,5172462621311172747079102094811188),(639,14647120165776485146642),(644,8523669571),(645,981902380739747986),(653,55531914371117),(655,9445881521099197178046),(666,69827377856572),(671,1108003718115508390),(672,454899300049502253),(683,134152566628500),(684,52232909922324),(685,631423775725760307822977163426),(686,77078356066365883635130549),(688,1008928926910300366),(734,347124571923917102584775182574192570138652),(735,42373828161867756138708394333491093526),(738,51682885509175),(742,16913375373),(744,139654017433774),(746,17614096576440816659306251890475851780),(747,77380661164111952570761376),(749,6641476420619599249440),(754,572017632124526614),(757,103908211351581),(761,1062977070777794724),(764,172881056005563541084963187352185109266436),(766,2150170653798582344836374688079878),(768,88859700516782703827542022),(769,69825297096763),(775,77078355922227602391564340),(776,7010586989212193316934),(781,1071984270166769830),(783,125906229469331),(787,77075773310486788989911072),(790,119989097627488584571437060),(795,56630687752199),(796,4989943235027129909632001013784612),(797,2398355985748178935849),(798,463906499438485545),(806,68726255394893),(807,43985162870791),(808,13429788191944442740780),(812,130307430383788),(813,138554371571884),(820,314470321470438058718614994988),(822,13503584176538181550126),(826,131407076245678),(827,105015844151461),(834,2515281262251981745013338680082460),(878,5172571577263889109148878362042453),(879,15906668685),(884,1148555905367113890),(893,77077322904560024413290656),(903,1153060608667254972),(905,6678500570338266611845),(907,869283244473229333),(908,8275537585286510760625446454632470),(914,454910295165706260),(922,1153061708313116862),(923,1135032458745126981),(932,1751936540138848260),(933,103907406004244),(934,1769950938648330244),(935,1787965337157812228),(936,1098994319703179412),(937,1751958533056086060),(938,1823994134176776196),(939,1842008532686258180),(940,9408884439712303276198),(943,9335097462319832662180),(944,38386826159930250604445725),(945,1148524020133937302),(946,628950011636268195007905136661),(948,1008906377928097845),(949,77077286011077369048580149),(950,42373706457516890189765459715344228437),(951,9408979015306290380975),(952,9408979012005607579810),(953,37480611545690227161301020),(954,633902376256396109910159671456),(956,3219749),(957,3252517),(958,110621361560689984511000617),(960,3350821),(962,3252519),(963,9408978994411810865312),(964,633901772974109453458177540256),(965,1769972931565568044),(966,1148557008100139191),(967,1783483730447679532),(968,14352044320389790793794),(969,1819512527466643500),(970,1842030525603495980),(971,14499618272979467206722),(973,262474119626695511910847709250),(974,631423777755100324211444867222),(975,35738154827823),(976,77378373745326065670439072),(977,47832917008403),(978,98417364082708),(980,3252549),(984,14942340130748496445506),(985,218259904036963),(986,14610298737421724516418),(987,224307217989731),(988,222108194734179),(989,77380661434325182239228052),(990,15053110685878018850874),(992,9408663734191557623943),(993,3318109),(995,47832447229990),(996,59378997141545),(997,756685010740740136),(998,1026900988382969956),(999,954843394345042004),(1001,1153061707239112815),(1002,307042076661112988414421516332),(1005,864771401797632064),(1008,1134987379439861884),(1009,1143994578694602878),(1010,963850593599782998),(1011,819735405523927094),(1012,1148518522240180359),(1013,123155101302916),(1014,810728206269186100),(1017,657604719426961424),(1021,67),(1022,1153060604975915181),(1026,50583239294981),(1029,1153027620096835729),(1035,1040435979809554582),(1041,348488858977506933644939542348228105339029),(1042,55531042136100),(1045,77380586962747861326274601),(1047,9076798001593164652694),(1049,15034138709),(1051,9445881522749001416767),(1053,633902378470158529938125463700),(1054,5192928284428129117191315299475606),(1056,9335115478367811158180),(1057,1103508914581086358),(1059,9335097462319832539309),(1061,1328598175166021636),(1065,2535571103424878000936832075251758),(1067,1148557008569901229),(1068,99515802632276),(1070,119989023840511190087385094),(1073,9335178524913699397813),(1079,486444288650321940),(1086,6375989296),(1092,864791743903596608),(1097,90718098726980),(1099,262473515126851682402793218114),(1103,1491011),(1104,88859848212345678522023959),(1111,75319768064038),(1114,563009333223759925),(1115,47833118335029),(1122,16616688747296235092697038377055305734),(1126,486444289657053225),(1128,454900949786730532),(1130,454900949786730537),(1132,2150098844208105591415719610859524),(1133,2150098844208105591415721020260358),(1134,454889953395015685),(1135,1026915284316102793),(1137,73752887527039391577047177),(1139,887309742778802308),(1145,292768063861006357),(1152,9408979023552627589310),(1158,67623992074276),(1163,454917444139106381),(1167,441403896880578610),(1171,572025877991931983),(1173,307041169708493860410606764060),(1175,35738154885152),(1176,35738154885149),(1177,56631157776466),(1178,1107989974220185750),(1179,846776247090651269),(1180,69827377741886),(1181,69827377741879),(1182,51682885672982),(1183,6383316631413488566420),(1184,563009333223923780),(1185,69825297276990),(1186,3394583752918373408805),(1187,463909248217432086),(1188,56631157776406),(1189,292763116058705949),(1190,74357719601440899416244374),(1191,69827176489022),(1192,633902378359559148983006216366),(1193,1153061708313116883),(1194,66498963579883003948712076),(1195,67624126308374),(1196,51682885394454),(1197,34088551882774),(1198,47832917008437),(1199,9445881522748330311893),(1200,69827377725500),(1201,47834460635191),(1202,9445872512251077689564),(1203,60480052568134),(1204,9408979022452780179644),(1205,14295564328),(1206,11274977320),(1207,9408979022453115945148),(1208,1148557007965921461),(1209,9408979012007419617453),(1210,4501446951832683716645),(1211,69827377872990),(1212,30240126828564),(1213,14905446628856040955950),(1214,1107986125593690175),(1215,69827377872958),(1216,9445881522748867313852),(1217,35736879677448),(1218,572024229194113079),(1219,81919253839900),(1220,1040457421158785193),(1221,869296994543542434),(1222,7822288786995836600404),(1223,103912372183072),(1224,9335178535356911689821),(1225,1652879341253935148),(1226,139104663273524),(1227,5192923329947298464132500059840606),(1228,262470492037476332793191841836),(1229,118210252169382),(1230,1098981675319402643),(1231,990898033041580186),(1232,9445872513898734166197),(1233,1148522370866495638),(1234,855784545856962695),(1235,47834460618772),(1236,720662262109593736),(1237,1008885485730775072),(1238,26391030841361),(1239,55529901023268),(1241,633901773675207329297907171490),(1242,139654017376430),(1243,8781695141206178586793),(1244,139100503318685),(1245,855784546259771542),(1246,1148522920622260386),(1247,98966851551284),(1248,116559037759552),(1249,56631627382820),(1250,10805813312),(1251,127554691555464),(1252,1153060607593250925),(1253,69825297342526),(1254,116010759012502),(1255,1148518522240155798),(1256,46733808001044),(1257,69825901346878),(1258,9445872513899069612189),(1259,1153060608667254963),(1260,69825901404230),(1261,8560158544446727987336),(1262,572008835561537558),(1263,968374537145335958),(1264,14429905059),(1265,1143997327339405366),(1266,123156108124215),(1267,20272877118753166036968185995280793650),(1268,35738154885168),(1269,571992890495352870),(1270,869298093920936096),(1271,45633759518740),(1272,69823350833184),(1273,9445881522749001547998),(1274,262468981064678267941168398340),(1275,463926290647785513),(1276,76171329691790631067287748),(1277,1139514621721690274),(1278,32989040255012),(1279,68726255222820),(1280,9335097462319832735908),(1282,34088551882790),(1283,1139514621251829917),(1284,486444290798026772),(1285,69822550447713586298527808),(1286,75566866777478066511241399),(1287,454892702644117542),(1288,418877101106700293),(1289,69827377856604),(1290,571992890495377446),(1291,76473634987712128990462130),(1292,68725584339004),(1293,454917442998018089),(1294,1026926273861558336),(1295,1026920778988101686),(1296,119861063303372),(1297,35738288988192),(1298,562985691106377760),(1299,68727664549933),(1300,4686036011750017957937),(1301,55531511914578),(1302,414377898519330836),(1303,1026919676791791668),(1304,1026920776303419446),(1305,1182075623922992485177106525844959055028043804),(1306,97311141642272),(1308,1098981675453816996),(1309,1040433780048076967),(1310,58337607564899076342235246),(1311,62871263824369476659413128),(1312,9003042535651304448173),(1313,495452588020785190),(1314,563009333223923732),(1315,563009333827764284),(1316,869298644079460514),(1317,851279847053607069),(1319,68725651431484),(1320,563000536661000252),(1321,55531042111558),(1322,9261364506677514371220),(1323,454899300049428518),(1324,382843355278901268),(1325,1098977826827509908),(1326,66497856775238581375606917),(1327,9335097462319832473764),(1328,69825297104947),(1329,4827785482278566801817604606115927),(1330,418870503634346005),(1331,47833118335014),(1332,9445881522749001547966),(1333,30240126844950),(1334,8560320698775009263749),(1335,47833453846550),(1336,68727664844892),(1337,62870636653085369849487502),(1338,562996686692458525),(1339,75566940623001156706558099),(1340,7674566190327676371077),(1342,562996686222671901),(1343,35737819324454),(1345,8412580039323250475072),(1346,119861197521100),(1347,68727664451629),(1348,1139540463197888669),(1350,53199193175658590463164552),(1353,269902968825080357342314709038),(1354,9003056068993060806820),(1355,9003056068993060470893),(1356,69827176415297),(1357,69827176357953),(1358,572025877857533981),(1360,59380406312996),(1361,47833118335026),(1362,495452589698629654),(1363,77378373754332164943773841),(1364,77380661164111952100982929),(1365,8560329705973257527462),(1366,69827176489054),(1367,562996688168656916),(1368,139650863194285),(1369,631419243840446821342454792354),(1370,77380070868302693309612176),(1372,69825900970001),(1373,55531041751060),(1375,869298644079460476),(1376,869298643609600157),(1377,9003074083391569952837),(1378,98965710839860),(1379,8412580035474758303764),(1380,60480052568102),(1381,1153061705090981983),(1382,1107994922022486151),(1384,77380587354613805667205188),(1385,66497856833789775383339156),(1386,463918595072901142),(1387,1031427681311695017),(1388,130306356584580),(1389,69827377684535),(1390,69825901150270),(1391,414377900465856583),(1392,8412525992279229759508),(1393,8412525993378942713876),(1394,74357424264358147099336872),(1395,68727664844860),(1396,9076870067985173766183),(1397,9076838540034976899143),(1398,4990047236500344315675665480597638),(1399,68726255288356),(1401,103366241058973),(1402,15089914069593136472110),(1403,4563542024),(1404,4563738641),(1405,9445602264932722991264),(1406,77380587633871627382128813),(1407,1040435979809603759),(1408,68726255427661),(1409,56631627538470),(1410,56630687612950),(1411,1044934630695026821),(1412,609133602644441497256705409062),(1413,9335065917328345809041),(1414,69827377684542),(1415,1148524020133937318),(1416,1139514621720789020),(1417,103366240018453),(1418,562997787881611284),(1419,125355601207437),(1420,1108020211259728038),(1421,56630687973398),(1422,9076843046387410083975),(1423,69827377815646),(1424,9076870067985376133286),(1425,74357719605941751271194790),(1426,69824827531286),(1427,77380661366797577248817318),(1428,124807187701924),(1429,77380661335254237378371750),(1430,124806717800596),(1431,77380661420849018577494191),(1432,9408852893623184015517),(1433,1067447680156934276),(1434,73752924623199418436657316),(1435,43985028849681),(1436,1153027620096704575),(1437,7248150545),(1438,77380329122715877623849120),(1439,7181180969),(1440,88859811120683203371794438),(1441,1040432131183132807),(1442,9372080997165997981781),(1443,60480052453414),(1444,628947897897755379059177734292),(1445,1031423832416747653),(1446,1108016912255041711),(1447,9445881522744773197999),(1448,1107986125795221654),(1449,1040435979809628310),(1450,411041433000469680566739591250),(1452,100616455241791),(1454,69826236964912),(1455,1035933473250533440),(1456,9445602261084432236694),(1457,9408663735841026490518),(1458,56631627399206),(1459,9335151509363249086587),(1460,69827377684545),(1461,9445872497403912102053),(1462,1148524020133961878),(1463,77380661434328480908484770),(1464,954842291477291049),(1465,6494006103054195196039),(1468,141304223744064),(1469,1139516821281816738),(1470,562996688168853533),(1471,77380587633871626778149068),(1473,292763115857453076),(1474,9445881521099733975103),(1475,1135007169977704471),(1476,9261364533069014925476),(1478,69824827285557),(1479,32989040254996),(1480,1031423831812767891),(1481,9408663734191759048854),(1482,69823350931488),(1484,557131355027695575304137318501),(1485,68726255263761),(1486,69823350874141),(1487,1035926876180766772),(1488,633902378470275642222282490038),(1489,14647138180723541983236),(1490,14942340133497879494722),(1491,1144039658134085701),(1492,139650191073343),(1493,35738288914449),(1494,959366238378991749),(1495,1139511323186765957),(1497,68723839262749),(1498,824257697989820468),(1499,35737819324445),(1500,9076870068535266394247),(1501,454896551270432809),(1503,9003002017000365129797),(1504,563005483121025065),(1505,98410451886102),(1506,103908211294240),(1507,7047444454062500708488),(1508,1098981675319574661),(1509,564567155771003225575670390932),(1510,563009333827960868),(1511,90716488089668),(1512,6936790978778857381956),(1513,130307430383781),(1514,130307430523045),(1515,7859128224801036189853),(1516,9076766473646993752159),(1517,382843355748802580),(1518,2150190453584585897409895756611588),(1519,9445881522749001416894),(1521,869296994543485073),(1522,869298093987987519),(1523,7248388144),(1524,4685896383670841393178),(1526,9445881521099733065823),(1527,9445872510600199241851),(1528,35738154770464),(1529,876592),(1530,1153045212618539184),(1531,490942942623146004),(1532,50583642480660),(1534,68726255132717),(1535,130307430523052),(1536,45633893752854),(1537,9445872510600199241915),(1538,1026918033095172228),(1539,887303695062114436),(1540,35737819283488),(1541,463924642386993193),(1542,77380587633871627382005948),(1543,981897982156210240),(1544,62870636594536924620849285),(1545,69822679752751),(1546,247725470047715335),(1547,9408979023552426025150),(1548,121501739794452),(1550,8523595835),(1551,544759510679549847462585974924),(1552,68726255534148),(1554,69827377799228),(1556,309517654212963832241597022236),(1557,144294678971646624732480153884450944811036),(1558,564567156693471044646867304605),(1560,563003834994483255),(1561,292764215503224854),(1562,68725651243067),(1563,68725651234845),(1564,9408965508355497582782),(1565,56631425884201),(1566,69827176046639),(1568,9408695262138332397718),(1569,9408979022453853921468),(1570,3394583749619435749396),(1572,1098981675453816980),(1573,7181475876),(1574,30239858483222),(1575,247725470584791078),(1578,563005484933226573),(1580,563009333827960900),(1581,56631425687559),(1583,59380540940324),(1584,56631426277455),(1586,1139516820879220884),(1587,59380540940356),(1588,1139516820879220900),(1589,55531578957860),(1590,9445872501803636400285),(1591,8523702366),(1592,69825297080375),(1593,69825297129531),(1594,135252682399907),(1595,68726724984891),(1596,134702322122836),(1597,56631627014151),(1598,77378373745324965554774164),(1599,9445872513900345000045),(1601,5172633490890096238072543470608551),(1602,108312969494662),(1603,68723839295520),(1604,4501446957881608257557),(1605,22542538678277),(1606,963883583311110295),(1607,631425591586592153365460287678),(1608,968378385771700374),(1609,9261089781600605954142),(1611,7181475908),(1612,69826370846779),(1614,68725181653069),(1615,454893802491289620),(1616,7248404551),(1617,14905446628855839596585),(1618,981902380337037398),(1619,91811972677640),(1621,103908211408937),(1622,959372835784401053),(1623,463901000940683272),(1624,34088820334614),(1626,47833319546887),(1627,110621361560689984376537134),(1628,77078245480477032680317118),(1629,633901773896676362166604251298),(1630,134153036538019),(1631,1130537659036631188),(1632,9445602263833278390417),(1633,4501446951832817950743),(1634,463904850171043881),(1636,88255311515560969450618884),(1637,77380661420849021262217422),(1638,66498484090639526938181777),(1639,562985691710226461),(1640,9334921796642577686697),(1641,139654017458350),(1642,9334903781686459678748),(1643,1153060607592603709),(1644,463926291318824992),(1645,130307430326404),(1646,463904850171019311),(1647,463906499438460975),(1648,463901001544548359),(1649,56631426162767),(1651,633902377437019264621860896916),(1652,68723436593188),(1654,454917444138770437),(1655,68726255484964),(1656,563017030878896181),(1657,981902380739747991),(1658,463926292795170823),(1659,1098981675319574685),(1660,76472859994752709356159124),(1661,77380661434355418943291554),(1662,5192923322692747399739050514710672),(1663,68726255288380),(1664,68726255427644),(1665,55531042029576),(1666,563005483322449973),(1667,130298906689604),(1668,9408979023553499766974),(1669,6913015887),(1670,51682885673015),(1671,1031427680909017236),(1672,463926291520200745),(1673,83019436843093),(1674,81919790997589),(1675,21103644601263457986108502108830941228),(1676,959370086871089300),(1677,103912372674652),(1678,846776242526715989),(1679,5903633690265909854276),(1680,9003074085041173471396),(1681,720658413684662405),(1682,720662262109577349),(1683,74355948493304299130757207),(1684,131407076384942),(1685,74357424264358147099312296),(1686,69825297277007),(1687,55531914567716),(1690,5192923329947630627136762545610900),(1693,631424986976139917556459077794),(1694,1031430430090764457),(1695,549493036112338997),(1696,1031427680908943508),(1697,69823350833169),(1699,463901000940527624),(1700,9445881514501254799550),(1701,292763116192899092),(1702,382841706011574301),(1703,382841706145816605),(1704,55529833930793),(1705,633902377621486702610177392800),(1706,77078097838972647616594086),(1707,77380587606841781669765277),(1708,9335178530960543547549),(1709,71637267518359673010102420),(1710,14647165178680061501444),(1711,609136625549358436973200851078),(1712,292768063391268881),(1713,572025878461554743),(1714,130307430326444),(1715,604184865318429938479590047876),(1717,59378997141521),(1718,4362526737),(1719,69827377815614),(1720,9003042531802678108308),(1721,2150190453584401461496005454520324),(1722,118209647952019),(1723,633901773084911518938060529812),(1725,6752310062980900307046),(1726,571992890830938160),(1729,571992890495352854),(1730,571992890495377430),(1731,3726535066004918345748),(1732,7382507537),(1733,60478508769321),(1734,562985691106394148),(1735,9445881518349948297423),(1736,1107986124788383891),(1737,824251651279978631),(1738,9408979019154983493822),(1739,76473782561661418050551856),(1740,6752256010987735302238),(1741,77380661434355418943291456),(1742,35738154827805),(1743,35738154770461),(1744,1148524020133838998),(1745,1040432131183288470),(1746,117110136520868),(1747,1107989974220185766),(1748,815220258809487389),(1749,9335178535360133562461),(1751,1031424932129833108),(1752,14610321265866765189166),(1753,1013396237888684168),(1754,463926292661051433),(1755,14647174191377277050886),(1756,1031424932129874068),(1757,423386197419933718),(1758,981901280825409620),(1759,477901076598071986981486837893),(1760,954849442665644116),(1761,144296838723723621971026709771024144056324),(1762,139654017433777),(1763,314474553411778489919564587063),(1764,1040435979809603750),(1765,47834460635158),(1766,9408911461862038323398),(1767,423386199232012307),(1768,454892702778163205),(1769,2576128490155799620174094440783916),(1770,604186074354943536044875022504),(1771,9297726534876679028764),(1772,88859848212345678522023942),(1773,1040457421293019305),(1774,15089819494550180372486),(1775,423386197889835030),(1776,9408979023553500029150),(1778,170161456337575601869779096912309474443270),(1779,563017029805056045),(1780,1098977826827509893),(1781,17946728128607861300258957993254961196),(1783,16040902799),(1784,77380513828852892863684768),(1785,391858251249369095),(1786,463901001544704022),(1787,69824827367446),(1790,122601385639958),(1791,125906229543045),(1792,631424986976139899957829845014),(1794,563003835598651442),(1795,1139532214645030940),(1797,7084373982552213594176),(1798,33539064520742),(1799,35738289143837),(1800,68723839320093),(1801,463901001477644326),(1802,60480052543575),(1803,60480052568151),(1804,77078356151936474907336882),(1805,54432000286740),(1806,6778675277),(1807,9408839397120100843670),(1808,47832447107091),(1809,13503584176538181550119),(1810,19949194611137382822494212),(1812,2535571103424693533490597085741062),(1814,76171071275208273185276037),(1815,5111771404078734273024585582575749),(1816,76473782561670216627486877),(1817,8523538487),(1818,5369094183),(1819,307042378892567893171361120322),(1821,2150185511497016057562679470309412),(1822,69826371084375),(1823,572017629976780822),(1824,2576128491667288936085707345477676),(1825,77380587633871626845257901),(1826,77380587633871626241147053),(1827,819748050108334096),(1828,252559716987521837668862312452),(1829,262463237744553761983627837444),(1830,56631425810439),(1831,8412282806144481017884),(1832,51682885648391),(1833,9076870067985376010409),(1834,8412679160296561352741),(1835,792726454156722215),(1836,247607956756593339174915981316),(1837,56631627522084),(1838,123159933731020),(1839,262470492037476332790507159556),(1840,122105418783588137889505312),(1841,495452587550883862),(1842,454892702778335252),(1843,1044931881915957381),(1844,8744747577974843482260),(1845,118211661512887),(1846,262471399174598936929398964252),(1847,2028404386586195586886435954900998),(1848,10773389486384832880644),(1849,21104029996757394931255398484823957557),(1850,69827176529999),(1851,3984951630218375176245),(1852,51682885648463),(1853,69824827506767),(1854,247617931981227830882779701269),(1855,69825901289534),(1856,8560329705974398263431),(1857,19949194611138482535448580),(1859,2150158272886700103058918511525892),(1861,463901001410486280),(1862,69826370871355),(1864,69824827367479),(1866,1071983720276615337),(1867,17614197983535865760865219207527497748),(1869,7121258459652959781012),(1871,51682885550135),(1872,720662262109503621),(1874,17613609726801645310645872814238875652),(1875,454899300049461268),(1876,572008833883758630),(1877,4564086912474029151175192057741366),(1878,60480052453398),(1879,35738289143849),(1880,631421661655170046654875451540),(1881,98412129689655),(1882,77075773324009688204820582),(1883,1319612968828518444),(1884,68726725238869),(1885,1008906378398064725),(1886,3800452665381587591190),(1887,68726725271643),(1888,68726724976693),(1889,13429788191944442781740),(1890,14610393324560650289196),(1891,2150158270771006118243477641109550),(1892,117661570228375),(1893,141304359002176),(1894,68726389776469),(1895,35738289143853),(1896,68723839320109),(1897,7382630445),(1898,55530706542662),(1899,2150158270771006118245676664365100),(1903,262474118076930293647676858374),(1904,238715522013962260),(1906,68727664918605),(1907,6375989316),(1909,563017029469773901),(1910,8412706195644597207197),(1911,55531042127892),(1912,262474118076966323544475885574),(1914,1783483730447704105),(1915,35736879661064),(1916,68726725025851),(1918,12953329692),(1920,9372085499664435429404),(1921,26297162090371741957390355),(1925,319793509446238244),(1926,74357498236005667501957255),(1929,9076667379610442629270),(1931,7084369431119534923840),(1932,26391030702085),(1935,9408978988365301334044),(1936,1148518522441482390),(1937,76169005104756330836492342),(1938,1139516820744732726),(1939,7181320242),(1940,631419243951127285784712102050),(1943,119688268305299409180672066),(1946,1139534413736353968),(1947,1010197459362776192571587182654),(1950,490917101146767368),(1951,1783483730917580844),(1953,21104009714348093806178778924079104028),(1954,69825297104943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2700448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7941038b031241 0xc8c18281250f33 0x1f043f0412590c2 0x49407280f30242) (w 0x13342ae876d05e6 0x166c05d856b057e 0x1c4c3f04125800a 0x273c19c8111137a)) (q (w 0x1e6443086c905e6 0x1c4e19183051b26 0x39407987e90fc1 0x1db42ae81250e26) (w 0x1417982bf099a 0x1605d856b0b36 0x175c1c6839d0ee9 0x1f740fd41258e7e))) (q (q (w 0x13d429884c30f62 0x43405d85730aa2 0x494442888703f7 0x654418800310ce) (w 0x2ec44785771022 0x1444742bf800a 0x6742ed89be871b 0x183c44244cd830a)) (q (w 0x1dbc5cf89628bb7 0x1cec503883a8c1f 0x12fc21c85168e27 0x13d415a85510baa) (w 0x20442d282b58aea 0xc43385db110e 0x1405d82bf1132 0x33c35c8ae28bab)))) (q (q (q (w 0x1754503871312de 0x22641c684cd0c1e 0x2ec2b5859b057e 0x71215fc0051062) (w 0x190452385e306f2 0x113c5cf8ddb1122 0x4045da8531003a 0x2b1423e438d90ce)) (q (w 0xe34099806300f6 0x376c5cf438d90ce 0x1d5c0828531089e 0xe345178439026e) (w 0x654001886709ea 0x15dc4088b31110a 0x223c15f88831062 0x1dec2b98551090e))) (q (q (w 0x1444380bb1e5e 0x73c59a823c871b 0x26f435086b3145e 0x8140398337067a) (w 0x145c5da87ed0862 0x20c406780e301da 0x16941c644cd8d92 0x13d42bb8811099a)) (q (w 0x220c00188670176 0x6021c6c005057e 0x12fc0a7810b0132 0x61444384f515c2) (w 0x6743fa81951022 0x26644c86b90b4a 0x1a846f088230e25 0x1b8439983e31976))))) (q (q (q (q (w 0x12fa0a7c6c90e76 0x13d428b847708b2 0x1384517814f1022 0x32ec35c80990b8e) (w 0x169439983b307c6 0xe3444c86e10e76 0xafc44186c9111e 0x1444388671062)) (q (w 0x2ec2b5859b0006 0xf341bf80a2800b 0x121c040895d171e 0x60608a89a48133) (w 0xafe07180ed0fd5 0x10421c6ccff120d 0xb343b945d5808e 0x99c1e089988bb7))) (q (q (w 0xc3c20083fb05ce 0x6241b980db1a9a 0x1b2463a81248c1f 0x1ddc0e3476d87ba) (w 0x204c092889c8eeb 0x21aa3f4c83510d2 0x1fc6416880f1662 0x1fa640989c50fd1)) (q (w 0x208e0cf81951029 0x1fec27a81371bb9 0x115c6ed88c09077 0x1d3a427c44f143a) (w 0x14c4082810b0872 0x1db441d89a7109e 0x1fa43f887fb09ea 0x1ba241dc8230006)))) (q (q (q (w 0xd3420e83b105aa 0x217e39f83dd0f42 0x121c41d880d102a 0x154437585730f6a) (w 0x1fec00282ff0176 0x1fa43f8859b0b4a 0x20ee0d388230006 0x1e3440a8839029d)) (q (w 0x1fc4411883b1bae 0x15ac2cd80030fd2 0x17f241dc1a70176 0x1d5a443c4f5026e) (w 0xc3c174802b026e 0x121c44385170616 0x13d42b983750b4a 0x1441d87fb0aa2))) (q (q (w 0x176c03648878176 0x4dc23e874d0eba 0x129428b80dd01aa 0x221c2d2892b0942) (w 0x1fec2a8800309ea 0x176e05d80051076 0xf8c65d86b9158d 0x1cec36487331077)) (q (w 0x231c44e88390dc2 0x36c2b5859b09ea 0x2ec2ed8577000a 0x183a443c1a7033e) (w 0x22a63fd88918b4a 0x1fec2a88891110d 0x2ec2ed8575000a 0x22743c388b0910f)))))) (q (q (q (q (q (w 0x1e344354891906a 0x231a4b1c87f10d2 0x20ea42fc86110be 0x1cec3c68bdf1072) (w 0x2244364885f0dc2 0x166c00184f512c6 0x5240d382ff0ad6 0x176c2bb800501b6)) (q (w 0x15d445488870176 0x1405d85510bb6 0x15442d280988bb7 0x2662b98323113e) (w 0x20ee00285db0176 0x1ef43c186010d2d 0x37406a80810e9a 0xf341e384a50a2e))) (q (q (w 0x2574495832f0a62 0xc41d85a5021a 0x13d400380bb0aa2 0x176c191889f05ca) (w 0x17640e34081800a 0x1d243de87770d2e 0x5441be8f030eae 0xc2c28b802b06d6)) (q (w 0x20406d857712f2 0xc8c00382e5113e 0xc27a80050bb6 0x28e2002c0bb0aa2) (w 0x292a040c6c103a6 0x74449b823d053a 0x368c19c89e300f2 0xbcc43286cd040e)))) (q (q (q (w 0x172c6ec41519166 0x4dc0a8892308ae 0x1e140778db91236 0x13d444d85a51e5e) (w 0x20a447280031102 0x1445980bb0aee 0x176e6ed892282a3 0x4142988b1b089e)) (q (w 0x239421c8ba70e9e 0x145a300c4f5026e 0x3cbc30081370bfa 0x22042a884f50b4a) (w 0x2ec2b988e50006 0x5460a880051166 0xc5c48d8ba71125 0x17f607783991a82))) (q (q (w 0x23242fe80991135 0x15dc41480031102 0x26600281510176 0x1447281fb02a1) (w 0xe843d040998132 0x67c1c741518332 0x2194464891116f2 0x4dc25f41fb9166)) (q (w 0x145a2fec8e509ea 0xc44084f50c02 0x16943da85fd1166 0x24b478085750aa2) (w 0x1447280bb0132 0x18062ba860e8bfb 0x15440ca88290b4a 0x17f444d891111ca))))) (q (q (q (q (w 0x220404c892d03f6 0x183e05d80050006 0x62c11e82b107ed 0x1b40da83071e7e) (w 0x246c3ad8c6b0382 0x81c6ed874f0e92 0x145c23e892301aa 0x12842528b1b026e)) (q (w 0x7447285511256 0x113c45989e300f2 0x17f444d81010a62 0x220404c892d03f6) (w 0x13d405d80050006 0x226c47285510c02 0x26449681fb0bfa 0x2ec00280031102))) (q (q (w 0x12842528d1e87ef 0xfdc30088e51256 0x226c472855109ea 0x26449681fb0bfa) (w 0x2ec00280031102 0x2eaa0fdc5a50c1e 0x67446488091752 0x7ec1918185033e)) (q (w 0x2521fbc0051222 0x72c21e87110972 0x35040b583170d5e 0xe9c077893719ee) (w 0x2de43c445fd8d7a 0x180648888651192 0x17f441488e50569 0xfdc30080bb0ad6)))) (q (q (q (w 0xc4408099125a 0x2ee2d281fb000a 0x2de43b2874b0831 0x257455183b31192) (w 0xfdc05d889b05ca 0x220404c892d03f6 0x2db2002c003000a 0x21a4435893d0202)) (q (w 0x221204cc00310ce 0x231c44e88390f76 0x29a426d85b48177 0x26f401c41fb97be) (w 0x203c0c984108073 0x20b4434886b10fe 0x176412c8696856b 0xc341858dd10eae))) (q (q (w 0x132c49a42598a2e 0x223c6dc890687ef 0x1806002893c8823 0x2274441819f0df5) (w 0x3a6a307c8a7106a 0x97c0ff819f0282 0x1d2e1798047161e 0xf9c0678db91505)) (q (w 0x4045b687bd89ea 0x202604c860f127a 0x107416a8d130071 0x20c4447873f07ba) (w 0x26430789bf110a 0x1d2c090825e9077 0x16f2023c04716da 0x4860a489c501de))))))) (q (q (q (q (q (q (w 0x15dc05d8e0b1d55 0x11c45e8121102a 0x2052023c56b0c1e 0x2db409088c70aee) (w 0x11c5bc893d0202 0x183c41d88090ad6 0x282c5af40478132 0x13d428980998a5a)) (q (w 0x48608686008177 0x11e0028d0d008d 0x20d21fbc6c907ed 0x16f60d881af139e) (w 0x11c2300c6d50abd 0x1fec06c87550312 0x13d428a837b0172 0x14b4026851506a2))) (q (q (w 0x229a1a8c93d09ea 0x20740778d0d07ee 0x20821fbc875109a 0xbcc36e8da308ae) (w 0x4cc2748e4688e3 0x11c4409847d032a 0x1b760ca83268c1f 0x183c434880f16c6)) (q (w 0x33c2888e83003e 0x15dc2b5804d0ff6 0x7e08080030b7a 0x203c5b180ef0db9) (w 0x185a307c5bd10d2 0x292c36286710c46 0x74c6a088ab165a 0x11c4518881308ae)))) (q (q (q (w 0xc30785bd089e 0x1b7617987c088e3 0x39407988130036 0x145c307847101de) (w 0x40400184f5003e 0xfdc08685770ad6 0x13d429681010006 0x7e1a88577127a)) (q (w 0x1e46d182fb0fd9 0x13346c98133173e 0x65443384f51106 0x223c408810d07ef) (w 0x14b41a88577003e 0xc27a893d0202 0x5041d28318803f 0x1af442682f316c6))) (q (q (w 0xd4408688a686a3 0x21d4487893d0202 0x543e544718006 0x16bc2d5858b01ca) (w 0xbbc4b98a5b1bd2 0x21fc1798b630d7a 0xbbe2de800310d2 0x22ac59686230be9)) (q (w 0x28c435e845703a6 0x1cda266c431170e 0x2d8c6dc8a5b0d7a 0x144c29684cd05e6) (w 0x345408085bd09ea 0x43449e810105de 0x11c00f8471127a 0x2e7c29642ef800a))))) (q (q (q (q (w 0x1ae432a85f70b9e 0x144c2188a2f039e 0x2264001886709ea 0xc43388310072) (w 0x3434441893d0202 0x14023801f05de 0xc7406182f085df 0xbcc0a08351175e)) (q (w 0x32ec49a41418d7a 0x1af439d810116a2 0x21fc49e86c90dc2 0xbc6001882d10d2) (w 0x3c8a1a8c2050fc1 0xc1645883050f32 0x14b422884cd03d1 0x1cec3dd8f1f0216))) (q (q (w 0xbc43fd84f5060a 0x24f408085bd0ad6 0x11c00f82ef08e2 0xd447914305800a) (w 0xa7c5aa43519162 0x1f9c0398201047a 0x25bc5b7831313f6 0x3cc1a886bd0e76)) (q (w 0x4042de830501ca 0x15ac27a82f1127a 0x11c00f82ef08e2 0x7e0028d0d000a) (w 0x13d4228848103d1 0xfdc40880478ade 0xc3fd84f50a5a 0x404447810b020a)))) (q (q (q (w 0x14177801f127a 0x7e002893d021a 0x7a64848ddb120d 0x15b434b85d91465) (w 0x145428b852d0de2 0xbbe4bc830b16fa 0x145c178c2e90901 0xc1650c84f50616)) (q (w 0xd4639b8ddb1241 0x230441088551661 0x3cbc5158e4f1bb6 0x115c22884590e9e) (w 0x14b43fd84f5089e 0xc27a87e90fe2 0x36c06e80d5000a 0x38121fbc1a7003e))) (q (q (w 0x34341fb44719cfa 0xbec6d143f7800a 0x4440488888899b 0x20f473480388bb3) (w 0x16bc2d58c0f0bb2 0x381c41c8815029e 0x1fa46eb85d51d96 0xfdc6868823056a)) (q (w 0x1400180cf01b6 0x14b215ac1a7003e 0x1db427a8517109e 0xfde41187e90fe2) (w 0x1cfc1ee82d50839 0x17641fb88148bb3 0x1fc468985bd0072 0x2c5400188230fd2)))))) (q (q (q (q (q (w 0xfde15a81a7000a 0x13d41fb82e505dd 0xad43fd801f000a 0x21fc0cf85d485df) (w 0x390a1fbc86b10d2 0x1454563856b0d72 0x3b2c68980390c1f 0x20e444e88c70dc2)) (q (w 0xc1fb84f5033e 0x1b84765860e8e6f 0x16f401c85d9118e 0x1cdc448893d0202) (w 0xfde00184f507ee 0xac13682591cb1 0x25e418585150a2e 0xb94003893d020e))) (q (q (w 0x13d415a82ef07ee 0x69c00f80050006 0x3cbc28942b58ff6 0xbbe27a84510902) (w 0x10041fd82c31e7d 0x1d3c17742c38316 0x286418280d501ba 0xc1602687fb06ea)) (q (w 0x115c1a1844d10f1 0x1a0c15d82c50f26 0x18fc7348cfb0cba 0x1cec2c78195107a) (w 0x20b4434887f101e 0x99479f80de87ef 0x654409880d0072 0xae44bd82c281bf)))) (q (q (q (w 0x18741018a068587 0x1ae431185cf12de 0x2ca226c6c50b1e 0x19c41688b270552) (w 0xe5450383a91476 0x1ec23e84e11aee 0xb0c41a806d0fee 0x115c455844d1462)) (q (w 0x22c4409873b0b1e 0x33c2278003106a 0x1d743a7875501b6 0x3543fd80dd0e9a) (w 0x163c734883c8bb3 0xb0c403460f8e76 0xbec6d188208e6f 0x1cdc307801b08ae))) (q (q (w 0xe4099807900f6 0x37c2ec8d930b7a 0xc14080800307ee 0x1d3c3aa80db019e) (w 0x1fec06a804d01ba 0x24f427a852d021a 0x7c0d382b5000a 0x37e08280468073)) (q (w 0xbc66a6856f05e1 0x1a0434487d90519 0x115c21c846f0e9a 0x203c41e863f1942) (w 0x15ac02681010ff6 0x20b401c85170a2a 0xc14001887f0e76 0x1449e84f50a5a))))) (q (q (q (q (w 0x11c0d3801f056a 0x1fec0018869020a 0x14b401c8515009a 0xa36002893d09ea) (w 0x22aa1a8c3511161 0xfde41a8a31089a 0x368c65d86b91225 0x1b2419d85bd169e)) (q (w 0xfdc409444d8dc2 0x1ee434b82e3089a 0xd4439d81050eaa 0x10dc21c892b0aaa) (w 0x4043fd845708a2 0x12942b5804d089e 0xbc427a85170a2a 0x14b418287fb051a))) (q (q (w 0x14540d38005127a 0xad427a80390a2e 0xdc472c428d803e 0x25e418582590056) (w 0x145c14682e5020e 0x13418280390a2a 0x1fec15a893d0a5a 0x1400184f5003e)) (q (w 0xe61eb8262803f 0xbcc6d189331245 0x96408688b284b3 0x13d444d893d0202) (w 0x7c0018881000a 0xad673b8a46851b 0x376c48d8ba70c82 0x13d422784571246)))) (q (q (q (w 0x22cc29680031102 0xd3c23842f189ea 0x3743a78f2f05de 0x41c00382e511ca) (w 0x13d4178852d08a2 0x7c002828d127a 0x14542b6848085df 0x41c29682ef0a2e)) (q (w 0x24f447284f505e2 0xbbe00f8005051a 0xbc63d08b6116f5 0xac13684371cb1) (w 0x41c4bc830b0a2e 0xbc445982e5000e 0xbbc4968b790eca 0x69c0cf893d0202))) (q (q (w 0x1427a88c9051a 0x219447280031102 0x176c5d3428d803e 0x368a177c44f08ae) (w 0x344c12c434f85e6 0x1427a81211166 0x966001801f1102 0xf5e1dd82bb07fd)) (q (w 0x1e449184cd0fc5 0x6546c9813308ae 0x20a409088b31222 0xc44080cf01b6) (w 0x226c296893d0202 0x1427a801f04b2 0x6d43af892c8243 0x188c2e78979060a)))))))) (q (q (q (q (q (q (q (w 0xbbc5d389231166 0x48428b843108ae 0x96444d893d0a5a 0x1400f8881051a) (w 0x169c002c00309ea 0x203c5cc8896803f 0xc9425f856d0d2e 0x21e45a988691b8e)) (q (w 0xecc080804d08ae 0x3bac390893d0a5a 0x33e443f86d3003e 0x21b40678875033e) (w 0xc27a8e7b105a 0x3040234121800a 0x941d9880f14c2 0x145443682f316a6))) (q (q (w 0x13d428b843710ee 0x33e2060c45710f2 0x15b4407887f01de 0x21a40838481008e) (w 0x13443a819f0182 0x169c49e852d0202 0x219c09085170a2a 0x13d4436882d10d6)) (q (w 0x3722060c0050006 0x1d043c44121840e 0x229c632890e84b3 0x20d412c88b0851b) (w 0xfde0868b2485df 0x14b421081050901 0x24f42b6851709ea 0x98a226c4f507ce)))) (q (q (q (w 0x1d040a8447186c2 0x12fc3ab829082a3 0x74417b87da8523 0xa4225fc3170636) (w 0x24d2148c0d901a6 0x120c1b181010256 0x2a7456d8b250766 0x120e37589390aee)) (q (w 0x3bf424183f70519 0xf6c01c43f7833e 0x3aec66881810073 0x155642687eb121e) (w 0x33c07280f3089a 0x304002819f07ee 0x8d420a43f7803e 0x144457b4235862e))) (q (q (w 0x2a744b087ef0bb3 0x1ec11a83630732 0xecc080813300c6 0x1449c844d127a) (w 0x8d6060801f07ee 0xbcc6c983491e25 0x4ac1468f2505de 0xbbe18b81d10396)) (q (w 0x9641a4cb871279 0x6b41778323034e 0x2d144dd42ef862e 0xe6c55f834907b6) (w 0x1438a823505de 0x8d6060801f07ee 0x120422b810706a1 0x113c3fd88270ade))))) (q (q (q (q (w 0x1af465e825885df 0x145c177852c84b3 0x96427a893d07ce 0x1cc11e42ef8aaa) (w 0x1f844c583498402 0xe2c55f831310c2 0x3cc22682ef0736 0x8d406780ef01ca)) (q (w 0x8d600f80c107ee 0x271406784831029 0x8d400f8005089a 0x1af46248f1685df) (w 0x14b402387bc86a3 0x434082810b113a 0x2c443fd84f5127a 0x231c096835107ef))) (q (q (w 0x8d400f80c105de 0x11f427487f885df 0x1444099806300f6 0x113449e80bb0202) (w 0x8d417780c1003e 0x1cc68981328177 0x231c1fb86bd097e 0x7c11a82ef0176)) (q (w 0x26428b40bb8182 0x8d405d80cf09ea 0x186a04cc01f0182 0x197420a822f0476) (w 0x2ee49c89770766 0x1e84117c10d1105 0x20c405d88990e82 0x11342ec89608177)))) (q (q (q (w 0x8ba11ac01f000a 0x22643a0822f85e2 0x1fd405d8363046a 0x18c03d844f173e) (w 0x24f408081330a5a 0x69c442883109ea 0x14060801f137e 0x40411740bb8132)) (q (w 0x69c3a08b251062 0x2ec067844d1132 0x7c04c8885137e 0x2d4204cc0050182) (w 0x10e474340bb8d9a 0x8be333871e8183 0x11f211acb690009 0x28447a1423b8942))) (q (q (w 0x30414885131d06 0x108c54d83c50db2 0x2e411a852d009a 0x1427a8e7b127a) (w 0x279a11ac099003e 0x108c27a86d30ada 0xbbe20888a68523 0xf1408280471e85)) (q (w 0x1294026842316d2 0x14b411a83e70a2e 0x26400f893d09ea 0x26d47294099800a) (w 0xc2211ac6cd1bb6 0xecc30842f184de 0xf9e61e83f886a3 0x108424082e90521)))))) (q (q (q (q (q (w 0x199c3414291886e 0x3743a78f2e87ef 0x104628b851301aa 0x1b4c775856d0521) (w 0x25dc26282918822 0x13d43fd852d009a 0x35406e8e4a889b 0x14546f386030903)) (q (w 0x13414b844d12c2 0x1fec49e852d12ee 0x1427a86d31272 0x8ea226c01f0132) (w 0xb0c241cf3700da 0x248225fc7fb078a 0x6bc41088c102a2 0xcdc22b8151840e))) (q (q (w 0x8ec79b45558766 0x208c09980630aaa 0x1d3c3ab875d097e 0x374026874d0eaa) (w 0x14b406780d501b6 0x13d449e81010a2e 0x7c04c80050006 0x69e0d387fb089a)) (q (w 0x5ac25c8e690129 0x1ec44e8cd51512 0x15ac09984bf00f2 0x1d5c3ae8813032a) (w 0x1343a687550e9e 0x33c06a80db01ba 0x24f408085170a5a 0x264002800309ea)))) (q (q (q (w 0x69c45887fb003e 0x148c286854d089a 0x2e741e28f42834f 0x14b411dc4a50842) (w 0x1b646cc44b989ea 0x37c210868502a2 0x134080842108ae 0x13d449e852d0972)) (q (w 0x113400f8099000a 0x8ec00240df834e 0x26400f84f50a5a 0x399c0f1823e82a3) (w 0x10dc22b81e88477 0x14b422780df034e 0x335206fc01f09ea 0x265c082810b008e))) (q (q (w 0x22740cf87410a5a 0x1427a893d02a2 0x1ae4210856b003e 0x37c45881a71462) (w 0x148c286854d089a 0x1a3c0bd855e808f 0x39ec0d580c11e6e 0x377406a85130866)) (q (w 0x13d428a852d009a 0x7c002893d01bf 0x11e04c80470ff6 0xf14161875d0905) (w 0x37743a787550e9a 0x54428b80d501ba 0x21b404c8005060a 0x24f427a852d009a))))) (q (q (q (q (w 0x54600f8003008e 0x5ee27a8e7b0521 0x2d840d3cb7b19f9 0x5ec43f8b0b0e82) (w 0x140a8886b033e 0x21a4416886d0132 0x13d4296804d0202 0x7c0018047127a)) (q (w 0x26400280df0ad6 0xc023893d10da 0xc0238875003e 0x11e2508476803f) (w 0x7c04c8b8d0009 0x24741d98120800b 0x18c431a8e150e3e 0x181c48e401f8c66))) (q (q (w 0x18cc31881e5040e 0x245421b85dc8133 0x18bc70a891d1bb6 0x1443d86330c62) (w 0x33c68740df8006 0x48664b8517122a 0x247421b89891229 0x21ec31986311c2a)) (q (w 0x5462188003000a 0x18bc37b83630242 0x18d434b82e3112a 0x486002863309ea) (w 0x145c48a80cf1ae1 0x249435e8151192e 0x2254001887b0242 0x18cc31a869705c6)))) (q (q (q (w 0x35ea090c4f5000a 0x7c70a80df08c2 0x22b404c82e30c62 0x13d431a869705ca) (w 0xc43d81210c66 0x6540a74003800a 0x357c30e40058b1e 0x2664da8618803f)) (q (w 0x26f206fc3e31975 0x1b2419c823d04ea 0x53e15589b48243 0x26f20a8c4a51255) (w 0x73c52f417b8396 0x7a61d38af28357 0x98a148c65504c5 0x27ec56b8b2914be))) (q (q (w 0xb0e12082450536 0x17c20cbc1970829 0x11362fa830595b2 0x11860778a4b062d) (w 0xc5c1c9839b1741 0xb0a241c31d0d52 0xfda161c1d3138e 0xec56c44a1987a)) (q (w 0x98a25cc5f50be2 0xc6c18b82f50396 0x13d63238852897f 0x15562c0858d0031) (w 0x1a0a2afc68b1c75 0x37822ecc6890982 0x12e22edc66f0d8a 0xf9a307cd411652))))))) (q (q (q (q (q (q (w 0xaec1fb43e78786 0x18ce22b89d88c23 0x2f6a342c66f08d5 0x2b3421547378056) (w 0x85e14d82168e97 0xa6e2b9856d1331 0x3cfa3afcd5d1e7d 0x44419e47658e9e)) (q (w 0x4960cc81248f13 0xcda3ccc1c11331 0x81c74a82350556 0xc341b881c68f43) (w 0x3adc0e347b98616 0x1ef63bc875c8f77 0x1f0628b81510a29 0x274a15ec3b50579))) (q (q (w 0xd8c0b547d9878a 0x1fb6036847c8fd3 0x1a223f7c4e51255 0x281c38647f187ea) (w 0x17e60dd85f88feb 0x89a3fbc29d1365 0x40423647f98562 0x1a4c30248078a5e)) (q (w 0x203642b83d89013 0x136c5ef480f8e66 0x1c62408c6e10e62 0x108406047198f2a) (w 0x204e15383368183 0x21ba40acee111b5 0x2952410c30f19ae 0xa9c33a4823962e)))) (q (q (q (w 0x20a61cf81e2904f 0x1c8433386650abd 0x36522afcc1d0e46 0x19c430c48358ce2) (w 0x262c51d823e9073 0x173c69e81d30356 0xe408888169077 0x213e1508674907b)) (q (w 0x20d204cc0990c39 0x20d65bd839f07b2 0x183a11dc1ff0475 0x28ec41c460f83a6) (w 0x253241cc6c504c6 0x9e42f848538d9a 0x1614388485f9baa 0x163c4b748678dc6))) (q (q (w 0x33ec3388a0690d3 0x19d4534486b8752 0x21be3aa897a90db 0xa4243bc1e714ad) (w 0x165438442918dca 0x1aac6ea48798ca6 0xa44387487b8e12 0x21b2148ca070e1a)) (q (w 0x10e43aa486d9022 0x98c32b870e8873 0x36dc79f4881940e 0x22161de88838782) (w 0x220a0b0c66102c1 0x295c1138371008a 0x6f4164840107fe 0x221e0db83089107))))) (q (q (q (q (w 0x51a444c0ed14b9 0x159c28548918aca 0x19c11240cb8196 0x224e35c88688acf) (w 0x370244bc037180d 0x16c470f489981e2 0x22a61798bac9137 0x355a455c2f31bfd)) (q (w 0x6643b648ad8d82 0x21e635c88788edb 0x3892460c42513e9 0x1b2469d48e58ff6) (w 0x246e3fd8e829227 0x175248ec7151d69 0x6542fe45d58646 0x20f600b883c8bfb))) (q (q (w 0xa4225fccbd097d 0x346df42918d72 0x24de39f8ce69247 0x13d20a8c42102a1) (w 0x18bc54944218c5e 0x20ee311883a89eb 0x582307c6c10c1d 0x7d470941618c62)) (q (w 0x25363578c92927b 0x60a389c58f0e25 0x2fcc3b9418388b2 0x258e6258e3a8ee7) (w 0x25ce35e83a71339 0x14842f6827d1ac9 0xc6c35787110d6a 0x3ec18b86bd0b26)))) (q (q (q (w 0x22b46364997874e 0x9661cd8258915b 0x248a2fec58f0bf9 0xe0453a49238336) (w 0x60e2118182933b 0x397a4d2c62f1c51 0x1f624d3c4e500d2 0x1abc1a049b18b4e)) (q (w 0x9c434149b38d46 0x11dc4d384789377 0x26fe6068980934f 0x145a336c9930cd9) (w 0xac472b49938182 0x273e36c8998938f 0x38c24f3c0c1134d 0x1af46ad816b1046))) (q (q (w 0x5ca411c3a70b1e 0x9943c74173833e 0xb1415d879493eb 0x12fe4fd84be9407) (w 0xcea505c6d11535 0x21ba508c6a50d66 0x1af425f4a1d81ba 0x27ec6018262897f)) (q (w 0x1a743864a2f8d7a 0xbe441c4a318d56 0x81c4de8dc90d66 0x8d615582349073) (w 0x2362410c1bd1041 0x28ce753830f0386 0x20420fec04503f9 0x20d44b44a3787ba)))))) (q (q (q (q (q (w 0x1b8457e895e949b 0x6bc19e4a558d76 0x2f8c0584a5d8362 0x29d6106826294bf) (w 0x2d0253dc3c3045d 0x162c6de4a818376 0x1fdc20f4a838afe 0x9f40f147f78832)) (q (w 0x98a545c23f1cce 0x1b345764a8f853a 0x7545364a91840e 0x163c40c4a938b9e) (w 0x8d474a4a9f8b0e 0x2ade4bd8a32846b 0x2af61b383770f25 0x2afe2ce84fb17d1))) (q (q (w 0x2b161b5837d0f25 0x70c6e8843b135d 0x13ec70e87b4935f 0x3b52563c52f1746) (w 0x14ac2ce87b109ca 0xd8c1fa8d96959f 0x2b66173830a95af 0xecc31086b31b91)) (q (w 0x17944a1844f0cba 0x1796366852f0a66 0x1fd2570c4eb1b79 0x89a3fac6bb0b26) (w 0x642144ae3858e 0x111c221849b002a 0x6f40db81a295db 0x2bc63388e008347)))) (q (q (q (w 0xc8c44f82e50345 0x2bce09f80188347 0x16d6244848d0b69 0x14ba327c4e90c9d) (w 0x38257ec59d09f6 0x2c463fd87490ece 0x1a24343864b1d89 0x192e3da8ef509ca)) (q (w 0x2c563a7810b1745 0x2c9658880270611 0x2812596c4fd1b9d 0x2d061e78b3583ce) (w 0x1c844a186d91a2d 0x2d1656b83f109ca 0x368c0808df713c5 0x278e191830b05c6))) (q (q (w 0x29ea575caeb0a59 0x21d418588150d1e 0x1fac1b9804113c6 0x1fec40e890b1222) (w 0x39c07a80f10a96 0x4046fb49e3819e 0x133608884cc94f7 0x6140c883b31355)) (q (w 0x35924d5cd930302 0x275c11a85211562 0x81c6d18337139a 0x2d562c983ed0d76) (w 0xfe436883711689 0x169c1e28a9b13e2 0x2d5443a82c91537 0x1aec3fd881d0b26))))) (q (q (q (q (w 0x2e744888a7b1216 0xfb42a589110e8a 0x137c03049e393c6 0x1c8a5aac4670c42) (w 0x169c575c94315d6 0xcf419b86b30766 0x3d43f54b578d9a 0x10d450d40e781ce)) (q (w 0x1b642e78d17120e 0x250c39086b70d16 0xcec1d985a7129a 0x20f428182fb04ca) (w 0x21d448586cd0ff6 0x200a07acb57040e 0x18c03a82250596 0x200c16589ac886b))) (q (q (w 0x1fac21a81330336 0x81c43a81e501ea 0x3d65ab821101ce 0x14bc27d8ba30c95) (w 0x14bc1038d2d10ea 0x169c60e801d0bca 0x40408a81110fd6 0x242c48888bd01ea)) (q (w 0x1aec3fd89e30a96 0x10d60c483fe81eb 0x3d607a854b111d 0x4d2281c10f1829) (w 0x149c09a483d8eaa 0x1b6c64c832d0e42 0x140c2fc87550792 0x2e34453413585ca)))) (q (q (q (w 0x3d42a5888f1222 0x17e65508bba81eb 0x33c5df49ad837a 0x1aec41088d513c7) (w 0x2d5e01c88169543 0x2d6e06880d70ea9 0x2b3c11e8b451469 0xc3455b81b51bee)) (q (w 0x1cc31f80cf0c22 0xecc38880411b26 0xcdc17186af0f9e 0x23c43fd8da3091e) (w 0xdcc40c837106c6 0x131c26682070006 0x210c19b823511da 0xc47b8a7b040e))) (q (q (w 0x23c43fd8a9a846b 0x21c447b80030592 0x23ac1b98a9f046a 0x53c30e448f8006) (w 0x7941a0862b0c32 0x1a8435c88ed141e 0x21c4164848f0d3a 0x23ac1b98a9f046a)) (q (w 0xc47b8a7b0d9a 0x4cc03c87ce829f 0xb8c18580cf1b26 0x100a11ac4cd1b46) (w 0x8d443884038592 0x23dc4458a7b029e 0x228a0a7c00301ea 0x3d447b814f1d22))))))))) (q (q (q (q (q (q (q (q (w 0x1a4054414f8006 0x61c3aa807f09ce 0x1b6440c87931332 0x19943338e51020a) (w 0x277439086031512 0x99413b87231286 0x2dc41d980390b4e 0x21c420c841f0ffe)) (q (w 0x23c43fd838f1616 0xd8c0018741108a 0x2a65ad8ac480ff 0x1fc11acb8d1145) (w 0x8d203fc0031116 0x1d040018845071e 0x123e0358226846b 0x2cec57c863f1585))) (q (q (w 0x6f447686b90b9e 0x1ffc5b8848f036a 0x139e47588451616 0x1e8c59683c90e31) (w 0x6dc09a84fd020e 0x2e3c5dd8309004e 0x139c45182e51682 0x21c447887fb00fe)) (q (w 0xc44588eb046a 0x3d447b814f1172 0x2e7440c407f8006 0x222c03f89c1032a) (w 0xc07a88eb11ee 0x4d61728bba80ff 0x28da0a7c3631775 0x160c5bf42358d92)))) (q (q (q (w 0x1e341ee85b503f6 0x139e37086bb0d92 0xce2301c2e51be9 0x3af238cc6a70d6a) (w 0x278c4664843821a 0x278e0e5831893bb 0xfae12a825707d5 0x6cc24d85010d6d)) (q (w 0x95c1f2449b8362 0x20a43854a3584aa 0x20a6545823f1cce 0xc5c3578bd30e15) (w 0x241c1148908946f 0x26a114c88f10ea 0xbfc37580f71c66 0x2a2607b831a94f7))) (q (q (w 0x17860df843b0bc1 0x2a6e2c185911cb9 0x257c4b8863f0451 0x22f442686bb149a) (w 0x1a9c68442299222 0x259c067865d0a42 0x8ec45382e50616 0x25c4483862508ae)) (q (w 0xd8c1ec8a4d1212 0x1aec4b48b7b059e 0x29542588229109a 0x1bac5bf818f12be) (w 0x22f448886e10d76 0x8ee07b83d48453 0x33c3308bbf134d 0x140c5c7813b1c42))))) (q (q (q (q (w 0xf5622b82e503de 0x197449986911c29 0x229c3c68d9b0b36 0x242448588d307aa) (w 0x25a41b1884d149a 0x22f442b86bb117a 0x194c72e85010a9e 0x1bac54d818f12be)) (q (w 0x1f1a0c7c8751222 0xe6c54443d583de 0x1aa435d83d5111e 0x21d440886c51212) (w 0x20340c78235114e 0x63e45e8911109a 0x140435d812d0a41 0x17b4098824487ab))) (q (q (w 0xb3c3c383d50bce 0x25a43298b7b1cba 0x213435d8a9b12be 0xf560c788bd1222) (w 0x115c74f8acb1549 0x20443628909021a 0x8d4453884d101a 0x18822f6c911117a)) (q (w 0x215e339820f08ce 0x13c24b4c65d1549 0x1ac40144f19616 0x176e2d785da949b) (w 0x2c6a55bcdfd0e65 0x2b0e0868aa30d2a 0x2b2e38486531b79 0x385c58182931b61)))) (q (q (q (w 0x2f417380290e9e 0x310c1b18bbb061e 0x33d468885df0c7e 0x2f66a885cb037a) (w 0xffa567cabd1cc1 0x2b3e56783bb0566 0xbcc5ca83631511 0x2b8e0358ae2968b)) (q (w 0x229c5a2c1891689 0xd8c31f85f896b7 0x6f435d870d12be 0x2f448445f98dc2) (w 0x29ee53d888e817b 0x2b2662f821b1591 0x164c5afc1891039 0x89c0fe822096c3))) (q (q (w 0x2d7432f8ac896eb 0x2dde0ba89589593 0x277635d89dd1041 0x108e21184250a59) (w 0x140c0f78e211621 0x7bc5c78c8b05ca 0x2e0616981a896fb 0x201e556868d100d)) (q (w 0x2e1e556868d1265 0x34d25c5c2111b91 0x2f44474b978d76 0x21d4426839b106a) (w 0x1a9c07b8520817b 0x18fc341865d14d2 0x2dfc4af888f0962 0x241c37086bb0bf2)))))) (q (q (q (q (q (w 0xfe41d98b610592 0x2f445e82c90802 0xd8c43a86bb120e 0x17e60c48bc4817b) (w 0x63c43a8b998592 0x229a5cfc911017a 0x147c67d890916fa 0xfe434183b30cba)) (q (w 0x2e7c40e88ad111e 0xc4af8a550c7e 0xb243708363109a 0x21d448880bd031e) (w 0x63c1648bc516c2 0x2f643a8911017a 0xe45568aff1211 0xb9c32288a71c82))) (q (q (w 0x129c171868f05ca 0x234c46a8bbb135a 0x129e142884d1216 0x2d7431f862910f5) (w 0x2e0243dc6bb0bf6 0x200c2d389d30766 0x242443d895f8596 0x129c483871501ea)) (q (w 0x21345bd839b111e 0x21d41b180bd073e 0x35c0f8875694ab 0x6dc770822101a2) (w 0x1a1c25184870faa 0x128e32f8b5d1c7a 0x12ec07a890912be 0x223c2538a551536)))) (q (q (q (w 0xe7c1cd8b7b103a 0x242c46986eb0742 0x1c541b18875109a 0x367c43a44a7817a) (w 0x257e1b184a7117a 0x2a844d686ad18fd 0x21ec4844a558d76 0x223c52a890701ea)) (q (w 0x257c40e88ad0752 0xb2405e871506c6 0x2f643a84a7117a 0x207443a8b991179) (w 0x257e07a890890f7 0x129c05e859310f5 0x229c12e8810817b 0x22f448482350d8a))) (q (q (w 0x26b40de837318be 0x252a253c63f120e 0x2956164887b8312 0x260443a84a7031e) (w 0x1c342c9881d1536 0x2f435d89110dc2 0x1bac11d88bc894f 0x3dc18f423b911e)) (q (w 0xffc1d988110d52 0x9f411d82c90312 0x12d443a865904aa 0x164c40e8a9b1302) (w 0x2f435d86e10e1a 0x840e4423b911e 0x1e3c110877b0393 0x12d633181ef1d16))))) (q (q (q (q (w 0x242428f83b30869 0x24c41bb8367096a 0x1a0c32e8cfb114e 0xb24370884d1216) (w 0x8ec2e9818f0caa 0x260431f8875094e 0x1b843868593103a 0x63e05e86bb1222)) (q (w 0x1abc4ee8a89111d 0x1c3c386863f0d5a 0x241c05e88750d76 0xa45ee895e8477) (w 0xc3c32282e705d2 0x234c4d68bbb11aa 0x6f450782ff1216 0x7ac71e8962894f))) (q (q (w 0xdac4af865f0b96 0x1c544698a0f094e 0x12d60de82ff0976 0xac4165880b1005) (w 0x12d645e84b51017 0x1aec07b8a371511 0x164454d84b5111e 0x2f443a89070476)) (q (w 0x169c55644b5831e 0x1c3436880f51212 0x63c38a80bd0d76 0x28de38a80f492c7) (w 0x202c2514a89831e 0x2a6c25d8a891212 0x234c37582ff12c6 0x63c05e88751216)))) (q (q (q (w 0x2d74484480b8ba6 0x28bc72e87eb10ae 0x1a8c37180eb01fa 0x2e5c31f86550ca6) (w 0x1aec387870d1462 0x38cc14640fd909a 0x29ec45e428d81ee 0x22f40c784b51016)) (q (w 0x164c4568962896b 0x277225ac4b5103a 0x1c3c386863f0d5a 0x129c1b9881d0b26) (w 0x63c38a80bd0d76 0x129e43a84b50592 0x21d416483bf0869 0x28e221ac8ad103a))) (q (q (w 0x1c2a405c65904fa 0x229c40588579416 0x223c11d8591086a 0x2f435d8907094e) (w 0x257a11dc4b5031e 0x63c38a863f16ba 0x10d643a84b50592 0x128c48444a785fe)) (q (w 0x1c3c54d84bb1512 0x234c37582ff094e 0xb240c780bd1216 0x8ec2e98875096a) (w 0x2afc27289988947 0xffc1bb83670296 0x12ec48588d307f2 0xefc16486110f92))))))) (q (q (q (q (q (q (w 0x3dc0be414b8c7e 0x215c2e9814b02fb 0x223c07e856b1536 0x63c05e86bb0946) (w 0x8ec43a84b50592 0x22b421a870e81fb 0x2f407e881d0b26 0xfec16282bc817b)) (q (w 0x41458a40fd8802 0x356c6ac414b9746 0x11744b3418f8b26 0x31bc494423b8cc2) (w 0x3c40c8818e886b 0x17cc2e7862888bb 0x18fc0da84a38bee 0x2cdc34482270862))) (q (q (w 0x14ca253c2cb00d6 0x24cc22b86911142 0x202e06b89ae896b 0x2e3a42bc65f1c79) (w 0xf5c55e4929964a 0x2b1a4afc7b101fa 0x41c316496388a2 0x11dc0118440820f)) (q (w 0x13f4053462d88f6 0x8c036875d0e9a 0x115c31b847708f6 0x75401f40a78ff6) (w 0xb944944967888e 0xe942ad89fa9253 0x17ba2adc6c905e6 0x12ae27784af0956)))) (q (q (q (w 0x2de4257c5a7170d 0x5e44a449af817a 0x277620083f902ea 0x58427d859f1265) (w 0x18fc3e4868309ca 0xd8c1b283710e22 0x234c35d82c913ba 0x2772505c9090dc2)) (q (w 0x282c2c9881d06e6 0x21d444789090592 0x26bc05e83ed0e8a 0x4047904a0b9212) (w 0xbcc70c84f31636 0x10245b288a703ca 0x242422b842f120e 0xd8c6ce881c885f))) (q (q (w 0x1254453817d1372 0x282c21785d30592 0x21d44d783ed0e8a 0x152c35d8909017a) (w 0x12562a58908885f 0xb5420786591301 0x1b843c385911052 0x7945bc89110452)) (q (w 0x1aec3128b030c66 0x241c45e884d085e 0x152c21788bd055e 0x1e1e6008b1a8c67) (w 0x336c2da89530a41 0x1b8435d870916fe 0x24c41b189808b6b 0x9542da85910cb2))))) (q (q (q (q (w 0x22b458384bf103a 0x79445b888f01ee 0x189470b8b030cba 0x10bc42686bb0a46) (w 0x38fa25fc633120e 0x27641df87230a56 0x18cc25f89110cbe 0x202c3a644bf920e)) (q (w 0x207427e8c7b0f06 0x1fd44998949096a 0x33ec39782550b36 0x1b844268e170cba) (w 0x383a2c8c8a70d92 0x164444745b586e6 0x164645382190282 0x12fc2c889b11221))) (q (q (w 0x241c21786330ff6 0x4042cd8948897f 0x164636483370e72 0x281c38882771515) (w 0xf8c2da881d0b26 0x7942c883b3137a 0x189470b8b030cba 0x241c426842f0d76)) (q (w 0x504319888f0dc2 0x12fc3a28ac3114e 0x506217863307da 0x1e3c3aa810719c1) (w 0x3a7a13bc3b5057a 0x152c0a044bf8b36 0x2de42f683d48283 0x25a439c43d58a96)))) (q (q (q (w 0x1e1425a859b02fe 0x115c4ee82c51e7e 0x13945d2417f8766 0x1e1431f84b50d12) (w 0x25ec40e8f3f1ab2 0xd8c1f7837306e2 0x229c36483c102fe 0x242c3fd8219077a)) (q (w 0x259c3f5417f8dc2 0x200c03d81330222 0xfbe07381850316 0x64409988890819) (w 0x2eac1b1880300f6 0x20742c983ef07f6 0xfbe0c080e70b6a 0x16d440e83a91ab1))) (q (q (w 0x229c1f789bd0caa 0x2444370817f12ba 0x10bc0a083d5109a 0xca4305417f8a96) (w 0x12bc0bf43ef954a 0xd8c498881c82ff 0xc5c45e82ef132e 0x223c0e982af01ee)) (q (w 0x10bc0a0817f0ba6 0x3d20a0c4950a96 0x223a0bfc14105fe 0x3b2c375817f051a) (w 0x5fe45e80bd16f2 0x139c0fd825d114d 0x2de411486c50b06 0x223c0a085231222)))))) (q (q (q (q (q (w 0x28dc0bf88bd055e 0x5fc45e8141055e 0x146c0c4838883f7 0xbac0f383ff07f2) (w 0x2a8c53383bd0d26 0x22dc164890b0dd6 0x8a60fd8875120e 0x26b41fc86451109)) (q (w 0x2074078818f06c6 0x242c44181850312 0xb240de8227008a 0x63e370890714ae) (w 0xbcc40e85f90635 0x63c44780f71372 0x17ec35d8229114e 0x7ec48882c90282))) (q (q (w 0x1c5403f418f90ea 0xa360a0818f04bb 0xa344dc8b451039 0x7ec35d8229114e) (w 0x2edc0fd418f831e 0x1e40744229911e 0x372415887eb05c6 0x6241d9894b0302)) (q (w 0x229c10384cd0b6a 0x63c0fd83730452 0x7ea074c88f0282 0x200a0c0c88f116e) (w 0x356422e863f1676 0xa364b185328453 0xfe4200817502f2 0x242c469822906c6)))) (q (q (q (w 0x14044aa4229920e 0x200c64281910a42 0xac4166823d005a 0x1fac00e80790452) (w 0x229c10384cd1356 0x20742c980f10302 0x1aec48886e101d2 0x9740a0818f03f6)) (q (w 0x944498402d8282 0x7ec35d80f71546 0x5ec6e440e9805a 0x81c179855b0632) (w 0x1aec48880e9114e 0xb40c7884d0282 0x3a47488b5a81d3 0x3a601681fb0d76))) (q (q (w 0xb407489971039 0xf0c1fc402d8a96 0x27ec5b58a2e81d3 0x81c3668da682f7) (w 0x63e383885e8303 0x50407a8a551d95 0x7ee43a888f017a 0x64444482110855)) (q (w 0x197440186190c2e 0x1c4431f86831676 0x63e42685cf031e 0x8340bc81750b7d) (w 0x281c1ca840107f2 0x2c42114c3630752 0x298c3f542518172 0x1ce40c888890b36))))) (q (q (q (q (w 0x148432e88030d6a 0x179c3418b3b137a 0x2134388863f0caa 0x1b1401685cf14ee) (w 0x8a437086bb0282 0x21340fd881d031e 0xb2445b88a714ee 0x21d444780bd1d96)) (q (w 0x1aec362802d0b9e 0x63e0a080f50dc2 0x8a62c9887b1039 0x63c07881fb1039) (w 0x3d476582c90452 0x21d405e8141111e 0xb240c48c0881e3 0x7ee43a817f031f))) (q (q (w 0x29dc5a881150859 0xbcc38089fb0d6e 0x229c0be88ab0d9a 0x21342e785d30d76) (w 0x388c5d287dc82fb 0x4341de8a671bbe 0x1a2434184e509c6 0x1c543708d590c7e)) (q (w 0x20741d387450592 0x242c46985fb03f6 0x5f443a817f07da 0x50401680bd01e2) (w 0x3d438a83d4817b 0xb40a088bd1076 0x20e445340f1909a 0x213444780f5116e)))) (q (q (q (w 0xb42e786230356 0x1cc3f540f58282 0x3c407a861f0586 0xb405e86231526) (w 0x1ada016c54b0282 0x272c2af40bd8d9a 0x3d626b867481e3 0x26cc2a182a70c2a)) (q (w 0x1b2439987350d5a 0xb44546823c8283 0x3404181d108c2 0x27320bec07b0322) (w 0x1524485417f8a6e 0x33c446141ab91fe 0x10dc64b41fb912a 0x97627985428453))) (q (q (w 0x3a92161c9ef0a29 0x15c458842d183ce 0x1fec3a787b51e5e 0xe56320868285df) (w 0x2f6a1eac2a315f5 0x1962216c0db06e6 0x2e1447b442f8d72 0x1a644ca8b9d0b6a)) (q (w 0x22e401688ba88bb 0x123424984f0896b 0x257441b88f6899b 0x222c2a488e9171a) (w 0x68c4b644e78a96 0x257447b83c70ee2 0x23a442288f1171a 0x35c06885490a96)))))))) (q (q (q (q (q (q (w 0x2e3c1848819050a 0x1c341b183a116f6 0x228c17284e70d32 0x171c4d0888b099a) (w 0x15fc42289c11172 0x28ba266c54b0dc6 0x2654445876f1c8a 0x23dc3c3895d11de)) (q (w 0x1234748810d077a 0x23a4371857f108a 0x139e26685490a96 0x14067882112d9) (w 0x23b440c81950e26 0xf8c65d86b908ba 0x1574364888b17be 0x23ba002c54b108a))) (q (q (w 0x1af422ec07f1362 0x117447b44f191ee 0x23bc08080ba88bb 0x11744fd89b11bee) (w 0x23dc42284f10e1a 0x133427388a3000a 0x1b8c2a5854911d2 0xc44640058afe)) (q (w 0x1a6458c445d9116 0x8f42f481e2899b 0x16ac1a644e78486 0xb400187ce869b) (w 0x1fc40388ee89e3 0x1406001802d11ee 0xe6c0ec80390831 0x10dc633453798d2)))) (q (q (q (w 0x15761d7871e8ab7 0x157e227865d1645 0x173c31081af14e9 0x16461e9822e8b07) (w 0x164e42480031089 0x16fe65280031b79 0x179e0018b3b1001 0x23dc47485a70a01)) (q (w 0x2cf2280c19f0baa 0x18fc4eb87090d46 0xe6c15885010bce 0xf5420c841d099a) (w 0x2c2c2a481a707b6 0x69e0cf8741071e 0x69c1eac9e10b25 0x1ae425341a78a96))) (q (q (w 0x1ac57b843711f6 0xc439880109d2 0x161c1ea838f1616 0x14060cf8741034e) (w 0xf541c7853702e5 0x67c3a081a70b0e 0x1fc55c88ee82e7 0x23dc4388b710ffe)) (q (w 0x140447445378006 0xe3c58581730a6e 0x69c2c383d50e82 0x5ce2a4819f0baa) (w 0x2e3a0d3c69912c9 0xf444ad438f81b6 0x1406167823c87ab 0x14de33784651b99))))) (q (q (q (q (w 0x164e32486411cdd 0x17422eac4dd013d 0x16b448045e78e5a 0x1b843a245ed8d8e) (w 0x221a2fcc70f0e22 0x18fc37e463386fe 0x1ecc661852e8d47 0xa5c210878f0aa6)) (q (w 0x24e45568c710cca 0x1aee32486d312ee 0xbac61885270659 0x8bc6b787b30f26) (w 0x15446e987b50f62 0x12a436986bb0b46 0x53473645278c92 0x39042ce85a306a6))) (q (q (w 0x228a0a6c0031272 0x22ea35dc8a50006 0x1c4e25a87018006 0x19423b7c4e9094d) (w 0xc6a3c3c7950fae 0xbfc1b1837b130e 0x205c15588528fbb 0x10823fac255041a)) (q (w 0x14ca40bc6d70daa 0x1062414caa517da 0x200a41bc1991582 0x20ee343883989d2) (w 0x214e001802d11d5 0x9044c58d3d0c49 0x6cc30e485f847a 0xdd41fc4883835e)))) (q (q (q (w 0x221e2a4884c910b 0x4c00f488b8fca 0x1f9a00fc1b3035e 0x1b1436688651d22) (w 0x1f6c4438849003e 0x5c009800d10aa 0x261c361831e803f 0xd8c1ba837b1062)) (q (w 0x343e781ad0362 0x982418c013002e 0x14c436887390766 0x218452786f90a5a) (w 0x1b14310844f09e2 0x3400980170fc6 0x9860d781b310aa 0x225627d85510a59))) (q (q (w 0x3b5a023c4a5008d 0x20b431187cd17fa 0x4c00680171946 0x22b642d883f0f62) (w 0x18b6320867f0c59 0x20c41fc88ad18ee 0x11c3da87a90006 0x18842278895107e)) (q (w 0x6cc42a87e30d8a 0x4c2788861035e 0x230e42d800d002e 0x10040bc81750a65) (w 0x11c46183b7115a 0x113c26a8261112a 0x6bc3f186c50c42 0x218441888550366)))))) (q (q (w 0x3400b801309e2 0x7c5b484bb0006 0x5c3ed84f110c2 0x532130c013001a) (w 0x9ac25488ad05d6 0x168c2ce83fb1826 0x26141df8d7d0dee 0x21943f386d312c2)) (q (w 0x11ac31086c50d9a 0xc430883104c2 0x6cc0d7884909e2 0x21543ed885b107e) (w 0x7c00b8013001a 0x188c428414d910e 0x362c340882d0c82 0x4c3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,9445872500154973249620),(3,391858251249393671),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,127556235059302),(18,1031430429688086685),(22,16980287575),(28,869299743725289634),(30,562985691710398505),(31,59243416400319521383055493),(35,6241755206),(36,815232904803950684),(42,69823350833181),(43,13825794191),(44,126457663250575),(63,1144053409076641879),(64,1031427681043259561),(72,544759511306622050728527675525),(76,76775866388575340004229286),(77,8265010621122144026676),(81,2150158270771006118244576951386156),(82,61027459145736),(83,3800421136335905292304),(84,262463237855265752723526688774),(93,1040432131384664214),(94,75566866777478066511208626),(96,32039855016569794759639046),(101,117661972979867),(111,5192928284428645734132113135296674),(115,123159597719686),(116,571992890830880815),(120,38387305937423346562482212),(122,131407076188334),(126,14905446628855973863456),(127,954862087519248519),(131,14647106643980540108804),(144,5172482445580949881309593787973768),(146,9408852893622244491421),(149,135802303979668),(154,454896551404675113),(155,5839142919),(157,495452588557656105),(158,42207248647614553676782130088520089747),(159,9224371956933029240979),(160,77380661294731186580938902),(165,1787980734951604228),(166,130854769942630),(167,851235858467405865),(168,37480611536681379444596764),(171,418870503634501661),(173,9408708777335999340706),(176,33551491928950896100589612),(185,139103321989303),(189,77380587498728999716429986),(190,815244451823886469),(191,118211661455526),(192,1040435979809628329),(193,262470492369517728868474404903),(199,35737819226141),(203,7121298999746992775313),(209,17614035657403322253988199937570127876),(210,15034122327),(211,1153060609405583580),(212,1153027620231053457),(213,876630),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608649),(239,810742502202318980),(240,1026915284316102788),(241,1026919682631049348),(244,139100368961693),(252,262460819745340580137078677510),(253,7084360440965059412075),(254,10847144912193109417993),(261,8781695141208258961583),(265,549493036447842323),(266,1035923583082487942),(267,1035927981732978822),(276,7181475925),(279,69827176153135),(282,9445881522746383933623),(285,56631627538511),(291,33247747683392912806502438),(295,1148557009173881015),(296,3099179117818564100100),(297,307041168638452088749129302044),(300,9335065917328211648672),(302,9076798001593164415059),(303,77380661164108104280064160),(304,70428452122469669360238657),(305,102266259734690),(315,1182079706313987707294388824990926874981056516),(325,382836208453361669),(326,32040260885476760617140228),(328,77380587539282836839481501),(330,30239925592079),(333,2535563671855448907461402672087084),(338,5172633490890096238072543470485671),(343,1008923427472842921),(346,37782916814587380084801589),(348,4362461201),(350,14905446628856175190060),(351,123155839623302),(353,414377898989232148),(360,2150098843603716459575852614696964),(366,563006585048571945),(368,52231164887063),(375,2535563671855190644012429787316228),(376,490925348289396781),(382,9371810785588281720979),(384,262462633392378466706752110620),(386,604184865318429938479120285828),(395,103366241058964),(400,77380587377131808972079252),(403,544748932320315260028465684628),(411,104465886920854),(415,99517413433477),(420,792729753027379335),(421,68726725247027),(422,77380661420837475651690679),(423,1040432131384615062),(424,6752183931401853780031),(427,9298023808193998979227),(431,9445881518899099820187),(450,77380661164105355031216285),(451,720658413684129860),(452,307041168527758110209454997532),(454,1026943868731949116),(455,382838957366747165),(458,68726859538480),(469,74357129229051205103435926),(470,135802303979684),(471,67627347927078),(472,1135011022027219100),(476,14905541226988472623148),(490,69822679785494),(491,35737819275296),(492,1148524020670759074),(499,572024227247915055),(501,139650796011693),(503,4058747614811174461495),(507,69826236514351),(513,69823350931497),(516,463926292795285545),(518,1008906931979468932),(520,2535563669437486587768802113921030),(528,37782953658532082238308398),(529,6308945987),(531,213861857525859),(532,887298196832829572),(533,896305396087570564),(534,382843356084346909),(535,1139545411805610156),(538,17046528094),(540,14942245543610643791878),(542,42041906573282533458586650241534165137),(544,11953940565911115702276),(548,125358554316997),(549,116561924366468),(550,73753035317191154599231620),(558,117661972725812),(560,815247201072857245),(561,12027736550504854511622),(565,117661570228358),(566,824241203704553566),(568,619027450555899340452879679642),(575,1567320846287626268),(576,2150145887743171664255145149112326),(577,5192928284428424274103145426354324),(579,15053020595190753755202),(581,923326993851793540),(583,26391030824977),(584,932334193106534532),(586,15436783718),(587,986377388634980484),(588,100616454529047),(589,75566940622994009411387555),(592,69827176529967),(593,9003074083389556719780),(595,9003042524649274810385),(597,73753035317191155404906702),(599,8523669591),(602,1139528366354497600),(604,73753035317191154599231637),(607,122601385541687),(611,8523538511),(613,631407152995754114171500994708),(614,134702926586022),(627,586837986777181534616590286980),(632,1139490979067232343),(634,32946955232168386186657838),(639,14647120165776485146642),(640,7121231435306550722696),(641,391843407506776071),(644,8523669571),(645,981902380739747986),(653,55531914371117),(655,9445881521099197178046),(659,2576175537620723233563392996818999),(666,69827377856572),(667,9408884439714182652111),(671,1108003718115508390),(672,454899300049502253),(682,1013431426018943123),(683,134152566628500),(684,52232909922324),(685,59380540940373),(686,572017632728301606),(687,74357535106943928798928967),(688,1008928926910300366),(691,26391030841351),(705,609138438938101360918879723692),(712,8523825199),(713,2535571091334512887541831674511366),(730,35738289086493),(734,140198672515126),(735,981902380739707084),(738,51682885509175),(742,16913375373),(744,139654017433774),(746,122607224619151),(747,77380661164111952570761376),(748,7248404528),(749,1148557008704381135),(752,55531914207237),(754,69822218338743175975985174),(755,1076482920314036398),(757,103908211351581),(758,1148557008301646014),(761,1062977070777794724),(764,76473561164705937688625340),(766,1139534412930949277),(768,4612109407376003186714),(769,463901001746030614),(775,8560320691076750287017),(776,69826236653615),(781,1071984270166769830),(783,125906229469331),(787,77075773310486788989911072),(790,97927603565741934511702065),(793,562979093835259945),(795,56630687752199),(796,4989943235027129909632001013784612),(797,2398355985748178935849),(798,463906499438485545),(805,980486898419909052674674737193),(806,68726255394893),(807,4697759751),(808,13429788191944442740780),(812,130307430383788),(813,138554371571884),(820,314470321470438058718614994988),(822,311994441502579288907440308268),(826,131407076245678),(827,105015844151461),(834,9408915964910768808070),(849,130300517253180),(861,117661972742198),(878,9408663735840825065607),(879,15906668685),(884,1148555905367113890),(893,77077322904560024413290656),(896,117660629770304),(903,1153060608667254972),(905,139102583783488),(907,869283244473229333),(908,116011228913830),(914,454910295165706260),(922,1153061708313116862),(923,3136216737647807332357),(932,1751936540138848260),(933,74356280534697629862477956),(934,1769950938648330244),(935,1787965337157812228),(936,1098994319703179412),(937,1751958533056086060),(938,1823994134176776196),(939,1842008532686258180),(940,9408884439712303276198),(943,262473513872351464558688509956),(944,38386826159930250604445725),(945,1148524020133937302),(946,262463238002884740209226858500),(948,1008906377928097845),(949,77077286011077369048580149),(950,9408852893623184072861),(951,1099004214434406417),(952,9408979012005607579810),(953,4575220423376289267740),(954,14315123785353289572356),(956,3219749),(957,3252517),(958,110621361560689984511000617),(960,3350821),(962,3252519),(963,307042076882518952194490089516),(964,1107986125593821331),(965,1769972931565568044),(966,1148557008100139191),(967,1783483730447679532),(968,14352044320389790793794),(969,1819512527466643500),(970,1842030525603495980),(971,14499618272979467206722),(972,17614319690372888063741565640496234533),(973,262474119626695511910847709250),(974,631423777755100324211444867222),(975,35738154827823),(976,9371986446864738492566),(977,47832917008403),(978,98417364082708),(980,3252549),(984,14942340130748496445506),(985,218259904036963),(986,14610298737421724516418),(987,224307217989731),(988,722987208486467894123423760388),(989,262473513614020486333089488900),(990,2400521),(992,2515281261345102890347479655743508),(993,3318109),(995,47832447229990),(996,59378997141545),(997,756685010740740136),(998,1026900988382969956),(999,954843394345042004),(1001,1153061707239112815),(1002,307042076661112988414421516332),(1004,69825901346881),(1005,864771401797632064),(1006,73751153519556521301123133),(1008,1134987379439861884),(1009,1143994578694602878),(1010,963850593599782998),(1012,8117288054694178029629),(1013,123155101302916),(1014,79792055879884085026406404),(1015,307041169708493862060008423452),(1016,486432744583700513),(1017,657604719426961424),(1018,1044962119425319062),(1019,633901773675207332047424340128),(1020,97309530816520),(1021,67),(1022,1153060604975915181),(1026,50583239294981),(1027,824228557710147671),(1028,60480052314163),(1029,55528894210053),(1030,9408979014204631015586),(1031,5192928284428645743144262272819362),(1032,9445881522749001294014),(1033,1076464776828543126),(1034,2150098844208105591414070947512326),(1035,4612240021110173220910),(1040,77380587498685011130130452),(1041,626466576951970530033482834068),(1042,55531042136100),(1043,131407076245671),(1044,633902378359595112352035946518),(1045,77380586962747861326274601),(1047,9076798001593164652694),(1048,734155464375803965),(1049,15034138709),(1050,9408979015304142626978),(1051,77379554359468629844836509),(1052,15033565265),(1053,123154966888496),(1054,21103746028168267688620190802338955268),(1056,9335115478367811158180),(1057,463922444504588329),(1059,9335097462319832539309),(1061,1328598175166021636),(1063,131407076245681),(1065,16980377687),(1067,69825901322327),(1068,99515802632276),(1070,119989023840511190087385094),(1071,569510755420553886601632301192),(1073,9335178524913699397813),(1075,9335151509363181977757),(1076,9408979022453115682973),(1077,633902378470208070085325897885),(1078,77380661434359820144066734),(1079,2150098845719558045365482201071620),(1083,3726535067105235427369),(1084,9445872513899338244253),(1085,35737685065757),(1086,6375989296),(1088,633901772789696058665725083805),(1089,1108013067185733795),(1090,562985691710398512),(1091,1761443),(1092,8117414157133615865989),(1093,734167012603887702),(1096,122608030015634),(1097,9408979014206778474653),(1099,108313439338637),(1100,86321663098964),(1101,1148538315932745878),(1103,1491011),(1104,88859848212345678522023959),(1108,959367338091946117),(1109,125906363785349),(1110,38718451017460353393853495048994766897),(1111,75319768064038),(1114,563009333223759925),(1115,47833118335029),(1120,32039670540121858879045636),(1122,16616688747296235092697038377055305734),(1126,486444289657053225),(1128,454900949786730532),(1130,454900949786730537),(1132,2150098844208105591415719610859524),(1133,2150098844208105591415721020260358),(1134,454889953395015685),(1135,1026915284316102793),(1137,73752887527039391577047177),(1138,1918587496001439842308),(1139,887309742778802308),(1145,292768063861006357),(1158,67623992074276),(1161,77078245444448234050519202),(1163,454917444139106381),(1165,1918587497101152796676),(1166,9408663735841026392166),(1167,441403896880578610),(1169,7121280977100065587333),(1171,572025877991931983),(1172,25389656068923176257732614),(1173,307041169708493860410606764060),(1175,35738154885152),(1176,35738154885149),(1177,56631157776466),(1178,1107989974220185750),(1179,77077322904563873509294228),(1180,69827377741886),(1181,69827377741879),(1182,56628540219439),(1183,6383316631413488566420),(1184,563009333223923780),(1185,69825297276990),(1186,3394583752918373408805),(1187,463909248217432086),(1188,56631157776406),(1189,292763116058705949),(1190,1130504121851306078),(1191,69827176489022),(1192,633902378359559148983006216366),(1193,1153061708313116883),(1194,66498963579883003948712076),(1195,67624126308374),(1196,51682885394454),(1197,34088551882774),(1198,47832917008437),(1199,2150158270771006118245676462899229),(1200,69827377725500),(1205,14295564328),(1207,9408979022453115945148),(1208,1148557007965921461),(1209,139100368904339),(1210,4501446951832683716645),(1211,69827377872990),(1212,30240126828564),(1213,14905446628856040955950),(1214,1107986125593690175),(1215,69827377872958),(1216,9445881522748867313852),(1217,35736879677448),(1218,572024229194113079),(1219,81919253839900),(1220,1040457421158785193),(1221,869296994543542434),(1222,7822288786995836600404),(1223,103912372183072),(1224,9335178535356911689821),(1225,262470492295757778017409187846),(1228,262470492037476332793191841836),(1229,118210252169382),(1230,68725181423645),(1231,990898033041580186),(1233,1148522370866495638),(1234,309517956186227376959327993862),(1235,2150158270770784766324540019195910),(1236,720662262109593736),(1240,69825901289537),(1242,139654017376430),(1243,8781695141206178586793),(1244,139100503318685),(1245,60477233561645),(1246,1148522920622260386),(1247,77380661434362020106969276),(1248,116559037759552),(1249,56631627382820),(1250,10805813312),(1251,761198506106298407),(1252,1153060607593250925),(1254,116010759012502),(1255,2576170584952838601561957374214188),(1256,46733808001044),(1257,69825901346878),(1258,9445872513899069612189),(1259,1153060608667254963),(1261,8560158544446727987336),(1263,968374537145335958),(1265,9002857884217955950761),(1266,123156108124215),(1267,2150158272886700107562519682498566),(1268,35738154885168),(1269,571992890495352870),(1270,869298093920936096),(1272,69823350833184),(1273,9445881522749001547998),(1274,1783520567308533806),(1275,463926290647785513),(1276,76171329691790631067287748),(1277,1139514621721690274),(1278,32989040255012),(1279,68726255222820),(1280,9335097462319832735908),(1281,1842030526073356337),(1282,34088551882790),(1283,1139514621251829917),(1284,486444290798026772),(1286,75566866777478066511241399),(1287,454892702644117542),(1288,124807321936022),(1289,69827377856604),(1290,571992890495377446),(1291,76473634987712128990462130),(1292,68725584339004),(1293,454917442998018089),(1294,17613995112394178188941906138840055814),(1295,1026920778988101686),(1296,119861063303372),(1297,35738288988192),(1298,562985691106377760),(1299,68727664549933),(1300,4686036011750017957937),(1301,55531511914578),(1302,414377898519330836),(1305,2150185501824687082370019671310342),(1306,105565935550637),(1308,1098981675453816996),(1309,1040433780048076967),(1310,58337607564899076342235246),(1311,62871263824369476659413128),(1312,9003042535651304448173),(1313,495452588020785190),(1314,563009333223923732),(1315,563009333827764284),(1316,869298644079460514),(1317,851279847053607069),(1318,123154966323209),(1319,68725651431484),(1320,563000536661000252),(1321,55531042111558),(1323,454899300049428518),(1324,382843355278901268),(1325,1098977826827509908),(1326,135252212474006),(1327,515041393876433066745964642444),(1328,69825297104947),(1330,418870503634346005),(1331,47833118335014),(1332,9445881522749001547966),(1333,30240126844950),(1334,8560320698775009263749),(1335,47833453846550),(1336,68727664844892),(1337,62870636653085369849487502),(1340,7674566190327676371077),(1342,562996686222671901),(1343,35737819324454),(1344,727939572700690847966047551493),(1345,9335065932723455115348),(1346,119861197521100),(1347,68727664451629),(1350,53199193175658590463164552),(1351,860289795288826018),(1352,70126220951341721758015622),(1354,9003056068993060806820),(1355,9003056068993060470893),(1356,69827176415297),(1358,572025877857533981),(1359,1139534415614607388),(1361,47833118335026),(1362,495452589698629654),(1363,77378373754332164943773841),(1364,77380661164111952100982929),(1365,8560329705973257527462),(1366,69827176489054),(1367,562996688168656916),(1368,139650863194285),(1369,631419243840446821342454792354),(1370,77380070868302693309612176),(1371,633902378359595160180791853078),(1373,55531041751060),(1374,14905446628856040898589),(1376,869298643609600157),(1377,56630687834167),(1378,14905446626656480772125),(1380,572016533216993321),(1381,42540427933790804372825411950757920852),(1382,1107994922022486151),(1383,122105418783585388170838045),(1384,77380587354613805667205188),(1385,66497856833789775383339156),(1386,463918595072901142),(1387,626473226745130277295486378017),(1388,32989308690452),(1389,69827377684535),(1390,69825901150270),(1391,414377900465856583),(1392,68010121088617062100770900),(1393,35736879661073),(1394,74357424264358147099336872),(1395,68727664844860),(1396,9076870067985173766183),(1397,609136323133165828765366542398),(1398,1031444175731146949),(1399,68726255288356),(1400,5172633493308279806085889004290070),(1401,75566055071188231870718099),(1402,15089914069593136472110),(1403,4563542024),(1404,4563738641),(1406,69825095983126),(1407,1040435979809603759),(1408,68726255427661),(1409,56631627538470),(1410,56630687612950),(1412,609133602644441497256705409062),(1414,69827377684542),(1415,1148524020133937318),(1416,3099179116718851145732),(1417,103366240018453),(1419,125355601207437),(1421,56630687973398),(1422,9076843046387410083975),(1423,69827377815646),(1424,9076870067985376133286),(1427,77380661366797577248817318),(1428,124807187701924),(1429,77380661335254237378371750),(1430,51682885427219),(1431,77380661420849018577494191),(1432,9408852893623184015517),(1433,1067447680156934276),(1434,279253417023889449),(1436,1153027620096704575),(1437,7248150545),(1439,7181180969),(1440,571987392802971689),(1441,1040432131183132807),(1443,60480052453414),(1444,628947897897755379059177734292),(1445,1031423832416747653),(1446,1108016912255041711),(1447,9445881522744773197999),(1448,1107986125795221654),(1449,1040435979809628310),(1450,609136323133350497794323972231),(1451,8523265057398753345686),(1452,100616455241791),(1454,69826236964912),(1455,123155771826209),(1457,9408663735841026490518),(1459,9335151509363249086587),(1460,69827377684545),(1462,1148524020133961878),(1463,77380661434328480908484770),(1464,954842291477291049),(1465,6494006103054195196039),(1466,88859811120687052333850660),(1467,423386197956911137),(1468,141304223744064),(1469,1139516821281816738),(1473,292763115857453076),(1476,9261364533069014925476),(1477,1040435979809603719),(1478,69824827285557),(1479,32989040254996),(1480,1031423831812767891),(1481,9408663734191759048854),(1482,69823350931488),(1485,68726255263761),(1486,69823350874141),(1490,14942340133497879494722),(1492,139650191073343),(1493,35738288914449),(1497,68723839262749),(1500,9076870068535266394247),(1501,454896551270432809),(1504,563005483121025065),(1505,98410451886102),(1507,7047444454062500708488),(1508,1098981675319574661),(1509,564567155771003225575670390932),(1510,563009333827960868),(1511,90716488089668),(1512,6936790978778857381956),(1514,130307430523045),(1515,7859128224801036189853),(1516,9076766473646993752159),(1517,382843355748802580),(1518,2150190453584585897409895756611588),(1519,9445881522749001416894),(1521,869296994543485073),(1522,869298093987987519),(1523,7248388144),(1527,9445872510600199241851),(1528,35738154770464),(1530,1153045212618539184),(1531,490942942623146004),(1532,50583642480660),(1535,130307430523052),(1538,1026918033095172228),(1540,35737819283488),(1541,463924642386993193),(1544,62870636594536924620849285),(1547,9408979023552426025150),(1548,121501739794452),(1550,8523595835),(1551,544759510679549847462585974924),(1552,68726255534148),(1554,69827377799228),(1556,309517654212963832241597022236),(1557,144294678971646624732480153884450944811036),(1558,564567156693471044646867304605),(1560,563003834994483255),(1561,292764215503224854),(1562,68725651243067),(1563,68725651234845),(1564,9408965508355497582782),(1565,56631425884201),(1566,69827176046639),(1568,9408695262138332397718),(1569,9408979022453853921468),(1570,3394583749619435749396),(1572,1098981675453816980),(1573,7181475876),(1574,30239858483222),(1575,247725470584791078),(1578,563005484933226573),(1580,563009333827960900),(1581,56631425687559),(1583,59380540940324),(1584,56631426277455),(1587,59380540940356),(1589,55531578957860),(1592,69825297080375),(1593,69825297129531),(1594,135252682399907),(1595,68726724984891),(1596,134702322122836),(1598,77378373745324965554774164),(1601,5172633490890096238072543470608551),(1602,108312969494662),(1603,68723839295520),(1604,4501446957881608257557),(1605,22542538678277),(1606,963883583311110295),(1607,631425591586592153365460287678),(1608,968378385771700374),(1612,69826370846779),(1614,68725181653069),(1615,454893802491289620),(1616,7248404551),(1618,981902380337037398),(1619,91811972677640),(1621,103908211408937),(1622,959372835784401053),(1623,463901000940683272),(1624,34088820334614),(1626,47833319546887),(1627,110621361560689984376537134),(1628,77078245480477032680317118),(1629,633901773896676362166604251298),(1631,1130537659036631188),(1632,9445602263833278390417),(1634,463904850171043881),(1636,88255311515560969450618884),(1637,77380661420849021262217422),(1638,66498484090639526938181777),(1639,562985691710226461),(1641,139654017458350),(1644,463926291318824992),(1646,463904850171019311),(1647,463906499438460975),(1648,463901001544548359),(1649,56631426162767),(1652,68723436593188),(1654,454917444138770437),(1655,68726255484964),(1656,563017030878896181),(1657,981902380739747991),(1660,76472859994752709356159124),(1661,77380661434355418943291554),(1664,68726255427644),(1665,55531042029576),(1666,563005483322449973),(1667,130298906689604),(1669,6913015887),(1672,463926291520200745),(1676,959370086871089300),(1677,103912372674652),(1678,846776242526715989),(1680,9003074085041173471396),(1681,720658413684662405),(1682,720662262109577349),(1683,74355948493304299130757207),(1684,131407076384942),(1685,74357424264358147099312296),(1686,69825297277007),(1687,55531914567716),(1694,1031430430090764457),(1695,549493036112338997),(1696,1031427680908943508),(1697,69823350833169),(1699,463901000940527624),(1700,9445881514501254799550),(1701,292763116192899092),(1702,382841706011574301),(1703,382841706145816605),(1705,633902377621486702610177392800),(1706,77078097838972647616594086),(1709,71637267518359673010102420),(1712,292768063391268881),(1713,572025878461554743),(1715,604184865318429938479590047876),(1717,59378997141521),(1718,4362526737),(1719,69827377815614),(1721,2150190453584401461496005454520324),(1722,118209647952019),(1723,633901773084911518938060529812),(1726,571992890830938160),(1729,571992890495352854),(1730,571992890495377430),(1731,3726535066004918345748),(1732,7382507537),(1733,60478508769321),(1734,562985691106394148),(1735,9445881518349948297423),(1736,1107986124788383891),(1737,824251651279978631),(1742,35738154827805),(1743,35738154770461),(1744,1148524020133838998),(1746,117110136520868),(1748,815220258809487389),(1749,9335178535360133562461),(1751,1031424932129833108),(1753,1013396237888684168),(1754,463926292661051433),(1757,423386197419933718),(1761,144296838723723621971026709771024144056324),(1762,139654017433777),(1764,1040435979809603750),(1765,47834460635158),(1768,454892702778163205),(1769,2576128490155799620174094440783916),(1773,1040457421293019305),(1774,15089819494550180372486),(1775,423386197889835030),(1776,9408979023553500029150),(1778,170161456337575601869779096912309474443270),(1781,17946728128607861300258957993254961196),(1783,16040902799),(1784,77380513828852892863684768),(1785,391858251249369095),(1786,463901001544704022),(1787,69824827367446),(1798,33539064520742),(1800,68723839320093),(1802,60480052543575),(1803,60480052568151),(1804,77078356151936474907336882),(1805,54432000286740),(1806,6778675277),(1808,47832447107091),(1814,76171071275208273185276037),(1815,5111771404078734273024585582575749),(1817,8523538487),(1818,5369094183),(1819,307042378892567893171361120322),(1822,69826371084375),(1823,572017629976780822),(1824,2576128491667288936085707345477676),(1828,252559716987521837668862312452),(1830,56631425810439),(1834,8412679160296561352741),(1837,56631627522084),(1838,123159933731020),(1841,495452587550883862),(1842,454892702778335252),(1844,8744747577974843482260),(1845,118211661512887),(1846,262471399174598936929398964252),(1847,2028404386586195586886435954900998),(1848,10773389486384832880644),(1849,21104029996757394931255398484823957557),(1850,69827176529999),(1852,51682885648463),(1855,69825901289534),(1856,8560329705974398263431),(1861,463901001410486280),(1862,69826370871355),(1864,69824827367479),(1866,1071983720276615337),(1867,17614197983535865760865219207527497748),(1872,720662262109503621),(1876,572008833883758630),(1878,60480052453398),(1879,35738289143849),(1880,631421661655170046654875451540),(1881,98412129689655),(1883,1319612968828518444),(1884,68726725238869),(1887,68726725271643),(1888,68726724976693),(1889,13429788191944442781740),(1891,2150158270771006118243477641109550),(1892,117661570228375),(1894,68726389776469),(1895,35738289143853),(1896,68723839320109),(1897,7382630445),(1903,262474118076930293647676858374),(1906,68727664918605),(1907,6375989316),(1910,8412706195644597207197),(1911,55531042127892),(1912,262474118076966323544475885574),(1915,35736879661064),(1916,68726725025851),(1918,12953329692),(1925,319793509446238244),(1926,74357498236005667501957255),(1929,9076667379610442629270),(1932,26391030702085),(1936,1148518522441482390),(1939,7181320242),(1940,631419243951127285784712102050),(1943,119688268305299409180672066),(1946,1139534413736353968),(1950,490917101146767368),(1951,1783483730917580844),(1954,69825297104943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2700448 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a3f3c3bf1c7d 0x17dc57684430dce 0x1f2c16486830c7e 0x3400b86230d7e) (w 0x110e0d981ad0026 0x1a0c63b86d51159 0x110c3e6864115ce 0x19bc13084e509c6)) (q (w 0x1974009800d002e 0x2da443242618c1a 0x21843e7883104c2 0x221c42484f10006) (w 0x5c3ed801f029a 0x7e42a8013001a 0x36920a6c2c90729 0x21320d8c1ad0362))) (q (q (w 0x4c00187cf0a96 0x11da130c00d002e 0x27a2221cce308a6 0x62c3f944538562) (w 0x126e06d881488ef 0x165438886531ab5 0x34130888a8c1b 0x2172130c0170026)) (q (w 0x13e428a47cb81aa 0x1f6e2d38b1e8f9b 0x197c6b784991549 0x6cc0d68a948933) (w 0x1fce77389988367 0x250240ac3c91931 0x3312416c4330c8e 0x293c557483187a2)))) (q (q (q (w 0x28a46be483f8aee 0x1772428c6d3077e 0x2156348856b1392 0x25ec1fc485b8a32) (w 0x124424b8a8490bb 0x1bd2430c2610916 0x15cc41648658c8e 0x185c15385d0905b)) (q (w 0x1b4c53848878c3a 0x106433b841e9117 0xdfc0e0890c912b 0x9e456941c1950e) (w 0xad213cce690bee 0x12844cc42b5886e 0x15e42b8836f0706 0x185c103862a915b))) (q (q (w 0x3afc29648c38c42 0x28843e7490189f6 0x12444308ca50006 0x122e13084970916) (w 0x25da4a0c68d0a61 0x1e4a4b1c87d0cca 0x1bda1dcc3b91e8a 0x25963ca84210706)) (q (w 0x2c3a4b3c68d1455 0x25a61798b6d00b6 0x284c73a88ad15cd 0x71a456c6410da6) (w 0xb9c184830b01ba 0x3cc3f2496d86ca 0x45436e499581ca 0x44408a87e48dbb))))) (q (q (q (q (w 0x268607b8d18932f 0x23a24d5c0ef1b65 0x1f924d6c54b086e 0x1f924d7c07500de) (w 0x144a4d9c07300f2 0x11443d84825904a 0x2d426980ac9397 0x2776164822093b3)) (q (w 0x36324f0c68f15cd 0xbe413149e985ca 0x9ac20049ef9e26 0x173c5554a0b84e2) (w 0x30c06381629443 0x28a62b18146818f 0xdb41684a2f82d6 0xe0c32486fc9463))) (q (q (w 0x225e13d8896946f 0x5960b2835702d5 0x1fba1abc49f0881 0x99c1874a5589c6) (w 0x62c6b04a6384d2 0x12342c6809094eb 0x163615680a08123 0xa6a53bcab50e61)) (q (w 0x169c4bb4a7b8cca 0x182c0f28498950b 0x2a260358e8a8933 0x317a545c3cb0535) (w 0x2a4e3228b5d04ce 0x213e398884f082d 0xe1254ac2eb05a1 0x259c37a43858326)))) (q (q (q (w 0xb06160868892cf 0x11722c6c4df0b19 0xcba22ec5490a96 0x2a6e34a84f905a2) (w 0x1c7a550c4330a31 0x316c6704ab5877e 0x1b1c40688109573 0x1cf4363880e957f)) (q (w 0x2afe39e8abe901f 0xcce35a83330a85 0x150a563c2eb06a5 0x1dc6084127824e) (w 0xbec08d833c95a7 0x68451f4aed8d9e 0x2bee3738cca947f 0x1ccc65d82ab13e5))) (q (q (w 0x14f439c4b078dc2 0xaac2e845398a72 0x2c07680908a7b 0x7646d74091832a) (w 0x112a585c91d01ca 0x282201bc0370966 0x1f3a259c4370c82 0xbe061802f00a2)) (q (w 0x1b2439c86af0671 0x1a2c55c859280a3 0x2e3c06886f90dfa 0x1f3a504c38105ca) (w 0x2a3a3e7c1150222 0x2a3e11e835504ea 0x2c5627d84fd134d 0x2c66513868f0c65)))))) (q (q (q (q (q (w 0x32e2591c5cf0c55 0x1d4a235c46b09aa 0x232a26ac3c1076e 0x1132470c8e1005a) (w 0x113636085cf03b2 0x83410582ab0681 0xd546244b258d9a 0xd540648b5286ab)) (q (w 0x2d4a064c6c1018a 0xd641ae8c490186 0x173c36680c90d6e 0x2062064c6c105e6) (w 0x11321aac8b906f6 0x17c413f831f01d6 0x173c106826303b2 0x5c00586c105e6))) (q (q (w 0x1cac29e40eb8192 0x30c06283410d6e 0x2aac26b86c105e6 0x1b342e780eb0c32) (w 0x17c413f831e818b 0x98a13fc6c103b2 0x1864062827f169a 0x1b3400b80c901d6)) (q (w 0x2d2a00bc2f30b9e 0x31636081dd0972 0x187444382110921 0x173c36680c50e96) (w 0x316130801705e6 0xc7c32d839304c5 0x17c425c844504fe 0x84421581dd0bea)))) (q (q (q (w 0x186430b820b035e 0x1b0417985cf0d9a 0x27ec23840c9802e 0x1b8433889bd0196) (w 0x173c42380c51c32 0x31606486c105e6 0x27e42f881dd0895 0x1adc285848d0cb6)) (q (w 0xbcc2e786cd0dd2 0x3ae06280170d82 0x173c0ec84b904fd 0x2aaa0d7c6c105e6) (w 0x173c3668211159a 0x2a143f0420b85e6 0x5c10587e50fc6 0x3ac06280c90cba))) (q (q (w 0x2aaa062c8ab035e 0x8343398b251d92 0x32417985cf018a 0x29b421440c584c2) (w 0x10ac0ee80c98bea 0x173c30c86170422 0x31413080170d82 0x77424540eb8d9a)) (q (w 0x17d2064c6c10192 0x1adc0ec827f0a3a 0xd044da872b137a 0x844555805d164a) (w 0x1b0417985cf0192 0x1b340628261002e 0x3262a380c581d6 0x3ae36684691e19))))) (q (q (q (q (w 0xc7c2f883930cb5 0x10a401d8c85088a 0x2182105c6c10b9e 0x98c10585f503ba) (w 0x1874441820d035e 0x5c36082f30d9a 0x173c06280eb0192 0x1adc381865a8417)) (q (w 0x111418f800f0a0a 0x7742fa85f10972 0xbcc36681af0856 0x3ac06480170d82) (w 0x31410584650b9e 0x6b40d98d66802f 0x173c0648017001a 0x141450b40178d82))) (q (q (w 0x22ac3c4874a818b 0x5c130861305e6 0x2d342c140178d9a 0x296c1c58a490193) (w 0x1b0417986cd1892 0x21ca0d7c01704c2 0x292452041b39306 0x2d0a105c6c10072)) (q (w 0xd66179827f822a 0xd661ac88ab0915 0xbcc5c58b4d0415 0x1b34108862104c2) (w 0x82a1c9c0170b9e 0x9843668b5316a2 0x29241cb80c88853 0x30c2458bc90716)))) (q (q (q (w 0x1b340d783930852 0x5c13086c105e6 0x4445858b48802f 0x5c36086cd0bf6) (w 0x2e4c5a4401786b2 0xd62064c2f314b6 0x105200bc01701ca 0x62c40141af87ba)) (q (w 0x240c53e881a86b3 0x35521c9c8e9111a 0x10a610886cd08ce 0x33c41fc867b0e3d) (w 0x19da215c3750da6 0x38cc47b444585f2 0x119e13083d8889b 0x163c35c873b160d))) (q (q (w 0xfe413586f688e3 0xa5c4bb426b86f2 0xaa42ea44919272 0x8d639e82348a0b) (w 0x179a285c5871505 0x4644cb451d8556 0x175612b89228b07 0x278a2f3c1911111)) (q (w 0x6b40bd4613872e 0xd36373834c82f7 0x82a381c5491359 0x1654440420b87b6) (w 0x1d2e31787868e57 0x2092306c6e10c19 0x155c0644787886e 0x120e35e84828193))))))) (q (q (q (q (q (q (w 0x230a0a5c4230295 0x108c14645578d9a 0x108e2128a9a851b 0x1dba078cc4b01e1) (w 0xa7c050476f8432 0x1e4a3c4c0b5015e 0x5923f0c7b1045e 0x7ea2e6c5cd1cd2)) (q (w 0x3c24541fb8c5e 0x3c9c3cd86968fc7 0x26240e983048f37 0x27f2182c5cf0d82) (w 0x20961bf853504de 0x10844b2857b1425 0x1e443df84870da6 0x1b542a886f88f7f))) (q (q (w 0x211e00188ec8aa3 0xe419c488191f6 0x1c0638088b89107 0x1faa443cc4f0441) (w 0xcb2089c113022e 0xc5a444c347068a 0xb4477488d81e6 0x2192461c8fd0006)) (q (w 0x191c6154865894a 0x1be437a888904e2 0x21fc01688709247 0xa3c14b860a90ff) (w 0x11ec1ab847892cb 0x1fa62b587e89307 0x265e47a80031205 0x8fa4d6c54b0a92)))) (q (q (q (w 0x26d60e98d3d1316 0x27aa13bccdf04ed 0x37c416f49e385a2 0x107420c827514ee) (w 0x6ec3ab49f987ba 0x26b64d6890e942f 0x29064fe80a912f1 0x32fa511c3bd1445)) (q (w 0x1a7c3a84a5b8d36 0x13dc27c80c08ea3 0x277a536c5190a2a 0xef453a49df85e6) (w 0x3bbc25488c094eb 0x29b253ec4370a32 0x10c45774a838aee 0x29be537832c950b))) (q (q (w 0x165a54dc69b0e5d 0x150a555c4890926 0xd32396c5570e5a 0x1ba4506434d8e7e) (w 0x185439c4a0d84c6 0x1b843a34acd8a86 0x2c2e3508710960f 0x17bc2fb81d50c51)) (q (w 0x2a2e2d48a8a964b 0x2b1a59bc3bb0ea5 0xb021e4c6db0792 0x113c12e46db8c92) (w 0x2cca12eca531dde 0x11744474ac78502 0x191c3f886f688bb 0x124c57d47f189ca))))) (q (q (q (q (w 0x16626c8058911f 0x23a447f86651505 0x21f454144d98082 0x33c47f84d90e3a) (w 0x39407987e50082 0x3dc47482b10da6 0x28f238ec0ef1036 0x67c37c84d906c6)) (q (w 0x1c7436988e90aee 0x39407987e5019e 0x1366077881b01ee 0x13ac04e89af015d) (w 0xa74652809705be 0x10643fe858b0afe 0x1d0479a87f704b2 0x13644d686bd0736))) (q (q (w 0x3cc3f280ef1092 0x221a04bc19f01ca 0xe045c740af83ce 0x1366524845c84b3) (w 0x329238ecd3d08b9 0x12443c57f0b16 0xe6c22e40058b56 0x16ac2d78ca4947b)) (q (w 0x2a0e2348ab29493 0x1cca57dc1ef1cc5 0x2cf63628b338dce 0x1a9e34f86a70191) (w 0x1f82423c02d108d 0x1f8649c871f0992 0x2d164a18d2d1ba5 0x369254ac2ed1529)))) (q (q (q (w 0x16c44474b4b85e6 0x7d449e8298969b 0xa561e782950cd6 0xd8214cc36d1869) (w 0x24f613184670dd2 0x310c4b88bd5062d 0xba4109439b8736 0x25c6088848a8427)) (q (w 0x24145adc00311ed 0x206c001881896c3 0x23f400188ee96cb 0x28be517816296d7) (w 0x11725becec11331 0xf4c4cc4b7f995a 0x75c4464b818796 0x2e1642988f883af))) (q (q (w 0x88a5c3c84711f5 0x137c5394b8b836e 0x137e12a8cd30ba2 0x2cf22e8c68f19e1) (w 0xbec4d14b978b56 0x2e6613088e70916 0x1c3a4b3c64112cd 0x2d0c2454b9f8b1e)) (q (w 0xbcc07980e50b06 0x2e861bc87949687 0x39b25d1c5d10615 0xf8c57f4ba798d6) (w 0xf6e1ed8afe975b 0x207253cc19b14f1 0x32744cc4aff8322 0x2ec63208c58975f)))))) (q (q (q (q (q (w 0xaf408780270ea9 0x3884184830b0a82 0xc8c44f8a05065e 0x2a1c5be42bd85ca) (w 0xc340848a1c96fb 0xc8c44f8d850612 0x143c15a4a1d85ca 0xad63208bb10966)) (q (w 0x227c1968a950661 0x19bc6a44a958646 0x266427a8be69763 0x1b6433386650a36) (w 0x31c439087230d16 0x12025dac323113e 0x21dc732848183da 0xb941b28371141e))) (q (q (w 0x21de1648323113e 0x16fa28dc51b1bd5 0x3c00a801910c2 0x1202007c58b0b0e) (w 0x2814732863319d2 0xb94191889f1682 0xdfc5184481837a 0x11722c3c323113e)) (q (w 0x56c553458b97a2 0x3742c3415b9552 0xa1c1fc486181aa 0x2aa62ca89549463) (w 0x5600c80150fc5 0x3a0412085c9179d 0xd8c58940198412 0x10dc68084b315de)))) (q (q (q (w 0x19bc2d989f28fc7 0x2a5434985e09627 0x19241a545e1865a 0x525dbc32d152a) (w 0x1a225dec5850b2a 0x150a24fc8cd093e 0xb6c66046158c2a 0x2f161ba8b8e977f)) (q (w 0xbc61bf82f10ded 0x291c18585110df9 0x26624f0c64113c2 0x7bc4ee4a4789ee) (w 0x2cde1da8b3693bb 0x10be387842f0e19 0x1d8a1ccc39908b9 0x2f2422e4bcf85f6))) (q (q (w 0xc2a488729793 0x21c64b5887110ea 0x21fa0adc15b08b9 0xa6c53648758006) (w 0x3ee07d845c90ff 0x1172077c0ef08b9 0x1a6c5c442f785ee 0x199c61e868692d7)) (q (w 0x249401688f09713 0x23b408685e0924b 0xecc1ec880d04ca 0x11bc50d4bd1908a) (w 0x14cc34088ed0d22 0x18fc329845d0a5e 0x543878863021a 0x166c5c28b970a16))))) (q (q (q (q (w 0x29a44088bdf0cba 0x20d437086c517a2 0x1bac49285230e7a 0x1134001802d108a) (w 0x23da226c003005a 0x148c5c28e330ee2 0x113443a802d108a 0x228a226c0030dd6)) (q (w 0x9bc5ae48119c66 0x33c4133890c90c7 0x21d61b88a0b0802 0x183a486c4ed15c1) (w 0x139423e460f8c46 0x2fc2984a0b90ca 0x1d3c4b28b150f36 0x3b941ca847308ea))) (q (q (w 0x30f41178b890c96 0x131c369824d0cce 0x2fe3fd806900ce 0x936478854b1215) (w 0x1e5446687b70425 0x197c16087c90602 0x219477284e50af2 0x93432587bf0e9e)) (q (w 0x2fc21085351426 0x1a403384c70da6 0x52c3c740bf8ff6 0x14b424884730db6) (w 0x2fc24284fb0b3a 0xe8c22e40bf80d2 0x72e0e5845c849b 0x1172160c31908b9)))) (q (q (q (w 0xcfc22e4319863a 0xcfe49a845c863b 0x117218dc31b08b9 0xe5c22e438b8716) (w 0x3de07b845c872f 0x117218fc31f08b9 0x3e422e4317862e 0x396072845c81f3)) (q (w 0x1172079c0f308b9 0x1b0c22e43a38d7a 0x14b6360845c890b 0x117218ac31508b9) (w 0xbcc22e41d183a2 0xc46188845c85e7 0x117217ac2f508b9 0x74c22e43918722))) (q (q (w 0x7660ec845c83a7 0x77a0eec1dd08b9 0xbfc0f141df85fe 0xc4e189845c83c7) (w 0x11721d3c3a708b9 0x276c22e43a5874a 0x1b0651c845c8d7b 0x1172361ca4b08b9)) (q (w 0x2b4422e48cd96da 0x1ff63fe845c926b 0x11724edc9fb08b9 0x2dbc22e49fb9692) (w 0x28e65b1845c9437 0x1172525caa708b9 0xbfc1d84aa79652 0xc86190845c8763)))))))) (q (q (q (q (q (q (q (w 0x1172568cb9108b9 0x31e422e48e391c6 0x2c56648845c95c3 0x1172594cc2d08b9) (w 0x2f5c22e4b499892 0x27564ea845c96c7 0x11725b6cbcb08b9 0x31f422e4b6f9a82)) (q (w 0x2f2e6ba845c9723 0x117242cc85908b9 0x267c22e4bd19b4a 0x2f4e6d7845c933f) (w 0x117230fc61f08b9 0xbfc07f42af855e 0x22a6454845c81ff 0x11721d6c3ad08b9))) (q (q (w 0x22ac22e4b5196a2 0x26e64dc845c9157 0x117248ec91d08b9 0x3bb422e4937926e) (w 0x2f5e790845c97ab 0x1172024c04908b9 0x3ac422e4b5396a6 0x2f9e6a9845c97c3)) (q (w 0x1172012c02508b9 0x262422e434f869e 0x2ee05d845c9313 0x1172040c08108b9) (w 0x97c22e46fb8df6 0x2fa667c845c84bf 0x11722fec5fd08b9 0x132c22e4327864e)))) (q (q (q (w 0x4ae095845c8997 0x1172230c46108b9 0x7a422e44838906 0x208e411845c83d3) (w 0x11724b9c97308b9 0x184c22e49a19342 0x1fe17f807e8c27 0x11720c0c18108b9)) (q (w 0x5f422e417b82f6 0x1f763ee845c82fb 0x139a42fc85f08b9 0x6c422e44e785fe) (w 0x26ae4d5845c8363 0x11720b2c2ff02c9 0x25a422e46dd8dba 0x82e105845c92d3))) (q (q (w 0x11720fdc2ff03f5 0xc1422e40c98192 0xe4e17f8392860b 0x173200bc01708b9) (w 0x277c22e42ff85fe 0x26d64da845c8b9b 0x11724efca5b08b9 0x223422e47518ea2)) (q (w 0x296e6d4845c911b 0x11725a5cb4b08b9 0x25c22e4b439686 0x26564ca845c812f) (w 0x1172353c6a708b9 0xe6c22e41d783ae 0x2fae68e845c8737 0x11723f1c7e308b9))))) (q (q (q (q (w 0x27446e8445d8c1e 0x160c099443f887e 0x274603d8a3e8c1f 0x28fe5b28a9d16c1) (w 0x25e408181bb0b0d 0x2fb64ad8a05171e 0x18c11380c10149 0x29608081031356)) (q (w 0xb8c2b5802517a9 0x5241f6832d1246 0x2f5616582269247 0x2fce06780db0641) (w 0x29b419080411329 0x1d0442488ff17e6 0x163c5b2856b11d2 0x159a190c8870976))) (q (q (w 0x1dfc0f981c7056e 0x10dc21987b11332 0xac46788ff14da 0xdac28a84f70a32) (w 0x36c516838f04da 0x221c5b284bb0642 0x23a435d856b0b1e 0x245c3cc41f382e6)) (q (w 0x1c84345894301e2 0xc8639186670cca 0x1d041d18a3d0fed 0x36c6bb8b648eff) (w 0x17743488eef019e 0x1dfc4748b87086e 0x1d04387863f1092 0x1ae43fb479983e6)))) (q (q (q (w 0x7cc3a088490f32 0xe841c78b648f33 0x7cc3bf879906c6 0x5cc35d88e91092) (w 0x346c04041f3833e 0x1dfc44588fa8eff 0x3ae42508b7c8eff 0x128636986411cea)) (q (w 0x233c47f87999602 0x2d840f9899711d2 0x16a42d08b808fef 0x25842bb8b64922f) (w 0x23ec5b783630732 0x1bec5b080970fc6 0x67c0f989971092 0x3b9c58f494391d2))) (q (q (w 0x1a5c3bb84270f22 0x14440e3856d0ae6 0x27f437c80dd0a1e 0x86446788ff171e) (w 0x229441286d305ca 0x19942d48976884f 0x1e4646788ff1ce6 0x1f82580c5590fc1)) (q (w 0x191c49d83d10b42 0x109c1b687911426 0x2d8441286d3119e 0x250c1728393024a) (w 0x23a40f98997114a 0x23fc3cc88ff1092 0x2d844748997119e 0x22941728393024a)))))) (q (q (q (q (q (w 0x49642481f31286 0x1e6a1c9c3d11149 0xb942408bed0a1e 0x16a42b9856d0da6) (w 0x6d405244279272 0x248c04b83170212 0x22946b784270732 0x15dc5b2812510e6)) (q (w 0x24e42d486d30e3e 0x23a42b688cf0726 0x29647f81f3132e 0x28141b688611601) (w 0x109e49c82710da6 0x1a5c06782e30635 0x1f843db84f70ab2 0x1b4c46788ff0f2a))) (q (q (w 0x14b449c827106c6 0x230441e448191f6 0x26943328f190172 0x22241a38e0d03da) (w 0x19ec33284270902 0x1c7c49c822f1ade 0x284c44586470726 0x23fc36980a50df2)) (q (w 0x22940f98997119e 0x296092887311d2 0x76405cc4670831 0x1cfc29685cf0bee) (w 0x8bc32088fa845f 0x67c0f989970862 0x8be31f80a516c2 0x14641a3c0cf126d)))) (q (q (q (w 0x30a40f788fd045e 0x92c61b836d1c1a 0x265c42483ed0492 0x21cc47488a503e6) (w 0xd8c0528b61024a 0x13e406c82d08497 0xc0411785130a32 0x23a446788ff07da)) (q (w 0x79c138824b06c6 0x21cc45281ef11fa 0x21845f6422f824a 0x7cc4cb822f0497) (w 0x2294092887311d2 0xd1c28a422f91fe 0x8bc502832b0d2a 0x2d8447488a51092))) (q (q (w 0x24da117c363014a 0xd2c067832b10c2 0x212447f822f148a 0x23a445281f3132e) (w 0x2945b0812510e6 0x3bc49b422f86c6 0x212447f824b04e3 0x2d941b180a516c2)) (q (w 0x7cc4cb822f0aee 0x2294092887311d2 0x92c50282708497 0xd8c117857716ca) (w 0x22940f989971092 0x8be0528b6111d2 0x24dc5b280cf107d 0x265c474884904e2))))) (q (q (q (q (w 0x92e0528b6103e6 0x7bc150851f11f9 0x1a3c368832b083a 0x2d941ef85770df2) (w 0x2124125839909b2 0x22940cf81f3132e 0x1cfc092887311d2 0x92e11780a516c2)) (q (w 0x1b5c618850f0df1 0x7b43ab82d10f6e 0x37406a8633026a 0xb945028cc5171e) (w 0x2d941cc82708543 0xa8412542718aee 0x265c46788ff045e 0x21cc47488a503e6))) (q (q (w 0x2124138422f824a 0x2d8447481f3132e 0x2f8428f424b814a 0x14540f780cf11fa) (w 0x1a3c368868d065e 0x265c424824b0df2 0x21cc47488a503e6 0x2945b0873f024a)) (q (w 0x3222125c22f0766 0x1b5c6ee86f90f6e 0xcbc16881ed03de 0x37406a8633026a) (w 0x23fc12582e5171e 0x22940f98997119e 0x92e092887311d2 0x67c12583630831)))) (q (q (q (w 0xecc0528b610e7e 0x2ce4117424b845e 0x2945b0873f033e 0x1aa43b788e284e3) (w 0x200453b81330d32 0x1a345578a4b019e 0x2d942bb86f90da2 0x212413883630732)) (q (w 0x23a40cf81f3132e 0x2d8439f812510e6 0x40411783b3014a 0x11543aa40a58496) (w 0x205c33f879308f6 0x9c637c86fd0dae 0x1d541e383cd0f25 0x2294081824a8543))) (q (q (w 0xc0414582a08603 0xc9405286330212 0x494439822f0496 0x23a446788ff114a) (w 0xc3a052c1f3132e 0x2a42092c0dd0e6e 0x173c3d08ddb00ba 0x292c4fc422f8c46)) (q (w 0x2d92125c6c907ba 0x1cfc125899d1662 0x7cc4cb88e91092 0x17ca125c0a5033e) (w 0x11ec34e81e50abe 0x10c40da863f0d0e 0x2cec274876f044a 0xb2c0358af717aa))))))) (q (q (q (q (q (q (w 0x2ba423d43018432 0x3b401f4325844a 0x160c4d487e4868f 0x17dc350827f068e) (w 0x10c4208434b8b9e 0x18c03388c10696 0x19e447e85cf064a 0x233c47f865d0cbe)) (q (w 0xc960dd81b50c7e 0x19c23a88c10821 0x26bc5f18c108697 0xcdc17d82f90b06) (w 0xd2c11281e50672 0x25fc34383b309c2 0x212447f81bb064a 0xc964b1882d119e))) (q (q (w 0x2e24343865f1de1 0x89c02280690696 0xd2e3698ce90442 0xc9475c83f716f9) (w 0x2a1c19189630696 0x23ec18088010da6 0x23fc467882d0942 0x3ae473a8b7c864b)) (q (w 0x2a2c68d43938da6 0x25dc4bf83b3082a 0xac461e83930cf6 0x20b41c9c8cf11fe) (w 0x2d721efc6d3150e 0x6d447e8629152e 0xd2c34c86a50d9a 0x23ec1ef8963064a)))) (q (q (q (w 0x26742508a8716ca 0xc8c0cf88cf11fe 0x1b4c474882d014a 0x265c10c824b16c2) (w 0x25c18d432583e6 0x23a40128a3f06c6 0xbcc5b081f3132e 0x1f8c47d852d014a)) (q (w 0x23a410c824b064a 0x2d9204bc1f3132e 0x1dfc04085770732 0x1bec3f18b6111f6) (w 0x7cc4cb88e91092 0x29404b8873033e 0x1b4c54383928497 0x10540af860e864b))) (q (q (w 0x274416d807b15a6 0xecc27084e91002 0xc9432f8d6f0d0e 0x1fdc47d822f11fa) (w 0x26745b2876d16c2 0x20b404b88730496 0x67c0f9899711d2 0x33c1854097814a)) (q (w 0xd1461e8ec6814b 0x14d473a86831d7e 0x1b4c772897712fe 0x23e42a5809682bf) (w 0x1ce4583873483e7 0xa9430d422f8d8a 0x19bc4db86ab0d62 0x92e23285b30a6e))))) (q (q (q (q (w 0x2662152c1b5062d 0x1f2414b84c10c9a 0x2662192c641029a 0x190475c829b18aa) (w 0xe4e26581808697 0xe4617a8391063d 0x1d521efc3691741 0x39c2208c2d10ace)) (q (w 0x109e32086491d6e 0x302a240ce3311d1 0x115c250c32b0d26 0x113445c44c183de) (w 0x1134474451f877a 0x204447b455f91de 0x24e4334897e8adb 0x19a629e86208c9b))) (q (q (w 0x19e634c86a90631 0x4ea250c1ef0941 0x1a9625083b30fa6 0x5b60b6816f0659) (w 0x5be0f68109065d 0x2372197c1b71e79 0x7bc50a46d780d2 0x1db62a588f88e6f)) (q (w 0xb4e169819b0829 0x123e0da82cb091d 0xdd440d8b9f1205 0x1dd23b7c36306e6) (w 0x13bc3c4477f966e 0x20c4aa8493091a 0x644005800901da 0x13be0da8d2e8017)))) (q (q (q (w 0xc6a3c8c8ab0b05 0x28123ccc3a701de 0x1a1c3d0c293052e 0x19e453b47d3856e) (w 0x6742a647f793be 0x2004080806f0266 0x1f941de8a75065a 0xb8c17982f7114a)) (q (w 0xc5c18d887303ba 0x6763b6852d16de 0xef419589c707fd 0x1cc16088a505c6) (w 0x265429681d30102 0x674077881b0312 0x63e0c7881a8edb 0x241441ec2c913e1))) (q (q (w 0x160c36081d91472 0x1db4439818f114a 0x3bc079881b0312 0xd8c2968849033a) (w 0x4cc077881a831f 0x268a0cec1850312 0xecc1de88a505e6 0x6745ca83fb120a)) (q (w 0x67630f89b3031e 0x47e4ca8bd3023d 0x45411e84531149 0x26cc0ce811f00b6) (w 0x16e0c781d30c3e 0x229408fc3bd1d5d 0x1e440c7805b10e6 0x114e0c7892e833b)))))) (q (q (q (q (q (w 0xbdc18c81b51ded 0x14b40998063135e 0x6740c2805b10e6 0x1db60c4881a8c3f) (w 0x187e229861f01de 0x114c30f818b1001 0x79445789aa88a7 0xecc0c683371036)) (q (w 0xb1c1fc840111f2 0x6d40318ef68c3f 0x3bc0c88bd30266 0x114c452861f1002) (w 0x63c02d8873033a 0x21cc6cf881a88a7 0x16e229818f00b6 0x16e02d81f31175))) (q (q (w 0x6ec3498c3b11b1 0x63e187830b036e 0x1cc2229c6a30be5 0x82c19b461f937a) (w 0x1b8439480de8d47 0x1e46210815e81bf 0x1c7a430c6bf1a41 0x1e8c46248738f42)) (q (w 0xc2413786829117 0x7e2137c371058a 0xf0c7a248af809e 0x20c07c816a91bb) (w 0x248e13389fc81f3 0x4ca497c4e30d01 0xeba4a1c06f022e 0x258e32f8b891c6a)))) (q (q (q (w 0x26962d085a9090d 0x46c2a149a98f2a 0x256a08dc6cf0a0e 0x29b2025ca050096) (w 0x33c18f49ab8f96 0x184473a834a935f 0x19043698a271df2 0x10fe06e843e8697)) (q (w 0x1b443458d070e21 0x25164a287869367 0x844dbc4631a05 0x1e043d68cc90002) (w 0x34bc27b84870f2e 0x12f468147818d22 0x15fc007479788fa 0x15fe0018096801f))) (q (q (w 0x38cc5b047ad8a1a 0x211404b8771138f 0x24ca3b8c5490f5a 0x1a943488b610e36) (w 0x21c4260813b1816 0x157c22b84bf0ee2 0x1d042a487ad012e 0x8a448a413b8a96)) (q (w 0x12fe0678eee8453 0x1e4a260c1d1062d 0x157e191889f0822 0xc5c17b81d109e1) (w 0xc1d188590636 0xddc1b38ede89e3 0x6245618a671866 0x13c4020810d1262))))) (q (q (q (q (w 0x162c42a893489e3 0x3a4447b46a5886e 0x23a447884f08e37 0x22042fe8b650d4a) (w 0x152c09d82190e02 0x1a9639d89c689e3 0x1c7c4a786650f01 0x15d453289b31dde)) (q (w 0x17f45f58b650ad6 0x1a9447488ff086e 0x1c044408b61077e 0xe8c10c813b113e) (w 0x152c19184f10e76 0x12d44988b6489e3 0xe9c1b1813b005a 0x206a2fec4f10006))) (q (q (w 0x4ec2fe88bb1262 0x13c627883a706c6 0x29f42fec54b11d1 0x19fc3f646a591fe) (w 0x1d741fd83f90316 0x3543c7874d076a 0xc1c2a588e90f96 0x270c22181c30d4a)) (q (w 0x337c55c870318ce 0x864191889f0b96 0x1c4c27882e50a82 0x110e47f8b870276) (w 0x1a96022804f1a05 0x1a9472483bb1461 0x340a3a0c323113e 0xffc231818b00da)))) (q (q (q (w 0xeec143875d08fe 0x1d344a287af0f8a 0x1a943a08ddd1c92 0x353c21f80d514fe) (w 0x1c0c3758323113e 0x8642fe813b0e26 0x1f0c1dc8b60850f 0x24ac2be873b1dce)) (q (w 0x177431f84a90ede 0x3bbc28c869109ee 0xc2c1b2854b11d2 0x227c38182871a96) (w 0xb942a086eb0646 0x2e1c09d871309e2 0x2c6a143c44311fe 0x227c13b832909fa))) (q (q (w 0x19f405342778646 0xfe43d18b11031a 0x18dc70b827707f6 0x1c4c5518286814f) (w 0x9de09d84f105ca 0xa1e2ed850b12dd 0x14ac083843b134d 0xd9c2f0864b021e)) (q (w 0x1e8c191889f06ee 0x261c411410f8b3a 0x131c5da810f16ca 0xd8c0c2828711ee) (w 0x1c4c1648eaf07fe 0x147c37589250276 0x21c45c384091186 0x43e1d1800304ee))))))))) (q (q (q (q (q (q (q (q (w 0xca607781951045 0x4ec38988b7021d 0x4d643b8134821f 0x340a1dcc8ff10e2) (w 0x1d5410f8423009a 0x2b3c3c38a2b0822 0xddc0a9836702b2 0x3640698323113e)) (q (w 0x1c4c5c388ff1262 0x13609d827710e2 0x55c1dd83b50abd 0x33b469781b90592) (w 0x3bbc28c869109f2 0xee4194881b009a 0x43c47f88e9086e 0x9dc4388713170e))) (q (q (w 0x12d2026c54b0276 0x43e09d80030592 0x2d845b2836310d1 0xef4719818907f2) (w 0x12d402686b9021e 0x54e016813b0006 0x4ec00183bd0969 0x55c0a983fe82af)) (q (w 0x4ec00184b5021e 0x74c4468304821f 0xd8c143815380fe 0x1ae4311851f07f2) (w 0x4ec00184b5005a 0x6e656188c282af 0xc25a804d02ae 0x55e08788710276)))) (q (q (q (w 0x142ed850b1595 0xb438d86b90dc2 0x1609d8003096a 0xc8c44f82e51189) (w 0x13400281b8843f 0x9de09d8003096a 0x74c4c480330489 0x230c311807f060a)) (q (w 0x9dc39d88f71cfe 0xb40ab82b107e6 0x12d4026810f10e2 0x54a019c13b0006) (w 0x141fd873b06c6 0x12d401686230a3e 0xcc0dc813b0006 0x4ec25a810f10e2))) (q (q (w 0x2572002c003009a 0x13444a84033878e 0x1fe12b8255099e 0x43e3858bff0e19) (w 0xce20a9c3cf10e5 0xf0c7204157951e 0x35bc58f8ee51d1a 0x6e63698a270cbe)) (q (w 0x278213bc65f0ab9 0x204438430586ea 0x117c40483088103 0x1dec06e87cb038e) (w 0x63c5ee8e4c8653 0x1a4c17382e90376 0x26d20c7c30b061e 0xba6311871d1476))))) (q (q (q (q (w 0xba21dac3bf0855 0x1872174c6230d7a 0xf921dcc6190d0a 0xc40043c38ce2) (w 0x124c2cc43c78ffe 0x5cc45244098912 0x13a46b544118276 0x13467d88a48847)) (q (w 0x123432b86530b6e 0xf1442e442b9092 0x153c48287b10cce 0x23fc21580151492) (w 0x273a215c65d119e 0xf141fc872106e2 0x16bc482866718e6 0x13942e3859b0856))) (q (q (w 0x1a0c34485d909c2 0x15340c288cf11fe 0x2ca215c50d0c7e 0x110e27585c709ba) (w 0x2cc140805709cd 0x1ec2218ad3016a 0x1dd4184445f90e2 0x31cc53083210ea6)) (q (w 0x9f411e4489824a 0x256c4528e950cb2 0x197c5b5848902ee 0x143446788ff120a) (w 0x32ea244c65d10e2 0x378439a8699178e 0x212402b80ab0912 0x54371854f0cba)))) (q (q (q (w 0x21c403d844309da 0x254c2b440ab830a 0xa44100815d0912 0xa0436f8497085e) (w 0x4fc05580ad0106 0x5432e854f0dc6 0x13842dd84ed0d02 0x110c31f884908be)) (q (w 0xfd40c2887100f6 0xb241f982c50576 0x14342a6842b0562 0x1db431f84231002) (w 0x1a4425f843c8157 0x10dc21685dd1036 0x12c462413f91f6 0x28741df83071d5e))) (q (q (w 0x183a0aec69301aa 0x1dcc54c428180f6 0x229414088710592 0x23fc482861102ba) (w 0x33c4008185119e 0x1cec47c415d8d16 0x1a44289815d0523 0x57621684230dd6)) (q (w 0x1a5c45282e30179 0x144c52a86d91a7e 0x11e205ec8cf11fe 0x23042b38067009e) (w 0x2d7446185cf017a 0x2e14272873b120a 0x1bac16487c90bb2 0x231205ec42d11fe)))))) (q (q (q (q (q (w 0xefc50e804b060e 0x10ae17280d50c22 0x229421582911209 0x57405e88710502) (w 0x5ac0b380830196 0x233c47f80cf01ba 0x200409f85d30a1a 0x1c1438386ff0846)) (q (w 0x10b440d81850c7e 0x17643f740bd8156 0x145c1fa8ad709ee 0x10b405e8bdb0a32) (w 0x18fc46788ff0dd6 0x2f605586ff0e0a 0x266436c85590e41 0xfc41b283710bb2))) (q (q (w 0x33ca065c61107ea 0x7944cc83410a9e 0x1adc43881b31706 0x230c2e786cd1d2a) (w 0x2d7432e84750766 0x23fc341868907f2 0xb9c1718611119e 0x5765c788a50616)) (q (w 0xfcc1628e9714c1 0x1a3c1738e7502ba 0x241430880cb0616 0x10cc28688cf11fe) (w 0x108c400813f0522 0x2ac38287070dfe 0x32e05e81850c7e 0x21c421582811149)))) (q (q (q (w 0x57606788cf11fe 0x89c18384031209 0x57416487c908ea 0x206c2f38291120a) (w 0x174c05e80cb01b6 0x1bfc2118801027e 0x18fc05587050e0e 0x1cec38440ab830a)) (q (w 0x1e42c140bd8dc2 0x39540ff8157067a 0x275c4688a07036a 0x21243b7870f034e) (w 0x7ca065c58f11f6 0xe8c1cd413f8a8e 0x576122887082af 0x241a0b3c9611221))) (q (q (w 0x1d44018a5b0602 0x128a0d3c399103a 0x10c429681dd1c5a 0x3cc52d8a51120e) (w 0xe6440e857706c6 0x1b1c43881a7135a 0x14ec09941a7935a 0xa9c39887390826)) (q (w 0x1e4167823d13be 0x13641ec81a703a2 0x1b1c079800d072e 0x69e3f18906801b) (w 0x6ce079831703ba 0xc5a006c9ad001a 0x3451e815703ba 0x26442f1400d81e6))))) (q (q (q (q (w 0x241c21b858b048b 0xc5c35781b503ba 0x3cc1d18a3d0636 0xe6454e881c83bb) (w 0x7744d681b306c6 0x7cc475800d1222 0x360f98549027e 0x6ce1d18a3d0635)) (q (w 0x23ac18d852d034d 0x39417b81b3135a 0x4fc00685490fd6 0x9c411341dd83e6) (w 0xc644388a37036a 0x241c06c852d15a2 0xa142bb8049107e 0xd8c1cc84d9103a))) (q (q (w 0x1fec099806303ba 0x2dc485884d0226 0x39417b81b3135a 0x342a488eb0fd6) (w 0x2cca0eec13f03e6 0x5142b281670d8e 0xd8c1c584050826 0xa0652d890684e3)) (q (w 0x15dc138831b0a5a 0x7741f689c51dfa 0x2f2c0d989ad11d6 0x15243f580e505ee) (w 0x360f9813f001a 0x258c1b783831351 0x13a44b089771dca 0x6ce32f86d30aee)))) (q (q (q (w 0x23ac5b78e5b120d 0x7762028317036a 0x9c6438806b195d 0x6d40cd880303ba) (w 0x2d520eec405062e 0xaa4093809f0d62 0x11a408b80610a0a 0x21c40358222824f)) (q (w 0x49c148c1e50412 0x66c40181dd1212 0x101418b81b50256 0x26c1058280824f) (w 0x23ac0098127114e 0x7cc77e800d027e 0x396a04dc131025a 0x77618b8127836a))) (q (q (w 0x77448381d304e1 0x351a0eec317036a 0x1e1c483427180d6 0x21c41a481d3036a) (w 0x103c4d6857704e2 0x24240ee8a3d09b2 0x66c4018efd0026 0x77608b8b15114e)) (q (w 0x25841568b271221 0x26b4107857700c2 0xd8c51e84d90826 0xc6a138cefd0026) (w 0x27a1a0c69d0d66 0x1845aa8621055a 0xc5c0da83410522 0x11a40cd880304e2))))))) (q (q (q (q (q (q (w 0x4c404d81dd0d96 0x4fc4758117025a 0x2aca04dc1f3001a 0x258448887591646) (w 0x13644d6881d0aee 0x28f41cc83970716 0x6d43fc409f86c6 0x21c404f8317082a)) (q (w 0x4cc031807300a6 0x20bc160412d8026 0x18ac6e2852d0e4e 0x1b2c30e8b550c42) (w 0x26b20eecaa708d2 0x9c61d1852d0502 0xbd41128be31499 0x4c0ee82c103ca))) (q (q (w 0x24f20eec8710562 0xa7c6e2889b0286 0x7940308b550c42 0x9cc60282210b9e) (w 0x21c40ee81b50622 0x1b2c00480130022 0x620eec2b108d2 0xbd421b82c1046e)) (q (w 0x77422e898b120e 0x106420a812f04e2 0x4b4077881d0026 0x6608b88eb08d2) (w 0x83c04f80730a01 0x4b400c84d90626 0x45c475801308d2 0x30dc51b87928033)))) (q (q (q (w 0x20fc06c80d30eaa 0x26b440e82850aee 0xd8c51e839909b2 0x21c204fc90b0ff6) (w 0xb4c16788031512 0x9c4160412d8562 0x11845f1881d05ea 0x88403581b51006)) (q (w 0x77615881ef1d16 0x1914321856f02c1 0x2cec40e8beb0d0e 0x200c077890709d2) (w 0xb6c09983430e3a 0x77443880731316 0x27c20a82b1025a 0x2c5445380191212))) (q (q (w 0x45c02080130ff6 0x9c4087401991d6 0x200c48881b3135a 0xb6c2eb871d06ba) (w 0x1fec20582d51316 0x49c160409f9216 0x49e38e82f5120e 0x17c2a1872907d5)) (q (w 0x184c1d6885f0d6a 0x9c409382630396 0x3bc40e809f083e 0x45c00980730266) (w 0x145a02fc5fb0646 0xb0406781b51e16 0x241a04fc2710636 0x2074012846109de))))) (q (q (q (q (w 0xb8c3498695013e 0x21c40f784a10656 0x17e1d9801300be 0x27e401806317a9) (w 0x11844a18133036a 0x49e08b801301de 0x45c4a1809f0265 0x18404e8668813f)) (q (w 0x794165880300de 0x1b2c08b82270446 0x7641ec85cf08d2 0x27c0678abb120e) (w 0x1872037c013036a 0x2b1c2f4840b16e6 0x15ac4d6871102f6 0x200c2798515155e))) (q (q (w 0x1bc1ae806b0d6e 0x241c2e781d904c6 0x33c18a83111576 0x2400981b5013e) (w 0x49c40e84690d96 0x18845aa851c80df 0xcac2a181e5025e 0x14b416082e30d6a)) (q (w 0x11a436583b3022e 0x8743cb409d954e 0x6fc2ba832b1182 0x3bbc55d858b0d2a) (w 0x33c04e8907086e 0x49c40e806f062e 0x24241d9890b0082 0x106475801900be)))) (q (q (q (w 0x2d5420585d71b89 0x4c553823d0c42 0x6d455d406f8412 0x241c067806f013b) (w 0x21c4039845d0266 0x242436584690082 0x23ac00c811700be 0x18409783408083)) (q (w 0x45c36584690c42 0x1cc657887080bf 0x74c438406f80c6 0x1284093c907013f) (w 0x184067844f1576 0x1860da806f0266 0x9c419582e30581 0x3bc438881d03de))) (q (q (w 0x242403083170692 0xaac154829d00be 0xecc08b804113da 0x1b02020c8eb0032) (w 0x3bc40e809d04e2 0x14c4838133019e 0x10445385cd0416 0x6447581170026)) (q (w 0x7cc09f800d0136 0xf642bb81668083 0xe641cb89ad103a 0x640208363147a) (w 0x4fc0f988eb0136 0x7cc2a4800d0026 0x3bc1cc8316801b 0x39417b83188027)))))) (q (q (q (q (q (w 0x1061cb81d68033 0x107c20c82f50ced 0x4e0c98013004a 0xc6a02fc11916a1) (w 0x32030c69b0d5e 0x6b449b806f834a 0x105a04dc9a1062e 0x2761ec8263165e)) (q (w 0x45e2b58a850a41 0x45c677412d8092 0x6d40ec8907034a 0x24dc15781a4822f) (w 0x4be18b81ad001a 0xb4c09fc48f1005 0x1ad408b846704c6 0xbd400689370d42))) (q (q (w 0x21c418b81ad0136 0x27439e89ad025e 0xc5c0d680610256 0x26b204ec09b05ea) (w 0x2740ec8157022e 0xc5c0d68937001a 0x26e04d86b50d42 0x2764d688530019)) (q (w 0x268435a812d120d 0xc5c0da81a5090a 0x229a08bc00d013a 0x66c09f412d95b6) (w 0xc6c43882f5112a 0x1d0c08b852d16de 0x26c18b809d0dd6 0x12dc5df8094813b)))) (q (q (q (w 0x267c0b18035162e 0x4c44a8b9104ae 0x1aea009c193062e 0x2562918b6115b6) (w 0x25c47894117801a 0x152c08b82f31b26 0x4ac097c1cb0982 0x6b45f489ad0136)) (q (w 0x4fe04e819f062e 0x2db408b82f30049 0x26b404d85c10a96 0x67c18b81ad17d2) (w 0x4e04e813f0026 0xd843c484930285 0x27b42e1826305be 0xe44418419082a))) (q (q (w 0x4a4088848b0082 0x96179819f022a 0x2c40a284930141 0x225403e80cd0b86) (w 0x95c13980530916 0x3c4c5a8833d0062 0x14b458b80250266 0x45c1798b490d3e)) (q (w 0x26c030812b0a96 0xc5c0d68be9135a 0x4e009809d033e 0x4a012c54b022d) (w 0x67c5f489ad025e 0xc5c0d6812b013a 0x4b448840138136 0x1cfc3fb4031801a))))) (q (q (q (q (w 0x6d456d8b61131a 0xc35d8b71044e 0x32020c8710a46 0x56c5b0409b8006) (w 0x152c04d88451022 0x2760cf800d0a46 0xe5c3ff806b0081 0x67c0098a3d135a)) (q (w 0x34001800d10e2 0x15b2020c09d0a96 0x10439f80030a96 0x944d64041801a) (w 0x1bea012c013147a 0x67c020802504c2 0x34291854d004b 0x6c442240418a1a))) (q (q (w 0x7942278b2a80d7 0x210c6dd85331212 0x2bea04ec8a7021a 0x19c44538909021a) (w 0x2742cd87350cba 0x23ac157887109b2 0x1041cb806b07b2 0x10600680250026)) (q (w 0x27640e81871005 0x14d432085270df1 0x244448588a70da6 0x26b41b1800d0ff6) (w 0x4c0128041147a 0x26b438a80308083 0xc60128013147a 0x205c058c5a50a5d)))) (q (q (q (w 0x33637c86fd149e 0x16940518cb10841 0x45e324810d1216 0x242422781e51e51) (w 0x45c4a485331b76 0x4344268641120e 0x1b145784117914e 0x1b443468df51212)) (q (w 0x15e408b86f70d1e 0xabc43880cd0ae2 0xe2c1cb83630ff6 0x4341cc881d080e) (w 0x1364142800d114e 0x1040188911109a 0x4c51e89ad004a 0x96012800d034a))) (q (q (w 0xc0459d8641120d 0x103446640318596 0x197c24c404192d2 0x22ac22b80411222) (w 0x6d41b189ff120e 0xf6c484800d1696 0xbcc03781b109b2 0x4c51e89ad004a)) (q (w 0x1cfc12f8be68083 0x28f43ed89ac80df 0x102066c00d0026 0x33447b41178a96) (w 0xf6c037811711de 0x67c001806b09b2 0x4c01282f30082 0x115c24c4013801a)))))))) (q (q (q (q (q (q (q (w 0x1bc4d688f70cbe 0x9842fd80f702e6 0x4c0068003033e 0x168c1e78790804b) (w 0x2ab442b8d6f102a 0x3dc00188f10ff6 0x4ec4d6865f0da6 0x3400180251146)) (q (w 0x2a22020c01301ee 0x56c43887ff16e2 0x1045b0873f04be 0x148c00180251146) (w 0x34130801301ee 0x3dc00681a5033e 0x1cc43840258026 0x1be179827e8083))) (q (q (w 0x1ac04a873f02b5 0x11344d688eb033e 0x94477806f1146 0x4c07b809b10b2) (w 0x19044764095801a 0x21c45b883011676 0x3363ff86c50df6 0x45e27484a710e1)) (q (w 0x14b408b807305d1 0x3345b088ad11da 0x23ac0cf80950ffe 0x148c3fd844d135a) (w 0x34478806b130e 0x94477806f1146 0x4c07b809b10b2 0x2d426980a0801b)))) (q (q (q (w 0x66c12a82d90baa 0x904438401380ea 0x67c1e88910804b 0xd5c29489a680d7) (w 0x1f4c3d38a6b09c6 0x6f40d187490b0e 0x13f417285030376 0x11e2039c36d09f6)) (q (w 0x1a40148a0b1396 0x25e40578b110f26 0x13ec494836d00e6 0x140c3fd868d09fa) (w 0x1ec2039c2e50c66 0x114427286970daa 0x11e423e8aef0f6e 0x1a4645802903de))) (q (q (w 0x1ec4272877c812b 0x26e36986d50dde 0x19045388ebf174d 0x130c04d86970f6e) (w 0x41c59685311636 0x1e543ef80950e9e 0x27f4674878f0f26 0x18cc2818979015e)) (q (w 0x205c65b409585ca 0x1f7c10d86970da6 0x1e3c3ca8e210f66 0x6f40dd82e50346) (w 0xadc23982248137 0xcc04d87d303ce 0xb9431987fb08ae 0x171447c40a180e6))))) (q (q (q (q (w 0x3361a28c98815f 0x1c94287894511a9 0x28e208bc82b086e 0x7f4113412b8232) (w 0x4b63c281bd141e 0x1b0a097c02704a1 0xbcc63a833903fe 0x2240638a2e827f)) (q (w 0x206a063c257049a 0x206440e80030a92 0x2f4423081890287 0x55e17982550396) (w 0x122c454817d16c9 0x4ac51c81110312 0x55e36e826102ae 0x46419a813f16c9))) (q (q (w 0x1e444681330242 0xbcc07981d11152 0x2d92090c6c9030a 0xcfc06484cb090a) (w 0x152404e413f8d92 0xcfc07284cb027e 0xfb409084770222 0x55c0c486dd0d92)) (q (w 0x152c3e7409d84c2 0x23a476688fa8243 0x26e44d688fd00b6 0x4640c4854b16ca) (w 0x23b44de8d26827f 0xc09088ab063a 0x2d9436482f316d6 0x98409f81190a96)))) (q (q (q (w 0x2a34695413f8312 0x1d44de8ae50672 0x1fac0778083018e 0x44409f881d1006) (w 0x98436482f3022a 0x61404e81890316 0x3bc07b8142818f 0x2f5c10a80530266)) (q (w 0x2740c480c716a2 0xd7a029c6c9030a 0x58c13185b90b82 0x1b0c18e803516da) (w 0x3bc5d6848b08c2 0x614179826104fe 0x27602980170d92 0x60413080ef0995))) (q (q (w 0x2760888053013a 0x2740c4854b16c9 0xf84514409d8232 0x2c5c2b08163191e) (w 0x11840308b6d1556 0x2eb41c986c316c6 0x7c08889b901de 0x17ec0c283ed05e6)) (q (w 0x27408c8053002e 0x31c04e8b5e818f 0x12b45398358813b 0x2aac2b180570b2e) (w 0x11841938677127e 0x2d7c4dc80ef16c6 0x2ec1a7818505e6 0x2d4c5eb83ed003e)))))) (q (q (q (q (q (w 0x17ec04e891d04ae 0x363c2aa40c780a6 0x24fc2c085c1028e 0x3bc23083270192) (w 0x7c05d834f0d92 0x7e2fd891d04ae 0x2ee2a4818916c9 0x7c36480c9090a)) (q (w 0x614029809d018e 0x62400d413f87da 0x7c09f80f301ca 0x14c04e827f018e) (w 0x6e0c283ed05e6 0x237a00fc54b0175 0x14b42308ab10456 0x27ec5a8833f067a))) (q (q (w 0x14e077826105e6 0x238c02d8b0d16c1 0x2762a4854b05e6 0x152c03d818b078d) (w 0xfcc11340bb8a92 0x6d405d8871013a 0xfb402986990cf2 0x26e44d680ef0036)) (q (w 0x48204ec063003e 0x22ac0ce80bb8006 0x2ec2c140c78232 0x276094809c8177) (w 0x6ac47d834b11d1 0x1fec00d8b6116d2 0x31c08c89b9135a 0x61404e854b0266)))) (q (q (q (w 0x26b200fc01f01de 0x2e142d383c51272 0x46400d891111f2 0x26c447c409d803e) (w 0x14c36686cf1212 0x207448880ef0266 0xfb400f809d0312 0x2d9200dc01b030a)) (q (w 0x1b02029c81b005a 0x1b844df409d84fa 0x229401686ba818f 0x16c42d980148243) (w 0x4842f688a6827f 0x50e5d483bd0766 0x2aa20abc96b0e21 0xc470415b891a))) (q (q (w 0x5ee001892482cf 0x320bec5ad1491 0x1aa419941818e2e 0x67631a81fa830f) (w 0x2d320d6c1911a49 0x3435341b18d8e 0x6fe3628b128367 0x1e6203ac075068d)) (q (w 0x1b8440741d38746 0x76652e89ee83af 0x187a0eec6310cd9 0x2400941fb8d92) (w 0x4e1ba87dc8013 0x109a0fec3751745 0x1b141dc42098c5e 0x83e124896c8417))))) (q (q (q (q (w 0xf9a111c6c51599 0xbf409e422b8da6 0x68e0dd81a2827b 0x29f211bc6470c59) (w 0x190c24f42418c5e 0x9363fd82a08493 0x2e4a128c4251689 0x97e17983230b7a)) (q (w 0x21c2138c2d510e1 0x734438427385ae 0x72e0e58870839b 0x21c2140c2cf10e1) (w 0x188c438429185b6 0x8c61188870853f 0x21c203dc07b10e1 0x1dc438407980f2))) (q (q (w 0x1c6038887080ef 0x21c20e8c1d110e1 0x7fc43842338466 0x806100887083ff) (w 0x21c2101c20310e1 0x73c4384207840e 0x7560ea8870839f 0x21c211cc23910e1)) (q (w 0x814438422d845a 0x8fe11f8870840b 0x21c211ec23d10e1 0x86410a42438486) (w 0x78610c81e0842b 0xb7a0efc21903bd 0x86431542a18432 0xaae10c86288553)))) (q (q (q (w 0x307a03ec21900f9 0x18bc3f040118022 0xab60da89ae8433 0xabe296809f0be9) (w 0x17d42f7827d03bd 0xb2e2e88d8c84fb 0x17da167c2f31341 0x2bb424542d38d7e)) (q (w 0x1b3c29f42d580f2 0x9cc03b80b485af 0x8142454077810a 0x1d8c357822285b7) (w 0xcda16fce6b1b42 0x235214ec1ff053a 0x6f421b87870fd2 0x8cc6c8848a85d3))) (q (q (w 0x2c3a119c0790082 0x2e943c942fd840e 0xc4e330892e8623 0x24120efc03503bd) (w 0x148218ac9030a6a 0x2fc540431d8ea2 0x1acc57540bf8002 0x40419b833d0766)) (q (w 0x169c36682070bca 0x1d540348224864f 0x42c4bd83711de2 0x23741648eaf020a) (w 0xcce2d383c51bee 0x1e3c3c280bf0295 0x231c3698491150e 0x307421a83330e26))))))) (q (q (w 0x2fe29187150b4e 0x52c00080691501 0x199c4fa43338f0a 0x38f457e810116ae) (w 0x307421a83330c96 0xc8c13087150b4e 0x1fec1918327017e 0x152c45340bf898e)) (w 0xc05f8b8d1146 0x17f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(2,1139534415144869943),(3,391858251249393671),(4,869289845570240645),(5,8265132223261295313029),(6,1581108),(7,139103322218702),(8,544759510679549847462585925767),(9,9002812817429047550013),(10,14631420108),(11,127008962437172),(12,134151425646644),(13,100609676443681),(15,1013410525834805281),(18,1044926384022028328),(22,16980287575),(23,954846144130785364),(24,1108008662024396817),(25,47832715681845),(27,14228693133),(28,869299743725289634),(30,562985691710398505),(31,59243416400319521383055493),(32,9195020328),(35,6241755206),(36,666601471106318388),(37,34088551882759),(38,1139536065151549495),(40,9408911456361728368806),(41,139102583488540),(42,69823350833181),(43,13825794191),(44,15436669071),(45,125908443381812),(47,1108003718115483700),(48,138001326964788),(53,1144020419029229623),(55,127005875036212),(56,79723788034088),(57,2535563670042023307063261978239004),(58,882795697455374469),(59,7674624745369370665000),(60,9195003944),(61,9731907624),(62,648593671881523241),(63,77380661420828678753353901),(64,1031427681042202664),(72,123708816728197),(74,170158797496191016096713069973773792608284),(75,1013427578131193942),(76,76775866388575340004229286),(77,93545788374981541011788343679554911893700438659506213),(78,9003078564448323346484),(79,125905154768936),(80,170158797496191014887971717799881713426460),(81,2150158270771006118244576951386156),(82,81917643235378),(83,79328026404319145611983735630411063452286908161499140),(84,262463237855265752723526688774),(85,5132036479801309560133410617729057),(87,1008923970583928887),(88,47834259382294),(92,9445881489759759859872),(93,123707340284036),(94,9408979022453854183644),(95,1040401339756765237),(96,32039855016569794759639046),(98,76473634987712128990503090),(99,9445881522748867059900),(100,74357940782199408342237236),(101,2854839790384094574023949667506629241968533557),(102,69826370838587),(111,631425893596650097140116676770),(114,10000425012),(115,123159597719686),(116,571992890830880815),(117,8560329705974398378119),(119,10537312308),(120,4685927909966066728996),(121,10000310324),(122,131407076188334),(123,14295408692),(124,66497856775238581174181940),(125,117108525670452),(126,14905446628855973863456),(127,954848892909838389),(131,14647106643980540108804),(135,77380587633871626777886892),(137,123159731953796),(139,9445872431976057053225),(141,999917328065290387),(143,35738154885161),(144,139102583701558),(146,46733271146501),(147,1008897032951595048),(149,9408807852128613974068),(150,982955222527477637723346812969),(151,3099219652964123844614),(154,32040260844932268604956713),(155,5839142919),(157,139103321989175),(158,5152252032179510928849073786224787),(159,140202699579596),(160,77380661294731186580938902),(161,139100435259455),(165,218259367059460),(166,563010433339367465),(167,851235858467405865),(168,37480611536681379444596764),(169,572024226576769071),(171,626471413061293559543624073380),(173,76472121976357778191696012),(174,1044931881580167208),(175,4686036005156035575874),(176,33551491928950896100589612),(178,5111711971772292256281481385705525),(179,8322211907),(182,30239925477403),(183,30239925542919),(185,139103321989303),(189,8322375767),(190,1148541615004549206),(191,118211661455526),(192,106113677303829),(193,262470492369517728868474404903),(195,8191322751510859112615),(199,262474420603596157827177324564),(203,7121298999746992775313),(206,105561505751093),(209,2150150837085366486082543937691666),(210,15034122327),(211,1026943868732088372),(212,1153027620231053457),(213,876630),(214,86321730297989),(215,9408708775686329204896),(216,1153061707776221399),(217,950360136756658228),(220,38388006936221094873940033),(223,9445881522747994726607),(224,68726255165485),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608649),(229,95118829191208),(230,95118829854760),(231,125905692565544),(232,90718635196456),(233,139100167577652),(234,125905155432488),(235,77078356084380281809150114),(236,9076667379610174193814),(238,38085258954455229361668140),(239,774709855079800873),(240,1026915284114505769),(241,1026915284114505781),(244,139099228053556),(249,14362878038),(252,262460819745340580137078677510),(253,77380661420844620061180066),(254,563009331411722260),(255,100617059360808),(256,96218475716648),(257,127005338427432),(258,100616522227752),(259,127005875298344),(260,37782953514402599168942084),(261,77077581330138584218648710),(263,88255274563524378078126120),(265,549493036447866899),(266,1035923583015108649),(267,1035927981732978822),(268,21104030036376312076124459336202666028),(271,2028401911310838202873178616905734),(273,5172633488774476053746941877870742),(276,15301697621),(277,572025876515356719),(278,128104313167912),(279,77077802691066369758724286),(280,128104984272936),(281,9076847523593658114088),(282,1148557007093506231),(283,11954053169646232191025),(284,128104178720808),(285,56631627538511),(286,792724804889280552),(287,1044931881714614312),(288,32946955209650384962371588),(289,1044931881714384936),(290,626473226744986173654161719332),(291,33247747683392912806502438),(292,454905897119252521),(293,9408884439713444389047),(294,32038858757263130502414340),(295,1148557009173881015),(296,314468809981099632956199591980),(297,307041168638452088749129302044),(300,562980193548083220),(302,609133602644171254339820191764),(303,1148518521837371444),(304,163),(305,102266259734690),(309,563017027993190445),(311,495431696695836717),(312,106114751766568),(313,97318390079528),(315,69825901084710),(316,4949474988141426546028659145416852),(318,604184865318429929678664278057),(319,127005875388551),(320,106114751782952),(323,77078356151939224693080148),(325,382836208453361669),(326,3911164658871674519556),(328,106114751537192),(330,572013781216280623),(332,68725651234869),(333,2535563671855448907461402672087084),(334,824256050333138984),(335,128108608659496),(336,797232803100098601),(338,103364025548837),(340,15638233129),(341,15638249513),(342,9002857882560231677973),(343,8560320698773867495464),(346,563005484463325237),(348,4362461201),(350,262473816915472123455556984870),(351,123155839623302),(352,1098981675118133300),(353,414377898989232148),(357,563009331411722276),(359,117110606323764),(360,2150098843603716459575852614696964),(361,8707894651364685938852),(362,7932924201695576113192),(363,118209782366374),(365,824250550828695592),(366,563006585048571945),(367,631419243692949433795942473878),(368,52231164887063),(372,396188268370608367459728007209),(375,2535563671855190644012429787316228),(376,563017027187785773),(377,12282388532),(378,12550823988),(379,12013690932),(382,9408879915220948369448),(383,623993416772075996859885322293),(384,135255298482193),(386,563005484463300661),(392,262472003526792244406432153644),(393,7248601167),(394,9372081014205542219836),(395,103365100077108),(396,1098976176620339252),(397,1098981675118002228),(398,73752592523259295636291636),(399,9002857882567748780084),(400,21103644618595827572617410329906200629),(402,20771337619648388793038054755519529001),(404,4426847663265612803683606391319378869554053141),(407,490921499461754888),(411,104465886920854),(415,1107989974219931700),(416,124807187431476),(422,1148541614736023735),(424,6752183931401853780031),(426,7822284264151601283133),(428,123154966519841),(450,9445881489758954471581),(451,720658413684129860),(452,307041168527758110209454997532),(454,1026943868731949116),(455,382838957366747165),(456,9002853371271070253108),(458,68726859538480),(460,106115556941876),(465,16980549684),(466,139100905906228),(467,139100905775156),(469,74357129229051205103435926),(471,67627347927078),(472,1135011021691519029),(474,572025876515315765),(481,77077839584536922911359158),(483,117661972430864),(484,571990141984759834),(490,69822679785494),(491,35737819275296),(495,15089999660526313381934),(503,4058747614811174461495),(507,69826236514351),(516,1008927826794635420),(520,1139534415145738326),(528,37782953658532082238308398),(529,7248289809),(532,9408879933364500881543),(534,382843356084346909),(540,14942245543610643791878),(543,55531041890309),(544,11953940565911115702276),(546,860288146155643045),(548,125358554316997),(549,116561924366468),(553,70126147029229946415054908),(560,783716505988866100),(561,12027736550504854511622),(563,140200686117036),(565,77078245480472634096861318),(566,824241203704553566),(568,631425893670464097783578378397),(575,1567320846287626268),(576,963886877013344311),(577,633902378470167533839113682996),(578,16443416628),(579,15053020595190753755202),(581,9798992004),(586,15436783718),(589,2150145887743245451231439786057734),(597,73753035317191155404906702),(599,8523669591),(601,68726255427604),(604,73753035317191154599231637),(614,134702926586022),(618,1751958533525987372),(620,869298643609600052),(623,76775607881924838671229073),(631,90716488089685),(634,32946955232168386186657838),(639,14647120165776485146642),(641,391843407506776071),(644,8523669571),(653,17946728128607861300258957993456386094),(662,16443547700),(666,69827377856572),(667,9408884439714182652111),(668,9408965508355027689662),(670,139654017433791),(680,68725852823612),(683,8781690635959162945719),(685,59380540940373),(686,572017632728301606),(687,2150079035656135283372299070357508),(691,26391030841351),(703,1013427578131193941),(705,100615448461398),(709,6936430685860395515956),(710,16040190086),(712,8523825199),(713,2535571091334512887541831674511366),(730,35738289086493),(735,981902380739707084),(742,968374536339898420),(748,7248404528),(749,1148557008704381135),(757,103908211351581),(761,1062977070777794724),(764,76473561164705937688625340),(766,123709420126292),(768,4612109407376003186714),(769,463901001746030614),(774,631425893596569014752557375636),(778,609138741169524748726241124502),(781,1071984270166769830),(787,77075773310486788989911072),(793,562979093835259945),(795,56630687752199),(796,4989943235027129909632001013784612),(797,2398355985748178935849),(798,463906499438485545),(805,980486898419909052674674737193),(806,314474552710721136029979852844),(807,4697759751),(808,13429788191944442740780),(813,138554371571884),(826,131407076245678),(849,69218124440399974285623348),(850,55531041775623),(861,117661972742198),(864,1098981675453677620),(865,851275997957562420),(875,55528558764037),(877,68724845813801),(884,1148555905367113890),(896,117661972824128),(903,1153060608667254972),(908,116011228913830),(914,454910295165706260),(917,77380587431177754084917405),(918,347128892706028806309425747027705940336790),(923,4685936901221664596009),(932,1751936540138848260),(933,37480722248663321169739820),(935,1787965337157812228),(937,1751958533056086060),(938,1823994134176776196),(939,1842008532686258180),(943,262473513872351464558688509956),(944,38386826159930250604445725),(945,1148524020133937302),(946,262463238002884740209226858500),(948,1008906377928097845),(949,77077286011077369048580149),(951,633896635039470614642577350709),(953,4575220423376289267740),(956,3219749),(957,3252517),(959,2150183025642303247206571399487492),(960,1182078347511074713879857831663255667318620200),(962,3252519),(963,55531511914532),(965,1769972931565568044),(966,1148557008100139191),(967,1783483730447679532),(969,1819512527466643500),(970,1842030525603495980),(971,454910296910757896),(973,2474706541639984282934696663859250),(974,631423777755100324211444867222),(975,35738154827823),(976,61026586763311),(978,98417364082708),(980,3252549),(984,14942340130748496445506),(985,218259904036963),(986,14610298737421724516418),(987,224307217989731),(988,722987208486467894123423760388),(989,262473513614020486333089488900),(990,2400521),(991,21104029996756488199997204863417532462),(992,2515281261345102890347479655743508),(995,47832447229990),(996,59378997141545),(997,14647097636781151133702),(998,50583239294995),(999,954863736451006548),(1002,307042076661112988414421516332),(1004,69825901346881),(1009,68726255427636),(1010,963850593599782998),(1011,572017630178107414),(1013,123155101302916),(1016,563017028798521377),(1017,2150170653798176439900062190256172),(1018,1044962119425319062),(1021,67),(1022,1153060604707446836),(1026,50583239294981),(1027,824228557710147671),(1028,60480052314163),(1029,55528894210053),(1030,9408979014204631015586),(1033,1076464776828543126),(1034,69826370822199),(1035,4612240021110173220910),(1040,77380587498685011130130452),(1042,572025875844210733),(1043,131407076245671),(1044,633902378359595112352035946518),(1046,8389304397),(1048,572013781216305193),(1049,15034138709),(1050,9408979015304142626978),(1051,77379554359468629844836509),(1052,15033565265),(1053,123154966888496),(1054,69823350775840),(1056,9335115478367811158180),(1059,139103522553943),(1061,1328598175166021636),(1063,5192928283521803732410460347547836),(1064,572025876515356727),(1067,69825901322327),(1069,633901771608636008055622369300),(1072,8707908164913421000868),(1073,572013780746477605),(1074,68727664648261),(1075,9335151509363181977757),(1076,9408979022453115682973),(1077,633902378470208070085325897885),(1078,77380661434359820144066734),(1079,2150098845719558045365482201071620),(1082,562985691106353184),(1084,9445872513899338244253),(1085,35737685065757),(1086,6375989296),(1087,20771337580030680758415507527043284998),(1090,562985691710398512),(1091,9335065932723589333078),(1092,33539064520726),(1093,136127403461629531132149080333460577779718),(1095,9445881518899636977883),(1096,122608030015634),(1097,9408979014206778474653),(1099,108312969576589),(1100,86321663098964),(1101,1148538315932745878),(1103,1491011),(1104,88859848212345678522023959),(1109,125906363392052),(1110,4686036002956542230557),(1111,262464748901864310168371920935),(1114,563009333223759925),(1115,47833118335029),(1120,32039670540121858879045636),(1121,139103657705574),(1132,2150098844208105591415719610859524),(1133,2150098844208105591415721020260358),(1138,1918587496001439842308),(1139,887309742778802308),(1145,292768063861006357),(1152,563009333156831302),(1158,8302016734450324480084),(1161,77078245444448234050519202),(1163,38387305910391853193617452),(1165,1918587497101152796676),(1167,441403896880578610),(1169,270246217769164845),(1171,572025877991931983),(1173,307041169708493860410606764060),(1176,35738154885149),(1177,56631157776466),(1180,69827377741886),(1181,69827377741879),(1184,67625804152854),(1185,968361890748178567),(1187,463909248217432086),(1189,292763116058705949),(1190,1130504121851306078),(1191,69827176489022),(1194,66498963579883003948712076),(1195,67624126308374),(1196,51682885394454),(1197,34088551882774),(1198,47832917008437),(1199,2150158270771006118245676462899229),(1200,69827377725500),(1201,69825901232175),(1202,56629546967087),(1203,68726255485013),(1207,9408979022453115945148),(1209,139098758209588),(1210,4501446951832683716645),(1211,69827377872990),(1212,30240126828564),(1213,14905446628856040955950),(1214,1107986125593690175),(1215,69827377872958),(1216,9445881522748867313852),(1217,11953940565910712549380),(1218,572024229194113079),(1219,81919253839900),(1223,103912372183072),(1225,262470492295757778017409187846),(1226,963852242866847796),(1227,138552828133500),(1228,262470492037476332793191841836),(1229,118210252169382),(1230,68725181423645),(1232,117110606282804),(1233,1148522370866495638),(1234,15053115179580162408514),(1237,982956431121395484359301439494),(1238,2064508),(1241,76473561092628545931092036),(1243,807167736949097771469946028038),(1244,139100503121972),(1245,60477233561645),(1246,1148522920622260386),(1248,116559037759552),(1249,56631627382820),(1252,1153060607593250925),(1254,116010759012502),(1257,69825901346878),(1258,9445872513899069415476),(1260,7637744768020833730696),(1261,1139514621251829812),(1262,463906499438387236),(1264,563005484463259701),(1265,172881056005580873152281374899546896875524),(1266,123156108124215),(1267,2150158272886700107562519682498566),(1268,562985691240636452),(1269,571992890495352870),(1272,69823350833184),(1273,9445881522749001547998),(1275,463926290647785513),(1278,32989040255012),(1279,68726255222820),(1280,9335097462319832735908),(1281,1842030526073356337),(1282,34088551882790),(1283,1139514621251829917),(1284,309516143055698322804120551453),(1286,5172618633494152180603390147264674),(1287,454892702644117542),(1288,124807321936022),(1289,69827377856604),(1290,571992890495377446),(1291,123615100264526885496700934),(1292,68725584339004),(1293,77380661434328480908329012),(1295,1026920778988101686),(1296,8560329707622524969126),(1297,35737819226144),(1298,562985691106377760),(1299,68727664549933),(1300,121508518387858),(1301,55531511914578),(1302,414377898519330836),(1305,2150185501824687082370019671310342),(1306,105565935550637),(1312,262463237633904823839481896966),(1313,495452588020785190),(1315,2150145892881844370974055009206316),(1319,68725651431484),(1320,563000536661000252),(1321,55531042111558),(1322,37480611536681379645898780),(1323,454899300049428518),(1324,382843355278901268),(1325,563005484463194141),(1327,515041393876433066745964642444),(1328,69825297104947),(1329,29140346839060),(1330,418870503634346005),(1331,47833118335014),(1332,9445881522749001547966),(1333,30240126844950),(1334,3911124121526621863942),(1335,391851654649405462),(1340,7674714809115379597445),(1341,21104030009140724628202379155176013868),(1343,35737819324454),(1345,5172586445541567549735895783719047),(1347,68727664451629),(1353,69825901404205),(1354,32038821863774984626946052),(1357,9445881518900643741918),(1359,1139534415614607388),(1360,50583239761940),(1361,47833118335026),(1362,495452589698629654),(1363,124807187562548),(1366,69827176489054),(1368,139650863194285),(1369,631419243840446821342454792354),(1370,572024230267854903),(1371,633902378359595160180791853078),(1373,55531041751060),(1374,14905446628856040898589),(1375,77078356084376432981581986),(1376,869298643609600157),(1377,56630687834167),(1378,14905446626656480772125),(1380,572016533216993321),(1386,463918595072901142),(1388,32989308690452),(1389,69827377684535),(1390,69825901150270),(1391,414377900465856583),(1392,134698496589876),(1393,35736879661073),(1395,68727664844860),(1398,118209782268051),(1399,68726255288356),(1401,75566055071188231870718099),(1402,15089914069593136472110),(1403,4563542024),(1404,4563738641),(1407,123156108025884),(1409,56631627538470),(1410,56630687612950),(1412,609133602644441497256705409062),(1413,9335178530961013309619),(1414,69827377684542),(1416,3099179116718851145732),(1420,562985691106353193),(1421,56630687973398),(1422,9076843046387410083975),(1423,69827377815646),(1424,9076870067985376133286),(1426,73753182895648994110242949),(1428,564567156693471044645457993780),(1430,51682885427219),(1432,9408852893623184015517),(1434,279253417023889449),(1435,14352044306644888641580),(1437,7248150545),(1438,9445881510652762874046),(1439,7181180969),(1440,571987392802971689),(1441,1040432129236451380),(1443,60480052453414),(1447,9445881522744773197999),(1448,1107986125392363572),(1451,8523265057398753345686),(1452,100616455241791),(1453,139652204838999),(1456,139652339761278),(1458,117661972529180),(1459,9335151509363249086587),(1460,69827377684545),(1461,126458200227942),(1464,954842291477291049),(1466,88859811120687052333850660),(1467,423386197956911137),(1468,141304223744064),(1469,1139516821281816738),(1470,20771662155538044358540889757403488302),(1471,959372835784204340),(1473,292763115857453076),(1474,16980377814),(1475,139103523487844),(1477,238715522014035976),(1478,69824827285557),(1479,32989040254996),(1481,9408663734191759048854),(1482,69823350931488),(1483,9445881510652964200638),(1484,9408726791184349970564),(1485,68726255263761),(1486,69823350874141),(1490,14942340133497879494722),(1493,35738288914449),(1495,20771337592412197324946041076980236332),(1496,9445881510652964102334),(1497,68723839262749),(1499,309517049750045019376686645252),(1500,9076870068535266394247),(1501,454896551270432809),(1502,139103053660317),(1504,563005483121025065),(1505,98410451886102),(1506,562985691240636436),(1508,1098981675117879348),(1509,118207835955252),(1510,563009333827960868),(1511,1148524020133707923),(1513,1031424930988851252),(1515,1148518521434718260),(1516,9076766473646993752159),(1517,382843355748802580),(1518,2150190453584585897409895756611588),(1519,9445881522749001416894),(1522,869298093987987519),(1525,846732261457567796),(1527,9445872510600199241851),(1528,35738154770464),(1530,1153045212618539184),(1531,490942942623146004),(1532,50583642480660),(1540,35737819283488),(1547,9408979023552426025150),(1548,121501739794452),(1550,8523595835),(1552,68726255534148),(1554,69827377799228),(1560,563003834994483255),(1563,68725651234845),(1564,9408965508355497582782),(1568,9408695262138332397718),(1570,3394583749619435749396),(1574,30239858483222),(1581,56631425687559),(1584,56631426277455),(1589,55531578957860),(1592,69825297080375),(1593,69825297129531),(1601,5172633490890096238072543470608551),(1603,68723839295520),(1605,22542538678277),(1606,963883583311110295),(1607,631425591586592153365460287678),(1615,454893802491289620),(1616,7248404551),(1619,91811972677640),(1621,103908211408937),(1626,47833319546887),(1634,463904850171043881),(1638,66498484090639526938181777),(1639,562985691710226461),(1644,463926291318824992),(1646,463904850171019311),(1647,463906499438460975),(1652,68723436593188),(1656,563017030878896181),(1666,563005483322449973),(1669,6913015887),(1672,463926291520200745),(1681,720658413684662405),(1684,131407076384942),(1686,69825297277007),(1687,55531914567716),(1695,549493036112338997),(1697,69823350833169),(1701,292763116192899092),(1702,382841706011574301),(1703,382841706145816605),(1709,71637267518359673010102420),(1713,572025878461554743),(1718,4362526737),(1719,69827377815614),(1721,2150190453584401461496005454520324),(1723,633901773084911518938060529812),(1726,571992890830938160),(1729,571992890495352854),(1731,3726535066004918345748),(1732,7382507537),(1733,60478508769321),(1734,562985691106394148),(1742,35738154827805),(1744,1148524020133838998),(1749,9335178535360133562461),(1754,463926292661051433),(1761,144296838723723621971026709771024144056324),(1764,1040435979809603750),(1765,47834460635158),(1774,15089819494550180372486),(1775,423386197889835030),(1776,9408979023553500029150),(1778,170161456337575601869779096912309474443270),(1783,16040902799),(1785,391858251249369095),(1798,33539064520742),(1800,68723839320093),(1802,60480052543575),(1803,60480052568151),(1805,54432000286740),(1806,6778675277),(1815,5111771404078734273024585582575749),(1817,8523538487),(1818,5369094183),(1819,307042378892567893171361120322),(1828,252559716987521837668862312452),(1838,123159933731020),(1844,8744747577974843482260),(1846,262471399174598936929398964252),(1847,2028404386586195586886435954900998),(1850,69827176529999),(1852,51682885648463),(1861,463901001410486280),(1862,69826370871355),(1864,69824827367479),(1872,720662262109503621),(1876,572008833883758630),(1878,60480052453398),(1879,35738289143849),(1881,98412129689655),(1884,68726725238869),(1887,68726725271643),(1888,68726724976693),(1889,13429788191944442781740),(1894,68726389776469),(1895,35738289143853),(1896,68723839320109),(1897,7382630445),(1903,262474118076930293647676858374),(1906,68727664918605),(1911,55531042127892),(1912,262474118076966323544475885574),(1916,68726725025851),(1918,12953329692),(1929,9076667379610442629270),(1932,26391030702085),(1943,119688268305299409180672066),(1951,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2700448 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc001849511dd 0x9c0e340bf895e 0xdb41738ce90616 0x8f2193c7790f16) (w 0x47419b4333839a 0xdc47674335840a 0x4641ea88a68687 0x81c16b43458202)) (q (w 0x345d988bc868f 0x8146d04349933a 0x352c40e434b822a 0x21ba1a7c0cf057e) (w 0x13943a543578206 0x3cc0e8831686bb 0xb5610382d483a3 0x85e0ae82170049))) (q (q (w 0xcdc19e84450485 0xcdc0ff826286bf 0xd865c989bd05f2 0x2b721b7c3130f69) (w 0x2f4a1a8c65f06a2 0x2da445e4383813e 0x148c5c2890f001a 0x111c169438b817e)) (q (w 0xacc0f3822085a7 0x6921c9c1b50396 0xe4c13182f51342 0xe4e142884d062e) (w 0x4ca1cbc2cf0349 0x200c080839b80f6 0x6140c68c4d0566 0x229a0c6c3fb07f2)))) (q (q (q (w 0x6921c9c3970726 0xaec1fe40f781ee 0x6c07b839306c6 0xeec0c641a58782) (w 0x1b0c40e81a5114e 0x213407b839306c6 0xaec3cf418d850a 0x22f40c681a586ea)) (q (w 0x6362918b85121e 0x239c19b82111731 0xe4c1e688a68727 0x8840da85f7088e) (w 0x241c35f829f0b9e 0x2134341863f0c82 0x24442918b85121e 0xa3c14483b30716))) (q (q (w 0xe4e00188eb052e 0xe4c1d6cb471211 0xeb21c9c297051e 0x225a1d6c297051e) (w 0x17c42f784151582 0x66c148807b016a 0x241c40185cf0d7e 0x18fc32084e109d2)) (q (w 0x243c42686830d0e 0x18fc43040b5970a 0x8843418907036a 0xc47580b5141e) (w 0xa3c14b8393075a 0xa1429183b30512 0x283a144c18d001a 0xa3e15b83950526))))) (q (q (q (q (w 0x44450681db0915 0x229c6d08719022a 0x6d411081e503ce 0x173c15b8285109a) (w 0x18fc169848a83b7 0x368434181150222 0x2214bc1e50526 0x28342458009810a)) (q (w 0x368438c81150222 0x444717848a810b 0x21410880e70266 0x213414b822500c6) (w 0x66c2e782b7050a 0x76c36280311006 0x243c14789070d7e 0x2cd44534085801a))) (q (q (w 0xc475876b010a 0xe2c4888523170a 0x2160c6800d0512 0x24240f58663168d) (w 0x4047564085810a 0x198c5a381e51b42 0x24240c6838b1222 0x341728cdc83b7)) (q (w 0x76c453428f9212 0x76e144818d051e 0x122c13880790665 0x1acc35a82fb141a) (w 0xbf41a582070d42 0x2140ed8769052f 0xa140c6800d0512 0x2161c58911109a)))) (q (q (q (w 0xa6015802912f1 0x11640148e490f8d 0x13a457b80b708f6 0x1e403d87eb1006) (w 0x21446980630082 0x23aa05bc00d0bf6 0x197422780b51b96 0x186430e82b10502)) (q (w 0x1b1414f85cf0486 0x2d61c589110a46 0x14cc57385a50a35 0x13c346869109f6) (w 0x19040e08edf000e 0xecc01980b5120e 0x234c0868a6b065a 0xb942fd80851216))) (q (q (w 0x342918b85121e 0x7943e34007816e 0x252003c00d000e 0xdb40d1407380e6) (w 0x1ca05ac979171e 0x243c48588d31482 0x140c0428523170a 0x260a039c00305ca)) (q (w 0x1e9c32382ef08a2 0x1d245888ec1186e 0x6f40dd81a3043a 0x243c48588d300e6) (w 0x140c0428523170a 0x1ce535800305ca 0x2e14487890b0141 0x130c04a80030a46)))))) (q (q (q (q (q (w 0x34459684fd0a62 0xc48588d300e6 0x1ce2918b85121e 0x2cb427e887d0135) (w 0x2e3c05a821b06da 0x434535807312f2 0x234c17280070c66 0x17ec00680851216)) (q (w 0x1e2918b85121e 0x2dd43db881712e9 0x6bc15883950d06 0x341b183811dfa) (w 0xdb456c40738f0a 0x26e0ee8ee4812b 0x2862d284510a65 0x191c6748a17090d))) (q (q (w 0x26c5be40b78842 0x18cc22c80b71d82 0x14cc34684fd09f6 0x1a0204dc52f12b2) (w 0x2e2a0c6c6db03ba 0x139423989990306 0x60e7608ebf031a 0x1e3c0ee80730aa1)) (q (w 0x242c46984210f2a 0x1ce32488a71222 0xdb417385510f35 0x205c320864700e6) (w 0x242c46985250306 0xe2c00385fb010a 0x148c5c2890f001a 0x32d43d4844080e7)))) (q (q (q (w 0x191c05b87b50002 0x11c5be40018c82 0x13f427d80010dea 0x26c03985311282) (w 0x242c46980030142 0x243c2fd800d010a 0x61c58523170a 0x1abc359846b1565)) (q (w 0xd2c103825504b6 0xf74362829705fa 0x1fac0738d2280e7 0x200c17d82110336) (w 0x40401887631b42 0x1cc001800111d6 0x21343628007114e 0x24442918b85121e))) (q (q (w 0x197402840018716 0x115c2998aa50b36 0x24441ee8da10202 0x1e00089090716) (w 0x28c32380470de9 0x250427d84c905e2 0xcb458d83ef0a66 0x2e14487890b11a6)) (q (w 0x3417280850a46 0x434000890908ae 0x79400388a700a3 0x26e0888bce800f) (w 0x229c36483dd0f39 0x2c6c2cd810100a2 0x182432e86911266 0x1c1c58911168e))))) (q (q (q (q (w 0x6000890908ae 0xc24185810b025d 0xdd41d982e31c22 0x1b245eb8337067a) (w 0x22f4001838b1222 0x148c5c2890f0002 0x2c1448440078202 0x122a028c1e5040e)) (q (w 0x10403c82390032 0x28e1ac8c088143 0x2de58d82e11265 0x39e1b4837905a1) (w 0x13f410980b70f6d 0x1eac2208cb50eaa 0x242c46987950f26 0xc1ba8b19010a))) (q (q (w 0x1bb43238001117a 0x4be2918b85121e 0x2e14487803d076e 0x6ec00088bd0a46) (w 0x1b540aa8e6c8307 0x1bdc0fe85d909ca 0x242c46981830f92 0xdd45f880030592)) (q (w 0x2e144878001117a 0x21f473c41838a46 0x293c45a86f9102e 0x3c64097418d86ea) (w 0x60c1658ce9061e 0x21446982c9031a 0x148c5c2890f06ea 0x2dda097c001117a)))) (q (q (q (w 0x36344428a250622 0xb2c324864719d2 0x81c14f8a208307 0x38542278909031b) (w 0x2e144878003046e 0x1eac0c1867b0a46 0x229c34986490f2a 0x27a46c682cb19d2)) (q (w 0x243c042890b11a6 0x445e8523170a 0x19ec34586f68347 0x14422b8b471142) (w 0x8f414f81e51212 0x2e1448788a702ba 0x200c03d82b10a46 0x14600088bd059a))) (q (q (w 0x1ddc59b804b1115 0xb945e28027038e 0x99c193878300a2 0xdd4042890b11a6) (w 0x22f42918b85121e 0x4bc0d181b50002 0x22dc45e4027920e 0x40455b40518002)) (q (w 0x289c1b086d10d1a 0x1d7a0d7c6c904ca 0x45408887eb003a 0x34a439841c79216) (w 0x95435782070e66 0x71c1b089a3066e 0x14445386c9035e 0x68c01388850766))))))) (q (q (q (q (q (q (w 0xe2c488884d025e 0x2e143a3890f117a 0x9e48380010a46 0x2f4c18c8eb3114d) (w 0x445e80f7013e 0x14648380270a5a 0xbac3c987f10f61 0x255c1ff887d0b3e)) (q (w 0x2bc551810d1da2 0x21448588d3077a 0x243c00088bd0592 0x2be0288523170a) (w 0x6c179801317e1 0x4c05788a68027 0x14400189070a5a 0x243c00088bd004e))) (q (q (w 0xc72013c523170a 0x1bf40da84310ad6 0x19042e989ff071a 0xc47580f7090a) (w 0x148c5c2890f004e 0x7040538ede80a3 0x1445e08a33057a 0x1a3c346802b1be6)) (q (w 0x234c57389ff071a 0xc2e980851216 0x22f401386411df2 0x148c5c2890f0002) (w 0x10ec083828c8057 0x2f34252857b1d7e 0x1f1418b81b515de 0xde41ef80f70f1e)))) (q (q (q (w 0xac1b1837506f6 0xc042890b11a6 0x22f401386411df2 0x148c5c2890f0002) (w 0x1441b183968057 0x1a028c02b114e 0x8ec0588909040e 0x129434686d51332)) (q (w 0x341445a8cf10382 0x242c46980511782 0x9c3208ef9010a 0x2e144878001117a) (w 0x601588a70a46 0x3972003c35f0049 0x1ae40eb80c70b62 0x9e4268835037e))) (q (q (w 0x60440e8bbd1aed 0x3bba015c0cf01b6 0x241c21b802b10b6 0xac2a388ea8057) (w 0x9c4268835037e 0xab46974027970a 0x322c4bc40519dde 0x3314319824d0376)) (q (w 0x40c08482e503de 0x29e1ee8334810b 0x228a057c1ef1485 0x2c645c813b02e6) (w 0x5207bc6991535 0x20a2083cbb1172e 0x16cc641412f8202 0x15c6f780590a0e))))) (q (q (q (q (w 0x9cc03b80b30916 0xafc40e4059840a 0xb341d9894b066a 0x2ce40183591756) (w 0x2074171897d0b69 0x8f410282bf069e 0x73c45e80b304e6 0x4641b082330266)) (q (w 0x18943638261114e 0x2045a889da8347 0x18940d188a70232 0x68e3a386c704c2) (w 0xb5c39481e51611 0x1acc35885c91422 0x17c20d7c1190d8e 0x6fe35c8655039e))) (q (q (w 0x71e02080790915 0x9ec4ec80570159 0x1ec139815d0486 0x10dc2748386815b) (w 0x22f448388030166 0xd8405681bf11d6 0x6bc0d182610232 0x2b648488a70e8e)) (q (w 0xa0c5d5823116b1 0x20740c883a91006 0xdc47588bd085a 0x19540e785f70862) (w 0xd843a386250d72 0x6bc0c282610232 0x19418382408167 0x200c1588af70802)))) (q (q (q (w 0x20740da819102ba 0x10fc21689c31a16 0x241c21b85cb0ab6 0x2cc0df88eb117a) (w 0x4641b08747035e 0x2424098818504c2 0x1962a688a7015a 0x276c056c1cb0d81)) (q (w 0x1b1c08c8b5104be 0x39406440b38746 0x3cc16d41318222 0x1b2409880c917ae) (w 0x229c059854c8263 0x1963a3826100ca 0x1c610280710479 0x2ce102811d0b99))) (q (q (w 0x2b61d183a50159 0x71c0bf819100b1 0x362408d85431006 0x1fc4f9865d09ae) (w 0x20743958e5d0b66 0x95c43683b30b6a 0x229c08c836104aa 0x98436381b1117a)) (q (w 0x1662a686e100ca 0xca43bd86930f71 0x5844cc878f1a16 0xd64067839a80ff) (w 0x1fc6438095030a 0x494132882d1432 0xdd476681a506c2 0x22f4453890f0232)))))) (q (q (q (q (q (w 0x148c0d588eb1212 0x16602c87fb04c2 0x16408ec00111f1 0x2b4040810e80b3) (w 0x9d40ae40ad9436 0x2f2c245807903a2 0x14b42308625028a 0x2cc09882570396)) (q (w 0x98408c812b00be 0x1940d888a70d8e 0x2b202cc11d00b2 0x19613086e10746) (w 0x2b52056ca03090d 0x295423e412b83ca 0x146428b802109ee 0x227c06e802912f2))) (q (q (w 0x19fc23e41318646 0x83c1fc855b086e 0x1ddc3c7897b00da 0x1d243a787550eb6) (w 0x7dc4ad83430206 0x227c53f83bd1ada 0x35340988cdf0646 0x40c737414585ca)) (q (w 0x256c1a18375060a 0x29fc1de814503ee 0x242c4758909117a 0x1641728323113e) (w 0x90c04f862482c3 0x49c160417f847a 0xb8c349869500a2 0xac40bf81e50656)))) (q (q (q (w 0x1461fd83ff06c6 0x25cc4a181d10fd5 0x62440e80ef074e 0x23e41d18051030a) (w 0x200c03d83bd0002 0x4045e140519ada 0x279407781330632 0x241c40e852d013e)) (q (w 0x1444d687e31766 0xef46b6880300f6 0x1640b088eb117a 0x1662a9891e80a3) (w 0x29fc1de81f7043d 0x11c443c817c824f 0x36720b0c6e10e76 0x12942b78d0b015a))) (q (q (w 0x10b4161869305ce 0x2b61b980db1a9a 0x10dc2ad863f0195 0x2b45b28161170e) (w 0x1aec4cb86c90e76 0xc13081ab0a92 0x512065c7fb00a2 0xc065854911fe)) (q (w 0x152438040cb80a2 0x32e02880cb028b 0x144065854916d5 0xaec643807e8197) (w 0x4943fd8a2510ea 0x20b41ba89e11432 0x38c03887e480ff 0x6b409981cf04e6))))) (q (q (q (q (w 0x223a038c07b06c2 0x59403b85c302fa 0x10c4528856b12aa 0x754048808300ea) (w 0x1c408880bb0246 0xc130818b078e 0x2d940ca83750dd6 0x49a038c6c9133a)) (q (w 0x1c435d8bc501aa 0x2dac4f088fb00fe 0xc1ba819d0a92 0x1440a280cb00a2) (w 0xc4c3798e1a80e3 0x16c02640779a16 0x265c39d80650d76 0x1c402880030a92))) (q (q (w 0x20e2a4805080ff 0x2dac766805b11f5 0x1c4001807f0106 0x22840e1884a80e3) (w 0x1a4413283091cde 0x42c05b83610d2a 0x1b244148101020a 0x1cec37080051146)) (q (w 0x1fe47484571196 0x13ec6788d0b0841 0x2dc1db868d0d22 0x3852065c45712ca) (w 0x1a444428cf10cf6 0x23d405b80cb0d1a 0x23a4465826100fe 0x198c0fc407f91de)))) (q (q (q (w 0x211c0858e171606 0x21a434c86b91052 0x206439d86e1000a 0xdc41b9836511ea) (w 0x23c403f836306ea 0x1fe47788e908ae 0x1cec00280651145 0x404095400591d2)) (q (w 0xfec1d9833f0672 0x22e4364801b05e6 0x2b0c45140b788ae 0x22e403f88ef016e) (w 0x1c404188e900a2 0x198c480851a816f 0x385c11d85cb0c82 0x261c18b40cb88ae))) (q (q (w 0xd8c06588ed013e 0x23d405b837b06d2 0x20c474807f000a 0x22e447888cb11de) (w 0x2e2002c05100e2 0xe141d0819304e2 0xa9c4cd40518e7a 0x8d412783dd0cea)) (q (w 0x1c6002890f114e 0x9c403fc1e5047d 0xecc2338625140a 0x9843638c1703ae) (w 0x20340154083801a 0x6d404185b3109e 0x36c1c7897906c6 0x1cf400686c7103a)))))))) (q (q (q (q (q (q (q (w 0x1c413080510dc2 0x3a82015c90f000a 0x14608c848b038e 0x20740c980a70136) (w 0x1c6006899d114e 0x116c08481f7128d 0x1f2c2c9836e8107 0xb9450c8b8f01aa)) (q (w 0x19844d5878e814f 0x2cec34386f30f42 0xac4148880309d2 0x242c053836d06fe) (w 0x1dc43f40b7905a 0xecc147878f0f96 0xdfc1b680b7082a 0x20b448580a706c6))) (q (q (w 0x3bf400680830ff6 0x2424038800d133a 0x23ac2a480050056 0x1c62a6802b8a92) (w 0xa040ec86e9025d 0x1b241ee841d04e2 0xa04233883680ef 0x29e39f838504e2)) (q (w 0x15e417785930625 0xe0450480d701a2 0xb940538b6504b2 0x67c03b88a30c6e) (w 0x232c478873f04c2 0xfb405888f508ae 0x1c45b580970006 0x14006802b000a)))) (q (q (q (w 0xae0a183fe800b 0x52038c4f91a7d 0x2ebc34440778b62 0x275205bceb90bb2) (w 0x10c422940b98dc2 0x1cec03240cb94a2 0xc2a4809680cb 0x6c443c8014820b)) (q (w 0x98439e86e1157e 0x6c406380148217 0x98439e8abf0d72 0x4ae1488196824f) (w 0x38d403684e3136d 0x1d2472487af0eb6 0x1a944ad81030eae 0x10fc53f83bd1ada))) (q (q (w 0x17ec45e812f920e 0x227c453829f0a46 0x11a41a781328287 0x200c30e810100f6) (w 0xef46b681e512b6 0x173c4f282e514fe 0x22f46a7881d0d8a 0x50c45388bd025e)) (q (w 0x148c44f80050bf6 0xb540034101823a 0x173c07582070232 0x2c40140eb853e) (w 0x294c5de848b09d2 0x2bb4227846508d2 0x243c40e872d040e 0x71c1d983050b6a))))) (q (q (q (q (w 0x2bb419b86b3120e 0x46416b80eb139a 0x22f400282070d8a 0x174003400b8202) (w 0xa7c510820b163a 0x17610386c50b9e 0x39ba005c00b0239 0x152400541018096)) (q (w 0x9943bf8100825f 0xbfc2f9803702ca 0x32c06a81950ad6 0x2f140da8125014a) (w 0x5844cb89e906ea 0x1b1413085d3053e 0xc47f889f000a 0x1c046a78b6505ca))) (q (q (w 0x296097800b0d76 0x23ec0268305132d 0x4bc38086bb014a 0x12052c00b0006) (w 0x3b42c140cb80ba 0x1a840ca833d1ab6 0x3c435896f0e1e 0x10b439d80530bb6)) (q (w 0x23ec1828437132e 0x81c09787010196 0x9840058003014a 0x266a005c0050d8a) (w 0x14e2029c3dd040e 0x2b0420a82710dd2 0x1b1430c86170406 0x14c45340a58326)))) (q (q (q (w 0x1fa029c00b000a 0x119c5028271039e 0x1cf4013407f8766 0x4ac158883a804f) (w 0x19743388ac1082a 0xa7c2e78193014a 0xad203fc29f00fe 0x1fc48340a5886e)) (q (w 0x243c4ce881d014a 0x141308053004e 0x2c08288330016 0x8b4541848a8017) (w 0x7441a082f50396 0x3bc0e9897303d2 0x1c1c18b4053874e 0x173c04f85f10972))) (q (q (w 0x19c45dc407f8746 0xbd40e5848b04c6 0x25cc0f481d10682 0x1b141d380ef03a6) (w 0x229c17983468197 0x120a080c00b000a 0x14dc25c8a0100ee 0x173c14f809f00fe)) (q (w 0xbd416040778746 0x1d5422a8a5280ff 0x100407e895f0cfe 0x5640aa8c6b0ade) (w 0x1e1c2f180d901a6 0x10dc191889f1576 0x1e040aa8eee81a7 0x10dc191889f12be)))))) (q (q (q (q (q (w 0x1b206cc5750ade 0x19146c481c50f7a 0x294c6508455098a 0x10dc3cb84e30042) (w 0x28ac70e878080db 0x10dc069806d01b2 0x1b645e8907103a 0x148c2fd826100a6)) (q (w 0x26b403b8229113e 0x1400581010646 0x14c065806c80a7 0x9844d680770452) (w 0x148c00580050bf6 0x14e0808323113e 0x95c2d883e51679 0x12c432d801504aa))) (q (q (w 0x14b42f882af0a6e 0x142e7829f013e 0x1bac3a383230016 0x2c0d3810100a6) (w 0xbf2029c11d00a6 0x34029406d85e6 0x1de2a480538016 0x2e44b785eb1035)) (q (w 0x1942ed88870242 0x2c002873b0746 0x16a029c0530006 0x1f8a065c0030016) (w 0x265c06588fb0016 0xc03b870100a6 0x23ac005c00b001a 0x81c4cd807280a7)))) (q (q (q (w 0x9fc44c407387ba 0x21ac1438d770d42 0x52a03bc73b032a 0xb145ef878f0b36) (w 0x10041d983b70782 0x32e1b981890b6a 0x21ac03b86b9050d 0x1f3c19b40778e76)) (q (w 0x16d406583b3003a 0x176c007807716ca 0x22e447886c50e76 0x1524474826100e6) (w 0x2c0298005040e 0x1d405d813280ef 0x1ffc0da80cf00f6 0x2e6c4ff843103fa))) (q (q (w 0x6541ba8d050c82 0x202c09b876480eb 0x1a345b280d114ca 0x2b9c03a81fd116a) (w 0x17447686410382 0x23a403b88f506ea 0x98403988b90a92 0x2c02988cb11e2)) (q (w 0x22dc474405d800a 0x174451854900e7 0x1d600580530162 0x1ffa03bc54900a5) (w 0x2fd4027864f0522 0x29ac1d983cd1c92 0x35c465810d12ba 0x29c5b2825901a2))))) (q (q (q (q (w 0x23a403988b90e7e 0x142fd826100ee 0x23d402e88a300a6 0x16fa02ec00b00ea) (w 0x3445c40738b56 0x9cc03d823c80eb 0x26f40e58b9b0ffe 0x372447a88ed1172)) (q (w 0x194103801700da 0x174002826105e6 0x2d92032c0530016 0xe8c05c82870bd6) (w 0x14c02e80050e76 0x2c03b80651146 0x27c61088ec80a7 0xa1471a846108de))) (q (q (w 0x1a4c175804f1dbe 0x299c7688a6f1032 0x4341de8bb31546 0x142fd88f104c2) (w 0x23d403b88e900ba 0x2c03288a300a6 0x2e02e800b00ea 0x9541f188131225)) (q (w 0x30e407a8186809f 0x1a0a029c3371346 0x30e432e8d8b06ba 0xdc41b283b30782) (w 0x1b843758bf107fe 0x11cc404405d8592 0x13943a5832f04de 0x30e432e8d8b0d06)))) (q (q (q (w 0x1bac1d983b70782 0x3772032c2c90dc2 0x1f5c2b585150ace 0x194438884f703d6) (w 0x138c31f87d50e96 0x1bac6c5868309ca 0xd8c1a18db50592 0x159a036ceaf06ca)) (q (w 0x36ac4d5407583e2 0x1984489878f0caa 0xd8c1b2865d0cc6 0x194757834300da) (w 0x1ae46da86e104c2 0x19600582c900ea 0x1b679f87cb031d 0xfe403681b70c71))) (q (q (w 0x1b8406f871106c6 0x165440e40778592 0x543298077015a 0x1d403285b30b62) (w 0xb246da89070d72 0x98448488a70232 0x1fec36380030356 0x13c02940658016)) (q (w 0xc03288f8809f 0xf403a806c80a7 0x243c1648b1906ea 0x14c469890b1212) (w 0x18f448440538016 0x3682029c00b00a6 0x1ed2032c24f104e 0x3543e6406d9356))))))) (q (q (q (q (q (q (w 0x200c0458a5e80eb 0x241c15584ab0062 0x267416e881d1dfa 0x19400a8057121e) (w 0xbe402785b30b62 0x1d8c50886af0d42 0x1b1c13081191336 0xf7400589091066)) (q (w 0x126a018c053117a 0x5bc1e6881d06c6 0x234c487810b024e 0x242466282e51216) (w 0x24244858084809f 0x180c4fb8907009e 0x22f44198031114e 0xc600580531212))) (q (q (w 0xef401e404f8a92 0x3abc31f876e80a7 0x2f7c32e83b30d06 0x15e39d82c91bc2) (w 0x1a0c31f84cd0179 0x21b453482a70cba 0x16bc007873b0592 0x22ec00586c900ae)) (q (w 0x3abc32b876e80cb 0x5f403283b3137a 0x22ec130873b00ae 0x362a032c6c90016) (w 0x2dc210866109c6 0x23fc46783c1076e 0xc2bf88bb0592 0xf40058b6b1432)))) (q (q (q (w 0x1944cb83751632 0xc4001857f1176 0x13c35d800b009e 0xd8c449899680cb) (w 0x6dc6e188d9178a 0x23ec5b280430042 0x337c6a78e8b13ba 0xb940f7860313ee)) (q (w 0x23fc45d82c900ca 0x13c2bf8b6b119e 0xc600580310006 0x1a7c35082231881) (w 0x281c021c63f0bf2 0x19bc3388683177a 0xecc40e822f0cba 0x9845f88eaf0312))) (q (q (w 0x2c164878d0dc2 0x3cfc096805c809f 0x148c0d583c107e2 0x1a0a02ec3710592) (w 0x1b84117865d0086 0x11a444d40438f1a 0x5a415f80e3028e 0xf844de808902d6)) (q (w 0x58a021c1190086 0x173c5148429057e 0xaa408d83e10112 0x92c232822f1226) (w 0xd640218bbd0cde 0x207402e83ff030a 0x984027836306e6 0x1b8408c80310bf6))))) (q (q (q (q (w 0x2c16488a70f1a 0x229c3c688bc8087 0x3b0c34140438086 0x1d4c32e87d11b16) (w 0xf041db81b7045e 0x3abc5dd83090766 0x281c4e4404f8592 0x197433887270d06)) (q (w 0xc2c067815a80bb 0x5aa032c2e305f6 0x8341088a07057e 0x22c5de80651882) (w 0x6241ac83b3103a 0x1965f88eaf030a 0x11a41088b21120d 0x1de06782bf0e4a))) (q (q (w 0x1d2a042c1911999 0x2b8c21182b9037a 0x127403b80851006 0xdcc40e8bbd00ba) (w 0x1941b1837106ca 0x46401886c504c2 0x16cc2d88015114e 0x17600582c90086)) (q (w 0x20d43b186a1018d 0x17438a8b79117a 0x10c2d985b1002a 0x229c08c803104c2) (w 0x1761ee82de8087 0x502021c043121d 0xfb401e87470766 0x46402e40658dd6)))) (q (q (q (w 0x17608c8065117a 0x11ea032c7cb11b1 0x1de271806708aa 0x3cfc4cc80a780ca) (w 0x49450c83c1076e 0x1fec1ba8b19007a 0x58a056c5230356 0xe7404982bf1122)) (q (w 0x1d8c5ab821105f2 0x207477e809b1b42 0x5424e80ad117a 0x267402e85b30b62) (w 0x98445381190086 0x157a021c00b0062 0x256c1a183650206 0x29fc1de804f03ce))) (q (q (w 0xb2459f83ed05ca 0x353c59f80310262 0x10c02980430016 0x32ac388404f8016) (w 0x2ef435c8653077a 0x243c40e89070dc2 0x16c42d980151a9e 0x14c0058b3f026a)) (q (w 0x13e021800b009e 0x2bcc44d84690915 0x14e00a86e7002a 0x30c2013c0271179) (w 0x3774287878f0f6e 0x1d3a02ecb8f00ca 0x1bc43c787b300e2 0x91a02ec05d06da)))))) (q (q (q (q (q (w 0x79c3d082b7079a 0xa643c7406585ca 0x1c63fd80750e9e 0x327c0de851115dd) (w 0x5bc032807100ba 0xb94319828b0ff6 0x13c4858027121e 0x2c01885fb0086)) (q (w 0xba40678724804f 0x256c1ab863a8087 0x5bc53f83bd03ce 0x1524013404f85ca) (w 0x17600188f9004f 0x1d635c86530179 0x5f403a811711f5 0x3c39d800300ae))) (q (q (w 0x2c001857f1176 0x1082007c6c50bb6 0xedc79f80b7014e 0x2c644428a190782) (w 0xb2447f88cf024a 0xc4007899706ea 0xc02e857f1176 0x189a007c0270016)) (q (w 0x9e179801b0232 0x9b470686630711 0x6244ee81ef015e 0xef41ff8eaf1212) (w 0x9c59f88a70592 0xc6007800b0592 0x2c1648027114d 0x44c0294057801e)))) (q (q (q (w 0x3bc3068bbd01f2 0x6d41c840538746 0x79415182630442 0x18842e782a880bb) (w 0x8bc51a805d0c36 0x1b1c029866f08ca 0x4fc07783a3001a 0xd8c40e80ef0c1a)) (q (w 0xffc75781850312 0xe8c13080a3077a 0x3c00582c9004e 0xc64d6803100ae) (w 0x148c08c8b430191 0xc445e4053801a 0x2da018c00f001a 0x198c01080578412))) (q (q (w 0xb2405789dd1d16 0xda402b405d9da2 0xb245f883d706f2 0x3abc1b4805c80af) (w 0x1741f8811e80bb 0x2774745802100ae 0x22f41648027114e 0x242448588d3001a)) (q (w 0x15e018800b001e 0x1d1c19e861501ed 0x2d0c02981190366 0xbcc3638523001a) (w 0x15c01886eb001e 0x323c1e1872e80a7 0x39a02ec6af05ea 0x89c0348a950206))))) (q (q (q (q (w 0xb2448588d30442 0x19740a64075877a 0x24e29680f7120e 0xd8c18f81b500e9) (w 0x20747688eaf01de 0x1b1c5d983bd00ba 0x3445e80930dd6 0x343a3800b114e)) (q (w 0x15c01886eb001e 0xbdc448405380a6 0x259c483405785ea 0x6d402b831f0a5a) (w 0x2140b1856b00ea 0x3bc4f2808b06c6 0x28c40e8ed11d5e 0x9c4538349077a))) (q (q (w 0x4fc00688bd0592 0x2c007803100a6 0x2a9c25c40278a92 0x14e39d80b88063) (w 0x23e202bc2550429 0x88202ec003004e 0x4540f28995054a 0xecc179833f0672)) (q (w 0xb245f883ff06c6 0x22ec452801b0d92 0x1d600580030afe 0x286c4c0809d021d) (w 0x24e39d86e10746 0x9c02e800f00e9 0x26e78c880480eb 0xc2bf8a231175)))) (q (q (q (w 0x9c02e800b00ea 0x8940e48220813b 0x2dc3da81e70ef6 0x3112051ceb90bb2) (w 0x424081891b01ce 0x29e164809b176e 0x12cc2b3891b0661 0x2dc05181e70dae)) (q (w 0x1bcc05340a3905a 0xfc41bc83690146 0xc47f88cf023e 0x14c4cb809d0592) (w 0x22ec03a800f0292 0x9c001805d0afe 0x624015400f8016 0xb2403a8323132e))) (q (q (w 0xc02e857f1176 0x206c5d9800b004e 0x1d42bf88bb001e 0x3e001802700ba) (w 0xae2a4802791d6 0x11c443c85af00e5 0x9c39d802b04c2 0x53c387405d8dc2)) (q (w 0x8c31f86451ae6 0x6f468885cb0bbe 0x35dc43588ee8047 0x208411380cf0046) (w 0x17447681bd14ae 0x21ec40c8a9f032a 0x1cec46588f104c2 0x1b2400580b10592))))))))) (q (q (q (q (q (q (q (q (w 0x21b2011c00f004e 0x24c5a783b3002e 0x8c00f82f307fe 0xb2439d82610d92) (w 0x2c00780270162 0xffc0c488188047 0x228c45b83bd00a6 0xb2401588e90046)) (q (w 0x2c00780270162 0x382011c00f11ea 0x1d9c18584fd0376 0x13544ac852f0306) (w 0x28940ba81790782 0x23c401e8b1906ea 0x3c01588e91196 0xf643d800b0046))) (q (q (w 0x163400a808714f1 0x243408a87cf09b6 0xa840ec81fb0e66 0x10741d882750dd2) (w 0xd3459883dd0832 0xf445c89c10e7e 0x2c13088a30d92 0x3c01186eb004e)) (q (w 0x1d5478c80b4807b 0x41c24e8ba5165a 0xecc3c9860311de 0x25740328033021a) (w 0x22dc45c873f0a06 0x23a401182e50c66 0x2c47888cb0056 0xce01e8027001e)))) (q (q (q (w 0x27f201ec3dd0351 0x29ac20d821b06c6 0xac44ae810d0766 0xac474803d1146) (w 0x1cfc5b881a10562 0x2c01982c91172 0x2552019c027001e 0x4442a7856b006a)) (q (w 0xc9402483170f9e 0x23b40ca80ef1346 0xd541bc83690766 0x2fc41ff852d06c6) (w 0x23c400f82f30026 0xb2401380231196 0x3c019800d1172 0x108434140138016))) (q (q (w 0x7bc261859f03ba 0x29bc6ef82eb03ce 0x4345518a671da2 0x4c45182c9077a) (w 0x232c38a800d1172 0x3c01588e90046 0x2272005c0330016 0x46419f400f801a)) (q (w 0x7e17286328027 0x46a011c5470015 0x18c0e3847b089e 0x150c26d8620804f) (w 0x81c16b89cd0d66 0xae23286cb0232 0x142019c1190265 0x1b3c19a833b05f6))))) (q (q (q (q (w 0xf3c3d08722806b 0x6d40678a58807b 0x112c2ca8a01010a 0x12635c827d0862) (w 0x329a028c0cd04a5 0x77c0ab405380c6 0x5ac355803704f2 0x1e1a01bc6b90e22)) (q (w 0x12c437405d837a 0x6ac5a083bf0c76 0x1ce3578b0a80cb 0x29ea03ac5a91331) (w 0xdfc3c740858cce 0x984131408786da 0x27613086c28127 0x2dea051c26109b1))) (q (q (w 0x9844ed40a784c2 0xe61308038815b 0x1a8a057c26116ad 0xdac3dd40b584c2) (w 0xe3c186815306fa 0x266205bc2e501b6 0x25f453040b99542 0x40c3a740bb85c6)) (q (w 0x15c19e40bd8212 0xa7c30c40579e26 0x9fa063c5cf040e 0x23c044807d00e6) (w 0x5ac05781331cd2 0x167c09c860080e7 0xc24054830c80fb 0x1f5415b83f6811f)))) (q (q (q (w 0x32e13489ba8153 0x2482063c6cd018d 0x104445d40cd9186 0x2a6054899881a3) (w 0x30741e5817106a5 0x34e369836d05ce 0x35e5318863061d 0x181a058c0b111e9)) (q (w 0x240a06cc605115e 0x32c06b40d181a2 0x4ec0b988b28197 0x116c0f8860a81af) (w 0x14602888da81bf 0xf2065c65f0195 0xfea01ec3d702ee 0x3b7c1b283c902da))) (q (q (w 0x360c1a1804b007a 0xf617289eb077e 0x307439086d90641 0x1a343e040e1878a) (w 0x16a43b980b881c7 0x2e62c887210b42 0x19940428bf91331 0x2543ca89a512ee)) (q (w 0x16a4173879a812b 0x39e36989390432 0xf2c48b808512ed 0x14d450c850f01ce) (w 0x39e3698a8712c2 0x1ecc03b8a470d2d 0xdb404383030f96 0x2a1c2c8809501ce)))))) (q (q (q (q (q (w 0x1de052882d0da6 0x240a052c00b1221 0x22ea073c92d0046 0x244207ac8c90046) (w 0x2b6207bc8f90046 0x48445840f986ca 0x2e3c136897881fb 0xdc44918d7c8203)) (q (w 0x241c0b98918820b 0x28140258e48820f 0xb9c1b5830a8213 0x43606888f88217) (w 0x2442087c0b111d5 0x39c086802301ae 0xa7c2e7884081af 0x4460058b6081cf))) (q (q (w 0x434001802d0161 0xf4c2ae402d970a 0x3d2058c66b03d6 0x32c02840d781ae) (w 0x2c47b40518cbe 0x142448b8aac81eb 0x197c6b78ee5150e 0x25c45d41138da6)) (q (w 0x168c6968926812f 0x45e2a58096822b 0x46e369864119e2 0x4cc11e80ed03c5) (w 0xbec1f481c7053a 0xcdc19e8ab105f2 0x1e1c635892a81db 0x350c1e3411f8ff6)))) (q (q (q (w 0x6d411e803f0562 0x4a40488449023e 0x168407685830246 0x152c47480e10b52) (w 0x81c5ce881b032a 0x1c5447f87fb0d9a 0x46c4818411021a 0x229201fc11d11f6)) (q (w 0x46c481803f009a 0x2a01fc8fb023a 0xfc048c9050a96 0x152401fc11d11fa) (w 0x200c1b98afe81c3 0xcc0c28bab07f6 0x14f42ab8469069e 0xb8c35981c70766))) (q (q (w 0xac16b8aed066e 0x3b601182070232 0xfc076803d114d 0x38407b89091216) (w 0x11a40e6848a81db 0x71c1388557047a 0x2bb405786b30a7a 0x46401582d71336)) (q (w 0x1642015c023040e 0x42c7778edf0d1a 0x6040258a050202 0x1fca035cefd00d6) (w 0x387427b82510b22 0x4040858eef0d1a 0x46e21b87fb01b6 0x387427b8bd904a1))))) (q (q (q (q (w 0x404777846909e6 0x1b2c48580cf057e 0x1ec57b88028203 0x404099406380c6) (w 0xd14035811b103a 0x151c475843700c6 0x3b445e802b114e 0x3dc4858909120e)) (q (w 0xae01f802301c2 0x2643398c8d0fe9 0x1b3410380c7031a 0xf201fc5cf053e) (w 0x1c5401f88a511fe 0x45c048802b11fa 0x12c6ee403d8a92 0x24ec1e88095134a))) (q (q (w 0x1b4c412882d02a6 0x2da01fc90b0ff6 0x112c28b801d0d1a 0x6d450085f50862) (w 0x1ae42e980db12f2 0x2641428108803b 0x28144ad81e50206 0x243c00e813107a2)) (q (w 0x229c2a388eb007e 0xa7c36585cf01d6 0x3dc48589090046 0x1fec015803d023a) (w 0x3d2015c0bf003b 0x4001802b0a96 0xae2fd8001803a 0x2d8201ec54b0239)))) (q (q (q (w 0xfe015803d000a 0x18e4e9852b15b9 0xfc01e8e330d75 0xf40028b5a807f) (w 0x169c403406b8056 0x6000806b007e 0x2694069826b0f29 0x1b4c3fd83c5172a)) (q (w 0x15cc47f803f86ea 0x23a41ba822b0df2 0xf400289050da6 0x23f458f802b0002) (w 0xac01e8005120a 0x25c08e406b8002 0x1ae000803d00d6 0x31843c787cb0f81))) (q (q (w 0x3a34345868d0db2 0x1fec32f894f13a6 0xa54082806b11fe 0xefc02588fd05ca) (w 0x353c0158005120a 0x24601e800111d2 0xaec4b1877315bd 0xd0c4a788af0d1a)) (q (w 0xf143ec827715ba 0x23fc47487fb173a 0x1ac32f8e8d0122 0x14000890511fa) (w 0x432002c02b007a 0x6000800500d6 0x12a41e2803f1271 0x1b4c1ba8cf112c2))))))) (q (q (q (q (q (q (w 0xfe2a488a6800b 0x3b4a035c54901ed 0x1d3c4d2878f09ca 0x4c44e988150eae) (w 0x242c14a87fb0cbe 0x20c2a3854911d6 0xcb40818523003a 0x24600082e507a2)) (q (w 0x15bc2ba84bd0f61 0x8428c847d08f2 0x36c56287550052 0x40c048808f071e) (w 0x1fec1e88083065a 0x242c00e82e5052a 0x148c2a3854911d6 0x37428c40218002))) (q (q (w 0x2f427f857310ca 0x37941b680870c9a 0x18c42ff81030d2e 0xcb402585a90b42) (w 0xf4449d897f140a 0xb9414a85230ff6 0x8400088250da6 0x1ac0008523003a)) (q (w 0x401f80010a46 0x166c0f283aa8043 0xd442368277089e 0x1b3c2a488bd078a) (w 0x148c00e80210232 0x148c035401d8002 0x1c7a00ec01d0002 0xecc067897f01c6)))) (q (q (q (w 0x5240c980350066 0x197c47581ab0ff6 0x46423685a10b52 0xac2918909014a) (w 0x15242a3801d0042 0xec59240298002 0xe4312848b0caa 0x1c57686a10d66)) (q (w 0x1b3c01582d71336 0x243c00e80210232 0x1524475881d133a 0xa4000854701fe) (w 0x1c7c1388be4800f 0x7fc1d781d9014e 0x1b3c019800703ca 0x197c00e80210232))) (q (q (w 0x243c0158909014a 0x23ac014881d133a 0x1e00085470a92 0x1a0471b857517ed) (w 0x66c40184e904ba 0x207406d899d000e 0x23ac36787fb0052 0x16842d4859b0cbe)) (q (w 0x2424052811908da 0x151c00e80210056 0x9a003c0010a92 0x166c003807b1072) (w 0x151c48480a508da 0x8408c802b0a92 0x1640a840018002 0x1f343db851708fe))))) (q (q (q (q (w 0x1f2c0328c9f09f2 0x1e3c47587c50516 0x18ec1b2854715ea 0xefc1da8b9d03da) (w 0x41450a8b410e6e 0x3dc45e890b05ca 0x429187fb114e 0x415980e8800f)) (q (w 0x441e80a4803b 0x1d145f780b88043 0x3e41e281490ff6 0x243c35c88bd1706) (w 0x44758725120e 0x26641498566804f 0x13dc25d88c10e3e 0x26c00a84330d1a))) (q (q (w 0x16542c285190a2a 0xfd448780270ad6 0x23ac3fd836306ea 0x22f45c180f9078a) (w 0x10cc4d240278002 0xc2c5ed879514c2 0x2e0c0108027003a 0x6ac01187fb01f2)) (q (w 0x22f41e288eb0002 0x9e2918547014a 0x118c06080470a25 0x16a42d089a50d1a) (w 0xa4c3d787230e3e 0x2f740338ef10eae 0xfd41838221044e 0x6ac3fd837106ca)))) (q (q (q (w 0x37406a83c50002 0x9c0108eaf0053 0x2940038323078a 0x23ac29188bd0002) (w 0x39d44cc40078a8e 0x361c219856f0e96 0xb0c34782e71706 0x36c4ce842d003a)) (q (w 0x43fd83731a9a 0x74003881c803b 0x151c05288bd11d6 0x1e2a485230356) (w 0x3dc4848831114d 0x762a485230002 0x1c8c36c86650c95 0x43fd8c710e42))) (q (q (w 0x168423189e68043 0x1d5c3d780210b52 0x5bc4ad8103017a 0x742fd87fb07a2) (w 0x43c14580d705ca 0x6ac00383ed0a8e 0xafa00ec5230002 0xdc372808b0022)) (q (w 0xc0432987111006 0xe842a480010d72 0x465de8015000e 0x10c57c808b1005) (w 0x540088907086e 0x3cba008c5490002 0x256c03885a9017a 0xa2c1e8816f1276)))))) (q (q (q (q (q (w 0x2444475890b1682 0x400f82e50ff6 0x8c2a3801d0a92 0x250c02b401d807e) (w 0x14402480cf0d66 0x1fec0a483a1035a 0x6ac08c86cf07da 0x41558523003a)) (q (w 0x2a200fc0070336 0x32c0858a6d0aea 0x200c00f881d01b6 0x168406f89070602) (w 0x2c432f8db50b52 0x1b3c3fd890908da 0x400e81ab0232 0xfb406b890f021e))) (q (q (w 0x188200fc523000e 0x11944ec81b500a6 0x22426f80110506 0x1954401886705b2) (w 0x8c2e786b90602 0x2bc1cf80010d9e 0x1c0c9801d0232 0x33c2b580728023)) (q (w 0x44083872500ba 0xfb408780010326 0x7408c80af073e 0x312008c007121e) (w 0x112c00a85f70f4a 0x164403a40158d72 0x28b434780bb0ade 0x23414181b5061a)))) (q (q (q (w 0x42c13287fb093a 0x2f644a6402181b6 0x119420487110d5a 0xb640048021002a) (w 0x1ae418086551006 0x36c39289070b9e 0x2bc1cf8011103a 0x243c2a3810f003e)) (q (w 0x740d581190d9e 0x148c00383ed01ae 0x1da003c5490002 0x151c48888eb0226) (w 0x6ac01180010ff6 0x1e2a480070a46 0x1c08e4009807a 0x25e40dd804e8023))) (q (q (w 0x18ec1b2878f0f96 0x41450a83bf03da 0x1fec47f809711d2 0x2c0088b611682) (w 0x400380090d76 0x2c5b086bb171a 0x17f200ac009000e 0x20cc008c011000e)) (q (w 0x2d9c05c401d800e 0xd8c1b280290156 0xf144f88eaf0686 0x23fc00a83230ff6) (w 0x404b82c90222 0x442868b650b1e 0x1c48186b9003a 0x16843b9806c802b))))) (q (q (q (q (w 0x1fec1e280f10b52 0x89c02282490222 0x143452b82c9037a 0x545c38001000e) (w 0x1c04b890311fe 0x2e7400e80110a1a 0x1434088801d012e 0x12000c0070022)) (q (w 0x240058b610456 0x23fc0f988bb06ea 0x23da000c001000e 0xc004800b017e) (w 0x1602d80018002 0xf2003c0010019 0x15c403e40098a8e 0x15e4509401189f6))) (q (q (w 0xf2c3df40158c8e 0x1b4c58680110b22 0x1e410b4011802a 0x1fc04940158916) (w 0x943fe8201015a 0x76000804102ba 0x74401282030159 0x74245801500f2)) (q (w 0x1c0200ac0010032 0x40048523001a 0x14b40188316801b 0xc6a00ec0010012) (w 0x418b401f8002 0x8e00080fa8043 0x3ca012c00101c9 0x41d140278002)))) (q (q (q (w 0xae00084848053 0xbca018c0010a59 0x41d340338002 0xde00086c0806b) (w 0x28a01cc0010139 0x4056403b8002 0x10e000858a807b 0x2ca2022c00115c1)) (q (w 0x41c440478002 0x12e0008bc88093 0x2392027c0011795 0x445540518002) (w 0x15e000891a80a7 0x7a202cc0011371 0x4064405b8002 0x5e000801680bb))) (q (q (w 0x6ca032c00114b5 0x45bf406b8002 0x1c60008bea80db 0xe62039c00101dd) (w 0x43f140758002 0x1e600080b480ef 0x18203dc001013d 0x403740618002)) (q (w 0x6e000801a80df 0x17a03ec0010395 0x400c405f8002 0x1fe00080a08033) (w 0xe0a040c0010101 0x416740838002 0x22600081d0810f 0x3a045c0010165)))))))) (q (q (q (q (w 0x4009400f8002 0x4e1df87608003 0xbb46308c5b1325 0xcac75486930d2a) (w 0xac411e81e50662 0xefc2b78a650026 0x1f3421c8518811b 0xac46be88f3157a)) (q (w 0x7940fa81f7047a 0xc002408f877e 0x54383801c8123 0xc403d80e7053e) (w 0x25603a801e803b 0x1fc046808f04ed 0x207400e80151212 0xc403d805b0e8a))) (q (q (w 0x244758715113e 0x1c45e83bf1216 0x31cc0bb8888802b 0x79c1368048803b) (w 0x3062024c225044e 0x1a344ab870d00ae 0x15e01a81490da2 0x29b46c182ed00a1)) (q (w 0x2614332877302ee 0x19c0348057156a 0xffc4d6801d0092 0x5241df8eaf0592) (w 0x1c543a2890b0062 0x5400488eb113e 0x7600388bd135a 0x14543e6869513c5)))) (q (q (w 0x23cc1bb83670136 0x3abc00e881d0026 0x227c4d680150592 0xefc485800911d6) (w 0x2692009c007117a 0x21446b183df105a 0xefc009897f0cce 0x23ac44f8007117a)) (q (w 0x4e2a4890b0012 0x120200ac0071171 0x4e00980910012 0x2400585491209) (w 0x4c07b80130017 0x2400980f50006 0x4c35d803f0027 0x138012))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,135254360178871),(1,712789),(2,15369683030),(3,193),(4,213),(5,15100526678),(6,712768),(7,12214337590),(8,314474552821451149964816695325),(9,1876150),(10,14227767360),(11,15504023735),(12,16375906451),(13,12281454625),(15,134153036513428),(16,12617810068),(17,14295474325),(18,1220755),(19,1220741),(20,2072821),(21,2007253),(22,139102583226432),(23,954846144130785364),(24,2007269),(25,1499315),(26,16980091037),(27,134153036554404),(28,12685000861),(29,12953559214),(30,16980091054),(31,14429896758),(32,9195020328),(33,846732261457567812),(34,16442687572),(35,68916889244808477129572509),(37,134153036513413),(38,1139536065151549495),(39,14429667475),(41,15369429125),(42,69823350833181),(44,16980041885),(45,16979886237),(46,9076897068139576213652),(47,135254360121519),(48,16845865108),(49,572013783363862551),(50,68726255427613),(53,116010758881428),(54,117110941868189),(55,15503646855),(56,103360871759957),(57,1286293),(58,12953559197),(59,8389435477),(60,1031430429822206102),(61,15369281576),(62,11611185192),(64,125906699345960),(65,125906363514920),(66,2576175538225186111841110736715820),(67,14295728311),(68,12617556008),(69,118209782013992),(72,15369683029),(73,12483674284),(74,1098984423897145492),(75,1013427578130317376),(102,126458199507046),(104,1013427572224737344),(108,2231327530823467925406092865404968),(122,14228111444),(123,15033417814),(126,117659959001142),(138,69827377684559),(142,1835222),(158,5152252032179510928849073786224787),(175,4686036005156035575874),(179,8322211907),(189,8322375767),(213,876630),(214,86321730297989),(220,38388006936221094873940033),(240,1026915284114505769),(255,100617059360808),(259,127005875298344),(285,56631627538511),(286,792724804889280552),(290,626473226744986173654161719332),(320,106114751782952),(333,2535563671855448907461402672087084),(334,824256050333138984),(394,9372081014205542219836),(453,15033426007),(581,9798992004),(631,90716488089685),(634,32946955232168386186657838),(666,69827377856572),(766,123709420126292),(861,117661972742198),(970,1842030525603495980),(999,954863736451006548),(1011,572017630178107414),(1021,67),(1054,69823350775840),(1067,69825901322327),(1103,1491011),(1110,4686036002956542230557),(1176,35738154885149),(1185,968361890748178567),(1215,69827377872958),(1218,572024229194113079),(1223,103912372183072),(1234,15053115179580162408514),(1238,2064508),(1241,76473561092628545931092036),(1272,69823350833184),(1289,69827377856604),(1295,1026920778988101686),(1353,69825901404205),(1368,139650863194285),(1380,572016533216993321),(1389,69827377684535),(1460,69827377684545),(1475,139103523487844),(1482,69823350931488),(1554,69827377799228),(1639,562985691710226461),(1644,463926291318824992),(1764,1040435979809603750),(1862,69826370871355),(1864,69824827367479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2700448 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xc402980190915 0x22c00cc01300f6 0xc6048801d8026 0x1f3c020829d0479) (w 0x1ec00480530032 0x20401e801303fe 0x6e407a40198026 0x7447488cb11e2)) (q (w 0x23d4009801711de 0x5e01880090032 0x7fc11e802f00f1 0x2445c803b0502) (w 0x4c041808100f6 0x27c200bc031002e 0x6616480130036 0x6c1ff83b30001))) (q (q (w 0x5c16480130d9e 0x2400180f48027 0x5e00c80168013 0x5c00980090009) (w 0x4c00388bc8027 0x32002c0050a92 0x23e2002c0050026 0x21a006c8eb0a8e)) (q (w 0x912009c01b131e 0x16c0218061036a 0x5e0148073006a 0x15d44d989a51309) (w 0xd9c03887950ad6 0x24c416282bb06c6 0xa400b881d00aa 0x241c03b8437135a)))) (q (q (q (w 0x227c45381ab000a 0x24a00bc8bd001a 0x13c010835b00fa 0x66044848b004a) (w 0x9c01b8ab103c1 0x402f805d007a 0x7600280290d9e 0xf440e80651359)) (q (w 0x241c04580190072 0x14367805f0002 0x250c09e848a8033 0x1cc0c881ad00d6) (w 0x1b3c02f80010232 0x333c00e89ac8043 0xb1c4018021103a 0x41d9801907fe))) (q (q (w 0x5c00d86cf0232 0x47445e800d0e2a 0xac01180948003 0x60038000801b) (w 0x1e0028b871231 0x2007cadb001d 0x151445240018716 0x6601689ac802f)) (q (w 0x1ad4023401d8a46 0x1402686ba8043 0x1624010800c8047 0x2292006c00500ea) (w 0x151c0264021807e 0x15240114025800a 0x26b40108001004a 0x8e2a480008043))))) (q (q (q (q (w 0x9628981590a2d 0xda41bc829b0bf9 0xc5450986670cca 0x23ec47f864112fe) (w 0x1fec00083bf0046 0x1438a80210dd6 0xde414d88a2804f 0x5c333866506d2)) (q (w 0x287c509815f0a6a 0x843fd80010356 0x13ba00bc027000a 0xd8c01280370d22) (w 0x4c4748b95086e 0x206c47d80290036 0x1400b80590046 0xda41bc80848043))) (q (q (w 0x23a418a8a1302be 0x1c5447d80130c82 0x26b400b81ab0ff6 0x4e01180050042) (w 0x33645498e8d01b1 0x34200bc65f0b96 0x8600980010046 0x22b440d81990019)) (q (w 0x23fc4678001012e 0x8c47d80131176 0x18a000c0050042 0x197c00087e7077e) (w 0x3600085230032 0x215c74684f51591 0x59c66c80170476 0x6c32f800702f6)))) (q (q (q (w 0x4291800d01fa 0x2003c001003a 0x429180191d22 0x30c037848a801b) (w 0xfec1b1801f0096 0x372419e801b0766 0xc0228207003a 0x3407e86cd0066)) (q (w 0x42918007019a 0x3f400d883c800f 0x1c0008523001a 0x1c00e8000800f) (w 0x360008b69000f 0x34003800f0001 0x207c08a8010801f 0x245445f88ed00da))) (q (q (w 0x1c000800311ae 0x16002800f001a 0x30941b180870029 0x340078007000a) (w 0x3da000c0010006 0x400480010016 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h15 h28 h36 h44 h48 h56 h58 h59 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u60 (R u56 (R u36 Z2664 36) 56) 60)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2700448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610⟩,⟨⟨(R Z272 u5 5),Z4033,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1112 85),(R u37 Z1876 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1293,(R u121 Z2096 121),Z3188⟩,⟨(R (R u15 Z745 15) u143 143),Z1519,Z2359,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 (R u1 Z1666 1) 37),Z2646⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4052,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1159 85),(R u37 Z1907 37),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z592 76),Z4152,(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1340 u92 92),Z2168,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z823,Z1542,(R u15 Z2398 15),Z3604⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R Z1039 u92 92),Z1737,(R u56 Z2764 56)⟩,⟨⟨(R Z429 u137 137),Z4072,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u56 Z1195 56),(R u37 Z1961 37),(R u121 Z2981 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1393,Z2214,Z3306⟩,⟨Z901,(R u15 Z1561 15),(R u108 Z2473 108),Z3746⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,(R u85 Z1073 85),Z1785,(R u56 Z2812 56)⟩,⟨⟨(R Z481 u12 12),Z4099,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1232 u120 120),Z2011,(R u121 Z3132 121)⟩,⟨Z716,Z1496,(R u101 Z2304 101),Z3385⟩,⟨Z932,Z1592,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3917,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z1640,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z287,Z4037,Z287,Z287⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u15 Z529 15),(R Z4134 u48 48),(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3205⟩,⟨(R u15 Z780 15),Z1525,Z2368,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1016,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨⟨(R Z379 u136 136),Z4057,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1169 85),(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4160,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1358,Z2185,Z3247⟩,⟨(R u21 (R u1 Z847 1) 21),Z1546,(R u15 Z2402 15),Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1046 21),(R Z1759 u100 100),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1200 56),(R u37 Z1972 37),(R u121 Z3038 121)⟩,⟨Z671,(R u21 Z1455 21),(R u108 (R u76 Z2256 76) 108),Z3317⟩,⟨Z908,Z1566,Z2488,Z3765⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4018,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1078 21),Z1811,Z2823⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,(R u57 Z1245 57),(R u56 (R u36 Z2030 36) 56),(R u121 Z3144 121)⟩,⟨Z721,Z1504,Z2325,Z3415⟩,⟨Z942,(R Z1603 u79 79),Z2580,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1647,Z2629⟩,⟨⟨Z291,Z4042,Z291,Z291⟩,(R u21 Z1141 21),(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z541 76),(R Z4140 u48 48),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1322,Z2135,Z3209⟩,⟨(R u76 Z814 76),Z1532,Z2372,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,Z1712,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,Z1182,(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3259⟩,⟨(R u85 (R u65 Z873 65) 85),Z1551,Z2420,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1057 21),(R u36 Z1770 36),Z2778⟩,⟨⟨Z465,Z4084,Z465,Z465⟩,Z1214,(R u101 Z1987 101),Z3105⟩,⟨Z681,(R u21 Z1467 21),(R u37 Z2278 37),Z3322⟩,⟨Z923,(R u15 Z1572 15),Z2537,Z3810⟩⟩,⟨⟨⟨Z173,Z4023,Z173,Z173⟩,(R u21 Z1085 21),(R u36 Z1822 36),Z2850⟩,⟨⟨(R u76 Z498 76),Z4118,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1256,(R (R Z2060 u100 100) u120 120),Z3168⟩,⟨(R u15 Z728 15),Z1511,Z2339,Z3449⟩,⟨Z946,Z1609,Z2589,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R Z1655 u92 92),Z2642⟩,⟨⟨(R u15 Z305 15),Z4048,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1154 u151 151),(R u101 Z1901 101),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z548 76),Z4146,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1336 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3227⟩,⟨Z819,Z1538,Z2377,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4068,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,(R u101 Z1941 101),(R u121 Z2977 121)⟩,⟨(R u15 Z622 15),(R Z1389 u92 92),(R u108 Z2201 108),Z3263⟩,⟨Z896,Z1557,(R u108 Z2462 108),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u36 Z1774 36),(R Z2802 u120 120)⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,Z1222,(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨Z690,(R u85 Z1482 85),(R u37 Z2287 37),Z3328⟩,⟨Z927,Z1583,Z2551,Z3820⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4027,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1107 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u56 Z2862 56)⟩,⟨⟨Z502,(R Z4124 u48 48),Z502,Z502⟩,(R u121 Z1274 121),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z734 15),Z1515,Z2349,Z3489⟩,⟨Z957,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2593,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3909 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,Z1634,Z2613⟩,⟨⟨Z284,Z4034,Z284,Z284⟩,Z1128,(R u37 Z1879 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u15 Z524 15),Z4131,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1294,(R u121 Z2100 121),Z3193⟩,⟨(R (R u15 Z748 15) u143 143),Z1520,Z2361,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 (R u1 Z1672 1) 37),Z2677⟩,⟨⟨Z363,Z4054,Z363,Z363⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4153,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1341,Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z830,Z1543,Z2399,Z3609⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1040 u92 92),Z1755,(R u56 Z2765 56)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u37 Z1969 37),(R u121 Z2982 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1447,Z2222,(R (R Z3311 u120 120) u124 124)⟩,⟨Z903,Z1562,(R u108 Z2478 108),Z3747⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),Z1791,(R u56 Z2813 56)⟩,⟨⟨(R u76 Z486 76),Z4100,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1235,(R u56 (R u36 Z2017 36) 56),(R u121 Z3137 121)⟩,⟨Z718,Z1500,(R u101 Z2311 101),Z3388⟩,⟨Z934,Z1597,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z1641,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z288,Z4039,Z288,Z288⟩,(R u21 Z1132 21),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨(R u15 Z530 15),(R Z4135 u48 48),(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2112,Z3206⟩,⟨(R u15 Z785 15),Z1527,Z2369,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,⟨⟨Z383,Z4058,Z383,Z383⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z602 76),Z4161,(R u76 Z602 76),(R u76 Z602 76)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2188,Z3252⟩,⟨(R u21 (R u1 Z849 1) 21),Z1547,Z2411,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3999 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),(R Z1760 u100 100),(R u56 Z2769 56)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1201 56),(R u37 Z1974 37),(R u121 Z3039 121)⟩,⟨Z674,(R u21 Z1456 21),(R u108 (R u76 Z2262 76) 108),Z3318⟩,⟨Z920,(R u15 Z1569 15),(R u57 Z2490 57),Z3769⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4019,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1080 21),(R Z1813 u100 100),Z2824⟩,⟨⟨Z495,(R Z4115 u48 48),Z495,Z495⟩,(R u57 Z1248 57),Z2046,Z3158⟩,⟨Z723,Z1506,Z2329,Z3417⟩,⟨Z943,(R Z1605 u79 79),Z2583,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,Z1648,Z2630⟩,⟨⟨Z293,Z4043,Z293,Z293⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z542 76),Z4141,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1331,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3210⟩,⟨(R u76 Z815 76),Z1533,Z2374,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z404,Z4064,Z404,Z404⟩,Z1187,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨(R (R u76 Z612 76) u92 92),Z1381,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3260⟩,⟨(R u85 (R u65 Z875 65) 85),Z1553,Z2425,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z1771 36),Z2796⟩,⟨⟨Z466,(R Z4085 u48 48),Z466,Z466⟩,Z1216,(R u101 Z1988 101),(R u57 Z3106 57)⟩,⟨Z683,(R Z1470 u157 157),(R u37 Z2281 37),Z3323⟩,⟨Z924,(R u15 Z1573 15),Z2541,Z3813⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4024,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1103 85),(R u36 Z1825 36),Z2851⟩,⟨⟨(R u76 Z499 76),Z4119,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1265 121),Z2064,Z3178⟩,⟨(R u15 Z729 15),Z1512,Z2346,Z3471⟩,⟨Z953,Z1614,Z2590,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,Z1656,Z2643⟩,⟨⟨(R Z323 u5 5),Z4049,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121)⟩,⟨⟨Z554,Z4147,Z554,Z554⟩,(R Z1337 u92 92),(R u108 Z2147 108),Z3231⟩,⟨(R u76 Z820 76),Z1539,Z2382,Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1034,(R u36 Z1728 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z411 1),Z4069,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u56 Z1191 56),Z1958,(R u121 Z2978 121)⟩,⟨(R Z643 u5 5),(R Z1390 u92 92),(R u108 Z2203 108),Z3293⟩,⟨Z897,Z1558,(R u108 Z2466 108),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u36 Z1775 36),(R Z2803 u120 120)⟩,⟨⟨Z478,Z4090,Z478,Z478⟩,Z1225,(R u101 Z1998 101),(R u57 Z3118 57)⟩,⟨(R Z692 u142 142),(R u85 Z1487 85),(R u37 Z2290 37),Z3351⟩,⟨Z928,Z1584,Z2560,Z3823⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4028,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1108 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u56 Z2863 56)⟩,⟨⟨Z504,Z4125,Z504,Z504⟩,(R u121 Z1277 121),(R u57 Z2076 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 Z736 15),Z1516,(R Z2351 u48 48),Z3491⟩,⟨Z959,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,Z1635,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,Z1129,(R u37 Z1885 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨(R u15 Z525 15),Z4132,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1296,(R u121 Z2102 121),Z3195⟩,⟨Z777,Z1521,Z2365,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3956,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,⟨⟨Z373,Z4055,Z373,Z373⟩,(R u85 Z1167 85),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z596 76),Z4158,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1353,Z2181,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1544,(R u15 Z2400 15),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1041 u92 92),Z1757,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1197 56),(R u37 Z1970 37),(R u121 Z3036 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u21 Z1449 21),(R u108 Z2250 108),(R (R Z3315 u120 120) u124 124)⟩,⟨Z904,(R u15 Z1563 15),(R u108 Z2480 108),Z3749⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4016,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1076,Z1808,(R u56 Z2814 56)⟩,⟨⟨(R u76 Z488 76),Z4101,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1239 57),(R u56 (R u36 Z2023 36) 56),(R u121 Z3138 121)⟩,⟨Z719,Z1501,(R u101 Z2317 101),Z3390⟩,⟨Z936,(R Z1600 u79 79),Z2571,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z1642,Z2625⟩,⟨⟨Z289,Z4040,Z289,Z289⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R u15 Z531 15),(R Z4136 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,Z3207⟩,⟨Z791,Z1529,Z2370,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u101 (R u65 Z1703 65) 101),Z2700⟩,⟨⟨Z400,Z4059,Z400,Z400⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4167,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u85 (R u65 Z862 65) 85),Z1548,Z2414,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4000 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),(R Z1761 u100 100),Z2770⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,(R u56 Z1202 56),(R Z1983 u167 167),(R u121 Z3040 121)⟩,⟨Z675,(R u21 Z1462 21),(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3319⟩,⟨Z921,(R u15 Z1570 15),Z2511,Z3773⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4020,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1081 21),(R Z1814 u100 100),Z2832⟩,⟨⟨(R u76 Z496 76),Z4116,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u57 Z1251 57),Z2052,Z3166⟩,⟨(R u15 Z725 15),Z1507,Z2335,Z3420⟩,⟨Z944,Z1606,Z2586,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R Z1653 u92 92),Z2639⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z546 76),Z4142,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1334,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u76 Z816 76),Z1536,Z2375,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,Z1188,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨(R u15 Z619 15),Z1384,(R u108 Z2198 108),Z3261⟩,⟨Z883,Z1554,(R Z2430 u79 79),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u36 Z1772 36),Z2797⟩,⟨⟨Z469,(R Z4086 u48 48),Z469,Z469⟩,Z1219,(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨Z684,(R u85 Z1475 85),(R u37 Z2284 37),Z3325⟩,⟨Z925,Z1575,Z2547,Z3816⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4025 u48 48),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1104 85),(R u36 Z1831 36),(R Z2855 u120 120)⟩,⟨⟨(R u76 Z500 76),Z4122,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z730 15),Z1513,Z2347,Z3475⟩,⟨Z954,Z1620,Z2591,Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3952 u48 48),Z35,Z35⟩,Z992,(R Z1657 u92 92),Z2644⟩,⟨⟨Z333,Z4050,Z333,Z333⟩,(R u85 Z1157 85),Z1905,(R u121 Z2932 121)⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,(R Z1338 u92 92),Z2152,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z821 76),Z1540,Z2394,Z3601⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1036 u92 92),Z1729,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z414 1),(R Z4070 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1193,(R u37 Z1959 37),(R u121 Z2979 121)⟩,⟨Z650,(R Z1391 u92 92),(R u108 Z2204 108),Z3294⟩,⟨Z898,(R u15 Z1559 15),(R u108 Z2467 108),Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),Z1782,Z2806⟩,⟨⟨Z479,Z4092,Z479,Z479⟩,(R Z1230 u120 120),(R u101 Z1999 101),(R u57 Z3124 57)⟩,⟨Z705,(R u85 Z1488 85),(R u37 Z2296 37),Z3352⟩,⟨Z929,Z1586,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4029,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1109 85),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u56 Z2869 56)⟩,⟨⟨Z505,Z4126,Z505,Z505⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z740 15),Z1517,(R Z2353 u48 48),Z3493⟩,⟨Z962,(R (R Z1630 u64 64) u160 160),Z2606,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,Z1636,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z286,Z4036,Z286,Z286⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z528,(R Z4133 u48 48),Z528,Z528⟩,Z1305,(R u121 Z2106 121),Z3199⟩,⟨(R u15 Z779 15),Z1524,Z2367,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 (R u1 Z1678 1) 37),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R Z376 u136 136),(R Z4056 u48 48),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4159,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,Z1355,Z2183,Z3245⟩,⟨(R u21 (R u1 Z842 1) 21),Z1545,(R u15 Z2401 15),Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),Z1758,(R u56 Z2767 56)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u37 Z1971 37),(R u121 Z3037 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u21 Z1452 21),(R u108 (R u76 Z2253 76) 108),(R (R Z3316 u120 120) u124 124)⟩,⟨Z906,(R u15 Z1565 15),Z2485,Z3756⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4017,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1077 21),Z1810,(R u56 Z2815 56)⟩,⟨⟨(R u76 Z489 76),Z4102,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u57 Z1242 57),(R u56 Z2027 56),(R u121 Z3143 121)⟩,⟨Z720,Z1503,(R u101 Z2320 101),Z3412⟩,⟨Z941,Z1601,Z2579,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z1646,Z2627⟩,⟨⟨Z290,(R Z4041 u48 48),Z290,Z290⟩,(R u21 Z1140 21),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z532,(R Z4139 u48 48),Z532,Z532⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2124,Z3208⟩,⟨(R (R Z803 u12 12) u48 48),Z1530,Z2371,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z401,Z4060,Z401,Z401⟩,Z1180,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u85 (R u65 Z868 65) 85),Z1550,Z2416,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4001,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1053 21),Z1765,Z2771⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,Z1213,(R u101 Z1986 101),(R u121 Z3041 121)⟩,⟨Z678,(R u21 Z1464 21),Z2276,Z3321⟩,⟨Z922,Z1571,(R u121 Z2516 121),Z3774⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4021,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1083 21),(R u36 Z1819 36),Z2849⟩,⟨⟨(R u76 Z497 76),Z4117,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u57 Z1254 57),(R (R Z2058 u100 100) u120 120),Z3167⟩,⟨(R u15 Z727 15),Z1510,Z2336,Z3445⟩,⟨Z945,Z1608,Z2588,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R Z1654 u92 92),Z2641⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z547 76),Z4143,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1335 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3225⟩,⟨Z817,Z1537,Z2376,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,(R u36 Z1726 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,(R u56 Z1189 56),(R u101 Z1940 101),(R u121 Z2945 121)⟩,⟨(R u15 Z621 15),(R Z1388 u92 92),(R u108 Z2200 108),Z3262⟩,⟨Z894,(R u15 Z1556 15),(R Z2434 u79 79),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u36 Z1773 36),Z2799⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,Z1220,(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨Z687,(R u85 Z1481 85),(R u37 Z2285 37),Z3327⟩,⟨Z926,Z1580,Z2548,Z3817⟩⟩,⟨⟨⟨Z179,Z4026,Z179,Z179⟩,(R u85 Z1106 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2856 u120 120)⟩,⟨⟨(R u76 Z501 76),Z4123,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z731 15),Z1514,Z2348,Z3488⟩,⟨Z956,(R (R Z1627 u28 28) u160 160),Z2592,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1001,(R Z1658 u92 92),Z2645⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4051,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1158 85),(R u37 Z1906 37),(R u121 Z2933 121)⟩,⟨⟨(R Z564 u79 79),Z4149,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1339,(R u108 Z2154 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z822 76),Z1541,(R u15 Z2395 15),Z3602⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,(R Z1037 u92 92),Z1732,Z2753⟩,⟨⟨(R u1 Z420 1),Z4071,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1194,(R u37 Z1960 37),(R u121 Z2980 121)⟩,⟨Z651,(R Z1392 u92 92),(R u108 Z2205 108),Z3300⟩,⟨Z899,Z1560,(R u108 Z2468 108),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),Z1784,(R u56 Z2811 56)⟩,⟨⟨(R Z480 u12 12),Z4094,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1231 u120 120),(R u101 Z2000 101),Z3129⟩,⟨Z714,(R u85 Z1493 85),(R Z2299 u173 173),Z3375⟩,⟨Z930,Z1588,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z262,Z4032,Z262,Z262⟩,(R u85 Z1111 85),(R u37 Z1873 37),(R u56 Z2875 56)⟩,⟨⟨Z510,Z4127,Z510,Z510⟩,Z1288,Z2086,Z3186⟩,⟨(R u15 Z743 15),Z1518,Z2358,Z3495⟩,⟨Z967,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2607,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
