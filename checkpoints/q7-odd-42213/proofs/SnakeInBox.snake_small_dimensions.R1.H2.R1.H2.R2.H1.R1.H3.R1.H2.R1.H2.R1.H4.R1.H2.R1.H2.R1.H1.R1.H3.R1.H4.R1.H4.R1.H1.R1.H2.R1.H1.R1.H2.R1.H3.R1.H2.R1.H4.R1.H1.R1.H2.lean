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
private def s2698354 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1810525) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8117414157133615939724) (lf 2056371) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35737416622097) (lf 15033958464) (lf 35737416622097) (lf 35737416622097)) (lf 140200686117047)) (node (node (lf 2617319431) (lf 140202699612375) (lf 2617319431) (lf 2617319431)) (node (lf 1859747) (lf 9445872513900345131196) (lf 1859747) (lf 1859747)) (node (lf 4026966052) (lf 1884384) (lf 4026966052) (lf 4026966052)) (lf 1630403)) (node (node (lf 112711552966797) (lf 1071984270166999206) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875298439) (lf 141304224555201) (lf 127005875298439) (lf 127005875298439)) (lf 16845873339) (lf 1679555)) (node (node (lf 10537312389) (lf 1067481769849749676) (lf 10537312389) (lf 10537312389)) (node (lf 12685025453) (lf 14362476560) (lf 12685025453) (lf 12685025453)) (lf 139100906021021) (lf 663569))) (node (node (node (lf 1597573) (lf 139103322218715) (lf 1597573) (lf 1597573)) (node (lf 4362346525) (lf 1126034062429536434) (lf 4362346525) (lf 4362346525)) (node (lf 4362477585) (lf 1835075) (lf 4362477585) (lf 4362477585)) (lf 1144019871287689390)) (node (node (lf 11208417415) (lf 17248821469) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 9445872510601273245884) (lf 99517145063557) (lf 99517145063557)) (node (lf 1098981675319574676) (lf 2080992) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 954875284410613892)) (node (node (lf 7674638256168252850316) (lf 128108608659625) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26391030841380) (lf 3252619) (lf 26391030841380) (lf 26391030841380)) (lf 1548349) (lf 1794243)) (node (node (lf 117110136348821) (lf 140203773452463) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 1491107) (lf 15906218149) (lf 15906218149)) (lf 106115557073053) (lf 1744981))) (node (node (node (lf 1597587) (lf 139103322218701) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 16443416757) (lf 15100813469) (lf 15100813469)) (node (lf 106114751766697) (lf 1835222) (lf 106114751766697) (lf 106114751766697)) (lf 35738289143840)) (node (node (lf 2751602697) (lf 9003074085041039229092) (lf 2751602697) (lf 2751602697)) (node (lf 125906229436549) (lf 1153061709118554334) (lf 125906229436549) (lf 125906229436549)) (lf 105015642742935) (lf 127007486173319)) (node (node (lf 14161207443) (lf 1941739) (lf 14161207443) (lf 14161207443)) (node (lf 792726454291169416) (lf 3309867) (lf 792726454291169416) (lf 792726454291169416)) (lf 68723839311925) (lf 14832771277)) (node (node (lf 14429905047) (lf 7382630448) (lf 14429905047) (lf 14429905047)) (node (lf 12819243183) (lf 1835171) (lf 12819243183) (lf 12819243183)) (lf 139100905971869) (lf 999917328870719638))) (node (node (node (lf 11074183301) (lf 9298167940976811344076) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 8389492796) (lf 319523) (lf 319523)) (node (lf 12550840499) (lf 1925334) (lf 12550840499) (lf 12550840499)) (lf 1153027620231151776)) (node (node (lf 11342585993) (lf 9003074085041038983332) (lf 11342585993) (lf 11342585993)) (node (lf 100617059377319) (lf 1148555359906676926) (lf 100617059377319) (lf 100617059377319)) (lf 104465886920854) (lf 5369282568)) (node (node (lf 46732801122309) (lf 8389501005) (lf 46732801122309) (lf 46732801122309)) (node (lf 1433773) (lf 3342701) (lf 1433773) (lf 1433773)) (lf 106115557187741) (lf 7449747535)) (node (node (lf 87970997764232) (lf 2007251) (lf 87970997764232) (lf 87970997764232)) (node (lf 11745419407) (lf 15033860148) (lf 11745419407) (lf 11745419407)) (lf 4362592303) (lf 15034138836)))) (node (node (node (node (lf 1106053) (lf 68725718605909) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615890572) (lf 1859795) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35737416572945) (lf 17047224384) (lf 35737416572945) (lf 35737416572945)) (lf 140200686117039)) (node (node (lf 11208302727) (lf 140202699579599) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 9445872513900345000124) (lf 1351717) (lf 1351717)) (node (lf 4026966036) (lf 1835115) (lf 4026966036) (lf 4026966036)) (lf 1613893)) (node (node (lf 113261375774854) (lf 1044962122311188646) (lf 113261375774854) (lf 113261375774854)) (node (lf 6715398561535624495238) (lf 141304291655872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325083) (lf 1794253)) (node (node (lf 12147990677) (lf 1135037413930401964) (lf 12147990677) (lf 12147990677)) (node (lf 15906250925) (lf 15033565200) (lf 15906250925) (lf 15906250925)) (lf 106115557138605) (lf 123159329751244))) (node (node (node (lf 1335431) (lf 123709890977949) (lf 1335431) (lf 1335431)) (node (lf 4362346513) (lf 16980549861) (lf 4362346513) (lf 4362346513)) (node (lf 106114751783081) (lf 1835203) (lf 106114751783081) (lf 106114751783081)) (lf 1581121)) (node (node (lf 13355901063) (lf 15504023779) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 141304358887647) (lf 125906229469349) (lf 125906229469349)) (lf 1098977826827436180) (lf 1630279)) (node (node (lf 7674638256168252833928) (lf 15638249640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26391030841352) (lf 3350935) (lf 26391030841352) (lf 26391030841352)) (lf 35738222026805) (lf 1053962173398220994)) (node (node (lf 12282159251) (lf 1076488969238724782) (lf 12282159251) (lf 12282159251)) (node (lf 15906349229) (lf 1753123) (lf 15906349229) (lf 15906349229)) (lf 139101174472877) (lf 6174711876))) (node (node (node (lf 873787397950718084) (lf 123709890863261) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454621) (lf 17114833147) (lf 123708011454621) (lf 123708011454621)) (node (lf 106114751766673) (lf 15302574180) (lf 106114751766673) (lf 106114751766673)) (lf 35738289045536)) (node (node (lf 11342520455) (lf 8707908163813707907236) (lf 11342520455) (lf 11342520455)) (node (lf 8412490009117514285188) (lf 1153061709118554302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 104465887019174) (lf 127008023044231)) (node (node (lf 1220629) (lf 1958123) (lf 1220629) (lf 1220629)) (node (lf 1044928033423917192) (lf 3326251) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 68723839311917) (lf 15906480325)) (node (node (lf 118209782145171) (lf 7248412720) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702671) (lf 14362673192) (lf 11879702671) (lf 11879702671)) (lf 139100905906333) (lf 1761493))) (node (node (node (lf 13221666949) (lf 140202833862875) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 8389361724) (lf 1351843) (lf 1351843)) (node (lf 12148170899) (lf 16913186940) (lf 12148170899) (lf 12148170899)) (lf 1153027620231053472)) (node (node (lf 86321394720901) (lf 128108608413863) (lf 86321394720901) (lf 86321394720901)) (node (lf 100616656707719) (lf 141304359002337) (lf 100616656707719) (lf 100616656707719)) (lf 855784546461073558) (lf 5369266184)) (node (node (lf 10537312403) (lf 8389500973) (lf 10537312403) (lf 10537312403)) (node (lf 1532077) (lf 3252619) (lf 1532077) (lf 1532077)) (lf 139101174472891) (lf 16040714439)) (node (node (lf 119859250946194) (lf 2007219) (lf 119859250946194) (lf 119859250946194)) (node (lf 16040452263) (lf 1753270) (lf 16040452263) (lf 16040452263)) (lf 106115691405495) (lf 14967087323)))) (node (node (node (node (lf 1204357) (lf 68725718556749) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 1859763) (lf 1318945) (lf 1318945)) (node (lf 4362477609) (lf 1753155) (lf 4362477609) (lf 4362477609)) (lf 140200551866551)) (node (node (lf 13355786375) (lf 1008928926708973774) (lf 13355786375) (lf 13355786375)) (node (lf 55528894308389) (lf 9445872513899808129212) (lf 55528894308389) (lf 55528894308389)) (node (lf 846776247694688404) (lf 1925344) (lf 846776247694688404) (lf 846776247694688404)) (lf 6778691653)) (node (node (lf 6493974569610265067656) (lf 1071984270166769830) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8486285992611741450374) (lf 141304157438144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16845889723) (lf 1695939)) (node (node (lf 12147925125) (lf 1957999) (lf 12147925125) (lf 12147925125)) (node (lf 12684992677) (lf 14362574876) (lf 12684992677) (lf 12684992677)) (lf 106115557138589) (lf 14698602707))) (node (node (node (lf 1597575) (lf 139103053766813) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 16980549813) (lf 10805813393) (lf 10805813393)) (node (lf 97318524493969) (lf 14363033684) (lf 97318524493969) (lf 97318524493969)) (lf 35738356260897)) (node (node (lf 13356032135) (lf 6778552356) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 140204578824383) (lf 99517413499013) (lf 99517413499013)) (lf 9002857884217955877012) (lf 5302181895)) (node (node (lf 10134659219) (lf 15638233256) (lf 10134659219) (lf 10134659219)) (node (lf 26391030824968) (lf 3227943) (lf 26391030824968) (lf 26391030824968)) (lf 35738221977645) (lf 1679437)) (node (node (lf 12282159239) (lf 1144045712696787118) (lf 12282159239) (lf 12282159239)) (node (lf 15906218125) (lf 1753251) (lf 15906218125) (lf 15906218125)) (lf 103915996946589) (lf 5704810516))) (node (node (node (lf 11074084997) (lf 139103322218653) (lf 11074084997) (lf 11074084997)) (node (lf 15101075617) (lf 2072701) (lf 15101075617) (lf 15101075617)) (node (lf 797232803100295312) (lf 1884374) (lf 797232803100295312) (lf 797232803100295312)) (lf 35738154827808)) (node (node (lf 9731907717) (lf 9003056068993060733092) (lf 9731907717) (lf 9731907717)) (node (lf 1368103) (lf 1153061709118423230) (lf 1368103) (lf 1368103)) (lf 104465887019158) (lf 963883583311200390)) (node (node (lf 46732801122323) (lf 1941613) (lf 46732801122323) (lf 46732801122323)) (node (lf 1044931881915957384) (lf 3293515) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 68723570810909) (lf 15906611405)) (node (node (lf 1237129) (lf 2056437) (lf 1237129) (lf 1237129)) (node (lf 16040468655) (lf 15033761832) (lf 16040468655) (lf 16040468655)) (lf 1564735) (lf 1843415))) (node (node (node (lf 13221798021) (lf 140202833862871) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 139105067180221) (lf 1368227) (lf 1368227)) (node (lf 12550856883) (lf 2080982) (lf 12550856883) (lf 12550856883)) (lf 1153027620096835744)) (node (node (lf 95118293082253) (lf 131407143297191) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875314855) (lf 141304359002305) (lf 127005875314855) (lf 127005875314855)) (lf 12819341499) (lf 12175328519692063703106)) (node (node (lf 12147925139) (lf 110016824868412175078228012) (lf 12147925139) (lf 12147925139)) (node (lf 1053944579064430754) (lf 10939924496) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 103916399665309) (lf 663631)) (node (node (lf 6936696433977169445004) (lf 2056419) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16040583343) (lf 1835190) (lf 16040583343) (lf 16040583343)) (lf 140200686117051) (lf 14832853147)))) (node (node (node (node (lf 1335429) (lf 68725718556701) (lf 1335429) (lf 1335429)) (node (lf 2214830097) (lf 1728691) (lf 2214830097) (lf 2214830097)) (node (lf 3288670225) (lf 1753283) (lf 3288670225) (lf 3288670225)) (lf 140200551833775)) (node (node (lf 11208351879) (lf 15101321437) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 9335178535360133824700) (lf 99517413531813) (lf 99517413531813)) (node (lf 1098981675319574692) (lf 16913268860) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 125907840311429)) (node (node (lf 7674566190327676371080) (lf 1071983720075411622) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1384489) (lf 3227907) (lf 1384489) (lf 1384489)) (lf 16845856923) (lf 1794255)) (node (node (lf 99516339626117) (lf 140203773452495) (lf 99516339626117) (lf 99516339626117)) (node (lf 11611185293) (lf 15033663516) (lf 11611185293) (lf 11611185293)) (lf 139101174472885) (lf 14430134419))) (node (node (node (lf 1335443) (lf 139103322218709) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 16443547829) (lf 12953329821) (lf 12953329821)) (node (lf 106114751783057) (lf 15034122324) (lf 106114751783057) (lf 106114751783057)) (lf 35738289143856)) (node (node (lf 2751537159) (lf 59380406452260) (lf 2751537159) (lf 2751537159)) (node (lf 125906229502117) (lf 140203773386943) (lf 125906229502117) (lf 125906229502117)) (lf 1098981675319459988) (lf 127008023109831)) (node (node (lf 14161191059) (lf 893035) (lf 14161191059) (lf 14161191059)) (node (lf 92919941079177) (lf 3244331) (lf 92919941079177) (lf 92919941079177)) (lf 35738221977629) (lf 7315529805)) (node (node (lf 14429642887) (lf 7382859824) (lf 14429642887) (lf 14429642887)) (node (lf 11879702695) (lf 1835043) (lf 11879702695) (lf 11879702695)) (lf 139100905971885) (lf 14967038103))) (node (node (node (lf 11074117765) (lf 139103053652125) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454609) (lf 8389492828) (lf 123708011454609) (lf 123708011454609)) (node (lf 12282405043) (lf 1753195) (lf 12282405043) (lf 12282405043)) (lf 141300197728417)) (node (node (lf 11342520453) (lf 9003074083391570215076) (lf 11342520453) (lf 11342520453)) (node (lf 1324083581831888902) (lf 1153061708313116862) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 100617260679318) (lf 5369282628)) (node (node (lf 46732801187861) (lf 8389501029) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994736881380318609442) (lf 3318163) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 106115557187765) (lf 15906480269)) (node (node (lf 1319061) (lf 2007267) (lf 1319061) (lf 1319061)) (node (lf 12819226791) (lf 14362771508) (lf 12819226791) (lf 12819226791)) (lf 4362592315) (lf 1843413))) (node (node (node (lf 7231862348606289805445) (lf 140202833862863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 9445872513900345131228) (lf 1466531) (lf 1466531)) (node (lf 12282388627) (lf 15302656100) (lf 12282388627) (lf 12282388627)) (lf 1614019)) (node (node (lf 112710479126669) (lf 1071984270166999238) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 141304358772929) (lf 127005875364007) (lf 127005875364007)) (lf 12685107355) (lf 1695949)) (node (node (lf 117110136283283) (lf 139104127590605) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 13087408144) (lf 11879686309) (lf 11879686309)) (lf 139100906021045) (lf 663629)) (node (node (lf 8117288054694580748428) (lf 2056403) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1450033) (lf 14362869824) (lf 1450033) (lf 1450033)) (lf 106115691372719) (lf 14967070875)))))
set_option maxRecDepth 65536 in
private def p2698354 : Prog := (q (q (q (q (q (q (q (q (w 0x496092827b025d 0x19e03380ad02da 0x1f2056c1170269 0x372195c0e501ce) (w 0xa920bec17d0306 0x8e20c1c2a904ea 0x1ea119c23304ee 0x1fe03f8083027e)) (q (w 0x4fe14982bd0545 0x4fa11cc2930545 0xa8209fc167051a 0xaec11c42a58526) (w 0xaa608880dc8473 0xb52196c1750325 0x35c0de82d105ae 0xb460538124837b))) (q (q (w 0xb2e06b82cb05a5 0x91206fc0df01b9 0x5c409442d3817a 0xb560c280dc82e3) (w 0x4da16bc2550305 0x9ec14f432f850e 0x27c09b82e88663 0xa340b842e9813a)) (q (w 0xa4c1584171822e 0x57c0b780dc8667 0x5840b980dc866b 0xcde05280c882c3) (w 0x8b219cc11d01b9 0x96c14c422d814a 0xcf60d281ea8677 0x616482c70001)))) (q (q (q (w 0x27405f83390269 0xb2608b8126858f 0xb3c06b4339815e 0xb3e0ab80dc81af) (w 0x5760b6815d01b9 0x4a20dbc1a5036d 0xa4c15940e581ca 0x12601e8048867f)) (q (w 0xb3a022c0f90089 0x74c11842cf82c6 0x3e40214341846a 0x66408782ce81f3) (w 0x36c0c443438336 0x38408a434581b2 0xd1e0cd819901ea 0x3720f6c1a503d9))) (q (q (w 0x4da1a4c15902d2 0x492016c02b005a 0x1c4174434b8146 0xd3612b822e85d3) (w 0x66a1a7c1e10375 0x2fc09940ef81de 0xd4e0bd80dc86a3 0x30a1a5c0530695)) (q (w 0xa607b81310052 0x90a061c0f101bd 0x4640614025804a 0x37e0ce8129025e) (w 0x92a078c22b048d 0x3d41594119848e 0x6ea07ac17d0336 0x784139412f8062))))) (q (q (q (q (w 0x5fc07781328377 0xd56060813681df 0xb520c4c13d0311 0x2c409542d5830e) (w 0x3ec0994357851e 0xa4c0c382b306b3 0x2b407b813686b7 0x2b40c480f7822e)) (q (w 0x396072812a8313 0x4a21aec2d50159 0xcd20c4c1170312 0x37219ac11706b6) (w 0xa821adc16b02b6 0x4a406f828104a2 0x2ca06fc1670332 0x3e2073c01701ce))) (q (q (w 0x2740144027804e 0x39e04d80e68053 0x6d207cc25304d5 0x67c0d441b58342) (w 0x31604e80c48353 0x982129c25304d9 0x944131426184a2 0x2ce04d80b284a3)) (q (w 0x972061c09b0185 0x26405b425d849e 0x2de16d82cc8133 0x4a0e2c1c50025) (w 0x684009419f833e 0x7060e080128343 0x4a0e4c1c90025 0xc2c0094263860e)))) (q (q (q (w 0x4e16f801284d7 0x72a008c0110395 0x340e540098012 0x72e1768262801b) (w 0x4a131c2f104d5 0xb1c09c401385ba 0x8be052822e84d7 0x2ca090c0a50241)) (q (w 0xb5409a4015802a 0x43c08983528167 0x66a089c19d0332 0xd6c087826d82fe) (w 0x64093410f8226 0x49407380828033 0x75407482608227 0xb1e14982b481d3))) (q (q (w 0xb5a0cac1050329 0x75413042018402 0x7560ea82a2859b 0x64a16dc2bd058d) (w 0xaf415242dd82f2 0xc1e08b812885bf 0x67a185c28d02ce 0xb1415a401d803a)) (q (w 0x7604d801c86a7 0x7c20e7c1cf052d 0x72a014c2b90052 0xc640088009001a) (w 0x27c04d812686bf 0xd86140812a824f 0x20a00cc0190251 0x5740944363807e)))))) (q (q (q (q (q (w 0x40416e406980d2 0x37e14680de8203 0x6740c180e30229 0x95e12b829881c7) (w 0xcfa012c0230049 0x3d41a44299857a 0x3f41ac40f582d2 0x25e04b810e85bb)) (q (w 0x91a087c16d0671 0x50c15a435984ce 0x6a411a4143828e 0xd960768250828f) (w 0x9c20a9c1530675 0x7d4182433b820a 0x60409c43098612 0xda605e813686cf))) (q (q (w 0xdae08b828f0255 0xcfa154c10b0551 0xa04077433f85aa 0x6641a480f506db) (w 0xd5a07ac181057e 0x7d4177434980ca 0x2240c842eb85d6 0xbbe19681348323)) (q (w 0x6a2196c2070679 0x3b413041a983a6 0x52410040ed83ae 0x75e0eb836483a7) (w 0x402087c28f021d 0xa4403441018116 0x25e160809680d3 0x73a07ac08f01e9)))) (q (q (q (w 0x74c11741cf840a 0x20a090c121067a 0x87c15840ed81da 0xcca0e9c27504ce) (w 0x7940f842018576 0x7e0eb801e840b 0xb2a000c2eb0001 0xbac06b41d785d6)) (q (w 0x6f617581bc81af 0x98a0fdc1fb0449 0xc940088009001a 0x8be1408330844b) (w 0x98614380710269 0xae2143c0570245 0x1c409b429185aa 0x8960fa82248563))) (q (q (w 0x4ca12dc25b0379 0x1c409c42cb822e 0xa5e101829685d7 0xc62198c105031d) (w 0x544198431983ea 0xc6618c83248667 0x2116c1a50459 0x80c14d400180b2)) (q (w 0x426084827280b3 0x45c09b809d06b9 0x5b408942038632 0x5c6031817082db) (w 0x90a09ac1810269 0x45c09b43258182 0xb0409380de867b 0x59c14682fd012a))))) (q (q (q (q (w 0x69409040df8616 0x49e0f481f88243 0x35e0bb817901ad 0xca20f4c18105b5) (w 0x27409941f98582 0xaec18042db813e 0x7e418142bd857a 0xc640be41f9857a)) (q (w 0x37618c80dc82fb 0x582135c31904d5 0xc640ae41618632 0xaf618c82ce82bb) (w 0xb52061c3190185 0xc641ad42cf8632 0xc0e18c833485ab 0xd0a185c31906b9))) (q (q (w 0xc6405943358632 0x2618c80088167 0x42006c3190019 0xc6403440118632) (w 0x25e18c809680d3 0xcfa07ac31901e9 0xc64154433f8632 0xa4618c82908553)) (q (w 0x23e047809505cd 0x37e19380df05f1 0x66c0ce816302f9 0xaf40be81988633) (w 0xc6618c810b0222 0x6640ce811102f9 0x5f4154819a8223 0x6640bd82a88687)))) (q (q (q (w 0xaa4136419d833a 0x56e0ce815b05aa 0x27e04f809b0255 0x5b2095c2bf0631) (w 0x574168410f821e 0x4da0b6c187059e 0x5a41a140bb8176 0x44615f811102b2)) (q (w 0x56602d806104c5 0x4460c082db0221 0x2ae14780ab0591 0x37205dc1170175) (w 0x45c1b4417b82f6 0x5ee0bf817a833b 0xb3a071c2d501c5 0x9b609980d101c2))) (q (q (w 0xaa611a81a90461 0xb46031815d0249 0x8d4118801b0351 0x96612c825a8353) (w 0x84e10582130021 0x76613981d904dd 0x6d212dc2670401 0xb40d041b584ce)) (q (w 0xd0e03581368633 0x5ac0be82690531 0x9a40b0416b85aa 0x1ea0b9c173067e) (w 0x88410241ff83fe 0xa6608b8348840b 0x962049c0930221 0x5541434111849e))))))) (q (q (q (q (q (q (w 0x966140813a82ab 0x2620eac1d50549 0x2fc06e40218042 0x40e08180cc8133) (w 0x96a135c17b04d5 0xc4081425b843e 0xa1e04482e68207 0x92a152c0c10265)) (q (w 0x8de11b82330456 0x3340d182550146 0x41c018812f04e6 0x6460a78190825f) (w 0x3e2125c0bd0595 0x7c407d823d03b6 0xad415b827f04b2 0x43402280d081f3))) (q (q (w 0x1c01d80a905a2 0xc8a01cc039011a 0x48a022c31703ea 0x46202bc057029e) (w 0x262086c1ab04ca 0x2661158247013a 0x3ba08cc1bb05c1 0x3fc08c8255045e)) (q (w 0x7d4071817f0336 0x254160815b012e 0x3be17482ec81c7 0xa2c09740e381c6) (w 0xc41a781a50626 0x25c17982e103c2 0x25416080ef02b6 0x7d4071820f061a)))) (q (q (q (w 0x99c0d7823e812f 0xa9c14982c281c7 0x78409740ef8306 0x75c16c825c81ff) (w 0x27405082428233 0x4be0a8818e813b 0x56e17681f505e1 0x2009c08b0025)) (q (w 0x26c1a0400180aa 0x72411240558142 0x2860ad81c1038a 0x91c11f80bd0499) (w 0x75e050835e831f 0x56c0e481c1038a 0x17403281ca8383 0x2ee03680ba838b))) (q (q (w 0x726035806d0395 0x1ea107c22b0485 0xd1c159422583fa 0x8fe0fa82f6845f) (w 0x96608f8073026d 0xdaa07ec0fd04a5 0x94e101805d015e 0xa3c11580af0551)) (q (w 0x4f609e830684bb 0x13c09e80510159 0x1340564051851e 0xa240a08145060e) (w 0xa3c08b822b00a2 0x4b402f825c80a3 0x374057823101d6 0xa3c08b822b017e))))) (q (q (q (q (w 0x17e028800f000a 0x4ec14482ad01f9 0xa3c08b804d009e 0x17c120824303b6) (w 0x3ac096404f8456 0x3ae14780af0462 0x13c07582dd01b9 0x3c028805f0482)) (q (w 0x3aa007c1170456 0x45c11580af0352 0xb4121404f851e 0x72c08b822b0182) (w 0x7cc016c299001e 0x17e0d9832480a3 0x4b4118815f04a1 0x67c00d801d034e))) (q (q (w 0x28200dc28f0456 0x37400d82350162 0x90c04e80bf009e 0x144007828f022e) (w 0x6e115802d00be 0x794144829d04a1 0x6a40d3812d0012 0x68405882350462)) (q (w 0x3c1478117009e 0x6bc115805f00a2 0x51a007c02d0036 0x3c003809b00aa) (w 0x3e147822b00a2 0x45c14c83430631 0x3e007815b0476 0xaf400dc2dd0131)))) (q (q (q (w 0x45c18380e502ae 0x76007815b051e 0xa3c0bd82bd0671 0x13e0368354805b) (w 0xa640e04051822e 0xb74016405180a2 0x91c0ad8117054a 0x156007822b0182)) (q (w 0x56c05680f70059 0xaf40b1801a8133 0x1340e0801902ae 0x45c00e80550132) (w 0x3e007815b051e 0xa3c03582530311 0x622007c051001e 0x6608b80e50166))) (q (q (w 0x3e007805d00a1 0xd6200dc08b05c5 0x30a00ec0c10362 0x1c40e4404d823a) (w 0xb60bf802c80a3 0x6202ac24f0231 0x31c07f4019813e 0x11c07980428117)) (q (w 0x19409240438096 0x12e0fa831a808f 0x384117836d0229 0x2660c0819b0332) (w 0xd82025c04b064d 0x3c18a409b84ea 0x6fc0e38218813b 0x63c15781f0813f)))))) (q (q (q (q (q (w 0x7c411e82b88143 0x2ce14982c4815f 0xbea070c23f05f1 0xaf4070409d813a) (w 0x3ae0b380e081cb 0x3ce10d821f06bd 0xb7c09f80e90249 0x8540c140e982ce)) (q (w 0x3fe0c3835081fb 0x75a08ac1cf0379 0x26004800d0022 0x85c03f400d8422) (w 0xd340a4834a8023 0x4660d2825703da 0x4b610682170011 0x4d209ec16501c1))) (q (q (w 0x7d4179413f823e 0x18c070414185ea 0x46e08d80e080c7 0x382053c0a701c1) (w 0x2b4070406780ce 0x4a609480e0815b 0x3820a2c16301c1 0x1740704125824a)) (q (w 0x19603280e080bb 0x3820a3c28d01c1 0x2a40704157851e 0x45e08b80e08153) (w 0x382058c0b101c1 0xb24070415f82de 0x5760ae80e082c7 0x3820b2c18901c1)))) (q (q (q (w 0xc2c07041678606 0x5ee19a80e082df 0x382034c06901c1 0x3dc07041138226) (w 0x5c60b880e081ef 0x3820bfc20301c1 0x6740704187867a 0x2ae05580e08313)) (q (w 0x382095c12b01c1 0x5b4070410f821e 0x63e16880e082db 0x3820ccc24b01c1) (w 0x2ec07040398072 0xb601680e08177 0x38200cc01901c1 0x26c070400f801e))) (q (q (w 0x11e02380e08137 0x38204ec09d01c1 0x3a4070419b838a 0x38608c80e081d3) (w 0xbea08cc1070199 0x5ec04c4097812e 0x3d417240998302 0xbb415f809902aa)) (q (w 0x25404b831b061a 0x434119409985f6 0x9c40dc8277016a 0x32c0d180a304aa) (w 0x4640dd81e10116 0x31c0838031069e 0x31c04c831c8063 0xbb4095831c8117))))) (q (q (q (q (w 0x25604582f3012a 0x55417280930639 0xc3404582f3012a 0x22e17d80970636) (w 0xada049c31103ee 0x91204ac2b90166 0xb4c13e82830052 0x6bc11180e304ce)) (q (w 0x25e05181248053 0xc6a04cc16d0331 0x53c0a882e501fa 0x78c02140a38292) (w 0xec03f81c70386 0x234002800300c2 0x79c03981f08007 0x36104800c800b))) (q (q (w 0xee15082cd0545 0x502021c15104ad 0x6d412140738156 0x784084407f8482) (w 0xa4c15d829e8157 0x32e0f980928167 0xc7a071c14701d1 0xd4171832d0062)) (q (w 0x8da018c13d05ce 0x68c0ab80b1003e 0x19419681eb063e 0x12c09e82e7040e) (w 0x7e02581410062 0xae40cb81ef00f1 0x34404d80fb0566 0x7c05480370216)))) (q (q (q (w 0x1c0a280e502fa 0x38418f400780ca 0x19409280b1003f 0x492003c04b000e) (w 0x1c07580e30162 0x24c187832900ca 0x1e04981f50196 0xc60a380eb0251)) (q (w 0xc3c0948157003d 0x17408d80310096 0x32c00381f504c6 0x81c14d401f8126) (w 0x7c0a4813d05ce 0x17408d80310096 0x1c0fa830f04c6 0xc7a003c0cb0126))) (q (q (w 0xbf406f802d065a 0x1c065830f0016 0xbf200fc077011e 0x7c018c06f015a) (w 0x7b200fc093000e 0x8c18f807900a6 0x2c17e8187005a 0x7c018830f00de)) (q (w 0x7d404980cb000e 0xa0409440078126 0x21c171400b84ea 0xcc0a0401f85ce) (w 0xc60698140805b 0x332019c07102dd 0x2dc05283370042 0x4cc05c815c8043)))))))) (q (q (q (q (q (q (w 0xb9201ac11705b6 0x224025c2e703ea 0x1be06c80a7031e 0x2240e0803905c9) (w 0x1bc019816f00d6 0xb92019c0bb02b6 0x9b40388131006a 0x2a401b804700f2)) (q (w 0xd6042811700ca 0xe6056816d05c9 0x5b401c81f5003d 0x4c03580ad00ba) (w 0xcc04480bb006a 0x1c418a401382b6 0x1e4031804a803f 0x3dc0c380c50046))) (q (q (w 0x2140098089003e 0x89c11481428027 0x5c089807d01ba 0x7040c7815d00ce) (w 0x56c027806301fe 0x4c0078085022e 0x56c031816c802f 0x1ac00980170332)) (q (w 0x7e04482e4802f 0x89200bc071002e 0x7ec03e8353030a 0x2c089809f01ce) (w 0x2640ae8069031e 0x1ac0b8806301fe 0x2140c5811702b6 0x5c0388013001e)))) (q (q (q (w 0x2c00b82868017 0x744024801a8017 0x27c0fe80270432 0x63c08780c30656) (w 0xa1c0b8806300d2 0x3dc0c48085022e 0x36c056818702b6 0x3e009800b02fe)) (q (w 0x8a403d81d30425 0x43c00c832b0416 0x3dc0c48063031e 0x5e0bf80db02b6) (w 0x5c00cc1f5003d 0x214009800b001e 0x33c00a400b8316 0x4dc0ab818f068a))) (q (q (w 0x45c0b280f7015a 0x2c0c5806302b6 0xc72007c0750032 0x3c03c80710016) (w 0x3e00c8063010a 0x2e007800b0651 0x42007c29303a9 0x87407940118386)) (q (w 0x5605381408027 0x50200bc2490281 0x2f40a04019806e 0x8e06a8140803f) (w 0x702013c0c70499 0x2ba019c01904b2 0x9841b381350502 0xde00f82b0806b))))) (q (q (q (q (w 0xca01cc1df00a9 0x1340114033803e 0x4fa011c139026e 0x8c018404780d6) (w 0xb400c81c08047 0x57c00a81628033 0x1cc01d4015828e 0xa4c0a38167002a)) (q (w 0x7d418a401582b6 0x5417d402d8642 0x45413940158576 0x22a018c29703b2) (w 0xcc011403b83ea 0x8ac02f801f00e2 0xc1714033802e 0x6dc09681c103c2))) (q (q (w 0x9640d581af0366 0xc9c17380a1003e 0x640ba80430322 0x96409c8285063e) (w 0x1c41588033065e 0xbf4180802d003e 0x9401580228007 0x8ac00b820f00fe)) (q (w 0xc1884017803e 0xbec00cc1f50007 0x5e00b802c8047 0x4dc076806100a1) (w 0x8e40c1827b0122 0xb9412d800d02e6 0x10c18d80570576 0x6417f80170626)))) (q (q (q (w 0x56c0018023003e 0x7c1754003805a 0xc01682fd0302 0xe001803b024e) (w 0xb417e8117006d 0x7d400bc3110006 0x5c00180148033 0x5e001809c802b)) (q (w 0x5c189800301c1 0xe00c80150636 0x7d41864015861e 0x9ba001c003002a) (w 0xae4132833b0072 0x5340a5817502f2 0xa4c14a81950326 0x9540514015820a))) (q (q (w 0x9940ba826f0662 0xaec0828201058e 0x9ec057813a802f 0x6612a80ef04f2) (w 0x9a4137812d02c2 0xb9c04a826504ce 0x654198808902ea 0x4140f4829302b6)) (q (w 0x8400a401f8006 0x1140bc818d01ae 0x9ba00ac14d020a 0xa4c04a82650032) (w 0x6cc102401983d2 0x2040ac805b00f6 0x614167803d0106 0x1f200cc0710032)))))) (q (q (q (q (q (w 0x8ac112801d02b2 0x9c0028185007a 0xa40d780950522 0x6c00c812d04ce) (w 0xb9c00a8193010a 0x56c00f8149029e 0x7a41498071005a 0x16001810505fa)) (q (w 0x1417e81e90601 0x9bc0b082d6800b 0x5613282690556 0x47c09180530021) (w 0x5840ac80828023 0x4409d80bf0182 0x5d4173803f025a 0xcc404280890036))) (q (q (w 0x3c418f4011832a 0x56411681b30182 0x6e04683628033 0x2ac08080a500a9) (w 0x6400d82e30206 0xb9c0968015039a 0x5240a6814b029e 0x1c4016815b0022)) (q (w 0x88c110800905fa 0x460018105000a 0x5ac09a827b001d 0x2400881f90602) (w 0x56c00282230442 0x1617e8071005a 0xc9a007c1810069 0x5d407c4005800a)))) (q (q (q (w 0xa540c58333058a 0xc04038800e8023 0x48a007c0710022 0x6b40dc40018002) (w 0x600081dd005e 0x5e40bb80d7037a 0x5440a9833300b2 0x1f2008c0450612)) (q (w 0x5a4020815903fe 0x4d413580c1023a 0xb9c047804706ce 0x240e680110602) (w 0x55400782230442 0x56c17e8071000a 0x160fa8003005a 0x97c05940098622))) (q (q (w 0x484189400f8516 0xaec00b8013001e 0xc04582ff001a 0x4088400d84b6) (w 0x5e40bb80d70062 0xc140a9812f00b2 0xc6c0a88105062e 0x22c17f802d001a)) (q (w 0x600280030012 0x45c005807105dd 0x4001810505fa 0x7d400080070602) (w 0x322003c311000b 0x1b405a819b012e 0x5d408b80ad0266 0x4140ca81930292))))) (q (w 0x22c17f82fb0016 0x1400380010006 0xc340fa830f0003 0xca40f980018002) (w 0x7dc18840038622 0x7d418e400583e6 0x180050002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2698354 : (runProg 5 (evenMask 217) (s2698354,get4 s2698354 0) p2698354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h15 h28 h36 h44 h48 h56 h58 h59 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u60 (R u56 (R u36 Z2664 36) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2698354 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2329,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z721,(R u121 Z2941 121),Z721,Z721⟩,⟨Z1190,(R Z4070 u48 48),Z1190,Z1190⟩,Z1586⟩,⟨⟨(R u1 Z91 1),Z2420,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3206,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R Z4134 u48 48) u51 51),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩,(R u101 (R u65 Z1698 65) 101)⟩,⟨⟨Z293,(R Z2642 u123 123),Z293,Z293⟩,⟨Z982,Z3306,Z982,Z982⟩,(R u85 Z1482 85),(R u101 Z1890 101)⟩,⟨⟨(R u76 Z496 76),(R Z2802 u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u85 Z1104 85),(R Z3908 u43 43),(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1536,(R u56 (R u36 Z2030 36) 56)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2358,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z780 15),(R (R u121 Z2945 121) u123 123),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u56 Z1202 56),(R Z4085 u48 48),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R Z1603 u79 79)⟩,⟨⟨(R u65 Z128 65),(R u108 Z2473 108),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,Z3210,Z923,Z923⟩,⟨(R Z1337 u92 92),(R (R Z4140 u48 48) u63 63),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R Z1760 u100 100)⟩,⟨⟨Z403,Z2677,Z403,Z403⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z3322,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,Z1500,(R u101 Z1898 101)⟩,⟨⟨Z504,Z2850,Z504,Z504⟩,⟨(R u85 Z1109 85),(R Z3986 u27 27),(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1540,Z2117⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2369,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z816 76),(R u121 Z2982 121),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1219,(R (R Z4124 u43 43) u48 48),Z1219,Z1219⟩,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨⟨(R u36 Z160 36),Z2589,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z929,(R Z3258 u123 123),Z929,Z929⟩,Z1384,Z1810⟩,⟨⟨(R u65 Z447 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1036 u92 92),Z3524,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1513,(R u101 Z1933 101)⟩,⟨⟨(R u76 Z548 76),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u85 Z1157 85),(R Z4000 u48 48),(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1545,(R Z2222 u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1268 121),(R Z4128 u43 43),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z1655 u92 92)⟩,⟨⟨(R u76 Z184 76),Z2593,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z967,(R Z3263 u123 123),Z967,Z967⟩,(R (R Z1392 u92 92) u123 123),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164)⟩,⟨⟨Z479,(R u56 Z2767 56),Z479,Z479⟩,⟨(R u85 Z1060 85),Z3817,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1529,(R u37 Z1961 37)⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R u121 Z2933 121),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u85 Z1167 85),(R Z4041 u48 48),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u15 Z1561 15),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z723,(R u121 Z2942 121),Z723,Z723⟩,⟨Z1199,(R Z4078 u63 63),Z1199,Z1199⟩,Z1588⟩,⟨⟨(R u65 Z117 65),Z2425,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z3207,Z883,Z883⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R Z4135 u48 48),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩,Z1712⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z2644 u123 123),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z983,(R (R Z3315 u120 120) u124 124),Z983,Z983⟩,(R u85 Z1487 85),(R u101 Z1891 101)⟩,⟨⟨(R u76 Z497 76),(R Z2803 u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u85 Z1106 85),(R Z3909 u48 48),(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1537,(R (R Z2058 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z785 15),(R u121 Z2977 121),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1213,(R Z4086 u48 48),Z1213,Z1213⟩,Z1606⟩,⟨⟨(R u65 Z129 65),(R u121 Z2516 121),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z3245,Z924,Z924⟩,(R Z1338 u92 92),Z1765⟩,⟨⟨Z405,(R (R (R Z2698 u100 100) u120 120) u124 124),Z405,Z405⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z3328,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,Z1501,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R u76 Z541 76),(R Z2855 u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u85 Z1111 85),(R Z3997 u43 43),(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1541,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2370,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z819,(R u121 Z3132 121),Z819,Z819⟩,⟨Z1222,(R Z4125 u43 43),Z1222,Z1222⟩,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨⟨(R u76 Z175 76),Z2590,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z932,(R Z3259 u123 123),Z932,Z932⟩,(R (R Z1389 u92 92) u123 123),Z1811⟩,⟨⟨Z459,(R u101 (R u85 Z2742 85) 101),Z459,Z459⟩,⟨(R Z1039 u92 92),Z3525,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1515,(R u101 Z1937 101)⟩,⟨⟨Z554,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z554,Z554⟩,⟨(R u85 Z1158 85),(R Z4024 u43 43),(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z1546,(R u108 (R u76 Z2253 76) 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2411,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1271 121),(R Z4131 u43 43),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z1657 u92 92)⟩,⟨⟨Z284,Z2630,Z284,Z284⟩,⟨Z970,Z3293,Z970,Z970⟩,(R Z1393 u123 123),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164)⟩,⟨⟨(R u76 Z486 76),(R u56 Z2768 56),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u85 Z1062 85),Z3854,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1530,(R u101 Z1996 101)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R u121 Z2934 121),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1168 85),(R (R Z4055 u27 27) u43 43),(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1580,(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2346,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R u121 Z2943 121),Z777,Z777⟩,⟨(R u56 Z1200 56),(R Z4083 u43 43),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z1592⟩,⟨⟨(R u65 Z118 65),(R Z2430 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z898,Z3208,Z898,Z898⟩,⟨(R Z1335 u92 92),(R Z4136 u48 48),(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R u36 Z1726 36)⟩,⟨⟨Z400,(R Z2645 u123 123),Z400,Z400⟩,⟨Z985,(R (R Z3316 u120 120) u124 124),Z985,Z985⟩,(R u85 Z1488 85),(R u101 Z1894 101)⟩,⟨⟨(R u76 Z499 76),Z2806,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u85 Z1107 85),(R Z3951 u43 43),(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1538,(R u121 Z2102 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2365,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z814 76),(R u121 Z2979 121),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1214,(R Z4114 u43 43),Z1214,Z1214⟩,Z1609⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z3252,Z926,Z926⟩,Z1339,(R u36 Z1772 36)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2699 u100 100) u120 120) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z3501,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,Z1511,Z1905⟩,⟨⟨(R u76 Z546 76),(R Z2856 u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u85 Z1112 85),(R Z3998 u43 43),(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1543,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2371,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z822 76),Z3158,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1231 u120 120),(R (R Z4126 u43 43) u51 51),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨⟨(R u76 Z178 76),Z2591,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z936,(R Z3260 u123 123),Z936,Z936⟩,(R (R Z1390 u92 92) u123 123),(R Z1813 u100 100)⟩,⟨⟨Z469,Z2753,Z469,Z469⟩,⟨(R Z1040 u92 92),Z3668,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1519,(R u101 Z1939 101)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R u121 Z2931 121),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u85 Z1159 85),(R Z4025 u48 48),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1553,(R u108 (R u76 Z2256 76) 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3193,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z1274 121),(R (R Z4132 u43 43) u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z1658 u92 92)⟩,⟨⟨Z287,Z2639,Z287,Z287⟩,⟨Z971,Z3294,Z971,Z971⟩,(R u85 Z1475 85),(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨(R u76 Z488 76),Z2778,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3899,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1532,(R u56 (R u36 Z2017 36) 56)⟩,⟨⟨Z718,(R u121 Z2939 121),Z718,Z718⟩,⟨(R u85 Z1170 85),(R (R Z4056 u27 27) u48 48),(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1583,(R u101 Z2311 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2348,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z779 15),(R u121 Z2944 121),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u56 Z1201 56),(R Z4084 u43 43),(R u56 Z1201 56),(R u56 Z1201 56)⟩,Z1597⟩,⟨⟨(R u65 Z126 65),(R u108 Z2462 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,Z3209,Z920,Z920⟩,⟨(R Z1336 u92 92),(R Z4139 u48 48),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z1757⟩,⟨⟨Z401,(R Z2646 u123 123),Z401,Z401⟩,⟨Z989,Z3321,Z989,Z989⟩,(R u85 Z1493 85),(R u101 Z1895 101)⟩,⟨⟨Z502,Z2849,Z502,Z502⟩,⟨(R u85 Z1108 85),(R Z3952 u48 48),(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1539,(R u121 Z2106 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2367,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z815 76),(R u121 Z2981 121),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1216,(R Z4115 u48 48),Z1216,Z1216⟩,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨⟨(R u36 Z151 36),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z927,Z3257,Z927,Z927⟩,(R Z1340 u92 92),Z1808⟩,⟨⟨(R u65 Z441 65),(R u37 (R u21 Z2710 21) 37),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1018,Z3521,Z1018,Z1018⟩,Z1512,(R u37 Z1908 37)⟩,⟨⟨(R u76 Z547 76),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u85 Z1156 85),(R Z3999 u48 48),(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1544,(R u108 Z2203 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z823,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z823,Z823⟩,⟨(R u121 Z1265 121),(R Z4127 u43 43),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z1648⟩,⟨⟨(R u76 Z181 76),Z2592,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z962 u27 27) u51 51),(R Z3262 u123 123),(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,(R (R Z1391 u92 92) u123 123),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164)⟩,⟨⟨Z478,(R u56 Z2764 56),Z478,Z478⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3756,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1527,(R u101 Z1941 101)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R u121 Z2932 121),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u85 Z1166 85),(R Z4040 u43 43),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u15 Z1556 15),(R u108 (R u76 Z2262 76) 108)⟩⟩,⟨⟨⟨Z87,Z2416,Z87,Z87⟩,⟨(R u85 (R u65 Z873 65) 85),Z3205,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u121 Z1277 121),(R Z4133 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u101 (R u65 Z1692 65) 101)⟩,⟨⟨Z288,(R Z2641 u123 123),Z288,Z288⟩,⟨Z980,Z3300,Z980,Z980⟩,(R u85 Z1481 85),(R u101 Z1889 101)⟩,⟨⟨Z495,Z2796,Z495,Z495⟩,⟨(R u85 Z1103 85),Z3905,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1533,(R u56 (R u36 Z2023 36) 56)⟩,⟨⟨Z719,(R u121 Z2940 121),Z719,Z719⟩,⟨Z1182,(R Z4069 u43 43),Z1182,Z1182⟩,Z1584,(R u101 Z2317 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2698354 ok2698354)
