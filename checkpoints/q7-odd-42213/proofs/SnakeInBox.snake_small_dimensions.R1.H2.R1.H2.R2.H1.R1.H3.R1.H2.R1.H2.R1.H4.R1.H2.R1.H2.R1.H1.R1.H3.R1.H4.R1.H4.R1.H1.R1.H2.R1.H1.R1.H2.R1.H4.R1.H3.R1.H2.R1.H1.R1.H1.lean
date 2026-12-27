import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876579) (lf 57349) (lf 57349)) (lf 97318121824421) (lf 1794243) (lf 15638257833)) (node (node (lf 13490004101) (lf 117661971955796) (lf 13490004101) (lf 13490004101)) (lf 26941055115281) (lf 15101206729) (lf 2007267)) (node (lf 10537312389) (lf 103915996946589) (lf 6510321755) (lf 141304358772929)) (node (lf 12953329821) (lf 117111478853765) (lf 123710025113761) (lf 3293521))) (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 14832738501) (lf 1941613)) (node (node (lf 112711552966797) (lf 15772418144) (lf 112711552966797) (lf 112711552966797)) (lf 12953460905) (lf 14430134419) (lf 16443416757)) (node (lf 1310868) (lf 140200686117039) (lf 123709890977949) (lf 3244301)) (node (lf 29139809902597) (lf 56630687948871) (lf 55531981545509) (lf 3285391))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 7449731087) (lf 16040911023)) (node (lf 6493974569610265067656) (lf 3557179428) (lf 1098999269653250196) (lf 1040507)) (node (lf 414348759850500108) (lf 141300197728433) (lf 69825498701903) (lf 3309861)) (node (lf 125905692565637) (lf 8486466157489704943750) (lf 61029942616135) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 53331750363153) (lf 1071986469257216176)) (node (lf 1220629) (lf 135252682358950) (lf 6376104027) (lf 2089087)) (node (lf 279240770828025870) (lf 1613893) (lf 140202699612375) (lf 3309875)) (node (lf 15503532199) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 125354795368476)))) (node (node (node (node (lf 286727) (lf 105564391079976) (lf 286727) (lf 286727)) (lf 792726454291169416) (lf 5436448837) (lf 128108474212521)) (node (node (lf 7379454313395251101828) (lf 14227955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11215908654132681342992) (lf 8265082710607389065360) (lf 2023651)) (node (lf 14295408773) (lf 1564735) (lf 6241869853) (lf 3187075)) (node (lf 123708011454621) (lf 125907840311429) (lf 1153045214564941984) (lf 3162467))) (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 14832738445) (lf 13429720636300764741676)) (node (node (lf 3154255887) (lf 15772450916) (lf 3154255887) (lf 3154255887)) (lf 3959857203) (lf 51132995624981) (lf 974951)) (node (lf 3959660571) (lf 1581121) (lf 123709890863261) (lf 3277077)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 486445941139456036) (lf 3187075))) (node (node (node (lf 4764803079) (lf 12885778496) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 16040730831) (lf 140203773452463)) (node (lf 7674638256168252850312) (lf 3557064724) (lf 531476438915366982) (lf 8523833403)) (node (lf 6936696433977169445004) (lf 1153027620231151776) (lf 6376087639) (lf 3309863)) (node (lf 1026919682362613892) (lf 40136939708425) (lf 4353927054535982596166) (lf 15771762704))) (node (node (node (lf 40134925950981) (lf 1597547) (lf 40134925950981) (lf 40134925950981)) (lf 11879702671) (lf 123709085573321) (lf 1007735)) (node (lf 29139004465157) (lf 12819341499) (lf 8255168603) (lf 572024230268092478)) (node (lf 2214830097) (lf 55531042054213) (lf 1144036915530088654) (lf 3293509)) (node (lf 15503515783) (lf 647245) (lf 57731273498665) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 7315497029) (lf 893035)) (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783057) (lf 5704933395) (lf 2056403)) (node (lf 117110136348821) (lf 69823350956079) (lf 6510321741) (lf 3260675)) (node (lf 1008911880453062800) (lf 8412670170696942895236) (lf 1859683) (lf 3178861))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 5436465223) (lf 1067481769849749676)) (node (node (lf 113261375774854) (lf 139653412798566) (lf 113261375774854) (lf 113261375774854)) (lf 1482931) (lf 46734747664404) (lf 7986798679)) (node (lf 120407060603027) (lf 35738289045536) (lf 995415378645057692) (lf 3293467)) (node (lf 99517413531813) (lf 127008023060679) (lf 130307497435301) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 13423370312) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 16040845519) (lf 16040927441)) (node (lf 1812111379) (lf 1098977826827436180) (lf 531476438915268630) (lf 16846119099)) (node (lf 2214813719) (lf 565315) (lf 8523604055) (lf 3244331)) (node (lf 56628003282983) (lf 468418346611146760) (lf 131407277777063) (lf 98966515908636))) (node (node (node (lf 9731907719) (lf 116561655005256) (lf 9731907719) (lf 9731907719)) (lf 16040452263) (lf 123709085573265) (lf 1007699)) (node (lf 10182836931262867980292) (lf 12819325083) (lf 14832853203) (lf 9445881521099734106334)) (node (lf 6509830161) (lf 55531042021381) (lf 53332689952801) (lf 3342663)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 7047258185) (lf 548899)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 483375) (lf 3984911095072614285324) (lf 1941739)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 14430150867) (lf 1728691)) (node (lf 5838659591) (lf 12953575611) (lf 51132995575837) (lf 3178761)) (node (lf 811043) (lf 56630151028807) (lf 1053968771944571074) (lf 3342701))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 6375989319) (lf 13503516619794991923246)) (node (lf 2951623176328392572936) (lf 1466515) (lf 990909030104334484) (lf 16577781975)) (node (lf 51129237069845) (lf 106115691323553) (lf 6510338139) (lf 3178789)) (node (lf 125906229469349) (lf 118211393151111) (lf 9003056068993060733092) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 44535523123217) (lf 17248886961)) (node (lf 3025491222364862709779) (lf 135252682358950) (lf 135254360342726) (lf 999532)) (node (lf 6375612439) (lf 1614019) (lf 140202833862875) (lf 3211569)) (node (lf 11745435815) (lf 128106595147913) (lf 9076870068535266394278) (lf 109961632350236))) (node (node (node (lf 13490004103) (lf 126457259802696) (lf 13490004103) (lf 13490004103)) (lf 35737416622121) (lf 114912724066449) (lf 679987)) (node (lf 12147925139) (lf 103916399665309) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 53330676293661) (lf 117111747322053) (lf 436900847076114464) (lf 3293515)) (node (lf 3837138962656239321096) (lf 1925325) (lf 15638257893) (lf 14362001443))))) (node (node (node (node (node (lf 286725) (lf 1925155) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 1925339) (lf 128108608430249)) (node (node (lf 11342585993) (lf 123159530176596) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 123709085524113) (lf 2007251)) (node (lf 12147990677) (lf 864795044787683500) (lf 53332555816989) (lf 17248821441)) (node (lf 15100813469) (lf 125907571875973) (lf 123709890896033) (lf 3162451))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 15906480325) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 139653010145376) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653521) (lf 14698569875) (lf 134705476960436)) (node (lf 1212552) (lf 17114325179) (lf 121510733455517) (lf 3326221)) (node (lf 55528894308389) (lf 56630687883271) (lf 59930430971941) (lf 3309935))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 4058707078566841466894) (lf 17114718415)) (node (lf 7674566190327676371080) (lf 3557179412) (lf 1761367) (lf 1007707)) (node (lf 103914386186381) (lf 141300197728417) (lf 6510338127) (lf 3326245)) (node (lf 125906229436549) (lf 1646665) (lf 61029808365639) (lf 125353990062096))) (node (node (node (lf 40133315338247) (lf 15435874371) (lf 40133315338247) (lf 40133315338247)) (lf 4058562945784431820814) (lf 12396644407632502292552) (lf 1153052362329948336)) (node (lf 29139004465171) (lf 4228341811) (lf 6241869907) (lf 572024230805094494)) (node (lf 423372451980984334) (lf 46734412161093) (lf 140202699579599) (lf 3350935)) (node (lf 127004935774343) (lf 1044945627757707400) (lf 1908841) (lf 126454307012636)))) (node (node (node (node (lf 548871) (lf 11274838056) (lf 548871) (lf 548871)) (lf 1044931881915957412) (lf 6241787981) (lf 15638012073)) (node (node (lf 1155085) (lf 15772319828) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 1728595) (lf 2023635)) (node (lf 14295670933) (lf 4362592315) (lf 53332555767885) (lf 3195139)) (node (lf 12953329809) (lf 125908377182341) (lf 9445746397716005126304) (lf 3228003))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 15906480269) (lf 15906676941)) (node (node (lf 5301739535) (lf 139653278580836) (lf 5301739535) (lf 5301739535)) (lf 3557187603) (lf 51132995510293) (lf 974935)) (node (lf 6107144219) (lf 35738289045536) (lf 121510330736797) (lf 3293461)) (node (lf 88253503491431971867082756) (lf 118211393167559) (lf 468429893160960036) (lf 3219847))) (node (node (node (lf 4764852231) (lf 15772155968) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 14966972615) (lf 140203773255855)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 423386199232135190) (lf 8255135803)) (node (lf 8117288054694580748428) (lf 1153027620231053472) (lf 8523604059) (lf 3326247)) (node (lf 1026919682631049348) (lf 468418346611163204) (lf 4353927054535982596134) (lf 139647641436176))) (node (node (node (lf 40134926016521) (lf 1925315) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 14027448521) (lf 974931)) (node (lf 46731190509573) (lf 12685107379) (lf 8255135771) (lf 572022031244836926)) (node (lf 4362346525) (lf 46734143692805) (lf 1843297) (lf 3342661)) (node (lf 1035923583082487942) (lf 745549) (lf 7047274569) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 385069) (lf 5167947789) (lf 909419)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 12953460911) (lf 6107619411) (lf 2056371)) (node (lf 117110136283269) (lf 8523358271) (lf 53332555702301) (lf 3293443)) (node (lf 303139) (lf 8412670172895966150788) (lf 6913040483) (lf 3195245))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 6376005711) (lf 1957999)) (node (node (lf 1187857) (lf 17046683755) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 50583239688212) (lf 17114783975)) (node (lf 119859250954395) (lf 4362469408) (lf 1826911) (lf 3326235)) (node (lf 95119098552453) (lf 118210990497927) (lf 9003074085041039229124) (lf 98965710602256))) (node (node (node (lf 2582715319200744800263) (lf 14227767363) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 4228259887) (lf 14966972559) (lf 16040927409)) (node (lf 3422724115) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 1144052309766652090)) (node (lf 6375612443) (lf 581699) (lf 8523604047) (lf 3309867)) (node (lf 56627600613383) (lf 128106595147973) (lf 128108608413863) (lf 105563585773596))) (node (node (node (lf 92918464454791) (lf 117661166649416) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 14027448465) (lf 1007667)) (node (lf 10182981046450943836164) (lf 16845889723) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 6510092321) (lf 97926090784102505085681668) (lf 53332622934096) (lf 3162443)) (node (lf 26940786663433) (lf 1695949) (lf 7047258153) (lf 1597475)))) (node (node (node (node (lf 106662426886276) (lf 11275165736) (lf 106662426886276) (lf 106662426886276)) (lf 876591) (lf 14027432133) (lf 1958123)) (node (node (lf 112711552868493) (lf 125359358771296) (lf 112711552868493) (lf 112711552868493)) (lf 12953460909) (lf 14698586323) (lf 9224480056518695862450)) (node (lf 10805747849) (lf 140200686117051) (lf 6241820701) (lf 3211529)) (node (lf 1351717) (lf 56630687899719) (lf 1876069) (lf 3162479))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 7449731143) (lf 13503584176538449985582)) (node (lf 2951695233922430500872) (lf 12550824083) (lf 1098999269653364884) (lf 2023655)) (node (lf 51129505521685) (lf 141300197744817) (lf 53332690001999) (lf 3195173)) (node (lf 125905424130181) (lf 127008023044231) (lf 9003074083391570215076) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 53331750412305) (lf 15638077617)) (node (lf 12013707411) (lf 16510337202) (lf 135254830145734) (lf 999516)) (node (lf 6375858209) (lf 1630403) (lf 123710025162959) (lf 3244337)) (node (lf 96218610196615) (lf 114912455598217) (lf 8781695141208057757862) (lf 116558702215196))) (node (node (node (lf 110512261111943) (lf 13422649416) (lf 110512261111943) (lf 110512261111943)) (lf 26941189333009) (lf 15101206733) (lf 549504032302579762)) (node (lf 14295408787) (lf 106115557138605) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 125907840344261) (lf 53332622835744) (lf 3342667)) (node (lf 468396903785332744) (lf 1695939) (lf 128108608659657) (lf 15033172003))))) (node (node (node (node (node (lf 548869) (lf 17046683683) (lf 548869) (lf 548869)) (lf 97318121808009) (lf 1053962173398220994) (lf 15638241481)) (node (node (lf 13490069641) (lf 125358553464916) (lf 13490069641) (lf 13490069641)) (lf 35737416572945) (lf 14027399313) (lf 2007219)) (node (lf 14295474325) (lf 864795044787617948) (lf 6241869909) (lf 141304291655872)) (node (lf 106113677893777) (lf 125908377247941) (lf 1153045214564942032) (lf 3318163))) (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (lf 1925293) (lf 13758931085) (lf 7315693613)) (node (node (lf 918828892453707908) (lf 126459138850916) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 8043744303020015894674) (lf 2023543)) (node (lf 1310856) (lf 17114325167) (lf 123709890928845) (lf 3178773)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 59930162274341) (lf 3342703))) (node (node (node (lf 1543577607) (lf 125357211287616) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 14027448519) (lf 17114718383)) (node (lf 7674638247921714299016) (lf 29140413874196) (lf 52232641470535) (lf 1007675)) (node (lf 88521223348365) (lf 869299194305052832) (lf 8523620447) (lf 3211559)) (node (lf 810742502202318980) (lf 44535120453701) (lf 56631493189671) (lf 126453501706256))) (node (node (node (lf 40134925950983) (lf 15436636262) (lf 40134925950983) (lf 40134925950983)) (lf 11879702695) (lf 12396576851988690042896) (lf 1153052362061512880)) (node (lf 46731190509587) (lf 3959840795) (lf 8255152219) (lf 572024230805094462)) (node (lf 423372451980951566) (lf 55530505183301) (lf 1008928926708973774) (lf 3178821)) (node (lf 11745419399) (lf 1044949476249747592) (lf 7047274597) (lf 10469859356)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 7315529805) (lf 1049465172316979368)) (node (node (lf 15944059559941) (lf 139652204838996) (lf 15944059559941) (lf 15944059559941)) (lf 97318524493969) (lf 5839167571) (lf 2023603)) (node (lf 99516339626117) (lf 69823350956091) (lf 6510321749) (lf 3227907)) (node (lf 15100813457) (lf 7822338331541218279556) (lf 1153045214564843680) (lf 3309923))) (node (node (node (lf 2508919334607006007301) (lf 123157382692916) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128655344124076) (lf 8707854109071898083468) (lf 15906676909)) (node (node (lf 113809185431687) (lf 15435915366) (lf 113809185431687) (lf 113809185431687)) (lf 3959840787) (lf 50583239802948) (lf 8523800679)) (node (lf 10404369013426366930962) (lf 4362584112) (lf 1008927827197329612) (lf 3326229)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 486445941139210276) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 139650862661696) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 16040714439) (lf 9372022478413690945710)) (node (lf 1204243) (lf 1098981675319574692) (lf 531476438915366934) (lf 17114816731)) (node (lf 8117414157133615939732) (lf 1153027620096835744) (lf 69825364418639) (lf 3162411)) (node (lf 1368103) (lf 468414498119122952) (lf 4353900032388126785574) (lf 10469269532))) (node (node (node (lf 9740061023700435124228) (lf 17046683715) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 114912858284177) (lf 974899)) (node (lf 46732801187861) (lf 12685107355) (lf 4501428942933745877018) (lf 141304358756543)) (node (lf 6509830173) (lf 55530236715013) (lf 53332690051153) (lf 3211591)) (node (lf 1384489) (lf 876621) (lf 7047274537) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 483373) (lf 7315628109) (lf 876643)) (node (node (lf 112709673787525) (lf 14362173526) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766697) (lf 5839151123) (lf 1859795)) (node (lf 7822230220957683957892) (lf 8523341883) (lf 6510321693) (lf 3326211)) (node (lf 319523) (lf 1630279) (lf 106993846205060452603936802) (lf 3244397))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 7449747535) (lf 69826438291535)) (node (node (lf 44532435656713) (lf 17047576702) (lf 44532435656713) (lf 44532435656713)) (lf 12148170899) (lf 134705007206597) (lf 17114783959)) (node (lf 119859250946194) (lf 106115691421873) (lf 53332690034775) (lf 3244321)) (node (lf 125905692598437) (lf 127007083520135) (lf 9003074085041039229092) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (lf 3288719375) (lf 1712209) (lf 17248936145)) (node (lf 5570207763) (lf 1098981675319459988) (lf 122060220809414) (lf 8255283293)) (node (lf 2214780943) (lf 680003) (lf 105785658228184424664186958) (lf 3326251)) (node (lf 10846892702916925472774) (lf 110514274869385) (lf 131407143297191) (lf 10469531676))) (node (node (node (lf 110510650499207) (lf 123158724870216) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 123709085556937) (lf 811091)) (node (lf 10182981059645553156114) (lf 106115557187765) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 436900847076114464) (lf 3195211)) (node (lf 26940786647049) (lf 1679555) (lf 57731139051561) (lf 13422362659)))) (node (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 876603) (lf 14832771277) (lf 1925347)) (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 14295916691) (lf 16443547861)) (node (lf 10738630792) (lf 12953575599) (lf 6241755165) (lf 3227913)) (node (lf 29140078370853) (lf 47833655336967) (lf 59930162520133) (lf 3211631))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 5302181903) (lf 17114718439)) (node (lf 2951695242168969052172) (lf 1482805) (lf 1098995421161226388) (lf 2023639)) (node (lf 51129237020685) (lf 141300197744801) (lf 69825498701911) (lf 3227941)) (node (lf 99517413499013) (lf 7896134315035445444742) (lf 9003074085041038983332) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 53331750395977) (lf 1153052362330144976)) (node (lf 14161191059) (lf 16510238886) (lf 1108007568553951430) (lf 8188166236)) (node (lf 4228079639) (lf 1728707) (lf 140202833862871) (lf 3326257)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 9076843046387410583718) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 15772221512) (lf 9731907717) (lf 9731907717)) (lf 35737416622097) (lf 123709085556881) (lf 2023669)) (node (lf 117108525670547) (lf 106115557138589) (lf 1810525) (lf 17249067233)) (node (lf 10625756967207516209168) (lf 112713432342661) (lf 53332488618016) (lf 3178833)) (node (lf 468400752277372936) (lf 1794255) (lf 128108608659625) (lf 15301640227))))) (node (node (node (node (node (lf 155655) (lf 98967321215016) (lf 155655) (lf 155655)) (lf 128104447385737) (lf 1679437) (lf 15638241449)) (node (node (lf 13490266249) (lf 126458065109076) (lf 13490266249) (lf 13490266249)) (lf 11215841098488869093392) (lf 15101206673) (lf 2056439)) (node (lf 12147925125) (lf 851282596235411612) (lf 51133398294557) (lf 3162371)) (node (lf 123705863938193) (lf 117111747289221) (lf 1013431976714698912) (lf 3342687))) (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 15906611405) (lf 7315497005)) (node (node (lf 1140973575) (lf 15301697636) (lf 1140973575) (lf 1140973575)) (lf 1466419) (lf 1744981) (lf 1040503)) (node (lf 10738630792) (lf 1144019871287689390) (lf 123709890928797) (lf 3227925)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 486445941139456068) (lf 3252619))) (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 14966989007) (lf 140203773452495)) (node (lf 7674638256168252850316) (lf 29140413874196) (lf 52232641372183) (lf 8523833435)) (node (lf 103914386137229) (lf 1153027620231151792) (lf 69825364451415) (lf 3227943)) (node (lf 1026915284316102788) (lf 57729259987013) (lf 61029808136231) (lf 9664552976))) (node (node (node (lf 40133315338245) (lf 1925187) (lf 40133315338245) (lf 40133315338245)) (lf 12819243183) (lf 12396644407632502292496) (lf 1153051262549885104)) (node (lf 46732801122323) (lf 549473243359494170) (lf 6376087635) (lf 572024230804963390)) (node (lf 1318945) (lf 42336097181701) (lf 1144037465621479630) (lf 3227973)) (node (lf 15503581351) (lf 1044949476249731208) (lf 57731273498697) (lf 15771861020)))) (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 6241755205) (lf 1925227)) (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 11879702697) (lf 6107603027) (lf 2056419)) (node (lf 117108525670533) (lf 4362592303) (lf 53332555767837) (lf 3252619)) (node (lf 15101075617) (lf 8412634141899923931268) (lf 1153045214430625952) (lf 3342691))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 1695823) (lf 15906480301)) (node (node (lf 113261375783055) (lf 15772467302) (lf 113261375783055) (lf 113261375783055)) (lf 11289668610479358230546) (lf 50583239802900) (lf 8523800663)) (node (lf 102814874558611) (lf 4362584096) (lf 1008927827197264028) (lf 3244315)) (node (lf 88255274414894044026257412) (lf 113812943986823) (lf 128108474179749) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 13422362691) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 13893165199) (lf 16040960209)) (node (lf 1543675923) (lf 1098981675319574676) (lf 531472590289027094) (lf 17114816699)) (node (lf 8117414157133615890572) (lf 1597507) (lf 6376054863) (lf 3195179)) (node (lf 25841275035655) (lf 468418346611163144) (lf 4353927054535982366758) (lf 92369446043676))) (node (node (node (lf 9740205138888510980100) (lf 17047249022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745419407) (lf 15101206735) (lf 1007715)) (node (lf 46732801122309) (lf 16845873339) (lf 14967087323) (lf 140203773386943)) (node (lf 4362346513) (lf 55531042086981) (lf 53332690051105) (lf 3227975)) (node (lf 26940786663461) (lf 745551) (lf 57731273269289) (lf 12885426211)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 385059) (lf 7315496973) (lf 1007723)) (node (node (lf 95118293082253) (lf 15772336214) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 102157552558725185994768402) (lf 1859763)) (node (lf 5838659603) (lf 8523341871) (lf 6241820749) (lf 3350935)) (node (lf 417827) (lf 47834058006599) (lf 15504023779) (lf 3309933))) (node (node (node (lf 10000375941) (lf 139650057355316) (lf 10000375941) (lf 10000375941)) (lf 486415151055273996) (lf 5436465167) (lf 69826438291503)) (node (lf 44533509398537) (lf 1532083) (lf 1098999269653364932) (lf 2089207)) (node (lf 1286173) (lf 141300197744829) (lf 69825498701915) (lf 3326241)) (node (lf 99517145063557) (lf 127008023109831) (lf 8707908163813707907236) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 53331750412361) (lf 15906513073)) (node (lf 3422740499) (lf 12752142502) (lf 135254830145746) (lf 8188166236)) (node (lf 4228128791) (lf 811075) (lf 123710025195735) (lf 3178801)) (node (lf 10847144907794593103878) (lf 114912455614601) (lf 9076870068535266394310) (lf 13087506460))) (node (node (node (lf 11342520455) (lf 125357748158536) (lf 11342520455) (lf 11342520455)) (lf 1450033) (lf 14027432137) (lf 811059)) (node (lf 10537312403) (lf 106115557187741) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 53328528777233) (lf 97926681115943859833552900) (lf 53332622934048) (lf 3244363)) (node (lf 468400752277372964) (lf 1794253) (lf 7047028777) (lf 14227767331)))) (node (node (node (node (lf 1409359877) (lf 139649252048936) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 15906513101) (lf 2056427)) (node (node (lf 112710479093893) (lf 15033262176) (lf 112710479093893) (lf 112710479093893)) (lf 106114751733905) (lf 14698602707) (lf 16443547829)) (node (lf 10738630792) (lf 17114341567) (lf 123709890978005) (lf 3293449)) (node (lf 55528357437477) (lf 56629748359175) (lf 59930162520101) (lf 3244399))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 7449862223) (lf 16040911055)) (node (lf 114910844559497) (lf 29140480991253) (lf 9003002017000365523092) (lf 2056315)) (node (lf 144131132739452940) (lf 106115557105825) (lf 6510338135) (lf 3260709)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 1892455) (lf 117657408552976))) (node (node (node (lf 891803995215036551) (lf 15301640259) (lf 891803995215036551) (lf 891803995215036551)) (lf 7449600047) (lf 44535388905489) (lf 1153052362330144944)) (node (lf 945853788618653843) (lf 16510337190) (lf 1794139) (lf 884828)) (node (lf 6375858199) (lf 1859779) (lf 140202833862863) (lf 3277107)) (node (lf 11342766215) (lf 936859236700815496) (lf 9076870068535266164902) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 139651399532616) (lf 11342520453) (lf 11342520453)) (lf 35737416605737) (lf 14027432081) (lf 2056437)) (node (lf 117110136283283) (lf 106115557073053) (lf 53332555817045) (lf 17249067201)) (node (lf 10805813393) (lf 125908377215173) (lf 123710025212065) (lf 3211601)) (node (lf 468400752277356552) (lf 1925327) (lf 15638257865) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132245bc39b0991 0xb7a45cc3a10a76 0xb5216bc2d70d1a 0xc04165c2cb0d0a) (w 0xb6a086c10d037a 0x1b0437342d58562 0x22ee24684cc85bf 0x22f636b86710959)) (q (w 0xc6e18d83210459 0x22fe33586710dcd 0x132e268866b0995 0xb3a051c4250145) (w 0x158c26944d185fa 0xe6c26548c18d6a 0x16dc34085bc9187 0x1a3434b85d88b6f))) (q (q (w 0x1a2c34886f08b7b 0x53c1768134918b 0x19e426648c78296 0x1a0c25c48c98cda) (w 0x1a4425d44b98982 0x232e24684ae8983 0x1b6a466c6b509ad 0x1a2c26d48cf8d82)) (q (w 0x156c1d584d589aa 0x44c1c084bc89b7 0x234e2c985c891a3 0x1dd246ac10b0975) (w 0x1c042c448d78f56 0x236e33a85aa91b3 0x136246ec6090b65 0x1b0437148df8762)))) (q (q (q (w 0x132433886e291c3 0x239628784b291c7 0x1b92473c379096d 0x1a8446a48e98d82) (w 0x6e4454822c91ab 0xecc26a48eb8362 0x226a477c55d11db 0x1a9c37248f18bca)) (q (w 0x1f4408587da91e7 0x23de34682ce91eb 0x8b247cc1030239 0xde425c48fb852a) (w 0x23fe150834c91fb 0xcc2480c4810b1d 0x42c40349038612 0x42c41349059022))) (q (q (w 0x42c446490790e2 0x1b9a485c8371213 0x1e143bc490d8d4e 0x243e10f83f10ea6) (w 0x110621e844111c5 0xb2a471c3b30035 0xc2416d49118362 0x87c38b87549227)) (q (w 0x245624c84ba8eab 0xb5a48bc6b705b5 0x1234258491983be 0x247615c82da9237) (w 0x20a248fc6770b55 0x23d647a8103020a 0xf92490c2b1059d 0x15ea491c3e30836))))) (q (q (q (q (w 0x8e411649258a66 0x24a627d8566924f 0xb5a495c2b90035 0xc8c116492d83b2) (w 0x249649284d6925f 0x24c6416818f1041 0x20fa471c35b11c5 0x2102499c883031e)) (q (w 0x84249ac88f031e 0x164c2d549378542 0x60c0c088429273 0x24f62ab88ec9277) (w 0x1b9a49fc183023d 0x1a6416e49418d8e 0x1adc16e49438d16 0x251e33c84b0928b))) (q (q (w 0x19323a9c753043d 0x24ac16e4949889a 0x24ae0f086bb076a 0x112c27784210809) (w 0x8424a5c58d0b1e 0x6c4108494d852e 0xa841a5494f852a 0x23e60c088f892a3)) (q (w 0x83a4a9c6bd05b9 0x1b6a4aac60b0542 0x13cc34d49578a2a 0x256629588fc89e7) (w 0x4924adc085023d 0x13f436d495d810a 0x2586070812292bf 0x1ef24b1c101024d)))) (q (q (q (w 0xdfc2dc4965850a 0x25a6368869a92cf 0x1e724b5c6790585 0x18e446bc3f111ae) (w 0x25be189833092db 0x1e9c386497182e6 0x12fa4b9c00d0ea2 0x1e9c3bb497589fa)) (q (w 0x25e633785a892ef 0x25ee357853d0991 0x37a38ac7170e29 0x19d42d34717856a) (w 0xadc34d497d895a 0x260624f86d112ff 0x8b24c1c1a303ed 0x1b0436b4985856e))) (q (q (w 0x143c07684ae930f 0x262e18c83489313 0x263642283691079 0x197c222862f0809) (w 0x19724c7c35b0cca 0x18c411fc665047e 0x1b3c11649918cba 0x265613b83329327)) (q (w 0x1b5a4cbc3690959 0x1c3400649998c42 0x9941a3470d8e1e 0x19e4257470f84da) (w 0x127c4b4499b858a 0x209c1b4882e92d3 0x267e20886d6933b 0x26860f3898505b5)))))) (q (q (q (q (q (w 0x8b24d1c2b10599 0x25cc10f41dd83ba 0x26960df89a292e7 0x1b6c4d3c6730585) (w 0x1d463a8821e9353 0xfc24d5c66f0b4d 0xbd411647778eee 0xc0417c822c935b)) (q (w 0x26c642587d3135f 0x12b44d9c6710db5 0x26de4a382c4936b 0x12c24dcc241059d) (w 0x19cc37349bb86c2 0x26fe28584ac937b 0x1c1e38487070019 0x1bca384c50f0aed))) (q (q (w 0x187c4c949c1863e 0x270e29985769327 0x271607084fd0975 0x7ea4e3c38b0b71) (w 0x31a4e4c1a30bea 0x19cc36d49cb812e 0x273e15382da939b 0x1a6a4e8c29d018d)) (q (w 0x15ea4e9c49d0572 0x1f406149d582ce 0x276607084ae93af 0x12b24edc16d0aed) (w 0x126426b49dd931a 0x24e04989d693bf 0x49a4ebc2ed0605 0xa1419949e1810e)))) (q (q (q (w 0x279633884c893c7 0xc124d6c2fb1359 0xd8425c49e78482 0x27ae24c84bc93d3) (w 0x27b62a883130dcd 0x16a24f7c51b0db5 0x232a4f8c2c50cee 0x27d607689f38a36)) (q (w 0x27de332841f0cbd 0x17224fcc26f0161 0x12ba4fdc4cf0cea 0x4ac48749fd8a36) (w 0x88c19349ff8252 0x25c0a74a018442 0x28162ad84d29407 0xd2411d82f70459))) (q (q (w 0x155c2694a078696 0x128426c4a09893e 0x236c2584a0b8d7a 0x8e416548db86d2) (w 0x17443334a0d869a 0x157437a4a0f8cc6 0x8b2508c6bd063e 0x16ea17bc2f705fe)) (q (w 0x164c2e54a1386c2 0x285e36089ee942b 0xb7250cc1890699 0x18dc4874a1b80ba) (w 0x19d42e64a1d8c6a 0x28862cb85d8943f 0xb6c511c26d03d5 0x492512c6991286))))) (q (q (q (q (w 0x286c5114a2780ae 0x288e26c82dd05b6 0xbda514c2930695 0x28ae1a5834d063a) (w 0xa4c11682f71315 0x1b724c5ca2b0536 0x14cc2c64a2d8c4a 0x28c6237858c945f)) (q (w 0x28ce237855b0b19 0x28d623d85290b1d 0x28de2ab85210b11 0x178251cc08112c5) (w 0xb7a51dc633072a 0x174416c4a3d8612 0xb722e8c31f0de6 0xb722e9c4d90ba6))) (q (q (w 0xc40904a3f839a 0x13f425c4a41824a 0xb3c17489e69487 0xa6c11649e785a2) (w 0xd241a68319063a 0x291e0f382d8948b 0x164c524c39b0b99 0x293631985c89497)) (q (w 0x293e1cd8a1f099d 0x8b2528c4fd119d 0x1a9c16f4a538632 0xb6252bc55114ab) (w 0xb2a52cc6b7063e 0x175a52dc0310066 0x1c045084a5d8c66 0xe6c50f84c89423)))) (q (q (q (w 0x17dc2f6887894bf 0x298e1cd84ce94c3 0x249a532ca17110d 0x1aac45d492784ce) (w 0x299e08584bc9177 0xb32534c53314a9 0xb42535c6810d2e 0x299a536c6810d2e)) (q (w 0x292537c6a10932 0x1c540064a718856 0x29ce2ae84d48e2b 0x165c2fc86b90bb9) (w 0x29de03583d094eb 0x295a53cc2931359 0x15c16e4a7b8612 0x7a416e4a7d824a))) (q (q (w 0xd2c18e89ac94ff 0xe6c2e74a81869a 0x2a1635789ec9507 0x24ba543c2e9064d) (w 0x89c182492f864a 0x1a7c0e182d09513 0x2a3631986f29517 0xb72547c27105b1)) (q (w 0x2a4615882d504da 0xb52523c6bb148d 0x2a445434a938d76 0xc2452a4a9585aa) (w 0x26e64dc82d0952f 0xb5a54cc55d1199 0x18cc37d4a9b8612 0x2a7e177869a953b))))))) (q (q (q (q (q (q (w 0xb52550c39b108d 0x121c0654aa3925e 0x2a9e2c985cc954b 0x27b635786c113d9) (w 0x2a561588a95059d 0x292a551c6b71545 0x154416f4a4b8d62 0x2aae3818a449553)) (q (w 0x2ab618f86b705a9 0x71a557c9930de5 0x2ac616884bd06fe 0x2ace24085ff07c9) (w 0x27f252ec39514b9 0x89c1834ab581da 0x1a4c3794ab78442 0x2aee2cb85d69573))) (q (q (w 0x12f255ec31d1451 0x4240938abf806a 0x2aca560c68b0cfa 0x19144c94ac3876a) (w 0x1d9a562c6f90dea 0x25de1ba83f112ee 0x29e65408a791489 0x2a0617d829b0699)) (q (w 0x1bde37b86870df1 0x1be601c8243038d 0x27e2051c03b0145 0x187c36949f980b6) (w 0x193630d864c8da7 0xefa1e0c35b0781 0xd7c2cc43bf86b6 0xef61ad83bc8b33)))) (q (q (q (w 0xe4a252c35d0949 0xd641c6439386b2 0xe3e1ac838e871b 0x18c21c8c3590721) (w 0x186c4a446318c32 0x134608184d09293 0x752314c6110c51 0x6540eb41d5832a)) (q (w 0xabe0cb82ae83af 0xdda24bc355092d 0xd441ba437786a2 0xe961a983a486eb) (w 0xe9a1d4c3530751 0x64c0d543a786a6 0x18ee309863a8357 0x18e21b9c35106e5))) (q (q (w 0x18542ca46398c26 0x6b60c981ac8b2b 0x259a0d7c193035d 0x5fc04949678d3a) (w 0x271e34e89c68127 0x292a533c6a114cd 0x1ac445b4a4b8bce 0x22e635888b8958f)) (q (w 0x26824a5c3591295 0x8944c749a18d76 0x28963458a24931f 0x1102495c35b1255) (w 0x14544ed44418a9a 0x174e35c85d29593 0x28722e8c6b70ba1 0x1ac45314a1d8c26))))) (q (q (q (q (w 0x1c4e389800c94c7 0x32385c70b0019 0x1d3410f400d8e22 0x87e3a7821e8e23) (w 0xaba3a6c75f055d 0x1dcc1f842af8ec2 0x1d7e3ba83f08e9f 0xfc23b0c77907e1)) (q (w 0x1e0c24b43f18ef6 0x1dce3c58594892f 0x16523bac78f0b29 0x1e242ca47798f1a) (w 0x1dee3d4879a8b2b 0x1d3a388c7a90e21 0x1ea424b474f8f52 0x16563d48594892f))) (q (q (w 0x1e4a39dc7ab0e75 0x1eac38547838f56 0x87e3d5821e8e17 0x1c723afc7ab0ebd) (w 0x1e9c393471d8f4e 0x1cf63d3873c8e4f 0x1d9a3a3c7a70e8d 0x1e9c3b747678f4e)) (q (w 0x1dce3d387728edf 0x3239fc7a10e7d 0x1e1438f400d8f42 0x1cae3c2872a8e3f) (w 0x1da2398c7850e61 0x1e143c047698f0a 0x1c4e3c287128f03 0x1d0a3b0c7850ec1)))) (q (q (q (w 0x1d8c39947438ec6 0x1d2e3b1874a8e67 0x1c8a396c7630e59 0x1d8c39b47238ec6) (w 0x1d763b1875c8e6f 0x6a3b1c86b0035 0xd7400d43fb87f6 0xd661ac801a86bb)) (q (w 0x6a3c2c7f30035 0xd3c00d478990d2 0xd6e1ad801a869f 0x6a1afc35f0035) (w 0x100400d43f587ea 0x1e2e406801a8803 0x6a3c6c8610035 0x215400d478f90a2))) (q (q (w 0x1e6e41d801a8f27 0x6a3d0c86f0035 0x219400d47a790b2 0x1eae42e801a8f53) (w 0x6a3f9c8250035 0x1f5c00d47b98f72 0x6600c84048037 0x1012009c0130809)) (q (w 0x6643ba4017802e 0x1dd60cc8778880b 0x1dca2cac1990b29 0x268416b47738332) (w 0x110635784408ef3 0x27c23ebc6bd1445 0x18842dd480d8346 0x13f434a88258dbe)))))) (q (q (q (q (q (w 0x20ee34e84b9097a 0x68c428c91f0581 0x216603c8ac290ab 0x21762fb85f310ed) (w 0x218615582a912e5 0x219616482c30342 0x21a6302837f07cd 0xcc0e3486b8902)) (q (w 0x268616889b910df 0x1814240838307cd 0x288e35d85dc93e3 0x11ec32e4ac383c2) (w 0x157c00b4acb8c56 0xc141674acd8ab2 0x2b3e34986cf1372 0x2b460dc82b505a1))) (q (q (w 0x12f2569c92f122d 0xc4c1974ad586c2 0x2b6607684b095af 0x2b6e07d81090f15) (w 0x2b76240860b07c9 0x2b7e413839b1061 0x132c24a839d0e19 0x117c20c4ae1899a)) (q (w 0x188c28e8365011e 0x153c2a4876095c7 0x22ac1b4887e95cb 0x2ba60db82d095cf) (w 0x2bae43f85f11155 0x2bb644285f110e1 0xd72567c67f159d 0x1612577c94303be)))) (q (q (q (w 0xd62578c55f08de 0x2bce25c88d5093a 0x2bd641385f1105d 0x83416c8323124d) (w 0x18f430085bd041e 0x16f257bc1e10d6e 0x176257cc63d0c02 0x165c31e8afb83c2)) (q (w 0xb0257ec6b70c0e 0xa645294aff8346 0x294e1a683490522 0xb32580c361097d) (w 0x1be40a74b03807a 0x14cc26e4b058596 0x2c264a382c2960f 0x25ce0e881d312e5))) (q (q (w 0x66c585c1cd03ed 0x2c3e03080ca961b 0xd12588c5450aed 0x14dc4a04b138612) (w 0x2c5636384ec9283 0x7da58bc5390aed 0x19ea58cc1950326 0x3842584b1b8b3a)) (q (w 0x2c5e27f8b16963b 0x15da58fc4ff0959 0x7da590c4ff0a6e 0x1aa42e44b2383ae) (w 0x2c9e21280a4964b 0x23021d7c3af07bd 0x44c25d4b298756 0x5c00c879a9657))))) (q (q (q (q (w 0xda41e84b2d8026 0x4c00b87a0965f 0xc543734b31916a 0x2cd636485451667) (w 0x15f24bac0e112e9 0x185c36c4b378a1a 0x150c2bd4b398c22 0x2cf618f86fa9677)) (q (w 0x2cfe212803b071d 0xcc25a0c6170dad 0x1b1436d4b43861e 0x234635088d0968b) (w 0x2d1e12982570dc9 0x2d261aa83510959 0x2d2e12982570dd5 0x11943bf8b170ebd))) (q (q (w 0x2d3e0cd81fa969b 0x2d4614487110ead 0x11945a9c74f0ef9 0x1ae41d884d296ab) (w 0xdcc38a876a96af 0x16a21b9c3510052 0xbec5624b598c2a 0x2d6e37f831f068e)) (q (w 0x19ea5a0c6111681 0xdbc4be4b5d8b26 0x26ac36b4b5f8c46 0x17325b0c6230812) (w 0x94450a4b63809e 0x164c2d44b6584ae 0x2da621f85c896cf 0x1345b14b6b8872)))) (q (q (q (w 0x2db631e866496c7 0x58a5b7c5930b4d 0x35424b4b71825a 0x1b8a24bc4a909c6) (w 0x2432271c6170c26 0x1bda5b9c30d0d92 0xec42eb4b758c7a 0x2de631e85ff16ef)) (q (w 0x12fa5bdc59316c5 0x1aa45534b7d8932 0x15ec21a86e2954f 0x18445ac4b7f8a82) (w 0x2e0631286d896b3 0x19ea5c1c30d065d 0x1b625c2c6d50b3e 0x1041ac49ab9356))) (q (q (w 0x2e26185832e970f 0x5825b8c25516e1 0xf425c5c25304aa 0x25e45c04b8d88c2) (w 0x5c3c64b8f8c4a 0x1b7a5c8c0130032 0x18f437d4b938466 0x2e5e24c88de972b)) (q (w 0x29525ccc6a91429 0x1af416a4b9b8a8a 0x2e7e0e681fc973b 0x15143734ba185c2) (w 0x2e960f482e09747 0x2cb25d3c3090dcd 0x10344be4b2d9096 0xa74331497d8812)))))))) (q (q (q (q (q (q (q (w 0x2eae15287ca9753 0x14ba5d6c6c90dc9 0xb825d7c4bd0842 0x641ad4bb1839a) (w 0x102420688bc9767 0x2ede28a8b10976b 0x2ee63b087970c51 0x199a5ddc7a50c71)) (q (w 0x14342bb4bbd8c42 0x2f0636186da977f 0x1d4a5e1c63d0bb1 0x17625e2c27904fe) (w 0x2b125e3c64103ce 0x1adc18f8b5b0536 0x5c3d34b5b8dfe 0x2f2644b80190026))) (q (q (w 0x1b9c37486ad0c71 0x137434a85d69797 0x2f362ff83b10c7a 0x2f325e7c68f0df5) (w 0x26e45584bcd8d72 0x1a8415a80ff1563 0xecc26c4bd191a2 0x7340fd4bd38d7a)) (q (w 0xc343648bca97ab 0x2f2e3af890f0f3a 0x1ba25ebc48f0959 0x2b12374c6eb0cd2) (w 0x2aba375c6ff0636 0x1bfc14d82930636 0xbf40888920955f 0x1e8c31c4bd98d42)))) (q (q (q (w 0x17fc31e89f697b7 0x27de37f863d155e 0x2d5a5eec48b0959 0x540584b578932) (w 0x17fc1d883e497bf 0x12f4210838e97c3 0x4407f8be38976 0x2f9e0e781fc97cb)) (q (w 0x15da5f4c017170d 0x14dc3b04beb8a2a 0x123c58f4bed8a82 0x22d400c8b30963f) (w 0x2fbe22686fa9663 0x2fc614d82930459 0x1ef25f9c4610af5 0x1a4c1684bf588c2))) (q (q (w 0x2fe635f86f297ef 0x2eca5fdc2a50f91 0xd6a5d9c3ab0766 0x12644684bfd81fe) (w 0x30061be83e697ff 0x300e491839307c5 0x1662602c48507c9 0xd41ee45998c3a)) (q (w 0x3fc25e4c0787ca 0x2c0e58182ce9813 0x2642605c4a106b9 0x2640a74c0d8c86) (w 0x304632286f2981f 0x304e08889af059d 0x2d0a60ac6bf0db5 0x2d941984b4384fa))))) (q (q (q (q (w 0x2da61cc8b68982f 0x30661b286230b4d 0x2cea60dc423071d 0x2dac2bd4b3b88ae) (w 0xe9602883a496d7 0x18a41ba87690f2d 0x188c1b788bc983b 0x10d421885c8917b)) (q (w 0x18ea5b5cb6b183f 0xc3c60b4c218f3a 0xd441e5884e982f 0x76416c4c2386a6) (w 0x309e2b084d2984b 0x175a0d5c2350355 0x2de2614c63d0bfe 0x18cc2e54b798d6a))) (q (q (w 0x1b6c35f866f0df6 0x1e443144c2b8d52 0x2ac64688ab0985b 0x32a617c671158d) (w 0x112c1e04c31814a 0x30d603c878a9867 0x30de090812501f2 0x30e60408107024d)) (q (w 0x1c0418d82fb1419 0x30ee29984c8941b 0x29fa61ec3691369 0x2af45034a7f8d76) (w 0x2aba503c701063e 0xf3255ec6b30c7a 0x1641df4c3f86d2 0x135c26c855b1883)))) (q (q (q (w 0x311631586669887 0x48a623c36114cd 0x1f3a624c2dd00ae 0x15145644c4b8a2a) (w 0x313e03e8126989b 0xd72628c94309b1 0x112c1df4c5380f2 0x2a0418d834898ab)) (q (w 0x203c2f5881898af 0x316e2a2870898b3 0x3176383876506e9 0x32a62fc9b9038d) (w 0x59c2bb4c61812e 0x319629f857298c7 0x2b1a633c6a1059d 0xc2416b81cd143e))) (q (q (w 0xe6c2f586ab14aa 0x18b40df85b498d3 0x31b628688ce98d7 0x31be07b81010f15) (w 0x31c60b9853f0af5 0x313a639c5970b69 0x1abc16f4c758202 0x2a3e13a8a8e98ef)) (q (w 0x296263cc49909b1 0x79c3248c7b9572 0x1106220844298fb 0x264a221c499096d) (w 0x24bc37b86f5151e 0x32061b485aa98ff 0x199a641c37f096d 0xc044d24c858902)))))) (q (q (q (q (q (w 0x32261b484b2990f 0x322e28085350aed 0x23ca646cb930665 0x12042c648f38d82) (w 0x138427384ae991f 0x32462868b4889cf 0xb2c16782b5170d 0x325628d8b489927)) (q (w 0x145464bc53f13b5 0x326e64a87d49933 0x12ea64ec4810b09 0x162a64fc4d70cfa) (w 0xeb42eb4ca1890e 0x329635986471947 0xb2a653c5f30b55 0x18f43784ca98372))) (q (q (w 0x231a656c6b31957 0x11a42c3409f813e 0x1ae45bb4caf8ab6 0x32c62af86f696ef) (w 0x4c1a74cb38c86 0x3b41614cb58032 0x2b4634f8ad0996f 0xd441a985f70799)) (q (w 0xd440d18ca69973 0x9140e24ca786ae 0x32f61bf883a9977 0x237a65fc0870245) (w 0xdfc25e48df8d72 0x330e55388629983 0x1362662c4b110a5 0x482663c4d70896)))) (q (q (q (w 0x20c08e4cc9831e 0x12ec21084bc9997 0x2ebe5d784ba999b 0xcc2667c1730aed) (w 0x149425c4cd1850a 0x33561dc84d499a7 0x16ca66bc1730661 0x38441d4cd986fe)) (q (w 0x20ee16082c30336 0x83a66dc0e10585 0x1a746604cdd80ee 0xd5458e811e9983) (w 0xecc4914cdf86a2 0x338603c884e9247 0x135a631c4fd18c5 0xf7a671c6870d22))) (q (q (w 0x12e2672c47506f6 0x37a673c10b06fe 0x33a607c82b50942 0x24f626d893d002d) (w 0xf9a675c49d0975 0x33be3058ced810e 0xcca65ac0171969 0x219c65a4cf182ea)) (q (w 0x33ce1338662996b 0x27c267ac55b19a9 0x339449e49f18102 0x47a49ec0790766) (w 0x12746604ce581c2 0x33e62cb85b899ef 0x33ee1a883530799 0x33f62ab855b1969))))) (q (q (q (q (w 0x1bda67fc60b1015 0xf7a680c4470892 0x63c2c64d038102 0x341e24f84d69a0b) (w 0x237a684c0fb069d 0x4246844d0b8942 0x343604389a09a13 0xf72687c46b0cc9)) (q (w 0xeac235860506fe 0x344e0cd85b69a23 0xcba68ac1ed0c19 0x111c1ef4d1782f2) (w 0xfea68cc4d500f2 0x1fc1a74d1b80f2 0x14342564d1d80ee 0x34860b9832e9a3f))) (q (q (w 0x42c48a4d238612 0x110e1bf8442922b 0x32d45058d1b07c5 0x214a68dc8671766) (w 0x3ec472c7d511ca 0xae406f80e101ee 0x13ec67e834f10b6 0x346c24f84d717a6)) (q (w 0xb8268dc6bd06a2 0x11dc1f34d258612 0x2e8268dcd1b1a4f 0x237c3eb4d298612) (w 0x1e41a782b90942 0x341a68dcd1b010e 0x1af423a8cb519fa 0x40408488e49a57)))) (q (q (q (w 0x34ac42d812301c2 0x2041f383e3088a 0x3312472c3511a36 0x27540924cc58216) (w 0x135c2998cfd10b6 0x275622a86bd093e 0x32d4222844709a9 0x24c3ea49d593aa)) (q (w 0x32e40358ad90f6e 0x6ec0e1880b1046 0x113c2dc8853069e 0x1a5424c84a10772) (w 0xd5426b84d50d06 0x239442786bd06a2 0xee664888528127 0x112c42d84d90932))) (q (q (w 0x24e35e809319fa 0x11843ea817f0f6d 0xd441a983cb0e12 0xadc4934ad982ce) (w 0x83410782dd05ae 0x17dc431880b03c2 0x337a68dc8670bd6 0x1a7425b4ad995b2)) (q (w 0x13bc42d8ad910a6 0x127c26b853319fa 0x346c4ea8093196a 0x24e35e88e5109e) (w 0x14cc2928ac910b5 0x41426b84b70faa 0x1af424c869d097a 0x2b664b084b093ab))))))) (q (q (q (q (q (q (w 0x2754429835106aa 0xcc1a740938126 0x1a5c15c80570b72 0x337e16d82d70d0a) (w 0x347467ec2b905b9 0x17dc431880b03c2 0x18467d8d2b8bd6 0x1af4472884f0126)) (q (w 0x16e465d85b28127 0xf9a472c6830d2a 0x14fc42d4cbb8902 0x34be29f84c89a5b) (w 0x34c6355835506a6 0x213a699c09310ae 0x34cc42d4cb99972 0x34d60af832e9a67))) (q (q (w 0x63c41c84cf0992 0xd541a9812502ce 0x34cc04988570d56 0x34e60ac832e9a6f) (w 0x337e35b8cdf0612 0x133c66f855110d9 0x215c1a986ab0992 0x24e69b83550126)) (q (w 0xd441aa80e11989 0x202c03c8cb8998b 0x214c07d8d1d069e 0x48452080e10962) (w 0xd540498839031e 0x34dc0308d3306a2 0x32e635d88628127 0x49266fc0fb19ed)))) (q (q (q (w 0x60c0904cf780f2 0x33ec0308ad89a3b 0x32d256cc35106aa 0x136426b84ef0896) (w 0x1af424c89d5096e 0x275456c885293ab 0x31424eac0930bc6 0x3840e6812307b2)) (q (w 0xd541a984b10b9a 0x1af42f1835706a2 0x2b662fd88630d52 0x12f45e98109069d) (w 0x2b64429849919be 0x275604989d5109e 0x132256cc6050125 0x4943db818d1a5a))) (q (q (w 0xd4c67d806100d6 0x181c40586ab06aa 0x2b6442780930bc6 0x326a049c9d510ae) (w 0x2756648885b0306 0xd544ea8b1d0241 0x1a744eac85306a2 0xc2419640938126)) (q (w 0x2c7631685b695b3 0xb8264dcd2b1a35 0x1c7c3a44d1b8d7a 0x7cc05b81d500da) (w 0x18ea002c00b000a 0x7342e6400b84ba 0x7340f08cc280db 0x1c7e653880a83e7))))) (q (q (q (q (w 0x32d45f5852b0fa9 0x12e409084ef02ce 0x135c26c844b0a66 0x34c442b86bd0932) (w 0x49463184b6996b 0x342450d80590d0a 0x135c26c8533196a 0x34c442b86bd0932)) (q (w 0x32d618f82d698c7 0x202a38fc0870e3d 0x17942f9886303c2 0xee663183b89987) (w 0x213c405848119d9 0x24c42f85f10be6 0x217a631c3b910b6 0x308a38fc0930e3e))) (q (q (w 0x1edc1998cfb016e 0x59c0c7818d1072 0x33b642783b910b6 0xee442d871f1975) (w 0x34b603081249a57 0x33b66768d3399f6 0x34ae6318d2b109e 0x34ac2f183c319d9)) (q (w 0xccc1428cfe99db 0x63c0c688390f6e 0x216c38f812502ce 0x213a1dccd2b0772) (w 0x318a1dcc3b919da 0x78416e471f8bc6 0x42c35082d098c7 0x1f5454889ae99db)))) (q (q (q (w 0xb44429867d192a 0x16ac0cd8ced0596 0xd5c1a88867198a 0x208c158809310be) (w 0x2352049c71f0772 0x2a5434583b994a2 0xfc091471f90da 0x1646284c95806a)) (q (w 0xb0a662c6bd00ae 0xfdc2b34cff854e 0x1456c82d69a57 0x173461181cd04ba) (w 0x218c67d86a90b92 0x182c300884f000b 0x2b661ab83530bc6 0xcb20f9c35303e5))) (q (q (w 0x82c1848d3784ee 0x16ac0cd81f305ae 0xb720f9c35706a2 0x24ac35d8ac30d2e) (w 0x179442788630702 0x2b640f985f11986 0x7ce0498ca71016 0x1a844dc8aa30e3d)) (q (w 0x7cc41182b10216 0x34220f9c8671072 0x63c090812500ee 0x41456487d48e3f) (w 0x213c5f987b690c7 0x484043808302ce 0x135c29988630246 0x34c442b86bd0932)))))) (q (q (q (q (q (w 0x277a38fc71f10b6 0x24ae29988638d7a 0x59c698857710ae 0x216c0c087d50a2a) (w 0x34223eac1f3031e 0x4840928d3319c2 0x1c7c40585f30faa 0x62c04441f383e6)) (q (w 0x48c0908cc507aa 0x63c555471f992a 0x178c2fc80048fab 0xdfc427835706a6) (w 0x160f9885f0126 0xc244118cff05b5 0x48c19780e10216 0xdfc4278cfb00c2))) (q (q (w 0x326c69981670126 0x217c049837f109e 0x215a002c00503e6 0x1adc35e886d13da) (w 0x11846114005800a 0x63c0c5885b0f6e 0x24c1bf884f1a66 0x1441c81f310be)) (q (w 0x17ac65c8c9a800b 0xdfc42780050bc6 0x1604981f310be 0x1322049c16b15ad) (w 0x1a7c16841f38d56 0x3e416847b78562 0x49242fc69f0372 0x59c0924aab810e)))) (q (q (q (w 0x2fce686812295b3 0x1bc2002c00513a9 0x5cc19949d58aba 0x326e12181c49847) (w 0x4c6251813101bd 0x329e23387810e91 0xe4a65cc1b90f6d 0x330e1ee8c070846)) (q (w 0x1bf41f9846f1819 0x4c00c8792981b 0x1e4a670c88b002e 0x302a67dc0f9020e) (w 0x1ae426a84d70776 0x6e415982cc9817 0x23ee14588fa9a13 0x133a686c6bb05b1))) (q (q (w 0x1641e04d31891a 0x34ce1ee83e7089a 0xfc269dc6b30bad 0x2e5a69ec41509c2) (w 0x1aec4bf4b978d72 0x34fe02081c492ff 0x17242e6825d03a9 0x350e2cb8ac29a83)) (q (w 0x351607380ef0e29 0x1c5a6a3c50d1369 0x8b26a4c49d01fe 0x21841614d4b85d2) (w 0x110e34e844290c3 0x309e35a849f184d 0x11846a6c1710af5 0x354608389b89a9f))))) (q (q (q (q (w 0x239a6a1c5fd1a85 0x8d436f48e78a4a 0xc0a6aac2c11aa7 0xb02113c221044e) (w 0x1fb63f68193032e 0x17943f58cb90ff9 0x41c5454d578bda 0x356618e8c249517)) (q (w 0x6640ca86b11491 0x1fdc62385aa9493 0x1814623c48d0ffa 0x14f463487f50cf6) (w 0x1af435d87f90ffe 0x6640c981970d16 0x356e2f186c10d4e 0x182c350810b1561))) (q (q (w 0x31a424687f50fee 0x19ec24582b10a7a 0x65c35381990d82 0x2ac426c87f89563) (w 0x356c0ca85cd072a 0x1b042f1867b0916 0x2ac60cb86a70332 0x174c2fc8c470ff1)) (q (w 0x19ec2458ab10ffe 0xac40cc8193032e 0x2ac62f186c10d4e 0x1fdc3eb848d0ff1) (w 0xd84533860b0bfe 0x64c30287fd0b56 0x178c33d848b0562 0x65c35381990d82)))) (q (q (q (w 0xda453387f6988f 0x6640c985ab06c2 0x33b42d78a669ab7 0x77c2ad83be9abb) (w 0x1f5c26b84d905ba 0x12343fc86bd0ba6 0x356c3fe8d5d0fee 0x19ec2458c470fea)) (q (w 0x6640cb8ab10ff6 0x1b0435385e30562 0x42c52884be8ba7 0x44c5744ab18d42) (w 0x26e45514ae98d42 0x356e0b5832e988f 0xac4401810b188d 0x1fdc2e988050d42))) (q (q (w 0x357e37f86f29abb 0x1c626b0c17917d5 0x10ec037863b0ef6 0x7ec2e585cd050a) (w 0x17fc3ff86a91632 0x64c0048003032a 0xf0c2f182170332 0x182c3f540038ba6)) (q (w 0x77c3c240038006 0x32e442f82dd020e 0x32043fe40098562 0x178c0cc81930012) (w 0x1fd42e988050d6e 0x320210bcd5d0006 0x26d23bdc1990326 0x17343e683c90a36))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c3ff8c870d52 0x1dec3fe869f0bf2 0x1fd410b87eb03f6 0x64c40181950006) (w 0x174c40285e30332 0x2ab43f740039aba 0xe2e988050006 0xb5a10bc903122d)) (q (w 0x1e140ef85d394f6 0x1adc40280f9020e 0x1fd23bdc6bd0ff2 0x19f41588a4917e6) (w 0x1ffc6ab86bd0ff2 0x1dee3bd8cb90d76 0xb2c108823b1a95 0x240e40181b700fe))) (q (q (w 0x30f410880870fe9 0x1f34182851b0476 0x1fdc4d689af05d2 0xc4018ced0596) (w 0x1ff415882d51522 0x37a004c77b0012 0xc641788a950d06 0x240d88aa3045a)) (q (w 0xc40189030f0a 0xb740ef82d51522 0x1e12004c77b0562 0x24481c0f9020e) (w 0xac43bd82dd03be 0x1dee5c38ab08013 0x1f3450b83b90fed 0x1adc402868b05fa)))) (q (q (q (w 0xee6158867d059e 0x314330803914e1 0x1ebc08e848502fe 0x292414280610fea) (w 0xee43f78b1903f6 0x654138826f04ca 0x243f580030326 0xac433e82d10442)) (q (w 0x1ffc6ab86bd0ff2 0x20143fc85d30d76 0x9be54886b70d7a 0x28821dcc4810cc1) (w 0x1aec5484a2183ce 0x1841ca805e94e3 0xb5c13981fb0b9a 0x65407c81070f0a))) (q (q (w 0x1aa413781990326 0x1fac53887ff0bda 0x7944814d4b8012 0x1fe2137c26f1a96) (w 0x1a9c355880516f2 0x1b8c2458b069a97 0x201431986c10cf6 0x65c1d88b790bae)) (q (w 0x165c6a586bb0332 0x17b43ff85f30ffa 0x2662583c5f70fea 0xdfc64185b309fa) (w 0x19ec245848d0fee 0x65c31e88050d82 0x626abc5970332 0x18ac3c2822d0da2))))) (q (q (q (q (w 0x259c2d981c3037e 0x19ec24687f706fe 0x66440181970d7e 0x7a46a5869f04de) (w 0x165c2eb83ad0bb2 0x1aec00185f30ffa 0x17b43ff85f70fea 0x1fea368c0090fd6)) (q (w 0x201446286fd0a7e 0x19ec26486c10a66 0xe54368869b0916 0x6640cb8d570bae) (w 0x1ffc2cb8d4b0d76 0x1fe42fb87f50bda 0x17cc3fe869f160e 0xac400180090fd6))) (q (q (w 0x1b4628789da832f 0x143c3c2c54513b5 0x1ff43ea87fa8ffb 0x200c4d68aad100a) (w 0x63406447d584de 0x10245aa4805890e 0x12cc2be848f0792 0x1fec2878179095e)) (q (w 0x1fbc14287af100a 0x17342e5843b0faa 0x1fdc3e687ff0d52 0x42c08181e900b6) (w 0x1fc40cc80e11206 0x18458c82771002 0x65c0c9819503f6 0xac416e80090fd6)))) (q (q (q (w 0x6540fd80610246 0x243f581970326 0x1f343ea87f680b7 0x26b449084d10216) (w 0x19f413782b11006 0x30143d7426f80b6 0xe5413787ef050a 0x1ffc52485cd0fea)) (q (w 0x1a9435e86bb0ff2 0x2c64001819900b6 0x64c0ca81fb00c2 0xe00487eb032e) (w 0x492004c59716f1 0x1a64168405b998a 0x65624c8cc08327 0x82a0cbc4110795))) (q (q (w 0x14cc37b41998362 0x108c1c6426f8c66 0x1b0429e86e28d4b 0x1f3631486d88f5f) (w 0x1f560c7810b13c1 0x34223f5c49d17a1 0x15ca3f7c69f05ea 0xc6c51447f1878a)) (q (w 0x1fd662b8a81135a 0x2542001c0030fd9 0x11341de47ed863e 0x1dc08e47f78bb2) (w 0x1fde3fb8ac28ff3 0xb623fdc6431a1d 0xe546a147ff856e 0x200e07089e89003)))))) (q (q (q (q (q (w 0x15da402c4470b1d 0x19c44bd49038a7a 0x28824f4cb7f0862 0x17945534a218d76) (w 0x199c224864c9453 0x1041c64a498cbe 0x2a9e2508aee9503 0x2c1e0c684870b19)) (q (w 0x12e458cc69d167d 0x12ea59fc4bb029e 0xb5a5e8c5270d3a 0x1dd2602c125067a) (w 0xd5c3b9477586ae 0x10161ab84048ee7 0x33ea1abc3570b29 0x1a8448a45958216))) (q (q (w 0x2bc637e8af0922b 0x321a5ccc5e51731 0x1af463c4c578d3e 0x2cae3508b2a990f) (w 0x2d9a67dc6111a79 0x1a845f24b678bca 0x22f628b88bc97cb 0x2d0a628c6bd18a1)) (q (w 0xffc6064b4382de 0x2bce0858af2981b 0x304a4fbc6b313ed 0x1bfc3fa4c138d42) (w 0x31f635d8c7c8feb 0x281a4fdc6b113f5 0x1aac6984a078302 0x2e3e1188b8e9a13)))) (q (q (q (w 0x2e5263fc6b718fd 0x1a242ef4b958d66 0xad442f45db8bb6 0x217e24e8be48bbf) (w 0x27da3d7c6af0f5d 0x145c5af49f787f2 0x25f6205897c96bf 0x2d825f2c32518f9)) (q (w 0x145c5da4b618816 0xf8c01f8c02976b 0x17b42f988a498fb 0x13fc28583f09a1f) (w 0x164c0d185aa9a63 0x2fa600c8be89a7b 0x34f262cca6118b1 0x2d940fb4d4b8bca))) (q (q (w 0x35760d482c49aaf 0x328262ec00318b9 0x1e043cb4ca18dfa 0x1042d7838e9ac7) (w 0x1dc1ae4d65999a 0x268634c80331342 0x164c6b3c39b0b91 0xf2c2458b009ad3)) (q (w 0x22a45c84b018992 0x35ae2ae8b069723 0x163a6b6c675095d 0x1c0c24085270312) (w 0x1dc0ef820c9adf 0x135c22589289ae3 0x17cc40f492989b2 0x5400781149ae7))))) (q (q (q (q (w 0x2ff60898bfc9aeb 0x14142564d778976 0x267c2564d7987e2 0x1c940784d7b8a2e) (w 0x6ba6bec0030e0e 0xa042334d7f8462 0x313e0838c4e9b03 0x33b26c1c0f90241)) (q (w 0x42c62fc6a118be 0x361e0c781269b0b 0x15f2574c2b115d1 0x14542308d8982ee) (w 0xd6429784be9b17 0x22626c6c3f50802 0x1f9a6c7c5450a7e 0x26846c64d9197d6))) (q (q (w 0x15da4d0c10b0d42 0x76c1044d939b1e 0x24b618e892c9b2b 0x365e08580770245) (w 0x2ba41078cdd1341 0x49a4d0c1b905fa 0x217a102c33f040a 0x6e410789a1010e)) (q (w 0x8b2102c10b040a 0x100c03b88fb1b2a 0x1a6415a8baf1b1a 0xb4417d82f505fa) (w 0x2ba408586a10596 0x33761ae8d8c9343 0x42c4d082030245 0xe3c03b89549b1b)))) (q (q (q (w 0xad466684bd06b2 0x42c35082cf0d32 0x36344d081b915d2 0x33744aa885e9b2b) (w 0xbf410282071b2e 0x26840dc8d8d1b2a 0x81608586a115d2 0x25560b681710f59)) (q (w 0x2686342867d18c5 0x5c00980190f71 0x20142c44ae98f92 0x1ad42ae84dc900b) (w 0x11ec294858a99bb 0x3fc568885e9b1b 0x365602c84d490bf 0x282635c83b11411))) (q (q (w 0xf2a3b8c771074d 0x102c2bb4d978be2 0xc4ff4d998af6 0x28760018a1c93ff) (w 0x25ca432c00310c9 0xc38349738006 0x36001800c8e0f 0x1c52385c0030e15)) (q (w 0xc38647158006 0x1c4e00187128e1b 0x1d523a9c0030ea5 0xc3a847558006) (w 0x1c4600187108ea3 0x2b8210fc003043d 0xc5e54ae18006 0x243e001890e9797))))))) (q (q (q (q (q (q (w 0x2d425e2c0031789 0xc1b94b518006 0x2186001886086e7 0x1592001c0031a89) (w 0x115c4874d4589de 0x19b633689bc9b37 0x26f603b81df041d 0x159a6cec3131a41)) (q (w 0x36862258d9f89de 0x243a6d1c39f0b99 0x36646d2cb550506 0x16f416e4da78af6) (w 0x7842fe85d89b53 0x68c4094dab8b2e 0x8e43304dad9122 0x1c1c38c4daf848a))) (q (q (w 0x6b438987408e33 0x1d4c3978b709b63 0x4925b8c7130e1a 0x7526d9c17f0106) (w 0x1eaa0eac7510e8e 0x228400c8013002e 0x36de38a83f09b6b 0xbdc50c4db98862)) (q (w 0x36ee35e84d69433 0x1aa44584dbd8942 0x63c2c74dbf8d4e 0x1a6434582da9b83) (w 0xb0c0138db09b87 0x7042db4db18582 0x1b0416188369b8b 0x13226e3c6db0ce6)))) (q (q (q (w 0x3726353854d072e 0xe6c1ce80030809 0x78c1dd85dc9b97 0x33c6be4dcd8d72) (w 0x14ec29a87769b9f 0x250635789409ba3 0x26126e9c2570c71 0x261616b8ad303b2)) (q (w 0x146c6eac0ed1351 0x376649786fa9baf 0x318a6edc3631b6d 0x14346674c638d76) (w 0xe0408484b89bbb 0x12e401883de9bbf 0x44c25f4de18702 0x1ac5fd4de38d42))) (q (q (w 0x68c2f8827703fe 0x3796150881c97f7 0x232c44b4bfb97f6 0x186c3018de796ee) (w 0x68c4cd46038c3a 0x3792301c603103a 0x384090499b8be6 0x180c27e89009bd3)) (q (w 0x2fec43e8de90676 0x120432e4bfb8672 0x17ec6f5c6190c36 0x37b65fd88a90676) (w 0x2f226f7cde91195 0x295445a8def0aba 0x163c2c684fd0a66 0x186c5cf85d89bdf))))) (q (q (q (q (w 0x2a042da4df18c3a 0x1ac6f8867d0b66 0x17e4150881d0bee 0xffc1fc827715d2) (w 0x129c30e86190806 0x2fec4548ded10fa 0x37bc05f81249503 0x100c1ff83f91502)) (q (w 0x2fe19d83390612 0x19742fc8b2f1721 0x2ba4244846100d6 0x186430d881d054a) (w 0xfe41ff8db50676 0x22d2540c87d0806 0xa845404b2f863e 0x2a042fb8de49503))) (q (q (w 0x1aec6d54a8190fa 0x36ae28684ae97f7 0x180c45485fb1bcd 0x36d45408de90a1a) (w 0xffc1fc861b017e 0x2fe19c861d0806 0x186434e85fb19b1 0x363c63b46038c3a)) (q (w 0x130c184831f116a 0x336629e8c769503 0x1a9c431853305bd 0x379e184831f116a) (w 0xc2418f8a571169 0x1641de4ded912e 0x222c6f38dec9bdf 0x1aec57d40bf817e)))) (q (q (q (w 0x379e03581fe95f7 0x7fa6f6c5f90bb1 0x1a645334df18346 0x37d608581209be7) (w 0x37de2ec805d0bad 0x2fc41a83391be9 0x7a450d85e09beb 0x1d8a6fcc61d0c36)) (q (w 0x2c0c167869b01ba 0x1f9a581c61d0c3e 0x2f226fdc9f30206 0xfe4299855109ae) (w 0x22d452a840307fe 0x37e45818683063e 0x2fc41a83350612 0x1ddc3b783a69607))) (q (q (w 0x37ee0708dfa9bf3 0x19f435c82cf112e 0x2fc41a83351606 0x20d41588df51116) (w 0x23ac40e40bf817e 0x8ac11485ed0bca 0x42c6fd888a9607 0x37ee52b88969beb)) (q (w 0xc7c45a8125198a 0x37ea6fec3390612 0xae44a188b50fae 0xa840f58309063e) (w 0x2fc1148dfd0ec6 0x15f205fc3391482 0x17b46f24dfb82e2 0xdfc34e85b29bcb)))))) (q (q (q (q (q (w 0x28726fec61d0c32 0x37fe37282df0a96 0x2ba413b8de710f9 0xfe420183ff054a) (w 0x186430e85b50336 0x5dc287857c9bcf 0xfe41ff8db50fce 0xf6c47c888b0806)) (q (w 0x11546f38deb1bfa 0x16cc2da865d1a7e 0x187430c861b044a 0xffc1528ae9103a) (w 0x284a1edc3f90806 0x18640ff83d10336 0x284e03584610c3a 0x7f46f3c1cd05ad))) (q (q (w 0xf6c302887d00d6 0x2ba440e80bf04ee 0xfe420183ff054a 0x284c43e43db9bca) (w 0x3844904a1386fe 0x284c445850d0966 0x16cc2da83611a7e 0x1c0c32c83411b6a)) (q (w 0x1864112827707b6 0xa94574881d0c3a 0x37941fc840307fe 0x14342a285728683) (w 0x19746f584551b6a 0xffc1fc861b0c0a 0x2e821edc6190806 0x22d41ed887d00d6)))) (q (q (q (w 0xf6e30d861f0de6 0x1bfc6da8c6d1169 0x1a7444583db0e06 0x37941a0867d0d0a) (w 0xfe413b82a515d2 0x207405f840307fe 0x1adc37943419152 0x19661ca8a2887b7)) (q (w 0x187c30d80bf07b5 0x33140f54a138dfe 0x2e862df822905ae 0x59c0c08bb70fcd) (w 0x22d405f8ba1024a 0xffc2018bc91426 0xac45d84ba187f2 0x7f40d188350d7a))) (q (q (w 0x4925dbc5e903fe 0x22845db8061031e 0x207405f82771742 0xfe41ff84031792) (w 0x37d41684ba18682 0x2ac44454bb78562 0x2edc0e38041142e 0x19f434584d10fce)) (q (w 0x2fc11282b105b6 0x284c45a83410b36 0x23446c24a139742 0x9dc6f381f69743) (w 0xd040d185e9017e 0xd065098835103a 0xd02509c1091b0d 0x159437d43418542))))) (q (q (q (q (w 0x1f563ea8204976f 0x1dc26f2c6b30de5 0x2ddc43e47718e2a 0x2e440358df09bcf) (w 0x178c2ff85f910fa 0x37ae20183ff07f2 0x34fe2da8d3f0b65 0x380630e8619044a)) (q (w 0x186c30e86bb0bb1 0xb6a701c341115e 0x16d4702c67d0d0a 0x7dc0cd81a31152) (w 0x186413b8e03039a 0x1874150881d017e 0x22a47028e009c07 0x2fc1508e031336))) (q (q (w 0x37ac574499b857a 0xffc1fc8277054a 0x266c1a088af0806 0x1bec45a499b903a) (w 0x247648e876295d3 0x2a4a4cdc2a11335 0x20d41a088af017e 0x3ec09140bf9336)) (q (w 0x40407b835a8683 0x36124cdc17f023e 0x23ac2da4d858562 0x186411582291152) (w 0x186c57d48eb8c3a 0x250c26b4afb8c3a 0x2fc69b884a9bd7 0x34de05f884b0626)))) (q (q (q (w 0x22d2700c4fd0959 0x1bea69bcd370d6e 0x380e30d861f0aba 0x228470183131169) (w 0xcb4199830902e6 0x2fc4258d3704ee 0x2fc189884a9c07 0x22d437e86f29c0b)) (q (w 0x186c30f83091c0a 0x2fc4258277065a 0x212c13b8cd69c0f 0x2fe70388a1017e) (w 0xc247028bb71169 0x187c7018e07017e 0x34dc20183ff0c36 0xfc408b8714817f))) (q (q (w 0x380e15882d89a6f 0x23ae454869f11d5 0xb72702c9ed1095 0x37f443e4e078562) (w 0x37f62f285eb1152 0x186c30f86b513a9 0x382634282d893ab 0x25ca705c08507c9)) (q (w 0x2952706c2a90556 0x38462998e0f8626 0x218c29983131219 0x385619382e09c27) (w 0x197269ec3691a79 0x1c640374e178dfa 0x386607b87628e33 0x386e36185050dad)))))))) (q (q (q (q (q (q (q (w 0x186c30f830907b5 0x494038876287b7 0x123467284ae9c3b 0x19f434682cc99cb) (w 0x37ae35e8dea859b 0x387e26c8c41023d 0x1362710c16f0665 0x126454c4e2380ba)) (q (w 0x389e1df84d89c4b 0x49a714c05d077d 0xd846a34e2b82ce 0x38be36086d89c5b) (w 0x2872718c7130e91 0x1c40924e338a02 0x360c6278e1c9c6b 0xe3c25b4e1d8316))) (q (q (w 0x38e617e87e69c6f 0x15ca71dc5150fcd 0x4140904e3d8a7a 0x290466287629c7f) (w 0xd845214e41824a 0x187c35b89c09487 0xc245cd49c18c36 0x3916475881c9c87)) (q (w 0x31a2723c50d1879 0x6ac2d34c698a7a 0x38ec46741ab8b56 0xaa41604e3b85fa) (w 0x150431a86e29c93 0x2f5e2828bd69c97 0x1c443c84e4d86d2 0x39464b985cc9c9f)))) (q (q (q (w 0x2f12729c5c703f5 0x2d4c2334e558e26 0x6941b885aa96a7 0x74c1d18a289caf) (w 0x2eb61868bac9cb3 0x161a301c6031151 0x138436b44838906 0x1b1436c4e5b8d86)) (q (w 0x397e33e82da9cbb 0x246a4e0c7011381 0x142c2be4e6186c2 0x39962a288b49cc7) (w 0x1d4a733c309065d 0x2cf2734c311061a 0x2cf630d861f0d6e 0x225c35e832705a9))) (q (q (w 0x180e301887c9cd7 0x8ac1148e051cd5 0x12346bd4e6b8dc2 0x2fc381834a9cdb) (w 0x390253dca7b031e 0x63c53d88971b06 0x29046ca87629c83 0x39047354e6f824a)) (q (w 0x1f9c6eb888a9c83 0x12e2735c0f701f6 0x39ac3b14e71806a 0x38446de8e6e9cd7) (w 0x222c6eb87e70306 0x1b0470288971c26 0x212c4508e41106a 0x4845138e6a9c0b))))) (q (q (q (q (w 0x39aa709c2d71482 0x4945208121198a 0x20d40c78a7b112e 0x29ee4508e051c82) (w 0x1f2437e8487141d 0x15c0fe81eb050a 0x2fc30c822900c2 0x48c16e881d039a)) (q (w 0xac44258df50d6e 0x22bc525887c8453 0xb746318087039a 0x8a465c88a90246) (w 0x22846fa82b10d6e 0x22844e08a7b116a 0x34e2114ca7b116a 0x121c331415f82be))) (q (q (w 0x186c14287c90dfa 0xf6a69cc0bf0c32 0x34e419683db8dfa 0x38160b7832e9a73) (w 0x384c6d983090f92 0xf6c1974db38306 0x20746d987e702d6 0x228441a884b1a72)) (q (w 0x27041148a7b116a 0x8a653d88b51142 0x8a444b86fd13a9 0x8a64508a7b116a) (w 0x178c2fb85f11c89 0xee61dc887c87b7 0x2fc30c861b0bee 0x270611485e31142)))) (q (q (q (w 0x186430d85eb0771 0x8a42f188a1017e 0xee457d88ae8773 0x8a42f189c1103a) (w 0x15ec0bd87c88453 0xee61148455090a 0x2dac4a082791b4d 0x183c189897102e6)) (q (w 0xf0c5b986ab10ce 0x22bc30288a90b26 0x14f41dc86610bfe 0x186430d80bf0452) (w 0x36646cd48a1903a 0x31c44a0827f04f2 0x183c189897102e6 0x8a429e8b7310ce))) (q (q (w 0x15ec23087c89383 0x22844e0887c93ab 0x2482450c81d116a 0x2a046fa8e3b1cbe) (w 0x2c4a4e0c2290562 0x8a405f8a551c76 0x22844e0884a94f7 0x2b1c6d348a1916a)) (q (w 0x25043378b4b16d6 0x2a144b88173117e 0x1aac433860f0626 0x22bc114853d16e6) (w 0x228445a82b118c6 0x219e0b38bbe8c1f 0x222c114853d14f6 0x2284307884b040a)))))) (q (q (q (q (q (w 0x183e11488b50ad6 0x22d2450c66f0b95 0x36424a0c2291b3a 0x8a470981670302) (w 0x20d445a82290a7a 0x2a044a0884b0c1e 0x183e4a0884b0452 0x186c30f8309176d)) (q (w 0x130c35b840307fe 0x2506114856b0c1e 0x212c4b8cd210451 0x2cf24a0c9411383) (w 0x100c1ff89410aca 0x183c11484c30ad6 0x96412f85ca8c1f 0xb5418489709283))) (q (q (w 0x29ee30788970d7a 0xb040fb82a71761 0x2c4e08481229503 0x2cfa5d8c1d31b45) (w 0x12643e4817f12b6 0x1f9c4458285020a 0x3584286833309fa 0x20741818173199e)) (q (w 0x183c44b822b044a 0x8964258a7b0452 0x48a115c50d1115 0x1d8c0708bb780fe) (w 0xa9c15c81df0586 0x89469cc2db05ae 0x20d430788970d7a 0x2704425830914f6)))) (q (q (q (w 0xf4e1e984d8844b 0x4840b3818b13a9 0x16ec2da83d310fa 0x3840cd81a31152) (w 0x187430c82c30582 0x89430788970452 0xb6c41a82a70d0a 0x225c35e8dc3173a)) (q (w 0xd121e9c81d0c1e 0x2fc0b381771c72 0x245411549c18452 0x8a44e0857709fa) (w 0x8ac70e87c88457 0x270630788970457 0x8a44ad81710f91 0xc241e949d582ce))) (q (q (w 0x225c184822a94f7 0x34e2115c2250c1e 0x183c44b83090d7a 0x8ae115883514f6) (w 0x21f40418d4f0f91 0x8a40b389d5023a 0x62c66549d581c2 0x21f42308a7b8f92)) (q (w 0x8a44ea857b197e 0x196445449d581c2 0x89232cc60909b2 0x295445a49c19382) (w 0x8ac1128d39863e 0x1c243f349c19382 0x364611481670302 0x8ac1128d3907a5))))) (q (q (q (q (w 0x19b459782da87a7 0x353c53d4b2f854e 0x21f253dccbf10fa 0x1964454850f1912) (w 0x8442dd87e71116 0x1fc01f81010212 0x784342891d115e 0xb6c6e181cd03be)) (q (w 0x2fc30e861905ae 0x222a32cc6bd0452 0x21c4ef81251b22 0x137401b8aa6923b) (w 0x7844fc8e290182 0x1f240c580830412 0x159c48e887d1a9e 0x100c1ff8659063e))) (q (q (w 0x1af4114856b017e 0x2754163819b14f6 0x225c35e8b2f0452 0x270441a822b0c1e) (w 0x12ca060c22507a6 0x1a7c490422586d6 0xf4e22a83de8457 0x2ba232cc1811c7d)) (q (w 0x186c30f83090a8a 0x1af411480c10a66 0x3862307c60f112e 0x5ec668461f8202) (w 0x212c30789708f93 0x32dc33c89888c1f 0x8a459e8e64923b 0x306060860f0a66)))) (q (q (q (w 0x2ddc44b853f0771 0x17dc457887d0cc2 0x186430d881d0bda 0x3042f180bf0c3a) (w 0x3dc65f43b98452 0x6ec48e87630fce 0x21f441a80870422 0x17942f588a911d6)) (q (w 0x2fc57d89bd115e 0xee411480c10bc6 0x183e077870c8773 0x1bfc45a850d1c79) (w 0x186c330865f08aa 0x3042f180bf0c32 0x26f430f47638452 0x187e06085e3017e))) (q (q (w 0xee44258763112d 0x17dc6f388ae8ec7 0x178c30e861b0bda 0x122433048978182) (w 0x2aac30f811d0106 0xffc1fc861b0302 0x8a42b580bf0c32 0x225c40e80c10bc6)) (q (w 0x4542b38dbc87f3 0x197c01e8b030dfe 0x2ddc65f8211115e 0x100c1ff861b010e) (w 0x15ac05f861d0c32 0x207406085e30452 0x375441a40bf912e 0x143c05f887d07b6))))))) (q (q (q (q (q (q (w 0x212c3b183f90fce 0x8a425380c10772 0x17cc2fb8602817f 0x2fc4458dfd115e) (w 0x2072114c0c10bc6 0x37f4457822915f6 0x3042f180bf1116 0x12402881fc817f)) (q (w 0x13c6e740c1874e 0x1aac45d84c90453 0x7fa1dcc005091a 0xb9427643db8056) (w 0x8743a6867a85cb 0xdd46bc43f98c2e 0x10ec47043ff8ed6 0xfe2201c54d0992))) (q (q (w 0x14145e046038c2a 0x10c427f87768c33 0x15ec2648d990aee 0xaba27fc48d0d56) (w 0x1f4a172c67305ca 0xaba30dc7e9155a 0x9440eb42e385c6 0x2cb230ec1fb03fe)) (q (w 0xd2230fc5210a52 0x1440fd474d8e02 0x1f9e29f88148ec7 0x1e4440ec6c50f99) (w 0x20d6282874f121e 0x6bc0fe821303ad 0x1872109c61d1afe 0x171c21d83f10e96)))) (q (q (q (w 0x2e245e2484b8c26 0x1d143a0821290fb 0x1d32445c70b0e26 0x22ac17e8189063e) (w 0x7f23a6c7e11136 0x22c244bc1fb1afe 0x22a616e86bb0d6e 0x2dcc457cbc50665)) (q (w 0x23ae0d182c8916b 0xaba4b8c5c70dd1 0x39b41f842af8e26 0x27062a3854d0d82) (w 0x1dbc06b8b5d074d 0x10ec1f887770e2a 0x141402788e10d82 0x1324257840f000a))) (q (q (w 0xda41b888bb0d56 0x2a8a4eac48d0962 0x12041ee4a7b817e 0x3e43d54aa38bfe) (w 0x22a46a889b903d2 0x227445182b114f6 0x2ba65518830954f 0x267469b83950742)) (q (w 0x13c1d08d3695f7 0x2b9c55188b09607 0x1f8a596c59b06c2 0x2cbe4808aa30306) (w 0x40c59ec3011609 0x2d763ec8a7b0306 0x2cb45ae86fd165d 0xd8427e80051606))))) (q (q (q (q (w 0xdc42cd8395081e 0x123435584c906d2 0xd840028afb1176 0x1aac264804f081e) (w 0xdc42cd88bb091a 0x1a045534afb8a0a 0x1acc2ff863d0bae 0x21d44518b03113a)) (q (w 0x14144f98afb105a 0x12bc207800513aa 0x22ec35584c9072a 0x1234258836906e2) (w 0x40c17e8b0493ab 0xca40c7861b15f7 0x1f7c49d8afa9607 0xfe2581c3291606))) (q (q (w 0x185433d80d7001a 0x141b889d50c2e 0x1aac264804f0962 0x84a1fcc8bb091a) (w 0x1d3c3bb87390e8e 0x1408b8c5c93ab 0x2cbe3a58212960b 0x25dc1e4839b0425)) (q (w 0x2d761f8874b0e86 0x8c0158e531bf1 0x238421d8b5d06d6 0x1ce45974b778a0a) (w 0x2dda1abc357080a 0x1324027840f000a 0x101645d848d0d56 0x1ce6027840f1609)))) (q (q (q (w 0xd5c33d84e513a9 0xf241cd888b01ae 0x311a1abc739072e 0x186c34f81030562) (w 0x2fc4108845109a 0x1e0c40e821e89cb 0x20d41d0861d0e8a 0x7fc0fd825104fe)) (q (w 0xd5c20780230056 0x103c24686ab09ca 0xe5c6db4357809e 0x27cc1ab473986d6) (w 0x12bc2588005080a 0x22ec24686ab0992 0x394c1d3435787f2 0x2d743b7836b0056))) (q (q (w 0x13c470843b0eee 0x22ec24686ab0992 0x40c17e822a874f 0x8ae194861b0e9a) (w 0x20b441b8a070fa1 0xe9c115c0bf0456 0xe9e282840f000a 0x25dc21d88e10455)) (q (w 0x14141d380230792 0x103c002835713e6 0x1aac26484af0962 0xd5e59c83f9091a) (w 0xe9e1d081d1121d 0xf821edc02307b5 0x22c404284850bf6 0xf86455887f0f96)))))) (q (q (q (q (q (w 0xb6a1fcc18115f5 0x14341ab4405863e 0x17721abc48d095e 0x2e9c16d474d83d2) (w 0x8b2343c6870d7e 0x2fc16d8319063a 0x141c28c8db68f07 0x9c0ff481d81d6)) (q (w 0xc4c4b849d5803e 0x9fc3a887470c3a 0x9c4ea81fb04f2 0x2f524b8c04f003e) (w 0xee44a2801f004e 0x2bee426851b0562 0x20d2582c2b11289 0xe842e288b31cae))) (q (q (w 0x73415888a9128a 0x7ec13c827f0a2e 0xee400f802713aa 0x123435584c9000a) (w 0x7f405e806e8b8b 0xc3c18581d7178a 0x10f41cb83a102c6 0x1d14301881d0862)) (q (w 0x1c2c389800d0e36 0x3ac09d813d0272 0x13c06780050b8a 0x22ec24686ab0992) (w 0x185c30a867a8273 0x141442588e0827b 0x7ec02780050a2e 0xd5c1dc801f004e)))) (q (q (q (w 0x22ec24684c9057a 0x22d221ec51b0d56 0x18467245c582d6 0xa450b8dce8c2b) (w 0xaf41ab843d095a 0x1aac264804f000a 0x1d4221ec8bb091a 0x674164461784f6)) (q (w 0x373c38985c48e37 0x33c027800512e2 0xd5c419882116e6 0x123435584c9087a) (w 0x1b2459945c59176 0x10ec36383f08d93 0x1d42363c6e90dce 0x1b2436383170e36))) (q (q (w 0x22d611981fe9097 0x12bc258840f1095 0x132402787150e1a 0x1445d848d0d56) (w 0xa41b4888a9097 0x120430283dc9117 0x291605f8a4492e3 0xe6c30e4b2f831e)) (q (w 0x63c6f44b338792 0x10f41ab882d0b8a 0x212c15582c2887b 0xb2435584e30342) (w 0x1ddc28284ec8b8b 0x23846bd815d0876 0x1c3427186c114aa 0x1402780ef01ce))))) (q (q (q (q (w 0x123445d84c90b8a 0x1d8221ec43d0d56 0x19b437182e30876 0x1872171c4e30ce6) (w 0x7ec3a883a70e8e 0x212e0ab857a8b8b 0x2b1c2e38b550dd2 0x10c44254b5d9172)) (q (w 0x1d2c3af884b8d8e 0xa045ae861d0e8a 0x2d2c28586c90b8a 0x27540fd84ad163e) (w 0xee400f8029004e 0x13c27180050da2 0x22ec24686ab0992 0x36aa2e2c43d06ae))) (q (q (w 0x212c6984b4b891a 0x1b1a285c4e30a16 0x15dc2b981570812 0x2d2c001850b095a) (w 0x132402784e3000a 0x171445d848d0d56 0x165c69d443d887a 0xcb2285c5f90c7a)) (q (w 0x1adc20245c5861e 0x317428287388d8f 0x103c00281a10346 0x13c25784b10592) (w 0x22ec24686ab0992 0x2d763b087749097 0x2ce445d81171095 0x5bc195484b86ae)))) (q (q (q (w 0x1d440fe830f0e32 0x14389870d178a 0x228a195c00512e6 0x24ba5b9c84d1992) (w 0x14143bb492f817e 0xa0430b4b778a2e 0x1f9450388488c2f 0x2e9e05f889f1166)) (q (w 0xaa45e282370655 0x211211bc0050e26 0x2fc44d87e1140e 0x185449d87d2988f) (w 0x1adc0ff8a81063e 0x94438c81fa8c2b 0x1438687510c2e 0xc2c18787509503))) (q (q (w 0xe6c1e4888a9913 0x2bee57d88209117 0x211a65bcb051041 0x3396421883d1546) (w 0xd844168ae91339 0x2ba61b08ce5155a 0x7dc196830f03ad 0xb9a69bc2a9178a)) (q (w 0x1c6269cc63b1142 0x354600281ff1c42 0xcb46bcce5d1789 0x364659c8c890c52) (w 0x36440ce8d370581 0x145c59c83f10742 0x1e64389870d0c32 0x3bc38587450006)))))))))) (q (q (q (q (q (w 0x215400280cf009e 0x2f141964d378956 0x19ec39c8c890d96 0x2ccc0ce82bf027a) (w 0x1c342468dcb06c6 0x3bc38587450e26 0x7bc0a88d389b23 0xcac196832f0432)) (q (w 0x1c340ce82bf1912 0xb02195c005019e 0x104c3b8832b046e 0x31741f483ed0822) (w 0x1e9406780ef1b22 0x8de02780050006 0xb041548bc51aa1 0x8dc0d1899716b2))) (q (q (w 0x1aac2468d37095a 0x33c02780ef0e26 0x96c0b14237800a 0xe5c5bb432b84b2) (w 0x3bc386848d0992 0xfb60768ba7000a 0x954129817d02c5 0x55c05e42558c2e)) (q (w 0x7f438c80a904c6 0x55405d40a9800a 0x2a040fb40bb82fa 0xcaa0aac00512e6) (w 0x2a40f880bb8176 0x2a6002870d0e6a 0x185c129817d16e1 0x1b1409687510152)))) (q (q (q (w 0x67415f80910cf6 0x1c3439a872f0e42 0xcaa054c005019e 0x185c0fb81d71c56) (w 0x2e9c386872f025a 0x1d1430e871900c2 0x1aac264804f0e16 0x392400288bb091a)) (q (w 0x10ec1d087750152 0x145c2828b770862 0x1c4c38680e107da 0x13c00280cf01de) (w 0x1aac2648237174e 0x2a607688bb091a 0x1d4412a80bb03f9 0x24433d84eb0d96))) (q (q (w 0x2ccc39c819d057e 0xf241e28dcb06c6 0x1cd439080ed091a 0x3bc38587450e1a) (w 0x2ee00280cf009e 0x31740f8c4110dbd 0x3bc05484ad0176 0x2e9c00280cf009e)) (q (w 0x123435584c9046e 0x265a054c0ed1176 0x14246839716ee 0x95625588548177) (w 0x2d9c0aa82330c29 0x9540708b730346 0x1c3411b8ba70176 0x10f405480ed01de))))) (q (q (w 0x22ec06784c9009e 0x123435580051096 0x1c6430b861482ab 0x2dcc0d181550c3a) (w 0x2e9c05d825501c2 0x1c343858745046e 0x10f405480ed01de 0x22ec06784c9009e)) (w 0x123435580051096 0x10f405481a31c92 0xa99096 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,1148544913942175945),(5,1648386740299874343),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(45,14429716615),(54,6161744002556537618502),(73,8523358237),(79,544759511306622050728527675525),(81,108313439240333),(84,415979288813396001076315332649),(95,235),(96,807168341448865030987638505513),(134,99517413433477),(152,986386185466314899),(156,246385371101296419590376248674654487912469),(158,64878367359026),(175,6375874583),(201,1098994319703179412),(202,1031442526463664276),(203,4021858626415561875526),(204,8560104498502420471974),(213,722988418740655753939327975428),(214,10773348923201055662084),(215,10773348927599370608644),(234,32038674249289998237229062),(235,1324114368627269638),(238,8634116660276118233255),(248,6174646341),(249,51682885648454),(258,1008923427472842921),(265,48855051566222284086320996748709904388),(267,1148515765876817952),(271,1769972931565568044),(274,414377899861377029),(275,105565801316527),(276,21460868502579972841578500),(277,7121010720986959872028),(287,1153052362061512877),(311,1153061705090981983),(343,19949416080169151068422148),(357,103366241058964),(358,135802303979684),(362,16510337205),(363,1556646),(367,69826907979838),(369,21103887990178701400275674759837409298),(370,1000283964893958988116212998162),(379,1053948428361777309),(397,1148546560793501868),(416,14295392392),(423,80273342496835),(427,415979288739577498482359214100),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(441,25390246441303524251942918),(442,11953940561512800755716),(443,11953940565911115702276),(454,954875284611965060),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(466,12027664488512367419431),(467,144296839210555928168030771995941166981159),(468,12027736550504854511622),(471,7674777890300112208007),(476,28412966877247168575610884),(478,963883583378350214),(479,1035941177416278150),(480,1035945575865442438),(489,905332389907071057),(493,468412297619251205),(496,628933389016735290321900470288),(504,15053020595190753755202),(506,112709740839044),(508,8412706195644597207197),(509,113809252466820),(511,67792777968062397151519314978296840196),(512,120406322233476),(513,572022029701234767),(514,140204242903218),(542,50779570365235191695974441),(544,38387453479846891496267846),(545,1031445275377049801),(577,8302034753246343725201),(587,1751951388109856789),(594,981902380739747986),(604,120960574849172),(608,1130537661654278292),(613,51682885550102),(616,1098984424098644125),(618,14899929286),(621,123709488226505),(625,69826908086366),(626,7084117232837393285148),(627,52232909922324),(633,74357940935342691024781490),(639,980480551227332701892322541600),(645,140203236565190),(714,99515802632276),(716,15436906723),(731,1062977070777794724),(734,1071984270166614182),(738,4362469423),(744,77380661420841874503508146),(745,11141111895),(749,1071984270166769830),(751,125906229469331),(769,14757926742553046450194),(775,119989023840511190087385094),(780,745557),(781,815237302917267484),(782,88859885123832280323784710),(783,8302030241949530955840),(788,1639370194458083372),(792,130307430383788),(796,1648378493358686254),(797,1648386740299874350),(806,1144045712428351662),(812,14295769245),(822,69825297104947),(835,1130501371528659038),(850,1067469673342738564),(867,17114341554),(868,69826907979835),(872,53332622876701),(873,139654822838458),(884,69826371108926),(885,9408947491757964665004),(891,1153061708313116862),(892,125355601207437),(899,1751936540138848260),(900,436900846605959197),(902,1787965337157812228),(903,1153027620096827559),(904,1751958533056086060),(905,1823994134176776196),(906,1842008532686258180),(907,945855437886095507),(908,21763099804354644795244548),(909,29140078370836),(910,3252489),(911,7932996276335802646676),(913,3350797),(915,3252501),(917,3318037),(918,3350805),(920,3318043),(921,3350811),(923,3350817),(924,144294679154210597108698960016868626284550),(925,3219749),(926,3252517),(927,3285285),(929,3350821),(931,3252519),(933,3350823),(934,9076843046387410583687),(935,14352044320389790793794),(936,1783483730447679532),(937,1819512527466643500),(938,1842030525603495980),(942,3350833),(943,14499618272979467206722),(944,14942340130748496445506),(945,3837242545447534395399),(947,3252549),(948,3318085),(951,3252551),(952,252563344724350999821138575364),(953,218259904036963),(955,14610298737421724516418),(956,128658364154028),(957,64383048342232213627125887),(960,3318097),(961,135252883685548),(962,69825498677277),(964,80273342496875),(965,756685010740740136),(966,1026900988382969956),(967,900800198816596040),(969,954843394345042004),(973,864771401797632064),(976,1143994578694602878),(979,963850593599782998),(980,1035908187637710950),(981,1008886589873487968),(983,69826371133527),(987,125906229428372),(988,657604719426961424),(996,436884902143926289),(998,1639377341283663916),(1002,959377234502000809),(1003,1035946125889519784),(1011,1008898681883779112),(1013,959377233696587923),(1014,1153061705292783776),(1015,1031430430090764457),(1016,3579091739247060246597),(1017,810728206269186100),(1018,1148546560793419936),(1019,4990047236500344315685011329433734),(1020,92919471177863),(1021,9445881511201511907504),(1022,69825498619933),(1023,135252682432678),(1024,127008962322503),(1025,120960573808661),(1026,1153045214430617760),(1030,3984965149811403989012),(1038,2150165700526935801809428260470790),(1042,9003042556542897651804),(1050,2150183034105595744848604203171884),(1053,1031441425809973298),(1061,50778721769967956357619732),(1064,468429891147571236),(1066,468429891147571241),(1068,127008694149255),(1070,125357748199465),(1071,959376683940782227),(1072,262463237560086321246666539012),(1073,14899929301),(1074,262463237560086321248075939846),(1075,88517196365909),(1076,1031441426616492168),(1077,1031448024021803144),(1079,1026915284316102793),(1086,14905446628855235551264),(1093,1159757182711809136869282310201778059092312070),(1099,722988418703555085364703068164),(1104,4538430527368699109414),(1108,97867675975782),(1111,14905446628855839531040),(1114,4021858607171692167176),(1115,4353895523839958990921),(1116,463924093772251215),(1117,51682885672982),(1118,6778691661),(1119,69825297276990),(1120,1148536116574019782),(1121,463922444504735766),(1122,1153061708313116883),(1123,66498963579883003948712076),(1124,51682885394454),(1125,50583374045204),(1126,140202632470738),(1127,1040476),(1128,959382182841196677),(1129,4353927054535982620742),(1130,120960574963893),(1131,13540387581146570522690),(1132,9408852909568585900192),(1133,3837377677628094578708),(1134,73753182891143743537709225),(1135,127008023134409),(1136,69826908110942),(1137,968384434159108228),(1138,70126147096801536703266948),(1139,9003024534998502449353),(1140,69826908110910),(1141,55528894308372),(1142,122060220735623),(1143,1148541614467653767),(1144,1026943867390058592),(1145,8523726910),(1146,81919253839900),(1147,1112523260997050516),(1148,106115020071048),(1149,1053948428160475305),(1150,990909029768831124),(1151,1153027620096778400),(1152,1153045214430568608),(1153,572010485164728352),(1154,756686656652083240),(1155,900801844728102964),(1156,1144013821154672724),(1157,1143996227424780340),(1158,69827176415294),(1159,262470492037476332793191841836),(1160,846776247359185044),(1161,16510238783),(1162,120960709206197),(1163,17114316978),(1164,12752068743),(1165,47834460618772),(1166,53332018634781),(1167,468429891147554852),(1168,134153036538004),(1169,8560257636834548449415),(1170,9076766473640215183392),(1171,1053947328648847525),(1172,9372053998112517800091),(1173,14430150751),(1174,12953444521),(1175,17114325164),(1176,810736450055700532),(1177,954851638131720256),(1178,963858837386477632),(1179,1044941227764777096),(1180,468430992873914404),(1181,88521222914112),(1182,8634107674520226177159),(1183,123705595429000),(1184,4353900032388126728239),(1185,1728678),(1186,17114218662),(1187,46733808001044),(1188,1144045712428294318),(1189,77379886544987041975279776),(1190,1044930232648499336),(1191,8560158544446727987336),(1192,1153027620230996128),(1193,14429864102),(1194,85771571437601),(1195,8188076061),(1196,959379434061930644),(1197,110511657222289),(1198,13490192529),(1199,1810554),(1200,1114133),(1201,87971467427973),(1202,7822068051783042080809),(1203,8560320698775009566884),(1204,74357940935341591244529842),(1205,5570469908),(1206,274854729019115366590001463342),(1207,69823350833184),(1208,1031448023216472260),(1209,2150190453584585897409895756611588),(1210,9002970490152766119957),(1211,2150183033198643116711202311913476),(1212,554002134774620196),(1213,572010484829143110),(1214,468429892288651341),(1215,9224471042172615540923),(1216,9076897086833690337467),(1217,3837377660034230853670),(1218,1148546560592019625),(1219,8523710556),(1220,436895898602479645),(1221,1153050160420618397),(1222,8412616123095850721344),(1223,77380034150470326601253037),(1224,77380034159485224383807692),(1225,140204578291884),(1226,11878801440),(1227,454914145604223049),(1228,15905800284),(1229,896302647241408646),(1230,8412616116498780954676),(1231,67076383940677),(1232,16443564201),(1233,134153036538020),(1234,1099004215777730733),(1235,8254824468),(1236,6174449684),(1237,59380608049220),(1238,1053948428361834670),(1239,1053946228801650845),(1240,7084401004151520624668),(1241,753747),(1242,6174711876),(1243,382843355278901268),(1244,1098977826827509908),(1245,108307600261140),(1246,127555161366663),(1247,436895898602676292),(1248,123315119551120691188899906),(1249,122602056810528),(1250,1098995421160382485),(1251,8560320698775009263749),(1252,3726571094801937383432),(1253,62870636653085369849487502),(1254,753715),(1255,16510337075),(1256,7674624745369370738828),(1257,9224480056518695886995),(1258,468400752277233669),(1259,864795044384964763),(1260,81919790981202),(1261,53332622934045),(1262,68916151280405058473836608),(1263,135254830145749),(1264,110512261300372),(1265,35736879628305),(1266,554007631661555782),(1267,73751559406503730701631636),(1268,38387748641262869798314016),(1269,1098996520874180756),(1270,8523538497),(1271,8187977757),(1272,125909182521477),(1273,47834460299284),(1274,47834460495901),(1275,1148544912331448513),(1276,13825794191),(1277,4058752127208035762198),(1278,46734747344916),(1279,262466865186185465618499870747),(1280,139650863194285),(1281,66497856833787026402869393),(1282,9076811512392852299974),(1283,1148546562941001885),(1284,1040455223679312073),(1285,14430027923),(1286,631420150497895528918162866324),(1287,9445795942258902958247),(1288,1148555359034204353),(1289,1013427027099844741),(1290,4353927054535982620710),(1291,8523522077),(1292,77379886544978794094379165),(1293,135253286338695),(1294,314470321470415540720478142508),(1295,4353900032387120152614),(1296,1071984270167023791),(1297,1044962122311188646),(1298,126457998540934),(1299,11208491143),(1300,56631627399206),(1301,9445786914166779674781),(1302,67076988043309),(1303,1153045213624926303),(1304,1153045214564835488),(1305,1153045214095073440),(1306,1153045213423599773),(1307,9445746396066401747101),(1308,110511657296005),(1309,9076838540034976899143),(1310,105011884245086),(1311,16510238759),(1312,1310853),(1313,117107921231941),(1314,140750441906336),(1315,127006345150639),(1316,77380624464302782478155950),(1317,463926292795432998),(1318,8818075149170713051206),(1319,35667149065317487514796054),(1320,1810559),(1321,9445786914167584981137),(1322,8523595838),(1323,8523538494),(1324,140200686010534),(1325,103366240837765),(1326,9076843046387409870919),(1327,35667149065321336745304102),(1328,126457259827241),(1329,463918595878494230),(1330,1035944471051419677),(1331,117112082825397),(1332,14966317118),(1333,124807187701924),(1334,124806717800596),(1335,118211795779765),(1336,15503630511),(1337,140202833797318),(1338,1040457422433992870),(1339,3837283095438514528273),(1340,1153050160420790432),(1341,17114243244),(1342,135251876905095),(1343,15503605895),(1344,144297004998900219733260746104014727331844),(1345,35667370430758768689618982),(1346,69827176357953),(1347,1144019871287713966),(1348,864795044049420444),(1349,125906229543045),(1350,9445881521099733713007),(1351,135255970693295),(1352,16510263471),(1353,15503704245),(1354,9372054009106090336404),(1355,12818833502),(1356,140202833797330),(1357,1359935),(1358,9408965512753543889007),(1359,74357940935336641697374386),(1360,8486367012868504215616),(1361,1040455222471213252),(1362,8301827554674377588872),(1363,9003020013801051045984),(1364,69826907922494),(1365,13490266272),(1366,17114341557),(1367,9408947493957793226929),(1368,959382182505652351),(1369,1040455222471213192),(1370,46734747541533),(1371,103915929854108),(1372,9445881518900173586611),(1373,9076870068535266418886),(1374,1148546563343655089),(1375,9002970490149545255045),(1376,135803981529221),(1377,1044962122311188649),(1378,9445881518899099844780),(1379,463922444504809545),(1380,6510329885),(1381,9445804950009323200717),(1382,9408893443614701092999),(1383,9408969986663605567636),(1384,1031423831812767891),(1385,140203437473964),(1386,1098995421160833093),(1387,8523358240),(1388,1114145),(1389,959359089606967336),(1390,1013420430365892744),(1391,8486403092793753395252),(1392,982960057972650308992139182084),(1393,454905898461274129),(1394,14942340133497879494722),(1395,9371972920119111884869),(1396,42373767245288912737233979631347433524),(1397,1144039663100477545),(1398,1026937276695650388),(1399,116009819324548),(1400,140202833838287),(1401,990909028157669508),(1402,1026930678283706420),(1403,1148546563343458440),(1404,1148544910586355878),(1405,261357795245817711982764731401102533402645),(1406,140203236565161),(1407,55528894382121),(1408,332152148205239737023341769194789487059014),(1409,564567155955470666310483705884),(1410,17114243238),(1411,140752589668497),(1412,46733808017428),(1413,752158315597078564),(1414,752191854459879465),(1415,7674638256168252833801),(1416,69825498677280),(1417,14295302277),(1418,4685896383670841393178),(1419,53332421550112),(1420,1103499020117516429),(1421,36876591420795475506798642),(1422,1044961020786090148),(1423,53332421550148),(1424,572010485097603104),(1425,727940178934465571109608914950),(1426,495453140528414790),(1427,887303695062114436),(1428,1148536116574019785),(1429,990909030104211589),(1430,628941549339804665363735158853),(1431,140752589430972),(1432,1144034165945630846),(1434,69826908004411),(1435,53332018855968),(1436,107),(1437,53331616145440),(1438,564567155512712779746717704340),(1439,544758000333995134207485255828),(1440,876636),(1441,4362461201),(1442,753723),(1443,572024230804594735),(1444,6174711875),(1445,53332153114644),(1446,17614238548355979832402798062946484240),(1447,743151115872550920),(1448,32038895664264827462058000),(1449,262472305868950137102397882384),(1450,262470492148165809933201719312),(1451,1040453574143418569),(1452,58830852235300),(1453,140202632290485),(1454,262474119626695511910847709250),(1455,57181383336013),(1456,57181383303245),(1457,4353900032388126400519),(1458,4353900032388327940143),(1460,35667149065323536305479753),(1461,35667149065323536439697440),(1462,9445881511203122577584),(1463,486445941273698372),(1465,1143995677669064768),(1466,1153061707843354814),(1467,14610298739071461736514),(1468,1148544913740849353),(1469,4353900032388327727111),(1470,9003002018100078477460),(1471,4686022498754461556768),(1472,8188108845),(1473,69823350923296),(1474,35667333523754324494532645),(1475,108312969494662),(1476,4362559520),(1477,220702222412103702),(1478,3837359656632179630088),(1479,57181383041069),(1480,1026940575633997924),(1481,6174416941),(1482,1148555359436914878),(1483,127008023158985),(1484,60480052568102),(1485,8523620414),(1486,14429962421),(1487,752158315597078536),(1488,68916630976875698041798824),(1489,572024230804987966),(1490,1108012514678292615),(1491,567512383363743772),(1492,9445804952206936744081),(1493,1144020420103487504),(1494,572022031244599355),(1495,73752740119739232385466516),(1496,35667149065323534828773383),(1497,70730204196258027646017668),(1498,5704917069),(1499,11342610565),(1500,269902968788186869195566759980),(1501,1837529677708247086),(1502,1153049061915754605),(1503,53332622876704),(1504,753755),(1505,9408947490659057287334),(1506,14905446628855839596585),(1507,1108013067185963183),(1508,981902380337037398),(1509,21103644601263457654040081686669410348),(1510,1148544913472413897),(1511,9408947493957323702462),(1512,8449622212787215507604),(1513,118211594494087),(1514,752158315127275528),(1515,6107603012),(1516,117110941851805),(1517,1819515279198765102),(1518,116004651442244),(1519,113261375807631),(1520,1040449725382860936),(1521,73752887671172173986431108),(1522,1153061707843117231),(1523,3837138965954975301639),(1524,8634058124478226407589),(1525,53332622442525),(1526,122408425186410819356295234),(1527,77078245480477032680317118),(1528,128655813984433),(1529,9003038039198368415892),(1530,7822068058931142991945),(1531,1130537659036631188),(1532,9445881518900173586555),(1533,130857387729065),(1534,959376134184804486),(1535,968391031363379333),(1536,8560226111637156855941),(1537,70126110207819738898301060),(1538,141300197539976),(1539,1044949476249747589),(1540,9002970490152766840979),(1541,127008492937348),(1542,1148545463630962895),(1543,66498484090639526938181777),(1544,9445881521099733713071),(1545,8634035592734449189021),(1546,2056284),(1547,35667149065325183559393312),(1548,468429893161033801),(1549,1067478469435760772),(1550,32946918275626545650696196),(1551,4353900032388126875727),(1552,1765480330611507246),(1553,6510092336),(1554,1107989973884592297),(1555,140202431144134),(1556,9408947490108965724358),(1557,631423777164660349730556706854),(1558,1747456585514975276),(1559,553999385324347465),(1560,4219246330294658346999938901147780),(1561,1035950524204638342),(1562,7416347802642181816360),(1563,7416406361533509042216),(1564,110513066606725),(1565,1004367593928802374),(1566,55531511914569),(1567,3837377677628094857224),(1568,1035941177416278153),(1569,74357424422001728391020681),(1570,9445777926760882086064),(1571,9408866353288936161308),(1572,135251876806791),(1573,756690505815531560),(1574,8523620381),(1575,99516540919941),(1576,14430027942),(1577,950370032092782724),(1578,1035950523265114246),(1579,125906229502109),(1580,126457260343401),(1581,572010484694515741),(1582,247610980104290664207699984388),(1583,68916630846258663591673988),(1584,62870636653085369849487496),(1585,15503605929),(1586,53332488675408),(1587,959370086871089300),(1588,572013784035156041),(1589,9003056068993060610221),(1590,8523620437),(1591,756691059061342248),(1592,53332153073729),(1593,9003074085041173471396),(1594,87971467501701),(1595,69825297309758),(1596,135254360367302),(1597,77380661402830222222934182),(1598,70126110207819738898407560),(1599,9445881512302029979820),(1600,3837377684775725768740),(1601,9003042553245503996105),(1602,9445795942809799827632),(1603,14430150854),(1604,1783483730917580844),(1605,53332421566496),(1606,50581897322528),(1607,1153045214564786336),(1608,6510256195),(1609,9002898420463094104198),(1610,1613957),(1611,53332488675357),(1612,6510272541),(1613,810740302977540228),(1614,1153045214564942025),(1615,8191345278856858321044),(1616,9408852909568585629841),(1617,74357719601440902302261449),(1618,9408884439714182586569),(1619,10884011393588319059984),(1620,1031427680908943508),(1621,9445881521099734048990),(1622,1153061709118496990),(1623,8302025743298712903840),(1624,9445881514501254799550),(1625,1153061707440578750),(1626,17114341542),(1627,1148523469236338740),(1628,125906229469332),(1629,1044958822098567304),(1630,1031441426146427028),(1631,13490266260),(1632,1031441426750709908),(1633,71637415128354257066598598),(1634,14429528199),(1635,135254360342735),(1636,15101075604),(1637,92919471177873),(1638,1098995421161300116),(1639,53332622934081),(1640,292768063391268881),(1641,1013427027905642644),(1642,122060220784775),(1643,53330676531248),(1644,69825498636350),(1645,9999654962),(1646,1148541614467727558),(1647,125908377215123),(1648,981901280825409620),(1649,16846143703),(1650,59849060059348248283381824),(1651,1031445275242733749),(1652,118209647952019),(1653,1098999269652856979),(1654,117110136520868),(1655,114362699776169),(1656,35737349365777),(1657,9445804952206936891567),(1658,123709488226439),(1659,13490192519),(1660,9003056070092773687460),(1661,15053034108739421585474),(1662,16510140563),(1663,12012920852),(1664,1153061706366836926),(1665,936859236700815493),(1666,1153045214564843713),(1667,135254830178519),(1668,47834460635158),(1669,127008023060627),(1670,127006345150630),(1671,126459138875433),(1672,1031442526463713481),(1673,1062977070777794597),(1674,1049465172316979241),(1675,53330676531229),(1676,7933032307332180639879),(1677,118210252128422),(1678,15100780692),(1679,53332018872388),(1680,6510092350),(1681,12818587713),(1682,135251876954175),(1683,1044947826982289544),(1684,74355505415598933929173000),(1685,1144037465621381325),(1686,1310729),(1687,531478088182808646),(1688,123314344747336099095494722),(1689,72241878047169870420320452),(1690,52231164657687),(1693,9408911461862038323398),(1694,31435871794169839217975337),(1695,604186074354943536044875022504),(1696,727944410248868925175312482310),(1697,127008962560169),(1698,1008928926910300366),(1699,6510256196),(1700,117110136324243),(1701,463926291520200745),(1702,53332622835729),(1703,53332622778385),(1705,6174384165),(1706,50581092057133),(1707,292185285143143893822542757924),(1708,1107991623152033961),(1709,4362584093),(1710,454892702778163205),(1711,9408965512754617655486),(1712,53332622712861),(1713,2990417),(1714,604185166959516967586600624276),(1715,35667370430758769427931209),(1716,35667370430758769629257801),(1717,1153061707440644241),(1718,54432000286740),(1719,1013427027637182621),(1720,127554691563655),(1721,1144006672785416293),(1722,954862087519248519),(1723,73752592523266994566766726),(1724,14905455658595552469033),(1725,67075914219597),(1726,19949194611137382822494212),(1727,10773348927599706152964),(1728,831924723608170158329017245737),(1729,12148015251),(1730,1026937825176912004),(1731,123708011348104),(1732,436899746758762513),(1733,53331213131793),(1734,9445746397714998100125),(1735,139652338819167),(1737,1144031959606591520),(1738,122060220211335),(1739,454907547729051716),(1740,53332622811168),(1741,17614238560735380151456110419145769004),(1742,8523620417),(1743,1144037465621504206),(1744,1144037465621504199),(1746,144294679032498808326202026140991415001134),(1748,1108016365787996326),(1749,53332018872340),(1750,8412679160296561352741),(1751,1071984268623061157),(1752,247607957088679772347728805894),(1754,1008926177124515936),(1755,262470492037476332790507159556),(1756,2150158271677700505475193753354244),(1757,14899929298),(1758,14899929235),(1759,17047535735),(1760,1153045214430625985),(1761,1728702),(1762,8707908163811694452869),(1763,139650057076756),(1764,572004986935435337),(1766,8560329705974398263431),(1767,19949194611138482535448580),(1768,119687567288493311217205314),(1769,1648378493358686257),(1770,50583239565341),(1771,5704687645),(1772,77078245480485830585467052),(1773,17614096571487847391846150224063021060),(1774,53332622876737),(1775,120960574890117),(1776,8117526773515532419205),(1777,8117526774614708363397),(1778,9445881521099197178046),(1781,14899929254),(1782,9076870067985376362662),(1783,963883583378350217),(1784,3837377660034230853640),(1785,117111143178419),(1787,9076870068535266394247),(1788,2150187984958800258232302042628102),(1789,53332488618001),(1791,2576168112700459826848980846198828),(1792,121501739794500),(1793,135252682383526),(1794,4362584081),(1795,16510263462),(1796,135256373444774),(1797,1044949476249747601),(1798,2150190453584401461496005454520324),(1799,8523595841),(1800,14966317121),(1802,76775866208406612676559014),(1803,9408911464061128679632),(1805,7248502869),(1807,609136020496080757307890466964),(1808,4362469393),(1809,1108003719927357575),(1810,140202833797333),(1811,74357424376962983069810822),(1812,1035941177416278183),(1814,13221240917),(1815,1040492),(1816,1328598175166021636),(1817,2576140873485902440565880637571116),(1818,10738606215),(1819,604183656060510382628976263300),(1822,572010485164728400),(1825,12818833505),(1827,55531847458889),(1828,3959857188),(1829,4686022498754864357455),(1830,55531444805705),(1831,1643872141999194156),(1832,1315888263718934519309604655732203339942871044),(1834,2150098845719447346883892655210500),(1835,3837377684775725506565),(1836,463926292795170823),(1837,7248535643),(1838,884795),(1840,108307734503444),(1841,436895898468458528),(1843,12818325536),(1844,14905541226988472623148),(1846,67076048461901),(1848,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1874142840b194d 0x7c01389d507a2 0x4e4419881d0772 0xe5c1cd888b095a) (w 0xcba05dc005091a 0x1438681559912 0x9fc199423782d6 0x5ac301823704ab)) (q (w 0x33c00283b9001a 0x123435584c9009e 0x6344ad42379176 0x4e441688270f66) (w 0xa44ea84ad050a 0x38421e80bb046e 0x1324027884b019e 0x2a445d848d0d56))) (q (q (w 0x222c40e84ac8177 0xee209cc48d072e 0x354c0d742378a36 0x13c00287130e82) (w 0x9840b48162835f 0x7f450a871904be 0xfbc095877112e6 0x4ae002870d0ea2)) (q (w 0xe54131c3a115d1 0xf16365867a8657 0xcac1f882e50256 0x166c0cf85a106de) (w 0x180c3898715035e 0x1234002804f001a 0x2ab46c3882c8257 0x7dc03081cd196e)))) (q (q (q (w 0x4ae5b9812b03fe 0x2d9417283c50ea1 0x1c3438a877107e2 0x6be00686030e26) (w 0x166c2d0836f04c6 0xe5424682311afe 0x98e00287130e82 0x343018b931501)) (q (w 0x1d6c14442e5800a 0x502195c0050e1a 0x864094832b02d2 0x317420982e5042a) (w 0x2e3c5404129800a 0xe842c981ae8283 0xdbc0a0821515d2 0x4ac13181290b36))) (q (q (w 0x4e45b98237095a 0x141dc800d0c06 0x13c1ca80cf01c2 0x22ec24686ab0992) (w 0xfc43a581d6801b 0x2402094c3970736 0x20b441389310e02 0x2dcc115859b1606)) (q (w 0x2bec28b85050252 0x7ec256825109fa 0xa401389d5174e 0x1400680eb003e) (w 0x13c42580e1087a 0x22ec24686ab0992 0x3172006c0bb0152 0x2a625784b1081e))))) (q (q (q (q (w 0x132428687f10959 0x13fa05dc48d0d56 0x33c077870d02e6 0x1aac264804f000a) (w 0x10241ff412b891a 0x15cc07780030862 0x143425784ad1682 0x22ec264804f0176)) (q (w 0x34002848d0d56 0x4e6286800c8177 0x31740b684090ae9 0xa406780051116) (w 0x132401483b9009e 0x123435588bb095a 0x4e405d8357001a 0x4e630d87d08177))) (q (q (w 0x12b426480290451 0x1424686ab1176 0xfc20b4c6d10283 0x22f42b984310c32) (w 0x13c6d580030a1a 0x68c45d8b590992 0x34002848d0d56 0x18646dc41af8176)) (q (w 0x2d04256857306e2 0x1324027850d117a 0x123435588bb019e 0xd5c05d800d000a) (w 0xf3c1ba400d835e 0xd8c1ce87388177 0x133c08c8002835f 0x12341b181af07e2)))) (q (q (q (w 0x8662a7854901ce 0x46426780490ec5 0x15241f880030453 0x326a11bc48d0a9e) (w 0x46426740398072 0xb964b985ca84c7 0x22aa195c6930809 0xcac37d4357988e)) (q (w 0xdbe03081fc8657 0x33ec1dcc2ab0e29 0x12c440682c506e2 0x12342a781a3095e) (w 0x18f46f243c5800a 0x1c6c3838c2c87db 0xb0c15582c90342 0x1945e28be687df))) (q (q (w 0xffe4bb8761121e 0x7f43c882790e21 0x133c022804d0c52 0x1b641f783ff0872) (w 0x2ce40d086730552 0x1aac38d82c90586 0xffe2a88ba687df 0xffc202c54f07e1)) (q (w 0xb0c00282ab0e2a 0x145c1f7850d156a 0x1425884e7095e 0x9ec23343ef891a) (w 0x1dfc0e783cf03fa 0x1d7c487839d00ca 0x1e5c3e641cf92ee 0x1141e783750ed2)))))) (q (q (q (q (q (w 0x73c21c8433099e 0x1433982a91672 0xb0c3558229033a 0x12bc28b850d07de) (w 0x73e24684b109ce 0x73e0e781a10591 0x1b743088411046d 0x1415f86730956)) (q (w 0x145c002823687df 0xfbc2568b3907ff 0x73c24686ab057e 0x4f4002821887df) (w 0x18f46f64409891a 0x1bd2209c6b30b2e 0xdd221ec6b7063e 0xc3b5840903e2))) (q (q (w 0x1aac1f780ef000a 0x25da204c1cf0956 0x1b7a273c0ef0432 0xdd43b487970c52) (w 0x10cc2678045079e 0x3bc00284e70872 0x8a40ce84ab027a 0x102430c81f1091a)) (q (w 0x73c35583ef0956 0xc2024409801a 0x1941e64405800a 0x9e441a44eb873a) (w 0x56c19944ff8a2e 0x13fe27f8575865a 0x19ec31487730f29 0x142a784fe8b43)))) (q (q (q (w 0x180e355848d027a 0x9ec129817d02c1 0x19ec362890f025a 0xe8c02581fd0ee6) (w 0x464267804900a2 0x141f887370e66 0x4f40028b77027a 0x138428686ab091a)) (q (w 0x1014301854f0a2e 0x138428b83ff033a 0xfbc09e8409095a 0x3435581cf01ce) (w 0xf12025c48d156a 0x2d7c5ac8229046e 0x1234355804b0346 0x2dda025c00d000a))) (q (q (w 0xf2410941cf8a9e 0x98a109c4cf14c6 0x44bb8237873a 0xdd43b4874084c7) (w 0x11402683cf112e 0x421c8433099e 0x225c02684ce84f7 0x25dc3a0839d00ca)) (q (w 0x9ee000827b0ec2 0xdd62a4854f1b6e 0x33c3a087490425 0xdd4572827b12ee) (w 0x84e2a4854f0052 0xabc3db819b0451 0x87409e88a701a6 0x16ca10ec0e1000a))))) (q (q (q (q (w 0x28341a4427b8bf2 0x9ea1bac0bf031e 0x2fc18d427b8b2e 0x8b605f822c8637) (w 0x1de21e2c0bf1295 0x2fc4d743c9817e 0xffe05f89ac87df 0x264217bc0bf05ed)) (q (w 0x2fc5154409817e 0x185605f8a788c07 0x2b4a30bc0bf124d 0x2fc57b461b817e) (w 0x4e05f80128d97 0x5a36ec0bf14a5 0x2fc00c4017817e 0x1c2e05f8acc8033))) (q (q (w 0x1baa390c0bf155d 0x2fc60946eb817e 0x1cce05f8a0c8e5f 0x1fd239ac0bf17e1) (w 0x2fc55e4739817e 0x1d8e05f898a8eb7 0x31fa3b8c0bf1765 0x2fc49e4773817e)) (q (w 0x1de605f8a068eeb 0x2fa23cac0bf11f5 0x2fc50c47cd817e 0x1fd605f8dd88fe3) (w 0x26120eec0bf03b9 0x14fc00640bf817e 0x874419480d83da 0x1340228896843b)))) (q (q (q (w 0xffc165404d899e 0x1cfc21c804c903b 0x87439287290e9e 0x14003800101e2) (w 0xd2c13583fe809b 0x1bdc380818f06ea 0x1f921bac70104d7 0xa9c34f851b09a2)) (q (w 0x298c06780f08e53 0x141f889770e5a 0x279c48b473f8052 0x2134425c2b10d3e) (w 0x2d6c5b9488b908a 0x1bf4647488b9116 0x24c441b8827112f 0x84c1b1888b105a))) (q (q (w 0x14cc002804b0d56 0x203407081ed001a 0x123428d84ad026e 0x222e0f6800d0aa2) (w 0x1fa447dc2fd1241 0x6040c787de924f 0x23ee47d87de927b 0x24f4135c73304d5)) (q (w 0x1a7c49388fb0e02 0xb6a47dc35709ca 0xc7c21e89278d26 0x208441b87010d6e) (w 0x185247dc8fb105a 0x154447d494b8e06 0x34299804b1116 0x203640680e103da))))))) (q (q (q (q (q (q (w 0x229c42487291681 0x12344068833027a 0x1ca60f6804b0d56 0x1ca424689fd09c9) (w 0x342a881ed0096 0x27cc11544e583da 0x2d2c27281ed0096 0x4c3f9422b8e52)) (q (w 0x134634f84d089cb 0x7b400685510455 0x1b7c20882128457 0x146c10e84ad0427) (w 0x34355848d01d6 0x8760f680050096 0x1ca600281191b9d 0x12c00686ab0425))) (q (q (w 0x12340f684ad000a 0x1f8442587e88427 0x13fc13f8574901b 0x373c267843909ff) (w 0x1402586ab091a 0x15d60f6800d0456 0x9e413f854f1069 0x145c026857513aa)) (q (w 0x1aac246821309c2 0x7b4002804b001a 0x13659c821d0456 0x34002854f09fd) (w 0x8ac246804d095e 0x34ea026cb3903da 0xabc33d42138c7a 0x396c2d2859d0452)))) (q (q (q (w 0x169436f421d89d2 0x1aac3bb870d0452 0x14025821d0a9e 0x3ac07281ed001a) (w 0x1234256804d16be 0x323a10ec6ab168a 0xabe4ce822b9262 0x13a61d38d57121d)) (q (w 0x37e227fc3a71aad 0x373c267843909d2 0x1b142d286250452 0x3430c86db0dbe) (w 0x2d7c0f680050096 0x1aac2568371132e 0x874274c04d091a 0xfe43ef421d9196))) (q (q (w 0x5822bac82d1086 0x2e2c0fb825b04b2 0x5841448b2282c3 0x18746fc806b02fa) (w 0x34433d8b850b26 0x133c078800701a6 0x1c9c3a387370eba 0x143bb83f10e52)) (q (w 0x153c31286d509c2 0x1874572874882c3 0x7c0138e570b26 0x12344d581610002) (w 0x145c00680050d56 0x12c026850d0a36 0x58610e84ab03da 0x23ca0bec54f0e9d))))) (q (q (q (q (w 0x187212dc25d04b2 0x7c0138e570b26 0x1d4a2cec0f10002 0x189433d82ad09fe) (w 0xab62c985a90daa 0x118c06c81530179 0x1b6403782610ce6 0x2d940e881fd142a)) (q (w 0x397448740bd800e 0x67c2d28091017a 0x1df42678df9055a 0x1d3c08b871d0e46) (w 0x143bb83f10ec2 0x2c6a048c00709c2 0x1c0c15740bd8daa 0x153c04840d99042))) (q (q (w 0xdc428b800d0d56 0x12340b084b106d2 0x7b410e850d0a36 0xfe43ec4091809a) (w 0x36437e893d191e 0x166c2ba8b2d19ca 0x133c1ca836906c2 0x1ddc3868e590232)) (q (w 0x14cc00286ab091a 0xdc40f6804b001a 0x1384048854f009a 0x5842588517001a) (w 0x13f4286851b091a 0xab2048c1ed043a 0x35c26786d90b4a 0x1b62130c5930cf6)))) (q (q (q (w 0x37e426780d7017a 0x1b04355800704c2 0x1b6205ec0050ec2 0x2f438a82290b4a) (w 0x2442a686c11382 0x584258837106d2 0x123410e84e10a2e 0x7b4002800d0d56)) (q (w 0x66c5ac4091809a 0x2f608182fd0596 0x2f43f2851b1681 0x12c04888331092) (w 0x7f2048c04d03da 0x1c745e28b4300de 0xe9c3bb8761121e 0x13a4465406f9bf2))) (q (q (w 0xfbc54787f4817b 0xb44165867f0602 0x1f7c35b82b10206 0x1ba0b0c82d1146) (w 0x67c2d28e5d000a 0x45c2678df9055a 0x1c27080050ec2 0x34355848d0a9e)) (q (w 0x24405e81ed16be 0x1be026836906e2 0x133c2d28d790181 0x1c3408c8e590452) (w 0x1aac3bb87610ede 0xdc41b4806f0a9e 0x1345af8005091a 0x3404880bd09c2)))))) (q (q (q (q (q (w 0x2e142d3406f83da 0x4a2060c593055a 0x67e0fb832d04b2 0x21f45e2815b05cd) (w 0x1d842d686d5033e 0x56e27084391bf2 0x3040ad8b851355 0x34426784390ec2)) (q (w 0x1aac00380cf01a6 0x1d1c2ce40c189c2 0x12c406081cf0e4e 0x14025848d00de) (w 0x24405e804d16be 0x1d42006c1ed001a 0x1c3419681f704b2 0x169431282291502))) (q (q (w 0x12b436f80e501d6 0x146c5a289f3132e 0x14355848d001a 0x3659c8091009a) (w 0x1b7a025c6730db1 0x5c3d4404d8a36 0x268a037c0130032 0x10f40d882fb0cfe)) (q (w 0x1c32048c2b10ee6 0x133c07580e50746 0x12345af84af0eee 0x1ccc1ba40bd8d56) (w 0x265c43f40c1902a 0x123407089e101a3 0x34e465800d103e 0x20540c789d90181)))) (q (q (q (w 0x244060c00d091a 0x1de43e740918dfe 0x123440a8807156a 0x27d449e415b801a) (w 0xc6a0cfc53f1262 0x73e1a5834d05fe 0x1f7c37f821d8542 0x98641688cb01da)) (q (w 0x36624680d90959 0x36407689970fb1 0x1c042cd848d0fe2 0xa841a583210542) (w 0x3844f082610e02 0x14fc299819f1196 0x14fc299809102b6 0x228c0c780d28123))) (q (q (w 0x32ea048c53f0122 0xd84069c0870c16 0x210c4cb84ad107a 0x2440068809091a) (w 0x7641ff40918a7e 0x6400b84e481b3 0x14cc29f80c082b7 0x2054647880e8183)) (q (w 0x14cc37f853f0432 0x3b43e78181000a 0x12bc25680c1100e 0x34355848d103e) (w 0x1c040c7826a8183 0x12b41b08824833f 0x226c0dc869f14da 0x3840cf848d0a7e))))) (q (q (q (q (w 0x3b449e419f8a66 0xd2a135c93104c3 0xa8429f826b063e 0x244060819f0dfe) (w 0x181c0da8b1c833f 0x1a7c536882484d7 0x86441b42ad8372 0x63c4f0887f055a)) (q (w 0x12b41b0853f1146 0x1234070819f1156 0x30400280910d56 0x86441e40c19196) (w 0x1adc4978ac4833f 0x20e44f0819e8433 0x208407687d31276 0x12342568361055a))) (q (q (w 0x202442280e10d56 0x244060853f001a 0x23c20c40919196 0x4c00c878a811f) (w 0x67e33e88f68183 0xab65a28c8d0ea5 0x6b2157cb631a81 0x94c19743758b4a)) (q (w 0xb02156c2ad0666 0x18f420443a78ce6 0x265c44b880e8833 0x13a62fe8cf888c7) (w 0x186a27fc1670559 0x118c40b87b7037e 0x207c40a8ae509fe 0x14fc299800d091a)))) (q (q (q (w 0x2445a488cb01c2 0x6c430d44638562 0x1b2c44e80bd02c2 0xaf45a48875010e) (w 0x13fe24689970562 0x1fe43c7810d0ee5 0x3c43ec80cd0306 0x15d615882bd01c2)) (q (w 0x2f45678cab10f1 0x32fc37e8575026e 0x131c1f8872d09fe 0x14fc19485330872) (w 0x118c25680291692 0x232c070848d132e 0x21e205ec6b70122 0x25140e68a29197e))) (q (q (w 0x118c15880bd18c6 0x232c070848d132e 0x2f465f887e817b 0x232c070848d132e) (w 0x43449740bd88c6 0x1fe40f0878d05b2 0x203439f8183114a 0x98c38680cd01ca)) (q (w 0x226c35b854f0eee 0x118c65c80bd1156 0x2d24070853f0652 0x123435584ad0052) (w 0xac415e80911196 0x152424684ad03e2 0x2f61d386da8123 0x118e36f810d8b4a)))))))) (q (q (q (q (q (q (q (w 0x32fc4ce44c7900e 0x118e26384630b36 0x20642fd83cf101d 0x133c2e485b7008a) (w 0x10e4219843f0336 0x19cc33784e70582 0x104436d8619080a 0x201c40b86df0c42)) (q (w 0x24423183611692 0x384355848d095a 0x20c2263c00d1196 0x33c39f84cf1002) (w 0x1ddc131870d01ca 0x20bc01486ab091a 0x2d242a7854903e2 0x1234256809108c6))) (q (q (w 0x131c00688cb01c2 0x1143b480ba81cb 0x10cc0d684cf0e82 0x139c6aa82c10872) (w 0x1b6c30c84050ce6 0x118c07286df0822 0x12b45a480290122 0x1aac24688cb01c2)) (q (w 0x1bf43b94045801a 0x2ee0438adc8123 0x3212072c39d099d 0x182410644638c16) (w 0x6e427444c78372 0x139e1b0898d0d3e 0x29ea274cca10f75 0x146c0b044ff8362)))) (q (q (q (w 0x14cc006881509fe 0x2cf20b0c53f008a 0x60c04884ff98ae 0xac400687cf0206) (w 0x26c44978c248123 0xc0635b82b10602 0x53c165824314f5 0x24bc1f789108a93)) (q (w 0xc042a44575864a 0x1adc2ba82d48603 0x32fc3ec45498206 0x7843f18a290736) (w 0x32e43f08b05039a 0x16760ef89448aeb 0x15d407c81070036 0x146c04885490562))) (q (q (w 0x58402284fd0a66 0x586380821c8123 0x20b210ec6fd0b11 0x18436545758a7e) (w 0x11541e583d115be 0x278441386fd0b16 0x350c56f45a7900e 0x1c5408b84cf072a)) (q (w 0xda44ce836b04c6 0x12344f088270b4e 0x3440384fd0a66 0x20b428d87d10306) (w 0x145c27083f10d56 0x24441180450a7e 0x1fcc03b81248b4f 0x16b60c180f70202))))) (q (q (q (q (w 0x1f442d6854f0b4d 0x3440380450a36 0x246048853f105a 0x9f4141830b121d) (w 0x1eaa2d3c333065e 0x1b2a38ec0f70202 0x21d444e86cb810e 0x464267839d0746)) (q (w 0x216c355848d0006 0x1c8e006850d102a 0x1b6438685a504c5 0xb2433982ab0056) (w 0xfc439184b10586 0x145c270848d16ee 0x244022850d10b6 0xa5c11642638d56))) (q (q (w 0x153c1314723851e 0x1f3c3bc880884c7 0x63c0c187d28e53 0x464072883c8e5b) (w 0x1234070800313c2 0x211a072c0050d56 0x1cce4c6839b1a86 0x1cca39bcaab1079)) (q (w 0x1cce1ca87370786 0x46439b836b0e19 0x246c39984cf022e 0x1aac246816101ca) (w 0x1cb40068729000a 0x2adc14a899281cb 0xc7c47f843d0696 0xfc407287d30e02)))) (q (q (q (w 0x11427085170eee 0x153c0028091057a 0x1cb400687290a66 0x145c2d340e584c6) (w 0x6343d6854f0b4f 0x1427081670306 0x169e0b785a68e7f 0x12c4161836b0771)) (q (w 0x1aac2468237080a 0xee6002854f07e2 0x10163d88483101d 0x101407089e109d1) (w 0x153c2d385170772 0x14cc27e84e1000a 0x16944bb4405801a 0xb24339802b0db2))) (q (q (w 0xee420284b10586 0x138424685170a9e 0x98c072873f000a 0x11428d80450122) (w 0x1a7c0dc89a28123 0x98e1588c6281cb 0x22c41cd85931a81 0x21fc455823704c6)) (q (w 0x60c08189e11972 0x20dc2a78b770e8e 0x3440f86ab091a 0x1fa428688a310da) (w 0x101604880450a36 0x22c2241caab10fd 0x298c1ca84e99a86 0x2b9c3868117099e)))))) (q (q (q (q (q (w 0x8dc1e1886d06d6 0x120a267c48d0d56 0x138420281830772 0x228c28b800d103e) (w 0x11428d87e90a1a 0x9cc05740458122 0x17e1ef805f08d2 0x35042c984c71155)) (q (w 0x77c48c805f072a 0x32fc07c87a10086 0xd84267887f010e 0x228c355848d0962) (w 0x207c1588c631162 0x5a45a5405f801a 0x201c55688088123 0x143404840af801a))) (q (q (w 0x5a60b381208123 0x9ce46580e10aee 0x9ca05fc92f017d 0x101602283b98a1a) (w 0x2772263c23f125d 0x232c0708cb9197e 0x133e0578aad091a 0x208441687010fd9)) (q (w 0xc022d3c0af1262 0xc0609b893b0206 0x2ab4180851b0fa5 0x2bc2d384cf09fa) (w 0xc062738aa0815f 0x1aac24684ad0992 0x101405744cf8786 0x139e22a83d0815f)))) (q (q (q (w 0x3ac389816b0559 0x123425780cf000a 0x132402784af0282 0x3ae45d848d0d56) (w 0x50640a85490fbd 0x318c3ec839b0fc5 0xab665f82b10a92 0x29ec081818309fd)) (q (w 0x3415684ff8f9e 0x1526158859c855b 0x40c07c81070036 0x13f400684ff055a) (w 0x132400681410a36 0x3ac28d848d0d56 0x318c15c87f28283 0x32fc08e8adf00fe))) (q (q (w 0x60c40385ad0ff2 0x146c0a0882d0fa2 0x1aac24684c901d6 0x11420280af001a) (w 0x1f7c38e8120815f 0xc7c48c89f5127a 0x3ae00688151086 0x484386816702a9)) (q (w 0x50607080cf01de 0x6bc36c85a50151 0x12c433982ab0056 0x186424682c30592) (w 0x2fc11781408153 0x205442d80a910b6 0x1aac264804f001a 0x11407588bb091a))))) (q (q (q (q (w 0x20f2075c405015e 0x1f8a0a0c7d902c2 0xd5c6a188470ef2 0xe743868b77132e) (w 0x12341ca839b072e 0x27840a084c9000a 0x34355848d0e52 0x39c0708405008a)) (q (w 0x2bc076872d01de 0xae4631414181d6 0x12c439984c882ab 0x1ca40b086ab091a) (w 0xa541a541618e5a 0x1f4a156c701063e 0x1ca405f82ad02c2 0x1144f9800d0e5a))) (q (q (w 0x12b20a0c14101d6 0x12341cb81af16ee 0xcbc1418c8882c3 0x256a156c16f0666) (w 0x1f3c40787b10306 0x60c0c687ac86af 0x278466587ba89ff 0x384156835709fe)) (q (w 0x39c077870d02c2 0x123455a86190152 0x13240278005001a 0x11445d848d0d56) (w 0x2a605780eb0282 0x8b2057c0170181 0x143c3f440c18632 0x1141dc88a281d7)))) (q (q (q (w 0x180456141418152 0x22c40b0cc630d2e 0x3440f83950736 0x120c355848d0992) (w 0x21340a0818f008a 0x506054800d103e 0xf0c1cd84e915cd 0x98c45842ad872a)) (q (w 0x32fc264887f0736 0x207c02286ab091a 0xd5e070800d0152 0x1d2402f44e99196) (w 0x13241d087610eee 0xd5c43686ab091a 0x41c0c682631162 0x1464283887f197e))) (q (q (w 0x207c24181830fd2 0x1141dc88a3001a 0x22c445b84e90152 0x114355848d04c6) (w 0x17e00680a9103e 0x1fc45881550f41 0x21fc3fc811d0736 0x4ac4518cbf0306)) (q (w 0x207c07080ed0fd2 0x20dc26488bb001a 0x1aac0a080a900be 0x228a02fc045091a) (w 0x3440f84050176 0x123435584c9072a 0xab4054887f008a 0x207c264805f0962))))))) (q (q (q (q (q (q (w 0x1aac24680450152 0x14f40484045801a 0x17c664881480bf 0x30da02fc0e1001a) (w 0x2d2c40a818f1872 0x17e006880700be 0x2062048c5510089 0x1324184839b1526)) (q (w 0x1aac36080910dce 0x114006848d101e 0x34404880700be 0x784686405f808a) (w 0x19ec2e18df88153 0x13c08b82e3035e 0x1324371843b06a2 0x1414258848d0d56))) (q (q (w 0x1b0446588bb0a2e 0x842095c045091a 0x6e43f786090f2a 0xee450b893c8283) (w 0x30618e80c0835f 0x112095c0e10255 0x4ac0908091035e 0x285c3e941af8122)) (q (w 0x24402283b91276 0x143c13942ad835e 0xe6c12f8bda84e7 0x13246e488e10ec2) (w 0x29542678e6d0a0a 0x14355848d0d82 0x11404889e1107a 0xb8e0d782ad00be)))) (q (q (q (w 0x12c426483c30601 0x384355848d0e6e 0x17c0d782ad05c6 0x9cc3e8405f8122) (w 0x48441089310302 0x244095805f0122 0x4ae1b58dda80bf 0x17a0d7c16715ad)) (q (w 0xcca02fc04513da 0x1fc3c742738462 0xb8e11a82c0855b 0xc063728dd30659) (w 0xcb21abc7030ec5 0xac1ba436b968e 0xdd636c82c9046a 0x39c077870d16ed))) (q (q (w 0xdd21dcc4b1095a 0x1b042558b770e7a 0x13c470843b0772 0x123435580050992) (w 0x11400688bb119e 0x1dda006c09100be 0x102c1e540458e8e 0x2460c4835680bf)) (q (w 0xf7a006cb390019 0x2a521abc47506fa 0xdd615889b90f06 0x27fa1dccd5907fd) (w 0xac41dc44058742 0x120e6f7820e8773 0x333a267c01d0e25 0x121c2c744e98a7e))))) (q (q (q (q (w 0x14660c283448a0f 0x167608183ef0595 0x16e42da803f0d49 0x148429480188b4b) (w 0x18ac1bd85b68b4f 0x32a453585a48b5b 0x113439184828b87 0x318c0b082b70b7a)) (q (w 0xc441b5416183c2 0xf9c22283c086d7 0x18cc2ed444d87c6 0xae0158b088907) (w 0x176e33e86890b71 0xd6a352c17b08c9 0x141448747299436 0x393c31447338a2e))) (q (q (w 0x2ec1e280d28e6f 0x11ec2c7473f8902 0x1d2623b86668e83 0x1d761d183a11b6d) (w 0x26f2241c3950905 0x1fa219dc9190676 0x118453b477381da 0x4ae1a8812a8ef3)) (q (w 0x359a3f8c71b10c9 0x21c4a747f98d62 0xe0c0e185b89003 0x20542f9889a901b) (w 0x20d615b8d0c904b 0x22aa425c795041d 0x19242ec487d9ae6 0x20bc2f988069117)))) (q (q (q (w 0x22de0b68902912f 0x1e3a465c0e11375 0x23de00c8013002e 0x222a2e1c1b90b85) (w 0x776359822d03ba 0x2cc2445c1b51299 0x36a247dc63d0c7e 0x18fc65149038d76)) (q (w 0x197e132865e9223 0x197a4a2c46b02b5 0xaa4728427184e2 0xc3450e465f8556) (w 0x8b24a6c6e70dc6 0x17e4639494f978e 0x262e3b08e68930b 0x4724c6c2a9121d))) (q (q (w 0x1924510499182fe 0x26b60ce82c0932f 0x2c9a4d7c06503f9 0xac454549b18076) (w 0x16b630285ac937b 0x23824e0c6fd1ad5 0x1a7c40649d98d4e 0x277635d8bc6901b)) (q (w 0x35f2488c5ff1221 0x1ac46b449f5800a 0x1fd635b87f4940f 0x1c62506c5f51a79) (w 0x1ab47254719800a 0x1fb637f87ec942b 0x297a50cc6a11aed 0xd444bb4a2b8d62)))))) (q (q (q (q (q (w 0x294e1a98df892ef 0x170a3aec3530eb9 0x1a4c34345c38d3e 0x58630081608d0f) (w 0x2532094c39d0251 0x179c503439d8d5a 0x4a61a98128929b 0xb82503c3690961)) (q (w 0x11a40094a5f8d26 0x3b4413447588ea 0x1dcc41b4a6b8fb2 0x1c2c00c84e48ee7) (w 0x203a272c55f0ab2 0x179440c4a7790ba 0x227253ccd0f102e 0x205a540c8150bda))) (q (q (w 0x29de42e8a770be2 0x2a2e40f85ed1161 0x2a3e344869705b5 0x776391898f03b9) (w 0x1c8e45585e51161 0x2a8641785e51061 0x2fa478c8f11139 0x1704264488b9116)) (q (w 0x17c42f288788b83 0x21dc2f588a4955f 0xe546974aaf955e 0x11e02381d6956b) (w 0x273a0ebc03d0971 0x273e19782c30612 0x8b230ec1a10c39 0x1aec3fb4abd84ce)))) (q (q (q (w 0x6ec4e347f783c2 0xd6c5614acd8b2e 0x124c58a4ac386be 0xdb448f4ad38a8e) (w 0xe3a48fc1a91aba 0xaa41614add8836 0x9ce13982c895d3 0xd6257bc3950799)) (q (w 0xe2c1c280170032 0xec01a80c295f7 0x1c94079403b871e 0x1c1e002870701e7) (w 0x1c96386811915c1 0x1f7a51dca3b0991 0x28ec3744b038126 0x4243d54a3b917e))) (q (q (w 0x200c1644b1581f6 0x2eea401c1a310aa 0x3041e44b1b8eaa 0x1a2c3468ba08793) (w 0xb241558372963b 0x2c8e22583bc86e7 0x2c9e345869905b1 0xb3a596c5591959)) (q (w 0x28fc5254b338216 0x2cf61908cb0947f 0x2d2656386750ff1 0x2cf25adc18f1009) (w 0x124c6db4b3d8c96 0x11a6234858496cb 0x15f239fc18f0e7d 0x3612289c45d0a26))))) (q (q (q (q (w 0x1aac4f44b679bbe 0x2dc627e89da93d3 0x1f4a5b9c16d0fd1 0x9dc0644b8b82da) (w 0x2e9e0b687d09743 0x13224edc53313b5 0xd2a1a9c35306aa 0x37cc59943558316)) (q (w 0x2ece0b583329667 0x1c925ddc6471031 0x2152392cae1022e 0xdce0d18aff06e6) (w 0x22ca4f4c9e90af5 0x14f44f444e389c6 0x73454d88be93d3 0x2b8629e8a2b158e))) (q (q (w 0x2f1e371825f0c71 0x1324266804f14a5 0x294e08287e2809f 0x15da5edc1050971) (w 0x2192281c5350a06 0x2196199827304f2 0x247a5f3c18b0f65 0xc5c374491f81d2)) (q (w 0x2fa607d87a08dd3 0xdfc043860907cd 0x184c4a688ac97e3 0x1d7c12e8c209827) (w 0x304e609894d1496 0xf3c1e5802306ed 0x30943b38dd0984b 0x273e07089ce985b)))) (q (q (q (w 0x172261bc0b70665 0x259a262c675098a 0x106c2d949678c12 0x17c441e4c39883e) (w 0x17c43f04c47908a 0x211c2f5883c98af 0x22c42f5887e98bb 0x20c42f5882698c7)) (q (w 0x212c18c883498e7 0x2a142a88c2e906b 0x239608488e49097 0x230a617c05705c1) (w 0x38c41574c7f8a66 0x328e33787f89937 0xef2653c533158d 0x32a62eb85d900ba))) (q (q (w 0x380a188c3110659 0x1c1a655c1e10d76 0x23d409340cf819e 0x175c4c7822c9963) (w 0x1a3c36686cf13ba 0x1bfc31e875b1bca 0x68c5ac498f863e 0x38a416b4b59914e)) (q (w 0x332e0408b12996f 0x2c92672c5ed0b91 0x143436d4b258bda 0x33ee24c84d299f3) (w 0x278a697c1811481 0x1284621417b82f6 0x2aee31f8aba9a6f 0x36ba4b5c96b095d))))))))) (q (q (q (q (q (q (q (q (w 0x8841f984770c9a 0x34f631681c49a73 0x1c1a6a0c6210db1 0x1c343bb8b770a12) (w 0x239425b4d43800a 0x104431448e58972 0x10cc33a84c89aa3 0x19f426b4d53983e)) (q (w 0x356603587bc9aaf 0x38226b3c17513c5 0x156421e4d698cfa 0x35ce1d584d29ad7) (w 0x2dba234c55b08d1 0x1a9c44c4d7786d2 0x35ce2ad8d729af3 0x1bc1ac87711545))) (q (q (w 0x35f600b80190026 0x56a6bfc6bd09b1 0x13dc2b34d9188f6 0x16da27bc4d509b2) (w 0x34ea6d1c37f0c12 0x1e3a323c647076e 0x177c0dc89bd1ae2 0x98e2f18263155e)) (q (w 0x1bf42858b230ded 0x238424184c89647 0x32345a287508907 0x1ecc04288269b4f) (w 0x142c02e84129b53 0x36de29284b69b67 0x1a646664db995f6 0x5dc5f54dcb8d0a)))) (q (q (q (w 0xbb6176830482ef 0x2d526e7c50107e1 0xae406f4dd184fa 0xd742694dd38942) (w 0x344204dd986b6 0x264c17585d09bb7 0xd2c1a4823b045a 0x1cd22e8c31f17ca)) (q (w 0xb6c1a58be5856e 0x37a60bf87bc9bcf 0x37b62498547158d 0x66c3398d410b6d) (w 0x2b0a6f7c2c90586 0x7841068d7100fe 0x94c4874ac382aa 0x158c2b0815a9be7))) (q (q (w 0x124c27081f29beb 0x17e207805e9bf3 0x31564318c5509b1 0xf2a6fec4990d7a) (w 0x1ee2701cc1f0732 0x10e44874e0982de 0x183e073860e9c27 0xf3a70cc491095d)) (q (w 0xefc26e4e1d8bd6 0x1bd437b86910c86 0x26cc2574e2b8d6a 0x38e62a185729c63) (w 0x38ee380855d0b19 0xe962e583a50b91 0x162271fc5270971 0x2732720c5570a3e))))) (q (q (q (q (w 0x1a7425e4e4589fa 0x393e35084b69c97 0x1322728c5331bb1 0x29f2729c4931cb6) (w 0x63c46c4a7d831e 0x1b3c0ee8d3a91b3 0x18f4300868f0d9a 0xc120eec6fd195a)) (q (w 0x395e17482210642 0x397e07c81070f4d 0x24fa633c10b18cd 0x146c61e4e658206) (w 0x1f403887a69cd7 0x1dc03f87a69cdf 0x39d64e682c69ce7 0x38824e6c9cd15fd))) (q (q (w 0x11f45984e77850a 0x363c5f54e7988e2 0xe8c1cd87189cf7 0x2a2c4b985cd03fa) (w 0x1aac43688b3103e 0x2d8c53143a39162 0x368c6d8887f18c6 0x7b4355886d0b36)) (q (w 0x18844c247199162 0x32f443f4b638d3a 0x2a2c4b985cd0736 0x68c4558b631162) (w 0x1aac43688b3103e 0x8d40cd86db0cde 0x363c2644b638dbe 0x1c6445586230eba)))) (q (q (q (w 0x1aac26188b31162 0x1b0c338866f0ce6 0x188411a819b0db6 0x3a40718b630dbe) (w 0x2f415e8dc701c2 0x14545a28dd7111a 0x66c3008ac28e33 0x3a40718b630e32)) (q (w 0x223405e8dc701c2 0xaf428a8dd7168a 0x164c2f48b6a8e33 0x1174288857c8bd3) (w 0x32f61db8aba96c7 0x88411c82451491 0x35966b284bc9493 0x16ca0ebc04103ad))) (q (q (w 0xa4417b4da38c56 0x1e0c15b822c8523 0x2f44e282c89b63 0x2bec6db8b30938b) (w 0x1a7424c855b0aae 0x337c5e987a09b6f 0x22340ca803d0932 0x4940b38bea832b)) (q (w 0x14cc6db80591146 0x1e843f48863190e 0x223401e80fb020a 0x39f66db88629b8f) (w 0x24ac2bb4e7f911a 0x12ec27e811f02ce 0x22346e3869d0932 0x1f32495ce7f1146)))))) (q (q (q (q (q (w 0x198426a845109de 0xf3413b8455072a 0x66c40f81ff07a2 0xd846b28ccd0976) (w 0x1a7424c84bd0b62 0x22340ca8dc710fe 0x1f2a228c92b00c2 0x11440418b8d971a)) (q (w 0x1a7424c84bd06c2 0x22340ca8dc710fe 0x24ac0308e7f1146 0x13bc2258afa88a3) (w 0x1ae4495cc0b09b2 0x12ec020845118c6 0x223434e8499097a 0x24aa0cacdc7032a))) (q (q (w 0x4a228c6b90932 0x2812495c52b0a46 0x4a502c6b9076e 0x35960eb85250a3e) (w 0x237c6e3c9391161 0x242c5378be306c2 0x66c0e482bd0d42 0x65443e88ab0932)) (q (w 0x368426b4e7f911a 0x75c25e867d09b2 0x39fc01e80410932 0x355a6d0c88d0ad6) (w 0xf46b284bd0ab6 0x33d43d04d578932 0x149428f80ff1662 0x7243508e4f097a)))) (q (q (q (w 0x7226abc4991aae 0x228c6ab80411212 0x242644681951b42 0x147c6b2c4db0f99) (w 0x242425d8ccd17c6 0x355c02081c90d42 0x223424c8da11146 0x147c64f4909832a)) (q (w 0x346a64fc4990aae 0x53c0c4832703c2 0x1e841df80df0266 0x355c1dd8dc69aaf) (w 0x90c3e6837915d6 0x112c11082230482 0x12d426c84d70396 0x66c33e86850d42))) (q (q (w 0x126402083611156 0x35945f144b5993e 0x126464f84b5199a 0x1c8c49c44b58082) (w 0x66c46f87cd9162 0x355e1b088ab0932 0xfcc1fb856709ad 0x355c5f1838f0cfa)) (q (w 0x12d60208499096a 0x1ae426c83bb17d1 0x1f3425a80410932 0x24241b088ab0336) (w 0x30220cac88d032a 0x38416444b58d42 0x1ae41dd84d88f9b 0x66c3e6890a9213))))) (q (q (q (q (w 0x1a8405e88368f9b 0x1f3425c84bd09fa 0x22340ca84990336 0x1d062928740832b) (w 0x4d25f4c2330665 0x12d2604c14f09ea 0x363c2bd44b5893a 0x15dc21984649aaf)) (q (w 0xbb46a44d658afa 0x2b941d084c89a93 0x10542848753121e 0x1b6436d88b10466) (w 0xa9c33986790152 0x2a6355886d1166 0x6dc6338d490f41 0xb0441b82b10362))) (q (q (w 0x66c48c8b890152 0x94c18481370652 0x22644468333065e 0x1e43d040a9832a) (w 0x337c4f8886b1233 0x63404280ca9a93 0xccc13b82850f96 0x207c2408d490df2)) (q (w 0x14ec2068b549a93 0x1b0c36f8d610afa 0x145419986db050a 0x22cc1e18d491146) (w 0x243a6a4c81f10da 0x140c6b08b450866 0x368628a857d0a26 0x119c218843303e5)))) (q (q (q (w 0x1be45874dc7881a 0x18a41cb859b079e 0x1be63aa8799121e 0x70c0df80611861) (w 0x306420888ab07a2 0x1e046e386f9080e 0x19bc3618837178a 0x2f44d98b450dbe)) (q (w 0x66c43688b30db6 0x9fc13c82770bee 0x1be640f82850f96 0xf324d8c2431361) (w 0x32c03081fb0252 0x142425c83611362 0x121c37c84fd0a3a 0x1f346d088a3031a))) (q (q (w 0xa1413c827f0f96 0x21fc2fb833304ee 0x4dc054881f1a92 0x22640cd886d1166) (w 0x722054c88d032a 0x72657984bb0d3a 0x73437cca9b065d 0x21443f85f703f6)) (q (w 0x20c40f80610336 0x21fc66f89189363 0xa140ff85f710fa 0x35a248cc061103e) (w 0x20dc4e2832f0612 0x355a42fc49d10be 0x217c3d049c588c2 0x2464043820300ee))))))) (q (q (q (q (q (q (w 0x66c01989b10f96 0x271449f88a290bf 0x41465f49b1820a 0x65442f89b110fe) (w 0x26c605487e9111a 0x4144d889910f95 0x223405487e910be 0x26c6082811e9323)) (q (w 0x5fc4e2ce770f95 0x217c4c8881f1362 0x2a644680a90fd2 0x75c29381731145) (w 0x26460b389b090bf 0x3d420884170059 0x10bc39587610e26 0x2cc45e286c30452))) (q (q (w 0x2f436f86db1366 0x13f42958523168a 0x7fc09b886d1166 0x22340ca88990d56) (w 0x33424e81c90336 0x1c443f87a10bee 0x18448c87cb010a 0x66c082885f1322)) (q (w 0xb640f80a9111a 0xb4066c16b0fd1 0x2644066402d8152 0x52c4eb814e819b) (w 0x20c0b787ca81eb 0x2234054802d019a 0x41438c87e8805b 0x22340ca88991216)))) (q (q (q (w 0x1fa2054c8a30242 0x2a40b381811cf6 0xb442681951146 0x2a43e68cc88153) (w 0x197a016c02d109a 0x21fc4548a8b0736 0x29f467b8a270d76 0x1c6c0d082a70cee)) (q (w 0x21b445982c90586 0x1e840c786ab103e 0x2234070890b01f6 0x2712054c18f0242) (w 0x207a066c81f031a 0x334090414b9cee 0x2152066c0a9109a 0x22ac43e89cd1486))) (q (q (w 0xc2435d8ba4832b 0xaac13c832d0746 0x68415386770552 0xb0c021814b0fe2) (w 0x3ec38d87a10592 0x213406680e11216 0x223443688b30152 0x23ac45540a9903e)) (q (w 0x207c070890b1cfa 0x3360548899111a 0x2bea0a5c195103d 0x52c6db8e4b19aa) (w 0x36f20cac499193e 0x52c0ca87a11b6e 0x2cc42ad88628297 0x52c41b86a1199a))))) (q (q (q (q (w 0x22640668c9f0932 0x341a054c88d0152 0xa8410540cd8aae 0x6561d88aa28297) (w 0x12ea0e4c5230975 0x12545b243a3820a 0x105e2d5867b034a 0xd6a32fc1051c7d)) (q (w 0x334201ec03d01b6 0x1bf45b6471382de 0x14345da857c8e33 0x1d2631787488e57) (w 0xe421685250ae9 0x16ec2d986070ca2 0x1644315869d03e6 0x25343fc882f0cea))) (q (q (w 0x181c33341f38c66 0x234c41745758c56 0x18cc231857515be 0x11ec33385e30cc6) (w 0x7ca231c8310d62 0x209c56f860d15f6 0x18f441883f707e6 0x7ce2f1800d1052)) (q (w 0x118c0f9818f1201 0x178c00688290a4a 0x11ec331863d0cce 0x4fc60b84048b23) (w 0x164c3e88ce504aa 0x20bc04580e1028a 0x181421684b902ce 0x208429283791202)))) (q (q (q (w 0x1644414880703e6 0x208c358800d08c6 0x178c31984071066 0x198c31e88310cce) (w 0xff4297408b88f6 0x2f043bb414587e6 0xeac00941f38a2a 0x10740ad44058ee2)) (q (w 0x12ea231c4ef088e 0x129c27e851511ea 0x19461c28cd28b23 0x27a3b8c51f02b5) (w 0x141a04fc3f70a52 0x11bc6c84507831a 0x16242c785570f9b 0x1ecc0358e1c8fe3))) (q (q (w 0x1204243882715be 0x276242fc83108aa 0x23ae32e8633145e 0x18844c384fd0b1d) (w 0x201c0c7885f11d6 0x23ae3108e2e90bf 0x217e42f82a10cce 0x209c56f8d2d1c39)) (q (w 0x20c442f84550902 0x24662a888e090bf 0x217e381818f10bd 0x1fc20acc15914a9) (w 0xca4360893112be 0x20ac3f8c7030ad6 0xeec643499190be 0x275e680858c938b)))))) (q (q (q (q (q (w 0x56c32287491325 0x1b3439a87fb0cca 0x2f941a346cf8d9e 0x73e0c081ce9487) (w 0xa4630182910db9 0x1aac4ec8a5d0991 0x8ac41646038aa2 0x2402115c5330a7a)) (q (w 0x1f4236ec18f12be 0x14344338763116e 0x1b0411586dd105a 0xca435d898f106e) (w 0x20c42fb88270bc6 0x38ea115c00d0bda 0x1b76194882d1262 0x219e333863d0c19))) (q (q (w 0xd5428689550aed 0x1cd4299882d039e 0x1a4c15b86f51422 0x20dc35a831f05b6) (w 0x3112115c22b1056 0x33c43e848b788ee 0xaee15d80de94bb 0x654504837902b5)) (q (w 0x1dc253ec499140a 0x1a742218d1111ce 0x1dc624c8a7d1542 0x239e34e8db902b5) (w 0x2bd435c8a05019a 0x1dc624c877118e6 0x36c26b84f90d35 0x12ec22884bc81b7)))) (q (q (q (w 0x1ae434e849901b6 0x1ae465e40db8b2e 0x2bec315827a88a3 0x1fcc06d845102b6) (w 0x165c4038dcd159a 0x178c4138c730bee 0x118c1ee44f98d3a 0x1f42502cb570762)) (q (w 0x1ecc0ad85231b12 0x13f422a848508ee 0x201c5f884431a22 0x110c50288310bda) (w 0x110e2f184f906fe 0x1eca27cc08717c1 0x13e422a84851a9a 0x2a8444b8b570a66))) (q (q (w 0x20b2221c44315ea 0x36a221c4430ee2 0x37d446640db8022 0x1dc66c587b289f3) (w 0x20a2502c48118e5 0xe3a53ec82b001a 0x6ec4b34a9b8d3a 0x12146c487b292cf)) (q (w 0x17dc57e8806959b 0x2bce4138c7315ea 0x1b2e55086cb112d 0x13f44c784e91041) (w 0x2bf635b882d0bc6 0x17b440380871115 0x20ac3658afd1062 0x178c2318af31b76))))) (q (q (q (q (w 0x38f46dd882a8d97 0x13f422a86cb106e 0x14b4278882d08c6 0x36cc1de452d883a) (w 0x31cc57a86cb8a16 0x2bce240852c9117 0x201c0ee88cf106d 0x13f457988270bee)) (q (w 0x7762968a0508c6 0x774296c51f0f99 0x56c2248bfa95e7 0x209c2fb8807083a) (w 0x20da57acaf518e6 0x2bd41fe888b1c7a 0x2bcc41684fd08aa 0x2bd60ee84431056))) (q (q (w 0x20b427e84551599 0x148c3e88af515e6 0x107457a894503ba 0x148e632882c83bb) (w 0x12043d98dfb1059 0x12ca4a2c455090a 0x73a566c0e106c6 0xa942a288370dfe)) (q (w 0x2bcc0b9882095e7 0x11542be8573174e 0x5c43d94af389fa 0x13f422a857d15e6) (w 0x1f342788dba95e7 0x118e579882d08c6 0x148a278c8c51181 0x20a427e84550a5a)))) (q (q (q (w 0x774231882b001a 0x112422284f083bb 0x118e316827a8893 0x1f42291c7671849) (w 0x2a6c25d452d97b6 0x2c342da48c18972 0x2bd6014897695e7 0x137257ec4ad095e)) (q (w 0xec426a4b0d8d32 0x2d5e0408c52961f 0x26fa5b2c3f31a55 0x17e422849bf86c6) (w 0x1b9e5e386e688a3 0x115c371843b0795 0x1241d445418a82 0x27825b6c3cb07a2))) (q (q (w 0x7742c449e191ea 0x1ad437541dd8b1a 0xb5c54b88368dd7 0x2e9e35e8cfc974b) (w 0x2bf6246853515f9 0x277c06f84fb0809 0x19f425c837909b2 0x277e24c84bb0d0a)) (q (w 0x2f06413849917a5 0x39c255fc109157d 0x383c4104bc78212 0x136462189a10e3e) (w 0x3ec5f184b90cfa 0x56c2928bc70fe6 0x14cc2ad855711ce 0x321a38fc49910c6)))))))) (q (q (q (q (q (q (q (w 0x20da38fc71f00b2 0x1c7e24c871f1532 0x1f5a4d0c4611bf5 0x20446f87f30572) (w 0x12644138bc1010e 0x1b1c667882097c3 0xedc29984ef0ace 0x37f443182b91416)) (q (w 0x2f841e1856b09fa 0xd8457b84d897cb 0x2f9425d84b90cfa 0x18424c87f301f6) (w 0x353a57bcbe10886 0x1c46ca87b30a66 0x5c44924be597c2 0x2afc3d9867d08c2))) (q (q (w 0x2f845f28af700fa 0x1494202407d8932 0x3ec4ef8c9f1416 0x1e404087f3124b) (w 0x1f603e882d0e3e 0x20840c587711261 0x1dc629c890e8e3f 0x1d7c36185010db5)) (q (w 0x20cc411863b0f3a 0x101c08f816716d6 0x2b2447a49df8d52 0x234c514825d13be) (w 0x110c03e86a90b26 0x20b425386e109f2 0xe5446685331532 0x110e24c86b509b2)))) (q (q (q (w 0x1ecc4cd8ac90fa1 0xec41dd88271a9e 0x136403e84431062 0x14cc54c882d0d6a) (w 0x23d2221c499119a 0x2bec25e84b716e2 0x129c221882f0d3a 0x2a6441686b5198e)) (q (w 0x126446685610a66 0x2336082893e8887 0x23d41ad871f1781 0xd0409181250212) (w 0x1af426c807d094e 0x384441b407d8932 0x110c431807d127f 0x110e292815a80fb))) (q (q (w 0x1d024efc1cd1451 0xbdc1a24abf8e06 0x2dc637f8b7495ef 0x2dbc60b8be9121d) (w 0x61c2c34b758d52 0x110e28f84429783 0x60c0088101013d 0x297e52f86fa813f)) (q (w 0x10c46a94be18d6e 0xba411d8abc97cb 0x13641ec8c40957b 0x35d465f43d9998e) (w 0x7842de82e097e3 0x35e25fdc6bb0c02 0x16fc6094c198d56 0x132433a82ae9827))))) (q (q (q (q (w 0x112c5f742af8996 0xc2c3884bef877a 0xed43a64c31861e 0x128c2794c418d76) (w 0xac417482ce8947 0x13ce34f80dd1526 0x13cc34d82f31525 0x1a7c15885970d76)) (q (w 0x79c635822c89e7 0x381c279869f0b2e 0x92416944f38d76 0x311634f81bf0b6a) (w 0xb4c11684a5153d 0xef42d2862d07fa 0x3c0e1880d0b6a 0x17dc43f44a58d3e))) (q (q (w 0x12941ad4a9f903e 0x17642eb8a2103d2 0x13cc15885970d76 0xd62629c63d094b) (w 0x16e401f85a51882 0xac42cb81bf188a 0x288a01fc4f30d3e 0x165c35d81e91436)) (q (w 0x1abc48c45a58562 0x13cc2d287a70f42 0x26f462984a50c66 0x169634f8c6a894b) (w 0x126c57d8da3002d 0xef417082f30d36 0x8b434f82b10baa 0x12942cb89dd0b4a)))) (q (q (q (w 0xd62179c63f0d76 0xb21dec5b9138e 0xd7431e84a70ef6 0x17740f483bd0386) (w 0x165c34f84f305e6 0xef2179c6bb094a 0x175c0f4835b0386 0x13cc34f85970bb2)) (q (w 0xf722eac6bb094a 0xdfc1ad85b30c9e 0x17541798c41101a 0x13cc34f8597094a) (w 0xef45c38a6e85e7 0x1a7c2cb82f309e6 0x1aec1dd874c877b 0xe2431f801287bb))) (q (q (w 0x394437144a586b2 0x1a6c47d86bf0d4e 0x16e40e183f506ba 0xfc1168969094a) (w 0x17742eb81e70c66 0x13cc34f82b10d76 0x165c17983dd077a 0x4c4b4894e894b)) (q (w 0xd6c0e185b90712 0x1a7c15886bb007e 0x165c1ee83bd09e6 0x17e417984a5076e) (w 0x3041ff89a4807f 0x186c54a41c38d3e 0xb82179c2b11372 0x1f021dec5e10dde)))))) (q (q (q (q (q (w 0xe421644a582de 0x10fc270896c8073 0xcb448686e504ae 0x1b6420a8b390d4e) (w 0xfea279c8cf0d82 0x2ba2eac0fb0212 0x185a2f0c51f0a4a 0xdfc2314617856e)) (q (w 0x17fc1f144638d3a 0x349a31fc35b06b2 0x1034487464f86f2 0xccc19786df04a6) (w 0x235a3a6cc8d168a 0x233c36c8301082a 0x1b6c27086c10d4e 0x23cc52a843f0d82))) (q (q (w 0x28a400588d28603 0x61c650400b8d52 0x99c4c9477b8aba 0x366a133c719195a) (w 0x36642bb857b0a02 0x235e4f6882a901b 0x23ee19682330db1 0x17c4c3840d032d)) (q (w 0x31dc12f88e0832f 0x24663808b3c921b 0x320a39fc7030e7d 0x63c71d494f8d3a) (w 0x26963668d6a92d3 0x22da4e3c5f91575 0x158c22448b78c0a 0x70e18e81c28893)))) (q (q (q (w 0x2cca4eecce716cd 0x19ac2624a238d42 0x19ae2f88c3e898b 0x13c24c7c6b7131d) (w 0x184c58d44f18ac6 0x2c6e3588be49577 0x23921a9c3530e49 0x36cc59147258d3a)) (q (w 0x86e10d8dd091cb 0x3692591ccc71c3d 0x2d046d3421b8436 0x1d365a0874c9667) (w 0x32c06182690161 0x98e131882684d3 0x177c0dc8d7106b5 0x66259ec0bb137a))) (q (q (w 0x32ac18c80c10f2a 0x70c391419983c2 0xc662f18199063e 0x37ba5b3c4810e31) (w 0x2f9600685e31cc2 0x1b7c05e86211a25 0x3d261fc3610956 0x178c56140a38146)) (q (w 0x216431f4ac3801a 0x2b0c0dd8155010e 0x18ac01c85ac9587 0x1c0c0c78c8e8073) (w 0x12bc5a08af4988b 0x1aec3014af5895a 0x165c00685e3091a 0x176c69e827a9683))))) (q (q (q (q (w 0x138c02745db8cfa 0xd6c2854c538aa2 0x2cc400c80170026 0x1dce3b984ae98d7) (w 0x14a43b9863d1c2d 0xdec315803909fa 0xfc35d891118d6 0x120400685e3091a)) (q (w 0xe65a08ac30b2e 0x1dce37e86cd1659 0x27c43d082b90261 0x178c6208be501c2) (w 0x1dcc41b8597001a 0x4c601f8b410072 0x4c4561cdd70fd1 0xe43b9803f106e))) (q (q (w 0x13bc48040399682 0x4c6381818f188a 0x2cb6736840315e9 0x1f125a0c1830f9d) (w 0x2f962f68b071cee 0xcc40b38e010b15 0x211c2f688089883 0x16dc1b08c411907)) (q (w 0x321413b82970472 0x1bd4184892f0c5a 0x1adc4d286cd0ab2 0x310624085e30dfa) (w 0x2cf405d8bf10781 0xff42f184a70986 0x2aaa59ec00d0072 0x320a555cb3d0306)))) (q (q (q (w 0x146c3e7809113da 0x1b04736840315ea 0xf0c2f68aab1516 0x123462084df0b36) (w 0x2aae00680390d56 0x1b04736840318a5 0x310455588b1167b 0xf0c246800d0d56)) (q (w 0x16da555c4df0072 0x23ac0dc8cb91196 0x17062e088e09197 0x31063558bf18aa2) (w 0x25c23ffc92f0ffd 0x1324256839506c2 0x3114480853309fa 0x314e2468703031e))) (q (q (w 0x12b405784fd15e1 0x25c4545836106f6 0x13242e083950176 0x17b45558039091a) (w 0x1fa2641c6ab001a 0x161c37e81830aa2 0x120427e851b0b0a 0x7c457a4c878a66)) (q (w 0x32ec03c83c1085e 0x321c256836112e2 0x123426186191906 0xe42cd83c30bc6) (w 0x38465f4af5801a 0x320e06983611236 0x1bf454586c11659 0x342998c8717ca))))))) (q (q (q (w 0x2bd46418819091a 0xf0c2cd86190072 0x10bc0274b2d8d56 0xdec256806f0a2e) (w 0x13241ca897106c2 0x12343558619165a 0x2bd44568aab0786 0x314c4234aab8072)) (q (w 0x1aac01c8af51556 0xe46418a788073 0x186459e4aab801a 0x16fc1e1848d15eb) (w 0x2cb637086ab1556 0x109c1ca8c3b0b09 0x1bf4204865d1986 0x320c596887d0c7a))) (q (q (w 0x178c24684a70d56 0x2aac01c8481001a 0x264c13285d88073 0x2e42132c6b30d1e) (w 0x11ec47b8c6b0be2 0x18f43b9823f08de 0x2aae37e86e10bc6 0x11ec1c680350421)) (w 0x18b413581b50cce 0x2aac62c8aaf052e 0x135c6fd0bc6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,1148544913942175945),(5,110621361542676137166618694),(6,6980034645),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,382835107867820037),(22,139649050722388),(28,123708547719253),(29,564563529583925776382690467982),(30,896314743211597958),(31,15504023733),(34,10884056434532395089986),(35,1324114368627269641),(37,884787),(38,7248453661),(39,19608263125813677294180403933310713928),(45,14429716615),(47,468425493705203782),(54,6161744002556537618502),(55,1035947774888738918),(62,118211795648564),(69,5192928279289788487903876957790260),(71,32644391690834856225513489),(72,15101075613),(73,8523358237),(79,123708816728197),(81,4462617919213926877172548737597584),(84,9371959391728446718036),(87,981897982156013608),(93,123708548628649),(94,6174449700),(95,17114169513),(96,12953575596),(102,135255031505111),(103,3099179117818564100100),(104,76774168810667520975085650),(105,123708548612265),(108,869298644079419559),(109,8523427206779434082451),(114,125906699329705),(117,9371648620262064889941),(121,14315051718961883398148),(122,544751652366511396798814388364),(134,490947890895167541),(148,262470492369517729969126883367),(149,262470492295739760873408970758),(152,123709756612801),(156,702630815397740572),(158,64878367359026),(160,8449514115399096279176),(162,123160135065756),(165,1044941227764793508),(170,15503532179),(172,69823149383703),(173,981897982156111924),(175,6375874583),(176,127007955943593),(180,1212449),(187,53332622417937),(189,53330676359185),(190,117571947095157762127659074),(201,1098994319703179412),(202,1040455223410761924),(203,572014332448677958),(204,1044962120096456873),(207,135802303979668),(213,722988418740655753939327975428),(214,10773348923201055662084),(215,10805567553),(225,125907034955957),(228,9002997513400737833108),(231,1153061705292841117),(234,32038674249289998237229062),(235,120960574595205),(238,9445746397713320378420),(248,6174646341),(249,119687567288483964630089757),(258,1008923427472842921),(265,1148545463832297670),(267,1148515765876817952),(268,140754602934444),(269,17614096561584327188257083269163991089),(270,1148541614937571488),(271,1769972931565568044),(274,414377899861377029),(275,105565801316527),(276,35667148993257142550298631),(277,77378373709265926932037673),(278,12483674284),(283,531472590289051655),(287,1153052362061512877),(298,35737148137504),(301,8523210791),(304,7121168344774156394517),(305,900812841253666868),(306,77078282337941882249027756),(307,5192928278081084119313216737632428),(308,62871743399174749788635270),(309,9408852904069685420137),(311,1153061705090981983),(312,1153051262549614759),(313,292763115857379348),(317,1099008066954502340),(328,1153027618217631889),(342,7379458818094390100040),(343,727944410248868922977430323240),(349,945858736420978835),(357,103366241058964),(358,135802303979684),(362,16510337205),(363,1556646),(367,69826907979838),(369,59926940893229),(370,1315893708569132548068715563213403113769811972),(374,864795043847962779),(377,1108019661638115476),(379,106115557081245),(384,4685950432362250117182),(392,69823350833199),(396,7121303499497859432553),(397,140200686117036),(405,9408947493956987920574),(413,1157552660536434823),(416,14295392392),(423,80273342496835),(425,14647246270964299276292),(426,1153027620231053457),(427,8301958181607116439685),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(437,572024230804725807),(439,617050326775963686),(441,257522056647699684106539704326),(442,1144049561658368148),(443,11953940565911115702276),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(462,2576168108166656024956687278940204),(465,1098999269653364893),(466,6612357717889013334045957464637512),(467,8254824484),(468,12027736550504854511622),(471,7674777890300112208007),(476,1107991623890280617),(478,631423777496863938071231873190),(479,1035941177416278150),(480,1035945575865442438),(482,9445746390018014355616),(484,15503728812),(489,905332389907071057),(492,9076847549436544041097),(493,468412297619251205),(494,1044962122311327879),(496,628933389016735290321900470288),(502,1153061709118496958),(503,103915996954781),(504,15053020595190753755202),(506,112709740839044),(508,8412706195644597207197),(509,113809252466820),(511,106115557138606),(512,120406322233476),(513,572022029701234767),(514,981902929958609095),(516,9445804950009255952588),(521,140203236565158),(523,91302018030893905061950196819489469876257242032185350),(524,77380661339775981498007756),(542,1153061709118423233),(544,38387453479846891496267846),(545,8302030245798761365556),(548,1153061706769506511),(550,70126184003803232857030790),(552,127008962699471),(561,1040457422299799725),(564,9445746396616157946057),(570,1013429776953188485),(577,574473999819390246889775095890),(587,1751951388109856789),(593,74357940935342691024519315),(594,1008885487811174433),(602,117111143178387),(604,120960574849172),(608,1130537661654278292),(610,4058752127208572772435),(611,9445881514501724569791),(613,51682885550102),(615,1824030971037630470),(616,1031430429688086685),(618,14899929286),(621,123709488226505),(625,139645896450142),(626,9408852910117267865652),(627,941309501624582152),(628,53332488675393),(629,3837314620635906121735),(632,9445881514500583710918),(633,572013232198787134),(635,9372053998112517767366),(636,9408807866974168580148),(639,123705862881296),(641,436899197472735261),(643,140752589652113),(645,140203236565190),(649,436891499951816733),(652,7121298999746992775313),(657,982955826953629079724622422086),(662,8117526766917052170268),(672,314473646569884865102522949700),(676,140199880630407),(698,9445764404416926318761),(712,9002970490146122342452),(714,99515802632276),(716,15436906723),(718,99517480599709),(720,2474746158441767312161170423955500),(722,1044961022799421613),(723,1013431426018943123),(726,125907840344228),(731,1062977070777794724),(734,1071984270166614182),(736,38387748677300463782781010),(737,70126147101307335890870441),(738,4362469423),(744,9445881511752878268576),(745,11141111895),(746,117111881113734),(749,611612505627942698425001508996),(751,125906229469331),(752,8302030245798761267240),(756,35667112162827638801768480),(769,74357498236005662736441426),(775,14647097636781151133702),(778,140750441848992),(779,105015374389413),(780,745557),(781,17114218668),(782,727940178934488086356751859717),(783,8302030241949530955840),(788,1639370194458083372),(792,130307430383788),(796,1648378493358686254),(797,1648386740299874350),(799,8523301065852391047300),(803,9408884439714182652111),(806,1144045712428351662),(807,1044952225297277064),(808,1031448024021835924),(812,14295769245),(815,123709353918621),(821,454910296508121096),(822,69825297104947),(835,137997233078366),(850,831925025839625061987854589985),(867,17114341554),(868,69826907979835),(869,9408879935014238273736),(871,5192928283823518579398113192476724),(872,53332622876701),(873,139654822838458),(878,77076954037239142440239156),(883,110621398517237324282839118),(884,69826371108911),(885,1148539965200146604),(891,1153061708313116862),(892,11140603936),(899,3099179116718851145732),(900,436900846605959197),(901,1148541615004549255),(902,1787965337157812228),(903,1153027620096827559),(904,1751958533056086060),(905,35738288988177),(906,1842008532686258180),(907,945855437886095507),(908,9408884439714115485872),(909,29140078370836),(910,1008892638194090080),(911,6641552986211915038749),(912,1148553160883183793),(913,1144040764491153513),(914,70126147137343280272277672),(915,3252501),(916,1107994921686679684),(917,53332018831392),(918,123705863176220),(919,959366238379032733),(920,3318043),(921,262471398990104467996261335084),(922,12953534641),(923,32947139744644019507281964),(924,140200686035104),(925,3219749),(926,3252517),(927,123708548587689),(928,1153045213960839328),(929,3350821),(931,3252519),(932,9445777913566272553133),(933,3350823),(934,27808614629904193937743904),(935,14352044320389790793794),(936,1783483730447679532),(937,1819512527466643500),(938,1842030525603495980),(941,140203236270257),(942,262474421489161483201370275844),(943,14499618272979467206722),(944,14942340130748496445506),(945,140750441676957),(947,3252549),(948,3318085),(951,3252551),(952,2150175607069564678944540112306220),(953,140203236532443),(954,1031448024156020871),(955,14610298737421724516418),(956,3837359656632179826705),(957,9408852908468738433169),(960,3318097),(961,135252883685548),(962,69825498677277),(964,80273342496875),(965,756685010740740136),(966,1026900988382969956),(967,900800198816596040),(969,954843394345042004),(970,106115355779241),(973,864771401797632064),(976,1143994578694602878),(979,963850593599782998),(980,1035908187637710950),(981,1008886589873487968),(983,69826371133527),(987,125906229428372),(988,657604719426961424),(996,436884902143926289),(998,1013429776953016372),(1002,959377234502000809),(1003,1035946125889519784),(1011,1008898681883779112),(1013,959377233696587923),(1014,140200685936800),(1015,1031430430090764457),(1016,8302003213204135600180),(1017,810728206269186100),(1018,1148555359906676908),(1019,70126220951341722898866310),(1020,4058752127208774099017),(1021,9445881511201511907504),(1022,69825498619933),(1023,1148553157460459686),(1024,8560194579841353621673),(1025,8117526716334215700521),(1026,1153045214430617760),(1030,2150175606767148711559750597574688),(1038,869294245563105428),(1042,1026943871617933408),(1050,8560329687829369372808),(1053,1031441425809973298),(1061,572013783363952705),(1064,468429891147571236),(1066,468429891147571241),(1068,127008694149255),(1070,125357748199465),(1071,574473699764948415592690016308),(1072,262463237560086321246666539012),(1073,14899929301),(1074,262463238002839702564625350662),(1075,5192928280196888784582656652607656),(1076,1031441426616492168),(1077,1031448024021803144),(1079,1026915284316102793),(1086,1144039660952993897),(1093,77076917134747644057165876),(1099,1026919682362122292),(1104,4538430527368699109414),(1108,97867675975782),(1111,14905446628855839531040),(1114,4021858607171692167176),(1115,1153047412447191216),(1116,463924093772251215),(1117,51682885672982),(1118,6778691661),(1119,69825297276990),(1120,66498779337648090234650756),(1121,463922444504735766),(1122,1153061708313116883),(1123,66498963579883003948712076),(1124,51682885394454),(1125,70126146961678700917727314),(1126,123709353599112),(1127,1040476),(1128,959382182841196677),(1129,4353927054535982620742),(1130,120960574963893),(1131,963869284827144244),(1132,1148541614937571521),(1133,3837377677628094578708),(1134,73753182891143743537709225),(1135,127008023134409),(1136,69826908110942),(1137,968384434159108228),(1138,631421359645238220712350122174),(1139,567044548113797287115417354292),(1140,69826908110910),(1141,1941631),(1142,122060220735623),(1143,1148541614467653767),(1144,1035953273654026336),(1145,8523726910),(1146,81919253839900),(1147,981897982156275784),(1148,106115020071048),(1149,67074571878445),(1150,990909029768831124),(1151,1153027620096778400),(1152,1153045214430568608),(1153,130857454854310),(1154,756686656652083240),(1155,900801844728102964),(1156,127008023134343),(1157,1143996227424780340),(1158,572022030171037743),(1159,262470492037476332793191841836),(1160,1108012517094449353),(1161,16510238783),(1162,120960709206197),(1163,17114316978),(1164,1148541613930717359),(1165,47834460618772),(1166,53332018634781),(1167,3837377671029682577413),(1168,134153036538004),(1169,8560257636834548449415),(1170,1013428127954182291),(1171,16846340286),(1172,9372053998112517800091),(1173,995412629462950021),(1174,12953444521),(1175,17114325164),(1176,810736450055700532),(1177,954851638131720256),(1178,963858837386477632),(1179,1044941227764777096),(1180,468430992873914404),(1181,88521222914112),(1182,106113677393948),(1183,1144036912978731060),(1184,4353900032388126728239),(1185,1728678),(1186,941362835119374388),(1187,46733808001044),(1188,1144045712428294318),(1189,123708011618464),(1190,495452590638293065),(1191,1031445275242807497),(1192,1153027620230996128),(1193,14429864102),(1194,85771571437601),(1195,8188076061),(1196,959379434061930644),(1197,110511657222289),(1198,13490192529),(1199,1810554),(1200,1114133),(1201,87971467427973),(1202,7822068051783042080809),(1203,8449626716386238996613),(1204,1148541614467711169),(1205,50583239565332),(1206,274854729019115366590001463342),(1207,69823350833184),(1208,1031448023216472260),(1209,2150190453584585897409895756611588),(1210,9002970490152766119957),(1211,262473514794756239832910438404),(1212,554002134774620196),(1213,572010484829143110),(1214,468429892288651341),(1215,9224471042172615540923),(1216,9076897086833690337467),(1217,3837377660034230853670),(1218,1099008066954502308),(1219,8523710556),(1220,436895898602479645),(1221,2576128490155799620174094575067180),(1222,2150158270771006118239079124811820),(1223,140203303690433),(1224,70126184053338429637779508),(1225,140204578291884),(1226,11878801440),(1227,1148545463832322223),(1228,15905800284),(1229,896302647241408646),(1230,8412616116498780954676),(1231,67076383940677),(1232,53332488560657),(1233,134153036538020),(1234,1153061707440677057),(1235,8254824468),(1236,6174449684),(1237,59380608049220),(1238,29140413947945),(1239,3837251556495415623687),(1240,117108727062664),(1241,753747),(1242,6174711876),(1243,382843355278901268),(1244,1098977826827509908),(1245,108307600261140),(1246,15369412741),(1247,436895898602676297),(1248,140202833797265),(1249,122602056810528),(1250,127008023158919),(1251,1108012517295775942),(1252,3726571094801937383432),(1253,62870636653085369849487502),(1254,55531511652393),(1255,1107967426311921696),(1256,7674624745369370738828),(1257,9224480056518695886995),(1258,468400752277233669),(1259,77380661308245834894655648),(1260,8523726942),(1261,122602056810525),(1262,990909029500231848),(1263,91816133959750),(1264,7416352313934833156124),(1265,35736879628305),(1266,554007631661555782),(1267,73751559406503730701631636),(1268,572010484829118496),(1269,1098996520874180756),(1270,8523538497),(1271,8187977757),(1272,125909182521477),(1273,47834460299284),(1274,1918587496001439842308),(1275,1148544912331448513),(1276,13825794191),(1277,4058752127208035762198),(1278,46734747344916),(1279,262466865186185465618499870747),(1280,139650863194285),(1281,66497856833787026402869393),(1282,8486515698733597663284),(1283,454910297112125460),(1284,1040455223679312073),(1285,14430027923),(1286,3800484189480675614761),(1287,9445795942258902958247),(1288,1148555359034204353),(1289,1013427027099844741),(1290,572024229798355023),(1291,8523522077),(1292,8117526774614909689990),(1293,135253286338695),(1294,314470321470415540720478142508),(1295,4353900032387120152614),(1296,1071984270167023791),(1297,117111143235765),(1298,126457998540934),(1299,11208491143),(1300,56631627399206),(1301,3837386689776091471910),(1302,67076988043309),(1303,1153045213624926303),(1304,1153045214564835488),(1305,1153045214095073440),(1306,1153045213423599773),(1307,9445746396066401747101),(1308,110511657296005),(1309,4990044759106894469259077324824638),(1310,105011884245086),(1311,9076599781630398881865),(1312,1310853),(1313,1153027620231151795),(1314,140750441906336),(1315,127006345150639),(1316,9445877007603427811493),(1317,463926292795432998),(1318,8818075149170713051206),(1319,35667149065317487514796054),(1320,1810559),(1321,1035945022283628572),(1322,8523595838),(1323,8523538494),(1324,140200686010534),(1325,103366240837765),(1326,6641530463814926336017),(1327,9408947493956987895974),(1328,126457259827241),(1329,463918595878494230),(1330,1035944471051419677),(1331,117112082825397),(1332,14966317118),(1333,7379508363184359145493),(1334,124806717800596),(1335,118211795779765),(1336,15503630511),(1337,140202833797318),(1338,1040457422433992870),(1339,125357748715625),(1340,126459139391593),(1341,17114243244),(1342,963886880570277940),(1343,15503605895),(1344,1035951070872674400),(1345,35667370430758768689618982),(1346,69827176357953),(1347,1144019871287713966),(1348,864795044049420444),(1349,1144040760464621673),(1350,9445881521099733713007),(1351,1859774),(1352,16510263471),(1353,15503704245),(1354,9372054009106090336404),(1355,12818833502),(1356,140202833797330),(1357,9039863975001919627396),(1358,9408965512753543889007),(1359,1144024267790205033),(1360,1035953270701236276),(1361,1040455222471213252),(1362,8301827554674377588872),(1363,9003020013801051045984),(1364,69826907922494),(1366,17114341557),(1367,126459139653737),(1368,959382182505652351),(1369,1040455222471213192),(1370,896281203543040082),(1371,103915929854108),(1372,9445881518900173586611),(1373,4095636594410358423596),(1374,12819341489),(1375,1013427027905618080),(1376,135803981529221),(1377,1144000075715485749),(1378,9445881518899099844780),(1379,463922444504809545),(1380,6510329885),(1381,9445804950009323200717),(1382,671086927717965897),(1383,9408969986663605567636),(1384,1031423831812767891),(1385,572007736318550042),(1386,1098995421160833093),(1387,8523358240),(1388,1114145),(1389,959359089606967336),(1390,1026935627428962436),(1391,8486403092793753395252),(1392,4685941425714831745097),(1393,454905898461274129),(1394,14942340133497879494722),(1395,9371972920119111884869),(1396,3959857172),(1397,1144039663100477545),(1398,1026937276695650388),(1399,116009819324548),(1400,140202833838287),(1401,4949492321115697447272464794386473),(1402,628911927705636960516958732360),(1403,7121298993149788815517),(1404,1148544910586355878),(1405,1031444175731146949),(1406,17614299425299583487190228511790563400),(1407,55528894382121),(1408,332152148205239737023341769194789487059014),(1409,1008892086961569857),(1410,17114243238),(1411,140752589668497),(1412,46733808017428),(1413,752158315597078564),(1414,1108007568553853107),(1415,127008492937417),(1416,69825498677280),(1417,14295302277),(1418,1008923424519667808),(1419,53332421550112),(1420,1103499020117516429),(1421,468430991934496847),(1422,9113718510239037694120),(1423,53332421550148),(1424,572010485097603104),(1425,74357424376962982666829972),(1426,495452590436827177),(1427,14161526950),(1428,1148536116574019785),(1429,990909030104211589),(1431,140752589430972),(1432,1144034165945630846),(1433,1783476034336047136),(1434,69826908004411),(1435,53332018855968),(1436,107),(1437,53331616145440),(1439,544758000333995134207485255828),(1440,1013402285939949596),(1441,4362461201),(1442,753723),(1443,572024230804594735),(1444,4058752127208505663561),(1445,53332153114644),(1446,17614238548355979832402798062946484240),(1447,743151115872550920),(1448,32038895664264827462058000),(1449,262472305868950137102397882384),(1450,262470492148165809933201719312),(1451,116011966808201),(1452,1026879545892315177),(1453,1153045214430617793),(1454,262474119626695511910847709250),(1455,57181383336013),(1456,57181383303245),(1457,53331481927712),(1458,139653010940109),(1459,9408884439714115428528),(1460,35667149065323536305479753),(1461,35667149065323536439697440),(1462,807168341448901064183173947460),(1463,486445941273698372),(1464,1148544913472233662),(1465,1144000075715584033),(1466,1182081070102621328855738443698704366390689824),(1467,14610298739071461736514),(1468,1148544913740849353),(1469,4353900032388327727111),(1470,9003002018100078477460),(1471,4686022498754461556768),(1472,8188108845),(1473,69823350923296),(1474,35667333523754324494532645),(1475,108312969494662),(1476,4362559520),(1477,864776896872185889),(1478,628917065935527240566311518216),(1479,57181383041069),(1481,6174416941),(1482,1148555359436914878),(1483,127008023158985),(1484,60480052568102),(1485,8523620414),(1486,14429962421),(1487,752158315597078536),(1488,7674566190327676338225),(1489,572024230804987966),(1490,1144013272539447348),(1491,14429765779),(1492,9445804952206936744081),(1493,1144020420103487504),(1494,572022031244599355),(1495,73752740119739232385466516),(1496,35667149065323534828773383),(1497,4362469405),(1498,5704917069),(1499,11342610565),(1500,269902968788186869195566759980),(1501,9408915951713541472296),(1502,1153049061915754605),(1503,53332622876704),(1504,8302034753246813462673),(1505,9408947490659057287334),(1506,14905446628855839596585),(1507,120960574365829),(1508,981902380337037398),(1509,21103644601263457654040081686669410348),(1510,1148544913472413897),(1511,9408947493957323702462),(1512,8449622212787215507604),(1513,118211594494087),(1514,752158315127275528),(1515,6107603012),(1516,117110941851805),(1517,120960574849181),(1518,116004651442244),(1519,113261375807631),(1520,1148548761762906278),(1521,73752887671172173986431108),(1523,869293694933958672),(1524,59927746158624),(1525,53332622442525),(1526,122408425186410819356295234),(1527,631424986976031819071848169606),(1528,4686004477209529213010),(1529,9003038039198368415892),(1530,7822068058931142991945),(1531,1130537659036631188),(1532,9445881518900173586555),(1533,130857387409577),(1534,959376134184804486),(1535,968391031363379333),(1536,8560226111637156855941),(1537,70126110207819738898301060),(1538,141300197539976),(1539,1044949476249747589),(1540,465521675725580317569332691084),(1541,127008492937348),(1542,1148545463630962895),(1543,66498484090639526938181777),(1544,9445881521099733713071),(1545,2555838656236901012812690897838146),(1546,2056284),(1547,35667149065325183559393312),(1548,17047404663),(1549,1067478469435760772),(1550,32946918275626545650696196),(1551,4353900032388126875727),(1552,1765480330611507246),(1553,6510092336),(1554,802216581217963559589350285382),(1555,140202431144134),(1556,9408947490108965724358),(1557,631423777164660349730556706854),(1558,1182081069604079713180101155827970467391127618),(1559,1107989973884280967),(1560,1751958533525987372),(1561,1035950524204638342),(1562,7416347802642181816360),(1563,364827306092535817),(1564,9003056068993060839629),(1565,1004367593928802374),(1566,55531511914569),(1567,8560320621249774919701),(1568,572014883949437010),(1569,74357424422001728391020681),(1570,123709957939393),(1571,1026930679089012800),(1572,135251876806791),(1573,756690505815531560),(1574,8523620381),(1575,99516540919941),(1576,14430027942),(1578,74357424376964632605687942),(1579,1026906483994468380),(1580,126457260343401),(1581,572010484694515741),(1582,1035937878343753792),(1583,68916630846258663591673988),(1584,62870636653085369849487496),(1585,1144040762612105321),(1586,53332488675408),(1587,117110606307506),(1588,572013784035156041),(1590,8523620437),(1591,756691059061342248),(1592,53332153073729),(1593,1035937877538447412),(1594,87971467501701),(1595,69825297309758),(1596,135254360367302),(1597,77380661402830222222934182),(1598,70126110207819738898407560),(1599,1004359347591520278),(1600,3837377684775725768740),(1602,9445795942809799827632),(1604,1783483730917580844),(1605,53332421566496),(1606,50581897322528),(1607,1153045214564786336),(1608,6510256195),(1609,9002898420463094104198),(1610,1613957),(1611,53332488675357),(1612,6510272541),(1613,160630559239959005243519546030396255813636),(1614,1153045214564942025),(1617,4538394495273078022217),(1618,9408884439714182586569),(1619,1004359347591594057),(1620,609138438975003871660595593416),(1621,127006345175209),(1622,1153061709118496990),(1623,8302025743298712903840),(1624,720650712807538716),(1625,1153061707440578750),(1626,17114341542),(1627,1035941177416278206),(1628,125906229469332),(1629,1044958822098567304),(1631,13490266260),(1632,1031441426750709908),(1634,14429528199),(1635,135254360342735),(1636,15101075604),(1637,14295834757),(1638,1098995421161300116),(1640,292768063391268881),(1643,53330676531248),(1644,69825498636350),(1645,9999654962),(1646,1148541614467727558),(1647,125908377215123),(1648,981901280825409620),(1649,16846143703),(1651,1031445275242733749),(1652,118209647952019),(1653,1098999269652856979),(1654,117110136520868),(1655,114362699776169),(1656,35737349365777),(1657,9445804952206936891567),(1658,123709488226439),(1659,13490192519),(1660,8188076117),(1661,1108007568553976006),(1662,16510140563),(1663,12012920852),(1665,936859236700815493),(1666,1153045214564843713),(1667,135254830178519),(1668,47834460635158),(1669,127008023060627),(1670,127006345150630),(1671,126459138875433),(1674,1049465172316979241),(1675,53330676531229),(1676,7933032307332180639879),(1677,118210252128422),(1678,15100780692),(1679,53332018872388),(1680,6510092350),(1681,12818587713),(1682,135251876954175),(1683,1044947826982289544),(1684,74355505415598933929173000),(1687,12953297029),(1688,123314344747336099095494722),(1689,72241878047169870420320452),(1690,52231164657687),(1691,74357424422001727719497865),(1692,76775349870719781553152165),(1693,9408911461862038323398),(1695,604186074354943536044875022504),(1696,1941626),(1697,262471398731841019023376564228),(1698,1008928926910300366),(1699,6510256196),(1701,463926291520200745),(1703,53332622778385),(1704,1639370194458026028),(1706,50581092057133),(1708,7822068051783578886153),(1709,4362584093),(1710,454892702778163205),(1711,9408965512754617655486),(1712,53332622712861),(1713,2990417),(1714,101553347930352102320373776),(1715,35736879603729),(1716,16443228326),(1718,54432000286740),(1719,1013427027637182621),(1721,9076811512392852299977),(1722,954862087519248519),(1723,3984965150914137202761),(1725,67075914219597),(1726,68010121102126211715899494),(1727,14430126278),(1728,831924723608170158329017245737),(1729,12148015251),(1730,1026937825176912004),(1731,123708011348104),(1733,53331213131793),(1734,9445746397714998100125),(1735,139652338819167),(1737,1144031959606591520),(1738,122060220211335),(1739,454907547729051716),(1740,53332622811168),(1742,8523620417),(1743,1144037465621504206),(1748,810723254305456144),(1749,53332018872340),(1750,8412679160296561352741),(1751,1071984268623061157),(1752,135252883652780),(1753,140203236565127),(1754,1008926177124515936),(1757,14899929298),(1758,14899929235),(1759,17047535735),(1760,1153045214430625985),(1761,1728702),(1762,8707908163811694452869),(1764,572004986935435337),(1765,117111747141780),(1767,123314344747336098625716290),(1769,118207835963539),(1770,50583239565341),(1771,5704687645),(1772,9076798001589674623108),(1773,963875880353570880),(1774,53332622876737),(1775,120960574890117),(1776,8117526773515532419205),(1777,8117526774614708363397),(1778,9445881521099197178046),(1779,1153056757490630816),(1780,954851642225360912),(1781,14899929254),(1782,572013783632502857),(1784,3837377660034230853640),(1785,2150158270771006118244577152737324),(1787,9076870068535266394247),(1788,51133398310982),(1790,1035946126091026566),(1791,2576168112700459826848980846198828),(1793,35667149065323535231688772),(1794,4362584081),(1796,5387097861545668386849),(1797,1044949476249747601),(1798,2150190453584401461496005454520324),(1799,8523595841),(1800,14966317121),(1801,2150170653798176453410861072367660),(1802,76775866208406612676559014),(1804,50583239294995),(1805,7248502869),(1808,4362469393),(1809,1108003719927357575),(1810,140202833797333),(1811,74357424376962983069810822),(1812,1035941177416278183),(1813,633902377621617324592832430214),(1814,13221240917),(1815,1040492),(1816,6174711828),(1817,2576140873485902440565880637571116),(1818,10738606215),(1819,604183656060510382628976263300),(1820,53332488618063),(1822,572010485164728400),(1824,9445746396066402181280),(1825,12818833505),(1826,1810483),(1827,55531847458889),(1828,3959857188),(1830,55531444805705),(1831,990909030104334517),(1832,9076766438458326548575),(1833,531484135765237830),(1834,2150098845719447346883892655210500),(1835,1148522921024938140),(1836,463926292795170823),(1837,7248535643),(1838,884795),(1839,963869836059918422),(1841,436895898468458528),(1842,123707206115464),(1843,12818325536),(1844,14905541226988472623148),(1845,55531042054173),(1846,67076048461901),(1847,963850594338021462),(1849,963863238788849750),(1850,50581091942420),(1851,4362412049),(1852,9371959419221404950654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c4238e210f89 0x11ec2ba82770542 0x1be62c8aaf00de 0x18f45fd88e514ed) (w 0x20f471087ba871b 0x15d413b82a10546 0x1bc2f588f708f6 0x15641c68c59155e)) (q (w 0x130c10c892f0abe 0x3401c826b0dfa 0x17ac3f1406f894e 0x2d7433d426b8fb2) (w 0x1544241413d827a 0x130c0b041e383c6 0xfc413438d8072 0x17dc01f88068907))) (q (q (w 0x176c30144838906 0x3c2f1891b06c2 0x120c15e848d0b2e 0x2ce41f84575801a) (w 0xc3d286e70a8e 0x100c2418575000a 0x123435586c11cda 0xe41c680430b7e)) (q (w 0x341c68a9f001a 0x2baa1c6c06f0072 0x1aac1c68a7703c6 0xe400685e3091a) (w 0x350c36d41e380de 0xe3636080ef01ce 0x342409e80d70255 0x246c25783c70a0a)))) (q (q (q (w 0x17c4736848d0d56 0x58453b40d7801a 0x4f601c800d0986 0x586355848d046d) (w 0x58411bcaf510fd 0xe4037848d0d56 0x1fdc40d41618b7e 0x246c1a880d6878f)) (q (w 0x1aac24684030d82 0x178c3fb881e81af 0x1bc09e859703c6 0x342fb84c30072) (w 0xe343fb848286a3 0x178c26183c701ae 0x342fb85970b7e 0x1b04736848d0806))) (q (q (w 0x5840f183510d56 0x1aac11b8039027a 0x16fc01c806f091a 0x2444f6884681af) (w 0x232c6398dd70fc6 0x12342f18aaf18b2 0x17ac037803918c6 0x21e209ec0d7001a)) (q (w 0x35c631813d17e2 0x34246803900de 0x31b443a40398d56 0xdec6be40d790fe) (w 0x16fc0ca84511412 0x5861108a88827b 0x6561ad835d1afd 0x78e44d8d4b1139))))) (q (q (q (q (w 0x8de36184e10db5 0x10b21a8c45d1cc5 0xb62050c0a10c5e 0xe4420438d8182) (w 0x41c16543c7907e 0x147c29288f6885b 0x3f607e8cea89c3 0x161a13dc38904f5)) (q (w 0x27621c4c4710ab6 0x276221cc4390876 0x2efa21ac4350866 0x97c2e745478a7a) (w 0x11242c6457584b2 0x162420e858c8bb7 0x10a621480ca8c07 0xb622fac5f51be1))) (q (q (w 0xf1465d46e79616 0x1fbc3ca820a878b 0x6043b147958372 0x1c3e55b870e8fdf) (w 0xf023fbcab50a15 0x147c46a48cb8bfe 0x3e439448e58936 0x2fda48dc2b1020e)) (q (w 0x1a0c0c94a898cfe 0x2aae2998dba953f 0x12bc24784910255 0xac44a94ab58966) (w 0x2c2e2508a9895eb 0x2dba1a1c3430de9 0x145c5a94b2d8bca 0x78441a4b3d8a0a)))) (q (q (q (w 0x145447a8122906b 0x2d762748807010e 0x20841428d290e25 0x12ec33e86850d8e) (w 0x225c4038da900c2 0x127407d808719be 0x209c04080790fe6 0x13a44164b6f9052)) (q (w 0x20841428a5d0a4e 0x1f441582b90d8e 0x1e43f988071b52 0x209c04388290102) (w 0x18c252ecb6f09fa 0x110a125c24b0856 0x20a467d85850756 0x20dc11586b50aba))) (q (q (w 0x182c24088070fe2 0x27fc56947f18e06 0x24345168623143a 0x20dc360898713b2) (w 0x14cc5a2842f0abe 0x7743e884fd0886 0x29f40c78d6f1202 0x20cc38187f11056)) (q (w 0x20c435485e31046 0x189471747f18bfe 0x2b4e28088ce945b 0x23d25b7c53d1219) (w 0x2e462b98b010a2a 0x1d843d18c690c75 0x9745c88b1b08ba 0x28ac33a84930ff2)))))) (q (q (q (q (q (w 0x20a44118833158e 0x31ca3d1c6b10736 0x2e925c8c5bf0786 0x7725d2c821196a) (w 0x139637e874109ca 0x19743068297017d 0x172431086330cc6 0x122c33a86d911ce)) (q (w 0x16fc1cd8ac70ce2 0xe441486ab0dfa 0x265433140bf8786 0x1b644978bf88cbb) (w 0x18f432e86210c5e 0x59c37e80bf1062 0x15640ad85810a66 0x157435b882b0abe))) (q (q (w 0x201a05fc931105a 0xde4069858193c6 0x2fa32ec829104e 0xe432e83c31116) (w 0x15642af882b02b6 0x1ecc49881670aba 0x99a05fc82d031a 0x1dcc37b87cd047e)) (q (w 0x21aa133c6fd0c7a 0x13e232ec82914ba 0xdec1d98b0b06ba 0x1bc67780bb1056) (w 0x17b44f8865d100e 0x31cc5028aa11722 0x1be2f182671062 0x36ec3488e670de9)))) (q (q (q (w 0x15740ee81670d6a 0x1bf464e40bb8dfa 0x99e0c5895c83bb 0x20a227cc5331bb9) (w 0x21ae27e850d17b6 0x243a1c3c3870971 0x2144cd488b8a86 0x257626a88e78766)) (q (w 0x10143f984771801 0x341c2508b570766 0x1d8223bc4d709aa 0x115c2bd49958a22) (w 0xfc43148e1a9337 0x1a744c24a058f32 0x274604b89d09543 0x2e461db855b09a9))) (q (q (w 0x36ec605868304f5 0x1c0c565427b8c56 0x384447088210c66 0x1a9c2fc827b0a66) (w 0x3345c8815b106e 0x28f416d427b8d76 0x1fcc60582b90a66 0x1aec498805b1482)) (q (w 0x20b251ec8370d4e 0x27b441b427b84f6 0x7a454b82d697b7 0x20dc09080fb0fe6) (w 0x2f6c49885511482 0x9ec41580391052 0xf2213dc837105a 0xc24381834b0536))))) (q (q (q (q (w 0x27b452b88211262 0x1f44158837105a 0x1ac21a8b52952f 0x26743358d971c9a) (w 0xe541d88407104e 0x384406684d502b6 0x20a453e8b91147a 0x9ec4178897152e)) (q (w 0x1aec4118833105a 0x20da13dc1ed106e 0x2676414827b18da 0xe2c0e0862d0b75) (w 0x274c16b81e90fe6 0x1aec63b86870612 0x9ec415853d0d4e 0x1a742cb807d106e))) (q (q (w 0xd842a041c1933a 0x13f428884bf12da 0x332c0848827119e 0x1a6415c81e90fe6) (w 0xb5c3d78b6f0d0a 0x2b4c52a830905b6 0x20cc1e481c1112e 0x1a9c35d85bf1046)) (q (w 0x9ec415853d03da 0x20dc4ce807d0d82 0x70454288208383 0x267403e882b0d82) (w 0x180448141c1906e 0xb5c18486e50c66 0x201c0f086a70d82 0x22a20e0c8370382)))) (q (q (q (w 0x7042df86e115f2 0x16444a2427b83c2 0xf943408695105a 0x17fc31e8d3b1566) (w 0x341e18a5d14fa 0x31c441645919056 0x1bea340c4550902 0x3ec36680df09f6)) (q (w 0x1fcc0ad82b9093a 0x1a041f3838106f2 0x29742c883ad076a 0x29f435d83c30bfe) (w 0x17cc0e0863d001a 0x37e13d882b100e 0x1a442458c3b0df5 0x139405f86f6876b))) (q (q (w 0x22ba2c8c82d0dfa 0x140422b86818ec2 0x13a46388b891b32 0x209c343c53f02e6) (w 0x20ac411883301be 0x17cc53e863d0b22 0x37e0e0827b100e 0x17440e7871f0fa1)) (q (w 0x17fc41388210382 0x208437f898f0e42 0x70435d863d01be 0x16462fc898e81bf) (w 0x1dcc37e8acb02b5 0x264c4bf471f8c7a 0x1a742318897845a 0x118e2fd89970b2e))))))) (q (q (q (q (q (q (w 0x1bec57e86bf1cd9 0x143426485330a76 0xed42318829091a 0x142c38f8395105a) (w 0xf0c2fd8ca50c7a 0x1aac0e086bb1066 0x37c41785971056 0x18b46d785b4876b)) (q (w 0x79c5f784451326 0x36cc2fc850b0d96 0x7042cb86bb0826 0xed42418a7d0d3a) (w 0x18f406f882f04f6 0x1a5446f40df8382 0x1a4c48b43b596f2 0x70435d863d0df6))) (q (q (w 0x1b8437f822a88c7 0x8ac6ee88208457 0x118c299855d105a 0x201c0e0807d1052) (w 0x1eca06fc0df04f6 0x118e37e8713160e 0x22c14e87130f65 0x118c2af815b0c5e)) (q (w 0x22e41587730dfa 0x5940b181170259 0x14043988b55086e 0x35846cc8753101a) (w 0x9e45c4857718e2 0x5cc29f8331050a 0x1f4415808b105a 0x8bc41188331052)))) (q (q (q (w 0x222c6ee408b900e 0x5cc58b8b890e56 0x20cc1988279025b 0x201c0b9822f1046) (w 0x24bc18f88210116 0x70413d80df0612 0xe44e0882a82b7 0x24bc18f88210116)) (q (w 0x70413d80df0612 0x1c4c3d9815b105a 0xc2418f8821100e 0x22e0e0827b01be) (w 0x13f45a28d7b1439 0x1c4c3d9818d0b0e 0x23cc52a854b11f6 0x1b041898823100e))) (q (q (w 0x60c50b87d081bf 0x20c406f8aef1482 0x36f405d88370116 0x135c24580cd0f9a) (w 0x157449f40bb8d7a 0x34e406981c481bf 0x18142d6837b13e2 0x2ee06f80ba81a7)) (q (w 0x37e05d8ddd1059 0x2d5412a8b430259 0x10142be8807080e 0x11dc26a8d070c16) (w 0x37c29985430a72 0x5cc35e88231066 0x2ec416850d0786 0x95c45086d681bf))))) (q (q (q (q (w 0x305c198862904a2 0x2e24646890f061e 0x4b63b087970d52 0x2c5c1a88b3b0a1a) (w 0x5cc06f882718e6 0x208c41980bb105a 0x13a205dc08b1062 0x20ac01c882d0a1a)) (q (w 0x1f446b40bb8176 0x56e05d882901bf 0x304c3d1869d105d 0x20ac41184570ada) (w 0x1f4280851109fa 0x17ac2748c711052 0x58e414807d1056 0x20bc1b08b8916e9))) (q (q (w 0x2c6c47a894f0972 0x35846cc84fd0a02 0x208c41984e918e2 0x20a403e882b0a7e) (w 0x17b45ae416582e6 0x20ac0b1882702ca 0x20a4045883100fa 0xfc20b1c15b0176)) (q (w 0x1d342be41659636 0x20b213dc5150383 0x2a744a6416382c6 0x1a74197882f0612) (w 0x20ac27e84b70cfe 0x2dc3d9443780fa 0x11542c3818d0666 0x10dc1b083cb079a)))) (q (q (q (w 0x58c0ad88370d6e 0x20ac1cd84fd0a66 0x17ac05d882900fa 0x139205bc08b1062) (w 0x2ec41480b702ce 0x2de0b1815b106e 0x20dc05d84e51051 0x10de0b3816302b6)) (q (w 0xe5456f8cfb1055 0x94412b85ce88c7 0x164c5b4800a88ef 0x4b2005c5eb0d52) (w 0x18a46128e5b0866 0x1d543d2800b0f32 0x2ccc3b38b45191a 0x34d44fd400b8bd6))) (q (q (w 0xfa41f5863b0aaa 0x1d543c387a50016 0x2d142b588231066 0xcc2005c5eb191a) (w 0xcc6354857508ee 0x20c421b85eb0016 0x14cc1e18463016e 0x56c41b86b702c6)) (q (w 0x2e04580bb1052 0xcbc18486fd0de9 0x1f4436d816b0d7e 0x209c0ee84fd0a4e) (w 0x1adc0b185330016 0x2ec414815b106e 0x303430585808017 0x7740b387b30886)))))) (q (q (q (q (q (w 0x1bf42728b070cba 0x297a05bc8271052 0x17242e68633039a 0x2fc27244378d6e) (w 0x58c0ad88370ad6 0x10da05fc0bb1052 0x2b1c33a832f0612 0x2dc03781670736)) (q (w 0x20c435480bf09ca 0x2c0ad88370116 0x20a403e882b02c6 0x4245db400b8176) (w 0x2c24e880715de 0x20da037c0bb1052 0x1ecc0c684e501be 0x2ec414806f1cee))) (q (q (w 0x20c429f8ac680df 0x1264415848b0116 0x20b405d88290016 0x45c3ae40b780de) (w 0x13a46cc84cd0a02 0x20bc51481730a7e 0x77c3f9801d12ce 0x20c43548833039a)) (q (w 0x127434a848b0116 0x20a400584991056 0x209c037882d0176 0x250c005401d816e) (w 0x13f4296401d803a 0x20a429f84e91ac2 0xdfc5ba882e817f 0x2fc6cc850106c2)))) (q (q (q (w 0x5cc29f8b8909d2 0x7440385ed1172 0x1bc41680b7104e 0x2c24584991056) (w 0x208c41980bb1052 0x1f42005c08b1062 0x45c38681f30cb2 0x208c41988b9099a)) (q (w 0x208404588310d52 0x130c53e853f0016 0x5441738972803b 0x2dac2658a2902ae) (w 0x124c24a84170eba 0x69400e86790ce2 0x2cb449c86230c4a 0xdfc41785931cb2))) (q (q (w 0x1aa4411883306c2 0x20c42f68a7d0a7e 0x1b5a00ec4c30116 0x1be2888573081a) (w 0x5c40b68da91961 0x2de29f857702ce 0x2dc28a886b0fa1 0x17b400683c3003a)) (q (w 0x20da00ec08b1062 0x28ac0e68cb518d2 0x17b400e88270177 0x2c410808b1062) (w 0x31cc05d401d8a7e 0x20840458831104e 0x2ed45aa40bb8016 0x15cc45c81710c32))))) (q (q (q (q (w 0x20a4286848d177e 0x2fe29f88231066 0x14543e8818113c1 0xf0c05f84a7016e) (w 0x20c400e88070176 0x14fc00588210116 0x2de37f8836803b 0x20da05dc7ed106d)) (q (w 0x5c42bb85450456 0x151405d8806817f 0x5c42868577017e 0x74415807d1052) (w 0x36ea05dc00b1042 0x20dc06fc31f1b86 0x7441585330a8a 0x2da0a8c00b1042))) (q (q (w 0x5b43e88291119e 0x143405d87b30aee 0x74415807d1052 0x2de0a8800b1042) (w 0x2ee005882117ce 0x182c37f86cf0879 0x15144038827106e 0x2fc22a84610a66)) (q (w 0x2ec286857d0aee 0x1f441480b702ce 0x2c410801d1056 0x208439f8c72803b) (w 0x20c42f688070016 0x1b45d2407d8116 0x1b62a88ac70cea 0x2b7c35b883700fa)))) (q (q (q (w 0x209c04588310d52 0x7441686bd1056 0x217c30280b78016 0x208404586b7106e) (w 0x20b435e882b0016 0x1fc430640bb803a 0x22c35b883710be 0x1af4415800b1042)) (q (w 0x2ec417801d105a 0x2ec30580b68177 0x1adc415883710be 0x2c410808b0d7a) (w 0x29f205bc01d105a 0x1f40c784c309ca 0x74416800b1042 0x1fc4302882e8177))) (q (q (w 0x209c56f806c817f 0x2ec41b885f017e 0x208404588310d52 0x74416807d0016) (w 0x1fcc06e83d880db 0x16c09081251482 0x74005808b1262 0x1f6036882b016e)) (q (w 0x74416808b1321 0x1f603e800b1042 0x20dc4d287cd0db9 0x1c0c036882b00fa) (w 0x2c410801d105a 0x762888c648017 0x12e2036c17904f5 0x149c5e0407d8836)))))))) (q (q (q (q (q (q (q (w 0x2de6c786d08117 0x34ca05dc55f1461 0x1adc1a587210ca6 0x1ce400540bf863e) (w 0x147c2ac88d881bb 0x56e1ff800a82a3 0x2f220b1c40f133d 0x2f220d2c5590abe)) (q (w 0x16242c6851f08de 0x5146a241f38e82 0x145428687da8457 0x1a0c34582f287b3) (w 0xbbe177822c881f 0x33b220bcacf0015 0x100c027441b8562 0x122c6d5404f8a7a))) (q (q (w 0x13f44e6440389ba 0x110e2088c1c886f 0x1ad4231c5611a0d 0x120e29288fc88ef) (w 0x502266c0f9197d 0x3643ca44e5810e 0x17402b83de81b3 0x15562ae82188a5b)) (q (w 0x2e7416b870f1b61 0xb6a2bac0c10d7a 0xc1e18382eb85d6 0x15d22c0ca4305b5) (w 0x18c22e7c7030122 0xac41834427884e 0xec4603430785b6 0x33ec29845fb8bfe)))) (q (q (q (w 0xfcc1fe855b08d2 0x2cba234c64d1292 0x11a4331460d8e06 0x30418e83350492) (w 0xcd635e84810e06 0x11a2329c33f1bcd 0x120433183070442 0x173a183c7030d7a)) (q (w 0x194c18344698492 0x24435e8703066a 0xc7c4938a10860f 0x11a418345cf8d7a) (w 0x17ec2e786bd0b02 0x1832183c7030902 0x2442e78307066a 0x224a183c4810bf6))) (q (q (w 0x1d2219ac6ab0d52 0x232c1ab44698536 0xfcc00780811976 0x32ea1abc30706fa) (w 0x12e41e080310bfe 0x1204009851f1bc2 0x2a8a018c381001e 0x30cc62245fb875a)) (q (w 0xe0401885fb001e 0xc624083811a06 0x63c2c780910a61 0x4c624087030262) (w 0x17ee44c80391119 0xc1c1ab80310261 0x1f7401c87da8063 0xd5e3028c84860f))))) (q (q (q (q (w 0x18365e4803919c1 0x1adc18f818f1bcd 0xac462f46538e06 0x1b3e02b82d68cbb) (w 0x2a40c78a511201 0x194c39f84a70e06 0x1932018c0310262 0x18bc2ff86630b9e)) (q (w 0x15d4110829b0e92 0xfcc24087030122 0x224c01c88868153 0x10844fb80be8263) (w 0x63c62289010ad2 0xfdc1f984810e06 0x1d02018c0310152 0x302054c703031e))) (q (q (w 0x7841a5814b0482 0x2fe150860111fe 0xc2418f8aa910fd 0x32cc47b414b8d56) (w 0x38da2b4c703134a 0x19f43448ac11a7e 0x195c24d8de70c9b 0x2d6c2c788f70cb6)) (q (w 0xd2c14d89510c2a 0x21fc360895f0e06 0x2a40c7814b0ad2 0x23da2b4c03110e6) (w 0x63c51987411c82 0x15a601887030ad2 0x2e9c23d8a0f1885 0x23dc14d82490942)))) (q (q (q (w 0x4940668575032a 0x16c5198a451482 0x21cc35e818f0122 0xc42b488710072) (w 0x2c4443f45758e06 0xd341a38167063e 0x38c21a6c7d90a1e 0xd3417d865394d6)) (q (w 0xd363ec850f0536 0x195e3ec850f0ca5 0x2c4436ec6c710fd 0x195c158861502ce) (w 0x21fa30ac7d90a1e 0x390c549465798b6 0x1bfc43f8dd70016 0xd363ec83c9069a))) (q (q (w 0x1c3635e8e4305b5 0x143c38682b10ca5 0x262413146538fb2 0x21cc006848d18b2) (w 0x185437f887f0ca6 0x35a131c7d9069a 0x98c0c087630dfe 0xab206bc57510ea)) (q (w 0x55430088350676 0x52c43940bf817e 0x29fc16b869707ba 0x5220a5c78f03d2) (w 0x88c04e82ff1812 0x21d462687d90792 0x21c4084887f0aea 0x31343ec409d81ae)))))) (q (q (q (q (q (w 0x27604e814a8293 0x29fa0a5c0fb0241 0x68c3c782c1054e 0x21dc09089070212) (w 0x1bfc0a5809d0bf2 0x2fc40780d710e2 0x2fe2e8898e813b 0x145405f88cf10fd)) (q (w 0x21d404e87630fb2 0x6040a4409d8aea 0x2dc42998176817f 0x1f6405f887f063e) (w 0x2740c587bb0302 0xb7a04ec57510ea 0x326443941558a8a 0xab67118cb484c7))) (q (q (w 0x98c35b84991bfa 0x1f6443a80bf10fe 0x21fa05fc8710302 0x2c39c8bd90292) (w 0x1b720a4c87110ea 0x68c5dc4263989a 0x7340fe81fb0462 0x140408e82d700c2)) (q (w 0x21ec42788cf0a22 0x1b0450a8e2f101e 0x21fc43c8c590292 0x21d406b809d017e) (w 0xcee08281498aea 0x1f643b186ff066e 0x35c05f887104c6 0x98e04e857510ea)))) (q (q (q (w 0x21fc626833b0fb1 0x2fc1318a450dfe 0x21c42ba8875013a 0x1bfc43f8e4301ae) (w 0x2fc43a8263148a 0x98e2ba80d7013a 0x1f640828e430291 0x35c438887f189a)) (q (w 0xd2a0a4c57510ea 0x1cd40a4831f0dfe 0x27405f8263056e 0xbda0a4c57501ae) (w 0x233c28a87d9125a 0x1fb4150834510fe 0x98c1848ba284c7 0x5243f6887f0d82))) (q (q (w 0x27443c86a9017e 0x2762ba887501ae 0x2df205fcbd90015 0x8d416440d78d3a) (w 0x392131ce2f0293 0x358c31440d981b2 0x7aa19bc40d08ca 0x65465f833b9a16)) (q (w 0x2d941c9434d8b2a 0x2a441a688ed0a5a 0x103615886bd05ba 0x13da0dec1bd0859) (w 0xd3420683b308d6 0xac435e82dd1522 0x25540818120869b 0x23b46ec440d82ce))))) (q (q (q (q (w 0x10342bb85331b7a 0x319c0de834d0a1a 0xb546d883ff0386 0xac435e82671522) (w 0x27743ed442d8dc2 0x48c09080870302 0x13f4286851511ea 0x363c133840d0aee)) (q (w 0x274370800b085a 0x332c32e442d8aea 0x209400688830216 0x220c0858cc088cb) (w 0x2a0416a800d0d16 0x1196232803f0386 0x139444188f10019 0x119430587d50332))) (q (q (w 0x1396305880088cb 0x14b219dc33b0329 0x13dc5b2846b0726 0x139419d83b311da) (w 0x70c1ff81bd18ce 0x2e7457a8a911b62 0xac4232888f0d7a 0x2742ba86e1085a)) (q (w 0x2ab4451442d8016 0x1d7c313821e88cb 0x173421d863b0f3a 0x2d1433786c30b96) (w 0x36fc28a86df0db6 0x21b454587e91162 0x291c0ec8aad1166 0x7341ff80c1049e)))) (q (q (q (w 0xbec17e84650562 0x1af464b889887ff 0x29643f4838d0a2a 0xac417e82fb07fe) (w 0xc6443e438d88ca 0x3401643198386 0xb7457a82cd1132 0xb3616b83190562)) (q (w 0x143420689c311d9 0x319c1a682670676 0x6f40e1831d0562 0x268a0dec0c109ca) (w 0x99e446802d0d42 0x178c39180d91515 0x32ac01f887c869b 0xb5218cc319069a))) (q (q (w 0x3444c86bd037a 0x119416682670632 0x2ab42ba809d071a 0xd1a04ec00b085a) (w 0x144471941bd8526 0xa4e23e858e84cf 0x200a166c04b0585 0xc945234319886e)) (q (w 0xd3618e8a46868f 0x9ea1c6c4810789 0x1c41ae427b846e 0x1b7a1e2c11f18ea) (w 0x24ac1c343ff8a2a 0x187c2c443878026 0x1f4a206c7d30e5a 0x126c0e4442d989a))))))) (q (q (q (q (q (q (w 0x10de4bc86d88393 0x119640783691021 0xd7223ac475180d 0x75c0c944e58026) (w 0x2920c9cb2b0226 0x29606480c3047a 0x1392061c1870525 0xb8c36c40c9802e)) (q (w 0x16340c1853083af 0x8f61fe83f30b0a 0x170207ec52701f9 0x123468f42938d5a) (w 0x30e29480c285c7 0x2ba1fec3810899 0xbf4005444d8aae 0x139657d84b685fb))) (q (q (w 0x288c3458343024d 0xdfc66087eb16ae 0x1a443668bae824f 0x14b628689a08687) (w 0x1bc433186bf1331 0x174608289588b83 0x18562f1898f18b1 0x2042313c6ff0521)) (q (w 0x14543e7850d0cb2 0x2f4c18f8dc28ca7 0x1a4615c86c68cbb 0x1976697865d0f16) (w 0x14cc6a786270f61 0x1974407818101be 0x197638488108c4f 0x1b1c7118adb1b95)))) (q (q (q (w 0x197424c86b7196a 0x5b43e780df0a66 0x158c057465d8f9e 0x189c32e80df0ac2) (w 0x204c3298c9681bf 0xae461a462781be 0x604363811d1472 0x2d2c30a80e10cbb)) (q (w 0x189c3e78813001a 0x2eec37d46dd81be 0x15cc1e785330736 0x1ec425f84611256) (w 0x18543c58c75006a 0xae40308057101e 0x197434986850d32 0x4143638cb5023a))) (q (q (w 0x194c18f86b70302 0x37c31387cf1026 0xd640f86dd1022 0x16342c7855f0bc1) (w 0x2bc2ac858881bf 0x1d0406f846f0bc2 0x2054380818f01bf 0x2ba30ac81f006a)) (q (w 0x25a4519847b1a0e 0x204c2ae86b5031e 0x1c0430a88110072 0xd640f8035102a) (w 0x312a30ac0391021 0xc440a88110cb2 0x194e082895a8c4f 0x5b40b887cf0f62))))) (q (q (q (q (w 0x2044313857702ce 0xd401888150a8a 0xd4018881518da 0x189e62680348063) (w 0x11d232ec3ab1a31 0x3440944759412 0x8dc3a646dd9022 0x1c261bf87248df7)) (q (w 0x2a386c5ff16cd 0x2d042c441118222 0x204a387c4fd0a36 0x33cc379471f8072) (w 0x17451247218c8a 0x1c966dd8deb09aa 0x2a395c53b1335 0xad400541038206))) (q (q (w 0x9cc4c682c2856b 0x9ce197833304a6 0x75a398c5010aed 0x64c6c241d78cf2) (w 0x336c6e541938d42 0x64c0058917054e 0x269c48241938b36 0x18a432886d901c2)) (q (w 0x30c43c88193102e 0xcbc19983090506 0x101c40d85070f62 0x204456b881f0dfa) (w 0x141e0b687da8327 0xccc36c8231074d 0x17f42e1423197d2 0x25a43808448874f)))) (q (q (q (w 0x6c60d8800a8893 0x2a168c2d10015 0xb3c00542d585aa 0xbd617a800a859f) (w 0x2a17dc2fb0015 0xb4c005410b8216 0xb2e165800a85a7 0x2a08ac2bd0229)) (q (w 0x3fc00540f981f2 0x41e083800a81ff 0x1a8a089c1130015 0x1a8400545c3857a) (w 0x1a7e34f800a8d43 0x2a0dbc1b70015 0xacc00542b18562 0xbe617c800a8567))) (q (q (w 0x2a0dcc1b90015 0xaf40e241bf837e 0x72e15e81ca838b 0x2a181c2bd0605) (w 0x268c00546a391f2 0xfbe1f7800a8e73 0x2a39fcaad0015 0x299c005474994b6)) (q (w 0x1d76537800a8e9b 0x2a3c3c9b90015 0x2a54005479593ce 0x1ece53d800a8f47) (w 0x2ada3e6ca6d0015 0x2b4400547d1857a 0x1fc65ce800a8fdb 0x2a3f9c9210015)))))) (q (q (q (q (q (w 0x234400547eb8fd6 0x1cbe397800a9003 0x2a401cce70015 0x235400548079926) (w 0x208e674800a9043 0x2a2cac5950015 0x33b400548259562 0x20a65f9800a904f)) (q (w 0x2a113c2bd044d 0x2ffc00547178e2e 0x20b665c800a9057 0x2a3dbc7b70015) (w 0x177c005482f922a 0x20c650c800a8bbf 0x2a102c2050015 0x313c00548339b06))) (q (q (w 0x20de5fe800a906b 0x2a427c2bd1ae9 0x378c00547d58faa 0x21ae6c2800a90bf) (w 0x2a436ca910015 0x2a9c005487d937a 0xfe61fc800a9117 0x2a465cb050015)) (q (w 0xee4005437586ea 0x1346268800a8773 0x2a0a0c1410015 0x207400548d194e2) (w 0x396072800a903b 0x2a46ac94b0015 0x1674005419f833e 0x235e633800a8b3b)))) (q (q (q (w 0x2a47bcb1d0015 0xaf407a48f99cca 0x23f6727800a81eb 0x2a2a4c5490015) (w 0x70c00544b5896a 0xbce179800a8387 0x2a051c2bd0145 0x169400541998332)) (q (w 0xfe01f800a8b4b 0x34a472c8e50015 0x2bd400540d3857a 0x2416544800a91ff) (w 0x2a483ca9f0015 0x106c00549159236 0x36606c800a8837 0x2a48dce5f0015))) (q (q (w 0xaf4326440f881e 0x1336266800a8c9b 0x1c22093c1270015 0xe9c00542bd857a) (w 0xdc44a38d5c8017 0x125c06a80f286e3 0x10d421c83ce81ab 0x3bc01582c881e7)) (q (w 0x5660ab81588057 0x23546eb8091060d 0x125e44083a7831e 0x1cd432d864d05d5) (w 0xc241a589510536 0x29140f9853314aa 0x147c24d83c3031e 0x22647178621092e))))) (q (q (q (q (w 0x1c0c2378bc9134a 0x1c26467889885d7 0x7cc2c781a509fa 0xbac3818497031e) (w 0x2a624b85690152 0x2a40f9c18f11a9 0xc7c38089d68153 0x2a444742eb8abe)) (q (w 0xacc17c82d28153 0xbe627a813285a7 0x139624c869d09c9 0x2ca227ac6691141) (w 0x377c0ca45698932 0x2286492849917a6 0x35ca490c6c11bfd 0x2cc2495c4990d7a))) (q (q (w 0x4c1ad8cdd119e 0x1494492892b002e 0x126445084fd0a3e 0x249656388709143) (w 0x2a641ca8a4d1189 0x24ae37e855d14e6 0x6740fb82331c5d 0x24c609e8844925b)) (q (w 0x20d249fc40f1b75 0x1a341684835831a 0x15742ed49438cfa 0x1f5e15887d68bb7) (w 0x236245ac19d1169 0x23662ae8969083a 0xdec31586050b65 0x40407b83f4928b)))) (q (q (q (w 0x252e20a8628928f 0x361a4a8c6db0db2 0x42c2ef82051ce6 0x194448c8bc892bf) (w 0x49a472c10b11ca 0x1a741a188030456 0x362c43941278216 0x4840c587bf024e)) (q (w 0x1f7472b895f0216 0x56c472888f05fa 0x6f637f81bc824f 0x6fc159831b045a) (w 0x1a7409382cb059e 0x362c3ee41278216 0x8ae4208181126a 0xd0e085869d0fe5))) (q (q (w 0x1c2428a89350241 0xbf43ee81270216 0x351a093c8410686 0xd0e28689a9187e) (w 0x2262384c10b1059 0xc2418982d50d6e 0x42c09047f39a42 0x63473b87be91cb)) (q (w 0x239409387f3111e 0x1f72093c7091026 0x59c0b5811d0206 0x1fce15889168e13) (w 0x2b5c19788990612 0x177e2ef8e730e12 0x1f740e6836f11f1 0x223c184817505ae))))))))) (q (q (q (q (q (q (q (q (w 0xa140bd832d0666 0x40c0bf812086df 0x17b41b787bf0e13 0x177c409803f1126) (w 0x1e1c176871691cb 0x39bc48d8a25059e 0xac4194869f00e2 0x224c2f6836f0f7e)) (q (w 0x23942ef8813007e 0x245c05b42ed824a 0x634197888f0612 0x23943ee82ed02ce) (w 0x224c2f6836f0f7e 0x177c40982b1007e 0x1f7205bc1271102 0x245c44c888f0ffa))) (q (q (w 0x220415881c309a2 0x49c05b8841092e 0x39740d1894a816f 0x2f2093c2151c92) (w 0xbb630586051b5a 0x2f221b7c9c30151 0x10f410c86cd08d2 0x27417687fb06de)) (q (w 0xcfc115851510e6 0x1f740b380a90dfe 0x21040c587bf0302 0x1bfc18f86b70b02) (w 0xc7c35b8de71082 0x9ea115c8410dfe 0x20543e785770a76 0x2d5c434427b9026)))) (q (q (q (w 0x107429742ed99be 0x107423580c8867f 0x337c24d82ed06df 0x11a628a89a8883b) (w 0xaf620e86050579 0xf8c20f84450191 0xdfc34e860911ba 0x337c5ab849b0d2a)) (q (w 0x200a15ec2bd05da 0x126c17682bd06de 0x11b41d742bd99be 0x330407089a885db) (w 0xaf43a6894f09fa 0x126c06442bd86fe 0x1a245e740c9893a 0xdfe37f8c1086df))) (q (q (w 0xbb21d7c92f0de5 0x94164407580ea 0x202c13d4025827e 0x205440487cf02f2) (w 0x15ac09b8515027f 0x29e415e8c5884f7 0x196c326878285db 0x13f45ad858f0192)) (q (w 0x38bc36d82b70c42 0x23541a5829b0e6a 0x1b040c78703157e 0x107601a8c770612) (w 0x313440a441f9012 0x1f3c4048035083e 0x2ac22c80b8883f 0xf443b98c588157))))) (q (q (q (q (w 0x101c1b3845f015e 0x13b205cc80f00ce 0x27fc24986c30a12 0x23405580b9121e) (w 0x1d44659835300ce 0x94c14183091712 0x634199832f0f62 0x207c37e80df02ce)) (q (w 0x107c6b0881513da 0x203c405881b0d56 0x1d0405740678f9e 0x389440f408d9466) (w 0x1c0c2ab808c8157 0xc4c4048863031e 0x12640558aab14aa 0x1c405680a4811b))) (q (q (w 0x17540c681050212 0x634090847107e6 0x2ae37e8cb2814b 0x233c28e85091315) (w 0xa0c18480ab103e 0x20240ba8cf1065e 0x1f3c217880b1036 0x1c0c5178066815b)) (q (w 0xc4046881308de 0x2943d880ad031e 0x6243818804814b 0x2022056c0a50a4e) (w 0x2bc440f40b993da 0x29429380ad0172 0x1072052c08d1026 0x204c01880350aa2)))) (q (q (q (w 0x2a1440440ad811a 0x23440986c1015a 0x38411888608173 0x8c03184b911fa) (w 0xf2c1e7833106c2 0x1dcc40c82ed0736 0x121c05780c90f62 0x202c40d845508f6)) (q (w 0x2b440480a50bc2 0x207c37e80df02ce 0x8e04688130172 0x1614299818300cd) (w 0x234409880f0046 0x1bf406f80a50bc2 0x2ba011c0b9103e 0x8c0ee85590326))) (q (q (w 0x207c37e80df02ce 0x129c05688090172 0x1c52011c0a50bc2 0x367440f40498092) (w 0x1a843c3861b00cf 0xac401188150216 0x1b044ab87ce811b 0x2344048035017e)) (q (w 0xa1a046c023102a 0x1d5c052c90f08b6 0x1cc45c48c3104a6 0x8c4199832f1b32) (w 0x2b629f817318e2 0xb5c15281e715ed 0xc243d88c691032 0x6044078a571a9e)))))) (q (q (q (q (q (w 0x2b44048031006a 0x202c40d87cf0a7e 0x2e60468023102a 0x130c05c862704f5) (w 0x15e205cc023102a 0x6b42998623014a 0x30c439e875710c6 0x345c199830f1912)) (q (w 0x2e4409880b1036 0x8c40a81790a2a 0x11a405e8d5501d2 0x29601188150a2a) (w 0x29205fcb9705d9 0x2d1436d86730d86 0x8c40a85150dbe 0x2032052c0351012))) (q (q (w 0x203c40b8a77171e 0x2bc66689590d3a 0x36ec29985630ac2 0x2e24199832f04a6) (w 0x202c40d810502e6 0x204c24c8023102a 0x202405287cf0172 0x1cc2052c81f006a)) (q (w 0x1a9c59a40df8a6e 0x64e0118815014a 0xb040d480d51709 0x16ac05f8a7681ab) (w 0x129c06a8677057e 0x1a7440b84b906c2 0x41424c84fd0976 0x2fe05c88130f9e)))) (q (q (q (w 0x25b446f8541101d 0xb7c50e825f1032 0x168c6dd853313b2 0x38bc31280bf0592) (w 0x1a9c360880b1036 0xd8428085110326 0x12ec34e88170972 0x1f3c082849909fa)) (q (w 0x8c40a80a5189a 0x1b0436d80b91026 0x13bc4314023814a 0x8c04640a5975e) (w 0x1b42198d608047 0x145436d86c30afa 0x2e66ce8808811b 0x1132028c05103a9))) (q (q (w 0x37042c48a3308f6 0x1b7405fc703031e 0x8c01885bf18b2 0x204206ace0f1012) (w 0x64e40a802318da 0x377440440d581aa 0x8c40880d5006a 0x157423d85848353)) (q (w 0x118c57880ae83ab 0x75637e81d50d6a 0x6a440a80d5103e 0x20440d488150e3e) (w 0x2b2c05740d58046 0x17e431e87730dfa 0x204401c881308a2 0x383c40441a98046))))) (q (q (q (q (w 0xe440980bf04f7 0x2fe0c980231022 0x64e0118ddd1021 0xd40d48809102a) (w 0x35440c80bf103e 0x3561a1803e817f 0x8b20d4c0231022 0x1ae42cb8a211302)) (q (w 0xedc316862b015e 0xd9e35c85970bae 0x16cc2da8dbd170d 0x37dc05f853306ce) (w 0x2fa1b3c6b90b2e 0xd9e1b386831556 0x60c2c386550b11 0x2fc2998dd70f9e))) (q (q (w 0x6a440a80231022 0x4720d4c03f06ce 0x17e40d4436780e2 0x18dc18b88f28353) (w 0x107e0d48819083b 0x11361b1845d0795 0x2fc299870f119d 0x2eb222fc0231022)) (q (w 0x118e5dc8737087e 0x145c231831311f5 0x20247178237119e 0x31b440a845f0e06) (w 0x202c40d841f0d82 0x2fc2cd80231022 0x107e0d488190d5a 0x117e2a5855307e1)))) (q (q (q (w 0x1ab45a3825109e9 0xf9c61c840488c7 0x1a0c2dc803307c6 0x18141c1849f0d2a) (w 0xe0c476835c8707 0x36ec05f85330942 0x2ee21c1c0bf0a66 0x2f411b8235137e)) (q (w 0x202c40d86df1366 0x8c408850d0b36 0x5cc0964235901e 0x202c40d8539025b) (w 0x204401a88090a1a 0x7c4fa44698046 0xf442598491073e 0x26fc22e844d00da))) (q (q (w 0xd8e28683eb06c6 0x202c2f5823508d2 0x20240d48819017e 0xe0c407841f006a) (w 0x2fc2a180231022 0x6a40ea88148353 0x1f9a0d4c41f103e 0x6a440980bf0072)) (q (w 0x204205fc0231022 0x2fc27e80231c62 0xd42ae893e8353 0x6a407088cf103e) (w 0x1f3c05f84fd1bae 0x8c40880391026 0x75652880be8353 0x176a11ac0230c29))))))) (q (q (q (q (q (q (w 0x204c0ea881f0dfa 0x14840578183046a 0x6a605f81a90a52 0x13720eac0431569) (w 0xd21c1c6bd0942 0x8c40883eb98da 0x1d0c3cc8628883f 0x2f44df86df035a)) (q (w 0x3bc2cd8cf90ce2 0x19cc6aa444d9352 0x204467c844d08d3 0x203c05f84fd0046) (w 0xfc226c1a9102a 0x14e42a1812c88db 0x206c2a18363025b 0x64c27e88111016))) (q (q (w 0x11b440c8c590046 0x2054407844d017e 0xfac40441938352 0x205401188110326) (w 0x183c55a41938352 0x202c21986fa8353 0x2fc27e857d0aee 0xc4404436382e6)) (q (w 0x20521b1c19306c6 0x2ba11ac363046a 0x205405f85290a42 0x34c3eb43eb86c6) (w 0x334512855d0a62 0x2fc01186bd0e4a 0xd8c40a8775027a 0x2fe0c982351026)))) (q (q (q (w 0x204c05f84db07d5 0x64c1b18815046a 0x148426d80ae817f 0x28b449040d38a52) (w 0x1b2401888090626 0x14cc2ab80af080e 0x32bc40583d70b0e 0x206435680bf102e)) (q (w 0x342c585881f1416 0x31bc51c811f0f16 0x9ea069c0d30306 0x135440f85330062) (w 0x34e06983b311de 0xc440483b500cd 0x2e2033c0d3102a 0x2e606988150062))) (q (q (w 0x14345af812d1bb9 0x206440b880b1036 0x205405f806714f2 0x2024011881101a6) (w 0x351a01ac0b9006a 0x19e28686df021a 0x1db43ce863b0749 0x116c5a18b170ebe)) (q (w 0x164c354857d12fa 0x207c1da881914f2 0x2044405881b1b3a 0x130c05f88170046) (w 0x307c5a640b98786 0x29e4354857d12fa 0x8c408880b1036 0x2fc40b88190b26))))) (q (q (q (q (w 0x34c1da881e81a7 0xf0c0b980b91b3a 0x13c205cc0311012 0xdc2069c4050c86) (w 0x11946a3410d81de 0x204401a80bf102e 0x22f4408412d8046 0x4f605f88170046)) (q (w 0x2ba0c9c0bf14ed 0x26ca057ca33146a 0x2e1425642358952 0x8d658482bf046a) (w 0x9c258848b0fad 0x2f5c1f887430356 0x2cb449c8e03046a 0x206c2df85930d52))) (q (q (w 0x119440788111016 0x64c05f88170046 0x19aa11ac13d006a 0x6ac00080210752) (w 0xfc43af87430eda 0x9ee33a8c81091e 0xd8e1e884310cd5 0x9ec1b1806111f1)) (q (w 0x130c408880b1036 0x205c0118465101e 0x4f40968815017e 0x9ee01a8193046a) (w 0x1dbc1d4800701e1 0x30da078cb770e4e 0x41d44371816a 0x119c1b8866b01e2)))) (q (q (q (w 0x1d7c3b7877f16da 0x3372078cbd716ee 0x157437e863d118a 0xdc61ca8439103e) (w 0x10d43d8877b103d 0x3c41b88d9708b2 0x9ec50384ad09fa 0x4dc408880b1036)) (q (w 0x8c232880f0986 0x4b440a80bf102e 0x64c11a8819027a 0x157410e40f1806a) (w 0x60c33d86a7103e 0x1b5415f84fd0952 0x214458489b50b3e 0x8c23288111356))) (q (q (w 0x4b440a80bf102e 0xd607880350326 0x6243818a37015d 0xd4404812d102a) (w 0x8c408871f006b 0xc42748808815f 0x205428686dd14ee 0x2fc01a8813015e)) (q (w 0x4fa01ac0231022 0x146c26183290072 0xd43e780231022 0xc40c986dc815f) (w 0x130c01180af1012 0x8c50b88108063 0x24aa057c0350f9e 0x206453c85930d52)))))) (q (q (q (q (q (w 0x2bc40f855d179a 0xc440980bf102e 0x2bc735880e815f 0x8c40880bf102e) (w 0x1b2057c0350f9e 0x11942be8457163e 0x2fc40b880b101e 0x5e401188110a1e)) (q (w 0x204a036c0350f9e 0x204428780310172 0x1b401a87cf0046 0x2022011c0af102a) (w 0x2bc40a8023083e 0xc62fb89ae8047 0xd6085840f1041 0x1b608582b11051))) (q (q (w 0x2be3bb8b530a45 0x10d431a854d0881 0x2fe07280228173 0x3965a284ab15d1) (w 0x3c64068b3b0ee1 0x35da096c2e90605 0x7c02441378bce 0x226200fc3d10796)) (q (w 0xca446780498456 0x14541fc87dc827b 0x220410280b709fa 0x15ac194804918da) (w 0x31e209ec0a9027a 0x20041ac813f8766 0x1f5415e88f70fd6 0x2f8a0c4c4990eba)))) (q (q (q (w 0x126408586a1192a 0x62609e81890eba 0xbf417a82f91045 0x20bc350880706b2) (w 0x14ba0c9c10b0eba 0x19640c78d9509de 0x108408581210246 0x62210ec82f0eba)) (q (w 0x1d7410e81930716 0x41c0914189827a 0x84610880228327 0x389a10ec8cf1145) (w 0x1bfc379864b0c92 0x146c46788a30636 0xbf417d815b0fbe 0x20448389051286))) (q (q (w 0x41c0c980330e92 0x33240c4813d1106 0x29442c44193820e 0x1c0c0c78a550a66) (w 0xbf450b801a846b 0xd24184823484f7 0x20cc3c9870304f6 0x63c06e4235831e)) (q (w 0x9ec11a87a084f7 0xb2a11ac18f1066 0x20cc3d5427b85fa 0xba60c48193046a) (w 0x4cc27d86eb0439 0x24a217ac2fb05ea 0xbd40cf84a10dc2 0xca449d893d0a36))))) (q (q (q (q (w 0x3e4411888305d2 0x6240c982350f56 0x30f443a42f9827a 0x226c16581c7197e) (w 0x88c23b81328607 0x1a7c17c88a30606 0x24f428d82f5059e 0x220c19482e91276)) (q (w 0x1eac07c82b51046 0x64c09e8189046a 0xf9430283928267 0x285c44141938cba) (w 0x1cfc4514235927a 0x226a11ac189046a 0x17c444e80230016 0x226a005c5eb0bee))) (q (q (w 0x8a174c69f1cd6 0x66c46d42f58542 0xc0e0dc802285f3 0x1f7c17c82e90e71) (w 0x226c08e80e10206 0x2c47f81c300ae 0x1fc44418cf710ea 0x4f40c48133046a)) (q (w 0xc6c28d821c8017 0x2c17e82fb0fbe 0x62409e88830fe2 0x217453a8a608017) (w 0x2c0c7805a8313 0x1fa2005c13d0266 0x4ce43f87cb1b16 0x56c5a2824f16a1)))) (q (q (q (w 0x2e4c455869f059e 0x22cc15a850d1c8e 0xca43d0888d10fe 0x876081827a8387) (w 0x8d607c82b505a1 0x70a13dc5f70139 0x20740cd81f91736 0x3e40ca41c384f6)) (q (w 0x235c04480b30386 0x73418482fb0e92 0x1fc4060831d063e 0x18401182b111fe) (w 0x70c02b88fe8387 0x1fc418e833a8387 0x70c040807911fe 0x2720e1c00b027a))) (q (q (w 0x115c55a42e98786 0xf644ed88f485f3 0xc6e00581030216 0x1fc219dc0e11c61) (w 0xcec18d4349863e 0x2c081810b07b2 0x1af448a84028637 0xcee005813d01c2)) (q (w 0x62c06e87851215 0x23d44388d8b0f7a 0xcec081810b07b2 0xc6e174800b0636) (w 0xc7c1848b9b1119 0x1a8c052433b8fe2 0xcec350882f0932 0x2fd42be40a58ad6)))))))) (q (q (q (q (q (q (w 0x219a1b8c1670316 0xb2c2e081bf048a 0x1bac37f82fb0536 0x15dc2be853308aa) (w 0x143435a80dd02ce 0x31b40994393814a 0xea6636887e874b 0x4740c0818b0749)) (q (w 0xba418d80a50726 0x296005813d0386 0x70e45587fd0fc1 0x1f6218dc6570fb1) (w 0x238c60143938f0a 0x182c49b8141036e 0x4f20a0c4cd010e 0x14b43dc43498692))) (q (q (w 0x22321d2c78f0f26 0x233c4d988ab01a2 0x4f40a089370c0e 0x29410283d90692) (w 0x21fa068c00b0ad6 0x30f40e143938726 0x70e1ec83930676 0x8140a080d10372)) (q (w 0x2941a4813d0ad6 0x315c3ec40d18016 0x34635180d08677 0x21fc5758ae71719) (w 0xe921c9cb11111a 0x59c08d83930fda 0x1842b582050282 0xe4e041807f00ee)))) (q (q (q (w 0x15ac10281410385 0x1e4a0a0c0f90fda 0x53a0e1c7a118da 0x198421386310856) (w 0x8b413a857d08aa 0x4bc1a281b1040e 0x1fb40a082fd043a 0xa840e180f91046)) (q (w 0xe4c03f8077040a 0xd2409e80a501a2 0x21c20a0c00b0ad6 0x6c406041c38752) (w 0x255417e821d068a 0xe4c04182a10282 0x2c052834901a2 0x390c1a240d1827a))) (q (q (w 0x143417e8181111a 0x81415080d107b2 0xd24005856b014a 0x2960c58e348017) (w 0xac4394840f09b9 0xb3a068c00f002a 0x220a09ec67f0d26 0x1a841ba41418a7e)) (q (w 0x1e0c0d88088840f 0xcc0cf82b11892 0x4840c581230596 0x374446419f85d2) (w 0x153421a8b0081bb 0x2a0406c88f0843b 0x56c1a6800d0bc6 0xac40cf800b1106))))) (q (q (q (q (w 0x6641748aae81b3 0x1adc1dc41998bc6 0x66400688cf111a 0x6660cf800b105a) (w 0x274467837101b9 0x3760cf82fd07b2 0x8c06e827b0019 0x2c06c83d90332)) (q (w 0xb206cc19f05fa 0x1d9206ec8cf0e7e 0x146128b0102fa 0x2c35586a1094e) (w 0x56c1a6820505da 0x5f6158819f01b2 0x296459388251145 0x67c06c82fb0182))) (q (q (w 0x1044ef81998562 0x81420d886b1136 0x56c1a6889d0736 0x274158819f01b2) (w 0x7340cc42758016 0xf34119836103f2 0x2d4c717806b1772 0x13f4284821d02fa)) (q (w 0x1cfc45188cf032e 0x22741cd82750b36 0xbf4002889f0fbe 0x106c0cd80230d42) (w 0xd3410282ed0d56 0xac40cf80d902b6 0x4e20bec00b013a 0x37428a87e315c2)))) (q (q (q (w 0xca4176809d02fa 0x81425382fd0016 0x3640ad834d0836 0x3660f982b1033e) (w 0x223206ec5ed0019 0x23d439f8139989a 0x7cc06c810b1106 0x1dc0dc893682b7)) (q (w 0x342f18aaf18b2 0x3e4083800b0f1e 0x56c17485bf01b2 0x2c0ad800d0bd6) (w 0x2d2c4fe87de82b7 0x123406c810301c2 0x8a005c00b0072 0xac453f407780ee))) (q (q (w 0x42c0058595110e 0x3702005c15b01b2 0x347206cc52908f6 0x1ad4156415b820a) (w 0x18b4331417d832a 0x30418e83391292 0xe3c0928c0505ae 0x238c6cf8489096e)) (q (w 0x388c63c8cc716ca 0x63c052817d09ae 0x1af41a08195024a 0x1a143948c78814b) (w 0x65448480a50cfa 0x353c3d640a58682 0x666106802282fb 0x19920cfcd0b0c7d)))))) (q (q (q (q (q (w 0x18f4365875b088a 0x6e62fc86ff0a16 0x1bfc35989270de5 0x10da0f9c31f0c7a) (w 0xa6c12641f98346 0x33e01380ce840b 0x472106c08315b1 0x8ce0b3810700fe)) (q (w 0x59c11988331c11 0xc1a106c20d0a92 0x40c08587df14e6 0x7ac02b805d023a) (w 0x8340b5886d1196 0x83635b816702e6 0x482119c1730949 0x5ac183424d8206))) (q (q (w 0x3e40b5801a84eb 0x9340b4827b820e 0x59c158820d14fe 0x289c47f8274849b) (w 0x59c0b4810b04f6 0x1efc01c87bc84eb 0x2804101886e84f7 0xb5416e869f0b3a)) (q (w 0x40c15887a310da 0x9d408181688407 0x2274425888e82d3 0x21435d86bd10ea) (w 0x228c081811d0406 0x5ac0b982330fbe 0x9340b3832902d2 0x188c0b18b2c82d3)))) (q (q (q (w 0x80e11b873082c7 0x2f2a126c1950f4d 0x349206fcb7f01be 0x182c01142758d7a) (w 0x6962ae81a48543 0x2c32130c2610015 0x5fc63a42ad8d1a 0x43e0878386859f)) (q (w 0xdfa0dec3210379 0x61414842e98642 0xa46357890c830b 0x1552176c6af16dd) (w 0x1adc1d742fb8dfa 0xc76308873685fb 0x25b2190c00b127d 0x18445dc43398c26))) (q (q (w 0xdd612b84628693 0xd2012c0e90049 0xaf403640358016 0xdfe2868b3c80db) (w 0xf121b5c6c106d5 0x17c41b1438782fe 0x2e61d080b886c7 0x4f2157c6b1055d)) (q (w 0x1a4c33f878705de 0xa5614a8022827b 0x8a14bc2970045 0x6c401141b38366) (w 0xa2e14580228363 0x8a14fc29f0045 0x17f401142ef8c0e 0xe9630080228727))))) (q (q (q (q (w 0x8a151c2a30045 0xa3c01142018402 0xa361468022851f 0x8a041c0830045) (w 0x1fc0114087810e 0x1ce039802280ff 0x8a03dc07b0045 0x76401141b7836e)) (q (w 0x76e0ed802283b3 0x8a0f0c1e10045 0x6ec01141b5836a 0x77e0ef80228377) (w 0x8a105c20b0045 0x83c01142098412 0x7ae0f681ea8047 0x7120e3c1ed038d))) (q (q (w 0x7b404441c583da 0x7b6355821c8113 0x38ba027c6af009d 0xc0c2dc420f916a) (w 0x9140e2421d8d3e 0x17721d7c5b90b66 0xbd401143b583c2 0xa8404383e28773)) (q (w 0x20f415e883e878b 0x1adc01643d1908a 0xf8e0ef879a87af 0xfae177869d0b71) (w 0x1eaa1fcc11b0421 0x1e3c10e89710686 0x178c2f285eb0f1a 0x1e4c1ad835f06b2)))) (q (w 0x12e02582c08807 0x1acc614440f8c42 0x1ad427c84d2883f 0xd6c1ae800d0f4e) (w 0x17b410e878c8843 0x1e6c21085e30bca 0x107c3d483590016 0x10ec35f06b6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,1148544913942175945),(5,1581108),(6,6980034645),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(14,53332153073741),(15,1012666387158558897180176982034),(17,1044931881714384936),(18,238708374383050757),(21,5704687621),(22,139649050722388),(24,328789163828887559),(26,14765695028),(28,15100207189),(29,564563529583925776382690467982),(30,896314743211597958),(31,15504023604),(34,10884056434532395089986),(35,1324114368627269641),(36,117656200593472),(37,7248191524),(38,7248453661),(39,2576128493783278118354723858382920),(40,32039153918680209994088487),(45,14429716615),(47,468425493705203782),(51,55531847458869),(54,134154714423348),(55,67076719624269),(57,79723788034088),(58,932355636938809479),(59,9195020328),(61,110510113611816),(62,990909030037299348),(63,9195003944),(65,9731907624),(67,13490004008),(68,7379346223155702169641),(69,8302034749398522765457),(70,436885452100993053),(71,32644391690834856225513489),(72,15101075613),(73,8523358237),(78,12952600628),(79,123708816728197),(80,8117504253867792375965),(81,4462617919213631675222523984871477),(82,7933059333877411152004),(84,117660696969302),(85,140202833731774),(86,32040113279987428610187304),(87,1182081069604059418390190195560087866774667280),(91,125908443381812),(92,69825901289551),(93,1153061707440578720),(94,6174449700),(95,125906698272808),(96,12953575596),(97,1153045213423575185),(100,117112150016204),(102,135255031505111),(103,3099219652964123844614),(104,74357129229047904219488308),(105,77380661276716789212479689),(106,1044962122511687765),(107,8449599695888791928980),(108,1153045213423870109),(109,8523427206779434082451),(110,56630687997993),(111,1416263397510015100891964621844779838797611040),(114,46733875175477),(117,9371648620262064889941),(120,2150175601326982523293919311396896),(121,572014332582895624),(122,544751652071309446774061629493),(124,10000425012),(126,1099002018432000147),(127,117107988783156),(129,10537312308),(131,10000310324),(133,14295408692),(134,55531041890309),(135,981901830580838533),(136,117108525670452),(137,117107988668468),(138,7822122130718134927413),(147,1639361395613409321),(148,262470492369517729969126883367),(149,262470492295739760873408970758),(150,864796144500572213),(152,1035951623716372582),(153,9371846795141497995361),(155,486445391383535689),(156,1144030860094898205),(158,138000387440692),(159,1108003720128962695),(160,1008922871139590228),(162,123160135065756),(164,59926940852244),(165,14295498899),(168,1148541614736187585),(170,69826908004414),(172,8523096087),(173,15101239453),(175,6375874583),(176,105565801275548),(177,67077122334797),(178,8275485593014081778220100504617026),(180,4362502177),(187,53332622417937),(189,53330676359185),(190,5756032722676344234012),(194,140750441652369),(196,7933000780483373375529),(201,35727302772601214019479857439511208068),(202,118207298977924),(203,572014332448677958),(204,1044926384022028328),(207,8523364146483743998084),(210,1148541615004549206),(212,8052379083746471807875246555832326),(213,722988418740655753939327975428),(214,10773348923201055662084),(215,10805567553),(216,95118829191208),(217,95118829854760),(218,125905692565544),(219,90718635196456),(220,9408879935014238224577),(221,125905155432488),(222,140200686092463),(223,125905692565556),(224,29319845731931171890667552),(225,1144030867007217736),(226,774709854475821097),(227,1026915284114505769),(228,1098998719897116820),(229,1026915284114505781),(231,1153061705292841117),(234,40805157536115261268631572),(235,67075779764269),(236,11745419304),(237,96218475716648),(238,1148541614937571529),(239,11208286248),(240,15503515688),(241,69521647351997886754103337),(245,1035923583015108649),(246,40545916528959929167898539037855129670),(248,6174646341),(249,17114652865),(252,486445941139087401),(256,97317987590184),(257,6510305312),(258,8707732500884695056524),(259,1144049559577722932),(260,792724804889280552),(261,1044931881714614312),(262,1148544353179172897),(263,4685941398223551012872),(264,1044931881580167208),(265,1148545463832297670),(267,1148515765876817952),(268,140754602934444),(269,17614096561584327188257083269163991089),(270,631410173945032399762116747316),(271,1769972931565568044),(274,414377899861377029),(275,105565801275445),(276,35667148993257142550298631),(277,140202094542912),(278,12483674284),(280,35737685041184),(281,123154966519841),(282,134151425646644),(283,778331),(286,9445746397715468255439),(287,1153052362061512877),(293,15906668685),(294,80273342496854),(298,35737148137504),(301,8523210791),(304,869283245211688981),(305,69822545502228),(306,77078282337941882249027756),(307,314470321470447075263718572076),(308,62871743399174749788635270),(309,1035937875927834652),(311,1153061705090981983),(312,1153051262549614759),(313,2150158270771006118245676328681492),(314,118209446723647),(317,1013427578130792464),(325,106114751782952),(326,97318524297256),(327,11879702568),(328,69825297309743),(329,4685945929314257789010),(330,106114751766568),(331,11879686184),(335,106114751537192),(336,15638011944),(337,11879456808),(342,122060220711091),(343,88859885128365020432351272),(344,1466420),(345,12550823988),(346,12013690932),(349,945858736420978835),(350,15369674953),(357,103365100077108),(358,7248191508),(359,10537279621),(360,1098976176620339252),(361,9002853371271070253108),(362,16510337076),(363,1556646),(367,69826907979838),(369,53332153114692),(370,1315893708569132548068715563213403113769811972),(372,1148555360443310255),(373,1148541613930717344),(374,69825498636335),(375,15638241320),(377,1108019661637845044),(378,12953460776),(379,106115557081245),(380,262472608174210033102104985606),(381,140202833797292),(382,1153061709118554284),(384,4685950432362250117182),(385,125905154768936),(387,1013427578130890780),(392,69823350833199),(396,959323902012989481),(397,76774168945773310303076384),(398,4021840609816753848364),(400,122060220301364),(405,9408947493956987920574),(408,3837386676580475330592),(410,15436791927),(411,32946918298147842523758608),(412,33551455035463848864268334),(413,1026930676673093660),(415,1008927827197304988),(416,14295392392),(417,1044961014141591605),(419,140203236147375),(420,32946918338680239438708780),(422,127006546477231),(423,80273342496835),(424,436895898267099168),(425,14647246270964299276292),(426,1153027620231053457),(427,9445795941160532385968),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(433,3726625152293264719880),(435,87970863521927),(437,69826907742255),(439,1148548762098712766),(440,64080189607920670641651785),(441,257522056647699684106539704326),(442,572014334193311791),(443,11953940565911115702276),(447,32039965697035886888763408),(449,122060220711059),(451,950345842971263121),(452,8302025743298712567953),(454,77379812758006898846072968),(455,1026932878649892996),(456,1026937276696404100),(457,128108608659496),(462,2576168108166656024956687278940204),(465,1098999269653364893),(466,15638257704),(467,1013427578131193941),(468,1144024263025139784),(471,604184865318429929678664278057),(474,9076843046387410583592),(476,1044941227563221032),(478,631423777496863938071231873190),(479,1035941177416278150),(480,1035945575865442438),(482,110514207752232),(483,1013427578131185728),(484,15503728812),(488,864746109674258496),(489,905332389907071057),(491,135800760025172),(492,116558702321757),(493,468412297619251205),(494,1044962122311327879),(496,628933389016735290321900470288),(497,7084301905715446415400),(501,8449626716385903411240),(502,1153061709118496958),(503,103915527053364),(504,15053020595190753755202),(506,112709740839044),(508,8560081973906408382504),(509,113809252466820),(510,574473699359210129509103747205),(511,7248551965),(512,120406322233476),(513,64078455492399794330853416),(514,981902929958609095),(516,9445804950009255952588),(518,77379554490081816338759708),(519,15905234980),(521,140203236565158),(523,9408969986661927780404),(524,77380661339775981498007756),(525,14295531572),(526,8523669551),(527,1148544913740734662),(532,66800826302577616448790664),(534,864776898885722176),(540,8523472967),(542,1153061709118423233),(545,4021840607618468773892),(548,1148541614467702977),(552,127008962699471),(559,15053115179580162408514),(564,67626139557933),(570,70126220946838673094656133),(571,17114554583),(577,1013427027905683604),(587,1013427578131193942),(593,74357940935342691024519315),(602,117111142899764),(604,120960574849172),(608,1130537661654278292),(610,4058752127208572772435),(611,9445881514501724569791),(613,51682885550102),(615,1824030971037630470),(618,14899929286),(621,123709488226505),(624,8302030245798761529416),(625,139645896450142),(626,8449599697538193727694),(627,941309501624582152),(628,53332488675393),(629,3837314620635906121735),(633,572013232198787134),(634,554003234286264358),(635,9372053998112517767366),(639,123705862881296),(641,436899197472735261),(643,954848889419759649),(645,140203236565190),(649,436891499951816733),(652,7121298999746992775313),(672,314473646569884865102522949700),(675,572010484829167648),(692,1148536116775346377),(698,15101075528),(704,1153056757490630844),(712,140203236565185),(714,81922609545268),(716,15436906723),(718,95668518756404),(720,2474746158441767312161170423955500),(722,1044961022799355956),(723,1013431426018943123),(726,125907840344228),(731,1062977070777794724),(734,1071984270166614182),(737,134705476960309),(738,4362469423),(743,140202833797313),(744,117111747322013),(745,11141111895),(756,35667112162827638801768480),(762,3726571094802407170056),(765,1144038014773264510),(769,1153045214564819104),(774,8302016735550037934284),(775,14647097636781151133702),(779,105015374389413),(780,745557),(781,17114218668),(782,727940178934488086356751859717),(783,8302030241949530955840),(792,130307430383788),(796,1648378493358686254),(797,1648386740299874350),(803,9408884439714182652111),(807,1044952225297277064),(808,1031448024021835924),(809,959377232287211665),(812,14295769245),(815,123709353918621),(822,69825297104947),(832,2150158270771006118245676664299552),(835,32040113279991276968091689),(840,17114341523),(847,16443547700),(848,16443416628),(850,831925025839625061987854589985),(867,17114341554),(868,69826907979835),(869,9408879935014238273736),(871,12751806599),(872,53332622876701),(873,139654822838458),(883,74355948470745615372197924),(884,69826371108911),(891,1153061708313116862),(892,11140603936),(899,3099179116718851145732),(900,10537279540),(901,1148541615004549255),(902,1148544913673625776),(904,1751958533056086060),(905,35738288988177),(906,1842008532686258180),(908,9408884439714115485872),(909,29140078370836),(910,1008892638194090080),(912,77380661420849021664755887),(913,1144040764491153513),(916,1107994921686679684),(917,436896997912944672),(918,123705863176220),(919,959364588843016244),(920,53332622925856),(921,262471398990104467996261335084),(922,12953534641),(925,3219749),(926,3252517),(927,17114341428),(928,1153045213960839328),(931,3252519),(933,3350823),(934,117112082825268),(935,14352044320389790793794),(936,1783483730447679532),(937,1819512527466643500),(938,1842030525603495980),(941,140203236270257),(943,14499618272979467206722),(944,14942340130748496445506),(945,140750441676957),(947,3252549),(948,3318085),(953,140203236532443),(954,1031448024156020871),(955,14610298737421724516418),(956,3837359656632179826705),(960,3318097),(961,135252883685548),(963,1098976177224319028),(964,80273342496875),(966,1026900988382969956),(967,900800198816596040),(969,954843394345042004),(970,73751559406502079957729332),(973,864771401797632064),(976,1143994578694602878),(979,963850593599782998),(980,1035908187637710950),(981,1008886589873487968),(983,69826371133527),(985,17114169396),(987,125905088446516),(988,657604719426961424),(996,436884902143926289),(998,124805576818740),(1000,103915594154037),(1015,17181450397),(1017,17114316852),(1018,1148555359906676908),(1019,77077544427583856064520274),(1020,4058752127208774099017),(1023,1148553157460459686),(1024,959382182840803380),(1030,2150175606767148711559750597574688),(1041,118207835955252),(1043,117109935079476),(1045,968391031362986036),(1048,8117526774614909304884),(1049,10738622516),(1050,123704789999668),(1051,959376132037197876),(1053,1031441425809973298),(1063,954848892909838389),(1066,468429891147571241),(1068,127008694149255),(1070,125357748199465),(1071,8117526774614707970100),(1072,262463237560086321246666539012),(1073,14899929301),(1074,262463238002839702564625350662),(1078,16510214196),(1086,15369019444),(1093,9003019983562870620212),(1099,77078024051996352979517612),(1104,123709488275657),(1108,97867675975782),(1111,14905446628855839531040),(1115,1153047412447191216),(1116,463924093772251215),(1117,51682885672982),(1118,6778691661),(1119,69825297276990),(1120,66498779337648090234650756),(1121,463922444504735766),(1122,1153061708313116883),(1123,66498963579883003948712076),(1124,51682885394454),(1125,17114120244),(1126,123709353599112),(1127,1040476),(1128,15503581236),(1129,4353927054535982620742),(1131,117110606282804),(1132,1148541614467686593),(1135,127008023134409),(1136,69826908110942),(1137,968384434159108228),(1139,968384434159198353),(1140,69826908110910),(1141,1941631),(1142,122060220735623),(1144,1035953273654026336),(1145,8523726910),(1149,67074571878445),(1150,990909030104334388),(1151,14429765684),(1152,1153045214430568608),(1153,130857454854310),(1154,137999716352052),(1156,127008023134343),(1159,262470492037476332793191841836),(1160,1108012517094449353),(1161,16510238783),(1162,135253286101044),(1163,17114316978),(1166,53332018634781),(1167,3837377671029682577413),(1169,8560257636834548449415),(1170,64080447601127274584899666),(1174,4685941398223551012902),(1175,17114325164),(1176,69823768085962437826478144),(1177,954851638131720256),(1180,468430992873914404),(1181,88521222914112),(1182,106113677393948),(1184,4353900032388126728239),(1185,135800693096500),(1186,1099004218328064201),(1187,112710479159430),(1190,495452590638293065),(1192,200119304355884),(1193,14429864102),(1194,85771571437601),(1195,8188076061),(1196,959379434061930644),(1197,110511657222289),(1198,999917328266403985),(1200,1114133),(1201,87971467427973),(1202,7822068051783042080809),(1205,50583239565332),(1207,69823350833184),(1209,2150190453584585897409895756611588),(1210,9002970490152766119957),(1211,262473514794756239832910438404),(1213,572010484829143110),(1217,3837377660034230853670),(1218,1099008066954502308),(1219,8523710556),(1223,140203303690433),(1225,140204578291884),(1226,122407650382625127550009410),(1232,53332488560657),(1236,6174449684),(1238,29140413947945),(1240,117108727062664),(1241,753747),(1242,6174711876),(1243,382843355278901268),(1245,108307600261140),(1248,140202833797265),(1250,127008023158919),(1251,1108012517295775942),(1252,3726571094801937383432),(1253,62870636653085369849487502),(1254,55531511652393),(1255,1107967426311921696),(1256,7674624745370176069774),(1257,9224480056518695886995),(1258,468400752277233669),(1260,8523726942),(1265,35736879628305),(1266,554007631661555782),(1268,572010484829118496),(1269,1098996520874180756),(1270,8523538497),(1271,8187977757),(1272,125909182521477),(1273,47834460299284),(1276,13825794191),(1277,4058752127208035762198),(1280,139650863194285),(1281,66497856833787026402869393),(1282,1010191112280821755587106193452),(1285,14430027923),(1286,3800484189480675614761),(1289,1013427027099844741),(1290,572024229798355023),(1293,135253286338695),(1294,314470321470415540720478142508),(1295,4353900032387120152614),(1299,11208491143),(1301,3837386689776091471910),(1302,8523653165),(1305,1153045214095073440),(1307,9445746396066401747101),(1308,110511657296005),(1309,4990044759106894469259077324824638),(1311,9076599781630398881865),(1312,1310853),(1315,127006345150639),(1316,9445877007603427811493),(1317,463926292795432998),(1319,35667149065317487514796054),(1320,1810559),(1321,1035945022283628572),(1322,8523595838),(1323,8523538494),(1324,140200686010534),(1328,126457259827241),(1329,463918595878494230),(1330,1035944471051419677),(1332,14966317118),(1337,140202833797318),(1345,35667370430758768689618982),(1346,69827176357953),(1347,1144019871287713966),(1350,9445881521099733713007),(1351,1859774),(1357,9039863975001919627396),(1360,1062976521022120100),(1362,8301827554674377588872),(1367,126459139653737),(1372,9445881518900173586611),(1373,4095636594410358423596),(1374,12819341489),(1377,1144000075715485749),(1378,9445881518899099844780),(1379,463922444504809545),(1380,6510329885),(1381,9445804950009323200717),(1382,671086927717965897),(1386,1098995421160833093),(1387,8523358240),(1390,1026935627428962436),(1393,454905898461274129),(1394,14942340133497879494722),(1395,9371972920119111884869),(1396,3959857172),(1397,1144039663100477545),(1398,1026937276695650388),(1400,140202833838287),(1401,4949492321115697447272464794386473),(1405,1031444175731146949),(1407,55528894382121),(1409,1008892086961569857),(1411,140752589668497),(1413,140202833797267),(1415,127008492937417),(1417,14295302277),(1418,1008923424519667808),(1419,53332421550112),(1420,1103499020117516429),(1421,468430991934496847),(1424,572010485097603104),(1425,74357424376962982666829972),(1426,495452590436827177),(1427,14161526950),(1434,69826908004411),(1435,53332018855968),(1436,107),(1437,53331616145440),(1439,544758000333995134207485255828),(1441,4362461201),(1442,753723),(1443,572024230804594735),(1444,4058752127208505663561),(1445,53332153114644),(1447,743151115872550920),(1450,262470492148165809933201719312),(1452,1026879545892315177),(1456,57181383303245),(1457,53331481927712),(1458,139653010940109),(1460,35667149065323536305479753),(1461,35667149065323536439697440),(1464,1148544913472233662),(1465,1144000075715584033),(1467,14610298739071461736514),(1468,1148544913740849353),(1469,4353900032388327727111),(1472,8188108845),(1473,69823350923296),(1476,4362559520),(1477,864776896872185889),(1480,127008694264015),(1481,6174416941),(1482,1148555359436914878),(1484,60480052568102),(1485,8523620414),(1487,752158315597078536),(1488,7674566190327676338225),(1491,14429765779),(1492,9445804952206936744081),(1493,1144020420103487504),(1495,73752740119739232385466516),(1496,35667149065323534828773383),(1497,4362469405),(1498,5704917069),(1502,1153049061915754605),(1503,53332622876704),(1505,9408947490659057287334),(1506,14905446628855839596585),(1507,120960574365829),(1510,1148544913472413897),(1512,8449622212787215507604),(1513,118211594494087),(1514,752158315127275528),(1518,116004651442244),(1519,113261375807631),(1520,1148548761762906278),(1525,53332622442525),(1526,122408425186410819356295234),(1527,631424986976031819071848169606),(1542,1148545463630962895),(1543,66498484090639526938181777),(1545,2555838656236901012812690897838146),(1546,2056284),(1548,17047404663),(1549,1067478469435760772),(1551,4353900032388126875727),(1552,1765480330611507246),(1553,6510092336),(1554,802216581217963559589350285382),(1555,140202431144134),(1557,631423777164660349730556706854),(1558,1182081069604079713180101155827970467391127618),(1559,1107989973884280967),(1560,1751958533525987372),(1566,55531511914569),(1567,8560320621249774919701),(1568,572014883949437010),(1571,1026930679089012800),(1572,135251876806791),(1574,8523620381),(1576,14430027942),(1578,74357424376964632605687942),(1582,1035937878343753792),(1584,62870636653085369849487496),(1585,1144040762612105321),(1586,53332488675408),(1588,572013784035156041),(1590,8523620437),(1592,53332153073729),(1595,69825297309758),(1596,135254360367302),(1597,77380661402830222222934182),(1598,70126110207819738898407560),(1599,1004359347591520278),(1604,1783483730917580844),(1605,53332421566496),(1607,1153045214564786336),(1608,6510256195),(1613,160630559239959005243519546030396255813636),(1614,1153045214564942025),(1617,4538394495273078022217),(1619,1004359347591594057),(1620,609138438975003871660595593416),(1622,1153061709118496990),(1626,17114341542),(1627,1035941177416278206),(1629,1044958822098567304),(1634,14429528199),(1635,135254360342735),(1637,14295834757),(1638,1098995421161300116),(1640,292768063391268881),(1643,53330676531248),(1644,69825498636350),(1649,16846143703),(1656,35737349365777),(1658,123709488226439),(1659,13490192519),(1660,8188076117),(1662,16510140563),(1663,12012920852),(1666,1153045214564843713),(1669,127008023060627),(1670,127006345150630),(1671,126459138875433),(1674,1049465172316979241),(1675,53330676531229),(1677,118210252128422),(1678,15100780692),(1680,6510092350),(1681,12818587713),(1683,1044947826982289544),(1688,123314344747336099095494722),(1691,74357424422001727719497865),(1692,76775349870719781553152165),(1696,1941626),(1699,6510256196),(1701,463926291520200745),(1703,53332622778385),(1704,1639370194458026028),(1708,7822068051783578886153),(1709,4362584093),(1711,9408965512754617655486),(1712,53332622712861),(1714,101553347930352102320373776),(1715,35736879603729),(1716,16443228326),(1718,54432000286740),(1728,831924723608170158329017245737),(1733,53331213131793),(1734,9445746397714998100125),(1735,139652338819167),(1737,1144031959606591520),(1740,53332622811168),(1742,8523620417),(1743,1144037465621504206),(1752,135252883652780),(1754,1008926177124515936),(1757,14899929298),(1758,14899929235),(1759,17047535735),(1762,8707908163811694452869),(1764,572004986935435337),(1765,117111747141780),(1767,123314344747336098625716290),(1769,118207835963539),(1770,50583239565341),(1771,5704687645),(1773,963875880353570880),(1775,120960574890117),(1778,9445881521099197178046),(1780,954851642225360912),(1782,572013783632502857),(1785,2150158270771006118244577152737324),(1788,51133398310982),(1790,1035946126091026566),(1793,35667149065323535231688772),(1794,4362584081),(1797,1044949476249747601),(1798,2150190453584401461496005454520324),(1801,2150170653798176453410861072367660),(1802,76775866208406612676559014),(1804,50583239294995),(1805,7248502869),(1812,1035941177416278183),(1813,633902377621617324592832430214),(1814,13221240917),(1815,1040492),(1820,53332488618063),(1822,572010485164728400),(1824,9445746396066402181280),(1826,1810483),(1827,55531847458889),(1828,3959857188),(1832,9076766438458326548575),(1833,531484135765237830),(1834,2150098845719447346883892655210500),(1838,884795),(1843,12818325536),(1844,14905541226988472623148),(1845,55531042054173),(1850,50581091942420),(1851,4362412049),(1852,9371959419221404950654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c2f283430f19 0xd7c1ad841f0f52 0x34126421d843a 0xc6210ec21d0843) (w 0x1e343a683c50bca 0x1ea410e8793057a 0xd741af8359083e 0xc7c2c0421d86b6)) (q (w 0x1bfc18f8c7a883f 0x2ae416c44278d6e 0x15945f0442b8d6e 0x734213879b1a46) (w 0x1e9c4a68a4b0c66 0x16fc1fd84011bfa 0x10063d5821d0f1e 0x109e37f82f5039d))) (q (q (w 0x10d605e89750591 0xfac2d9819b081d 0xd7c1ac869d05de 0x100410987a887d7) (w 0x38f2109c35b06be 0x1ae425f87a709fa 0x1e9a207c3590cfa 0x18cc3d786e31ca2)) (q (w 0xd741af840f0bae 0x932207c6c106b6 0x1ea43c68633129a 0x11064758660886f) (w 0x10dc204870505ea 0x362c00d8105081e 0x1e3410987a10d4e 0x15ac1fa848907d6)))) (q (q (q (w 0x1ee423083c307f6 0x31a46fe87a687eb 0x15ac3d484010f42 0xfee1f5878d0786) (w 0x32c04b81cb0421 0x4140bf840f08aa 0x20c3538c4d0036 0x84c1fa87a10546)) (q (w 0xfac3c683fb074a 0x33c43dc42138ad6 0x9dc17a82a30f36 0x84c3d5865f0036) (w 0xd641ad83c50f1e 0xfee355824c87eb 0xd945b0851d011d 0x1d5c57282870c46))) (q (q (w 0x1d4c3a8871106a6 0xc3c18583330462 0x6543d38d5b02d6 0x17c43c4834f123e) (w 0x197c00d83eb0f1a 0x1e3c10987ab07f6 0x6e1ac835b078a 0xc2418f8a570f41)) (q (w 0x63c381834b049a 0x1eac1fa801b0f36 0xd6c1e2878f0426 0xaf43c7401b86b2) (w 0x23e2f985f70f1a 0x188436f89750599 0x1a7421a819b0b76 0xd641ae83190f1a))))) (q (q (q (q (w 0x6e00d808f06be 0x12f2047c2b111ad 0x6c08586a106ba 0x8743d0401b86b2) (w 0x1e4c2fb878f18da 0x6c3c984210036 0x1eac01c824c8427 0x84e00d87930426)) (q (w 0x100c3d486bb0769 0x6543d3800d0bc6 0xd6c00d879306be 0xe945e1401b8426) (w 0xd6c2eb421383c2 0xe943d0835f0c7a 0x93634e85ba843b 0xb041b986790451))) (q (q (w 0x10cc11b81c0869f 0x2a9211bc5770afa 0xd661518187830e 0x6a1adc39b055d) (w 0xce019835f974e 0x8a1afc07f06bd 0x21c0cc4365810e 0xed60ef801a86e7)) (q (w 0xf1614b828f0459 0x31421f5c50d0dbd 0x3c1fe43f583be 0x21c15083e487f7) (w 0x100667e801a87fb 0x2962201c1df0855 0xe142db440983c2 0x2b943a9440f8c56)))) (q (q (q (w 0x32c02a80c68843 0x10ce03f8a1280ab 0x10d609286cf0035 0xb7418486971475) (w 0x10de35d81e105ae 0x1dc00d44458d4e 0x1544222444d824a 0x4034861c888b)) (q (w 0x6b2000c74706a6 0x39240d6c2c3004e 0x116639d821f0552 0x16c231c0f70035) (w 0x11960c081211482 0x24ca233c1b30411 0x1fc52081230212 0x122618984f288db))) (q (q (w 0xb5a247c0770149 0x331c65b449183be 0x126e35e849918f2 0x49435e8d370f25) (w 0x220c499846d00b6 0x12960418124893f 0x4940908cc508c5 0x12a607d801a88c7)) (q (w 0x1eaa256cc271b69 0x36d2258c82b096a 0x1a8408889590392 0x12ce2f983188223) (w 0x2e9c48b832503d5 0x1e400d8d0b0572 0x12d60918081010e 0x1a6434a83bd09a9)))))) (q (q (q (q (q (w 0xef635a88df0762 0x36ea097c12f0575 0x126423b8db50ac6 0x1a8215dc883111e) (w 0x333434e889b0966 0x198225ec1050932 0x8741d2812f078a 0x1ad4370863d1212)) (q (w 0x8747148952843b 0x306c56e8c79097a 0x372c087869d0972 0xfcc1fb8ccd0a56) (w 0x41435a84990576 0x7aa087c883111e 0xe1425c421d91da 0x2a345cc42bb8a56))) (q (q (w 0x32d436381cd0d26 0x1b1a1c2c31f0d6e 0x7ac16c43f78d26 0x23c624879502c2) (w 0x42c00586b70562 0x1a0c445408f8d42 0x6420b0c5bf11be 0x12f609181210106)) (q (w 0x1ca225fc07f1625 0x38407d810b19fe 0xca463c84bf097a 0x27e421280c4897b) (w 0xa84151802307ce 0x3160c8847907e6 0x2921f3c1df1969 0x1264253884308da)))) (q (q (q (w 0x23f419f83de884b 0x12646138db506f2 0x1664251433f8ad2 0xaf415a8baf0762) (w 0xecc41888e3106e 0x1ad43508801067e 0xf5425642b58932 0x12c219fc56906f2)) (q (w 0x1ad415a833f027e 0xad61c589ea827f 0x12640078cc50149 0xf5654d84b8867f) (w 0x11b60078499091d 0x48a0e2cd390389 0xee4247c1df162a 0xadc1e244a38542))) (q (q (w 0x12c64a98023095b 0xdee1bd86051a4d 0xb2a266c44b1c51 0x3152268c107036e) (w 0x16463c44d38932 0x13b60f0835e89af 0x2e9c16d826d03d5 0x185c011426d8572)) (q (w 0x8b2277c2d705ba 0x24bc15b82d703b2 0xa5c10844f18c36 0x1d2c2a8835a89e7) (w 0x37b40cb84f987e2 0x2e444f885b0736 0x123e24780228a1f 0x143c43a80870945))))) (q (q (q (q (w 0x27b4421800d1106 0xaf418c889a8947 0x128c006888310ea 0x143e4f688430016) (w 0x37b43bb855106a5 0x2e4287839b032e 0x148e44f885b0d56 0x7fc0e88d81121d)) (q (w 0x1a472481fb079e 0x227c3a7877d0342 0x37b40cb852310b6 0x128c05c850f0736) (w 0x1a64f688430016 0xaf4441848d1881 0x16fc47885eb10ea 0xc0c3db406980d2))) (q (q (w 0x1a4222889c83f7 0x1dc03f8400888b 0x2c4f688428803 0x26b421d8aba8947) (w 0x238425188c90996 0x11142a886c90522 0x1eaa21dc6ab00d2 0x8bc15c8753099e)) (q (w 0x46408b83c905b6 0xc242e981e90876 0x295c14886c91086 0x227c42d8551150a) (w 0x1a444e86bb0d82 0x20c08e40698d56 0x220c4f987de822f 0x10ee070810b0206)))) (q (q (q (w 0x11160f083a50045 0x128e10881b509e1 0x22745cc889b05de 0x9f43e08083088a) (w 0x171413b825704a2 0x11162f9898284fb 0x210c13e82790b89 0x228a267c0691146)) (q (w 0x133c287c06903e6 0x226c15e88748a47 0x220c3558b991506 0x146c73a452d801a) (w 0xfdc379452f81da 0x14b41fbc6330dfe 0x7442f686b7063e 0x1a44518523113a))) (q (q (w 0x1adc1fb4523899e 0x14b40e68cb487ef 0x133c03488a307ee 0x8440da8db087ef) (w 0x23c443a808705ea 0x1adc1fb85e30bd6 0x148c12780691146 0x228c18f889d099e)) (q (w 0x48a1fbc4cf00d2 0x14de1f38b15010e 0x6c14a807f08cd 0x1a5c34c82b9112e) (w 0x10241f381e10d0a 0x93c267852307ee 0x357a1fbc0691146 0x1a4c0e6852d0c66))))))) (q (q (q (q (q (q (w 0x1adc18f86c7196a 0x22742f680691146 0x31fc5f044098a1e 0x1a465a88a288cf) (w 0x66c29744cf839a 0x220c0e782110fbe 0x23c437f82bd05ea 0x2c03488a30bc6)) (q (w 0x148e20480870a1e 0x148c00685371105 0x102403488a310ea 0x1adc18f832a8813) (w 0x18cc33a8ac70a66 0x228c355852d0b9a 0xe6c2f584cf00d2 0xcae287889d0812))) (q (q (w 0x2b1c22c843f1841 0x1a444f852d1496 0x84c44e440987ee 0x1adc34b82b10812) (w 0x226a109c0691146 0x2c54525840903f6 0xb740f081df113a 0x3444186b70426)) (q (w 0x1a445184f1045e 0x18f40f089028427 0x4640674409874a 0xa9c6ad82c10586) (w 0x232c16b82dd0612 0x3403488a30d6e 0x84a267c32b1086 0xe6c26781cd143e)))) (q (q (q (w 0x1a44518409113a 0x293c44e42138d56 0x133e35581cd03c2 0x1d7c10f805f1689) (w 0x18ec497879d045e 0x18cc249843f08ce 0xe6c4fd8a631186 0x119c204889c88cf)) (q (w 0x227c42d8213099e 0x84e03488a307ee 0x21d404382a1091d 0x84e00688830426) (w 0x17ac43a80870945 0x178c0f0889d11e2 0x123c2008022891f 0x228c35b82130bc6))) (q (q (w 0x104c44d421380d2 0x1a427888a2891f 0x133e35b87fe8947 0x84e10982970945) (w 0x57e531815f158d 0x142c316899317dd 0x104c0f381e91542 0x210c261815f113a)) (q (w 0x1a445186b70656 0x2272251c2bd10ea 0x12cc441450f82be 0x9fc49786e68a47) (w 0xa9c20a831d045e 0x1adc16080bd1c92 0x143e550850e8a5b 0x228c310852d0336))))) (q (q (q (q (w 0xcac42183f700d2 0x226c15e88750bee 0x18b4287452d8426 0x12c0cd84a3125e) (w 0x226c15e88750a5a 0x84c03488a30a46 0x128e441832b1086 0x298460f83a11849)) (q (w 0x1d843b48875113a 0x10543cb82bd1542 0x25440cd889b0c42 0x26b457f86d90db6) (w 0x19c433a84930582 0x216c44184a30cf2 0xe863558213113e 0xafe0ce82bf0b41))) (q (q (w 0x8bc251c9930fe9 0xafc724831d03ce 0x108215fc89d0daa 0xafc0258e5d033a) (w 0xe5428b84c90a66 0x18f4209850b136a 0x17b444d889d187e 0x3424685e30be6)) (q (w 0x228c44f885b0742 0x1aac10983f700d2 0x226c01f889c8097 0xafe10985f30bda) (w 0x1a445186b705e5 0x1a84070832b0743 0x12c15f800d1106 0xcac21d83a08097)))) (q (q (q (w 0xafc00688830d42 0x7345a785b8857f 0xcae20985970bf2 0x2ba40d184150639) (w 0xb2438d82cd1352 0xfdc109804b057e 0xafe33786d88097 0x1ec1d0c4ef0331)) (q (w 0x250470943f783be 0x287437288d311c2 0x10ee36086ad0b26 0x69e31281a70b51) (w 0x228c42181f31139 0x220c57d824c8a1f 0xb0c1c282611136 0xa9c18f8a8f0016))) (q (q (w 0xd2c12082490d8e 0x1cd411685610ac6 0x1a4c15b82e9087a 0x7cc44e831f0d8e) (w 0x93635a841f0d6a 0xee2130c19b0411 0x1ee03d82a103be 0x15c11681b10421)) (q (w 0x18f40f541db83b6 0x1b1c34982e90de6 0x10f635a831f05ae 0x10ae32281d90855) (w 0x36f20dec7d10379 0xd7c00d8a0b099a 0x6a1afc07700fe 0x4e00980170032)))))) (q (q (q (q (q (w 0x199a00bc9150641 0x66177862d052e 0x6a11ec46f0479 0x14c2266c9f10eea) (w 0x238c65d837d08ee 0x120415083fd010e 0x2b2a1bec1831616 0x8fc13245238bf2)) (q (w 0x99631e8719047f 0x112622484770025 0x4a0edc1db0415 0x5460c7874102a2) (w 0x14b628f85590b15 0x14be23d862f0cc5 0x4a298c7410025 0x1d042c4846f0a3e))) (q (q (w 0x113229bc18f1a0a 0x10ce0c7814b0866 0x11365198e410a61 0xadc0308b9f1a19) (w 0x10d413b87351426 0x10d60c7814b0696 0x28cc51b80d90025 0x6d42da40d9831e)) (q (w 0x1fe03f801a8a63 0x6cc1da454380ee 0xae42a144ef89de 0x153607c82f28a93) (w 0xbcc46581070769 0x8221dac6b70a9a 0x23fa039c1df00e6 0x20c630455583be)))) (q (q (q (w 0x15a66ed883e8acb 0x7a2bcc04b111d 0x1bd200fc0e70956 0x162e35a858999c6) (w 0x5cc002850d046d 0xed634f83b48b1f 0xcbc1298b8901e1 0x21c41998b630b3f)) (q (w 0x13c411788531112 0x1fc10845a182e6 0x1674169828f03b6 0x1a7c11a82ef0206) (w 0xf6411b407f8606 0x163c2d041db90a6 0xac451f8884846f 0x16da169c6b7076a))) (q (q (w 0xbbc31681b51c5a 0x168e22b8e388b43 0x391c42285a109e1 0x8de11b883f107a) (w 0xe7c03180a700a5 0xbbc307889b16f6 0xb3c10887c11912 0x6c16185430366)) (q (w 0x124415382b9039a 0x216c184891705ae 0x13c414b822f113e 0x18e041823280a7) (w 0x38438e804310c1 0xcbc0b38063023a 0x9f4278822f00a6 0x17ac354889f10b6))))) (q (q (q (q (w 0x210c6eb87df0056 0x39ac2ce87de80a7 0x1ecc436889b0362 0x223c02986b5076a) (w 0x21d444e85eb001a 0x4a029c2371106 0x11dc11e81830c06 0xefa031c55d0dfa)) (q (w 0x135411e86991436 0xc2470240a79b76 0x2704031858b0f5a 0x14c6eb855d0dfa) (w 0x1bd4366860c80c7 0xd620d9c6fd0156 0x381413d8083012e 0x363410c81b30612))) (q (q (w 0x6ce0c186b70dfa 0x13c400c83910141 0x69423d8529013e 0x375c18386fd0366) (w 0x18e029803900c6 0x4c3018167065d 0x11dc2c5823d0612 0x286029855d0dfa)) (q (w 0x6ac390802109cd 0x1cf42ce8943120a 0xc1c5bb819b0206 0x30f449c8e030c42) (w 0xda42c981371cd6 0x225437e80b71122 0x21cc01c85eb10ae 0x18c05083350262)))) (q (q (q (w 0x29a010c0530072 0x18e35a855d0dfa 0x97423381191935 0x1fe42e68027039a) (w 0x19d424a82c10586 0x1b84169815f0cf2 0x1aa42f588531112 0x221c05088810736)) (q (w 0xf1a010c02110e2 0x86010805300c6 0x9e00d854312c5 0x15ca029c4270fb1) (w 0x18e6b6845716d2 0x150c27884ef0421 0x391c3f0869105de 0x73c00586b51bae))) (q (q (w 0x38aa050c6ff05ea 0xf9c0b68bbf0a66 0x1bfc0508053063e 0x8437f824d0042) (w 0xdc2029c0210b9e 0x10ac1a582f707b2 0xbd435a831f083e 0x220c43880210dfe)) (q (w 0x14e01085cf00a6 0x1a440cd85430421 0x143413580ed1cea 0x1bfc17a8213039e) (w 0xca4115800d0bc6 0x112050c0530042 0x24941578d990926 0x1f6c0a0816d1676)))))))) (q (q (q (q (q (q (q (w 0x220c4298889039e 0x1bfc43885eb0736 0x284443888105ea 0x36c2029c0530042) (w 0xc7c1a582950516 0x14c380818f0d6e 0x86010800b0042 0x31f407b80c50809)) (q (w 0xa5c1fc81b509de 0x12d427884770542 0x8404386b5024a 0x32741be858c80a7) (w 0x14c2ae84810dfa 0xc7416640538042 0x163c2bc40a195d2 0x60c18340a780a6))) (q (q (w 0x60c0438124818b 0xe346eb80c481db 0xa84240808707fa 0x14c05380210dfa) (w 0x25dc5da8c64814f 0xb8c5a588b90052 0x123442483c30c32 0x210442185e50a1a)) (q (w 0x29c42383c70ad2 0x76a014c0530042 0x29e41f87db02f2 0x2e241978b1b1be5) (w 0x366411883330e62 0x22240a0817318e2 0x2204443888310a6 0xa4029883f018b)))) (q (q (q (w 0x108c2d886308233 0x9dc3338211048a 0x1bf465d816b0666 0x3b418384810542) (w 0xa441f8021010e 0xa1a08cc11900a6 0x94c22d81ab8eae 0x2e24197821b1862)) (q (w 0x366439882310666 0x22240a0817318e2 0x22041e1888310a6 0x80426741b3907e) (w 0x183445b85ad078a 0x24bc10c80ab0ab2 0x6cc24086fd0032 0x221c08c85e5110a))) (q (q (w 0xa601080530052 0x29ca029c1b109e5 0x5e2ae86b5002e 0x14a429080d30025) (w 0x34e2ae86fd193a 0x140a026c04d060d 0x14c278411982f2 0x841508029010e)) (q (w 0x14e14f85188053 0x21c108824109e1 0x1adc20f82f50542 0x8601486ff0042) (w 0x20f4014ce471089 0x78427683a08367 0x73e1c9859707ba 0x4a0edc4090041))))) (q (q (q (q (w 0x1a3c132864708f6 0x1dcc37e855d195a 0x69414b852e8403 0x176434786f105fa) (w 0xe9431e86b303c2 0xc2c45742138dfa 0x8de0e980308437 0x303a122c0e71c31)) (q (w 0x183c430426582fe 0xef40f4826884fb 0x20f43da8099010a 0x1b1467c41e98fa6) (w 0xac40b48216850f 0x23b4083835c842f 0xa2e6dd84b51b7a 0x7ac3e9810301a1))) (q (q (w 0x1ad443688cb02da 0x275411242af8016 0xb4e5b180f0844b 0x1d8217ec31f06a9) (w 0xd6658b83511676 0x68407783db136d 0x1c744ad887486bb 0x322211bc043046e)) (q (w 0x346a1b8c30f04fa 0x26b40fb82a7039a 0x734247437d833a 0x21d403280310bea) (w 0x8dc38e889d12b6 0x1f7c1be83710086 0x140b381730466 0x375c184802b0666)))) (q (q (q (w 0x226a119cb3903b6 0x227411bc8750012 0x8cc2f685f70be6 0x308c2bc81db1846) (w 0xdf64a280128467 0xfb2119c233042d 0x1bfc3f7438d982a 0xd221c8c8470fc6)) (q (w 0x10440ce84430b46 0x351c30c86df017a 0x141c9c50d0056 0x20f21dac50d139a) (w 0xef64c788450012 0xb521dac3b503b5 0xc241da83bf8d6a 0x7fc12c804687b7))) (q (q (w 0x2efa023c1a31306 0x8ac29f88bb02ae 0x223a0ffc23307b6 0x22742f6800d049a) (w 0x7fc42181f30dfe 0xc720f9c1db0466 0x354436f41ff8822 0xc72119c50d1a8e)) (q (w 0x96636d86d90a2e 0x21d444d80090af1 0x101637f824c87b7 0x1bf435a855d0b11) (w 0x10ae0f984118612 0x1c098863305c9 0xd7413e83ed0de6 0x5a435f86690cde)))))) (q (q (q (q (q (w 0x1bf4184833304b2 0x7cc35b803910ae 0x3224187830b03b6 0x11c0e98370800f) (w 0xccc0b4810d1306 0x215c59c8c890e8e 0x2ce4215800703b6 0x8fa003c1f30072)) (q (w 0x18f41f6870d0bfe 0x8aa086c4810dfa 0x7cc00380390822 0x1a3c366837c800f) (w 0x1bd46878a610cfe 0x76c35a855d0402 0x8fe2f180ab0dfa 0x8fc098810d10e5))) (q (q (w 0x4360ed85ed0bee 0x1bf435a855d1589 0x26407080f4847f 0x9ec183871b0a52) (w 0x39dc0b3816b02d2 0xe9c11581db0666 0x8fc37e8219034a 0xe40868007045e)) (q (w 0xcb4003c30903e6 0xa1c4b98c2a83e7 0x8fe286824506ba 0x2ce435a81db077e) (w 0x188457942e59072 0x6cc36b85f90826 0x1afc5bc850d03b6 0x18f45ca836f0cfe)))) (q (q (q (w 0x7cc42182e5108e 0x1411f839085cb 0x2dc459c81db1bae 0xb9437f824d077e) (w 0xe4a11fc1f30d6a 0xd741438973088a 0xb962868245050f 0x104c38a81cd0061)) (q (w 0x8942d181b3140a 0x211c0f483c31c8e 0x59c0b8845505ca 0x375c12285770ae6) (w 0x210c41c850d077e 0x14cc0f98b3903b6 0x15842b18013080e 0xb941c84031847e))) (q (q (w 0x2ce40ed80051bae 0xefc28686ff071a 0x7cc01886ff049a 0x6ce20288428063) (w 0x9146488287108d 0xe4a0f4c1db0a1a 0x7a45e6883d1c8e 0xc7c0ed8c911672)) (q (w 0x15f407082f883d3 0xabc0f5804301a2 0x3464658b390d6a 0x20f4068803f0051) (w 0x14340ed83250516 0x3460f4800b0053 0x5c43178ba90f69 0x4c37786ed125e))))) (q (q (q (q (w 0x115418f85610ac6 0x7a629985730aee 0xcb40d9850d01a2 0x223a018c031000e) (w 0x1c018822b19ae 0x143405e4007801a 0x8aa018c1db033a 0xefa068c00d0366)) (q (w 0x3411580d10062 0xa20f5c00703e6 0x7ac014c31f03d2 0x1c06880310a1a) (w 0x1e00681f30456 0xc62ae88d90819 0x8f401884490819 0x5c6eb855d0dfa))) (q (q (w 0x340f980318456 0x375c1c84007800e 0xef404ec847013a 0x17cc2fb85ed0bc6) (w 0x17b404e40d183b6 0x211204ec1db0bee 0x178c4c788430fee 0x123435581db0be6)) (q (w 0x34604e80d10456 0x21120f4c00703e6 0x36f426641eb8016 0x4c46878a610aba) (w 0x7a400381db0bda 0x21cc24084c683e7 0x178c0f9863d0402 0x43437e81db0bee)))) (q (q (q (w 0x1e0f480070072 0x181424288e71c15 0x351c5a281fe821b 0xf320f4c50d07d6) (w 0x10541a481f50732 0x39745a280e51c92 0x39630c800504fe 0x96413e866f1761)) (q (w 0x9fc13c80e50ea2 0x282072c02b000a 0x43443a41f38a2e 0x1f043ef86a901ca) (w 0x166c6eb81e9113a 0x2ce413f8279050a 0x8ca086c1db000e 0x2d140f4c7110f22))) (q (q (w 0x399c1df41ff8a1a 0x4360868225841a 0x2d140038b9303d1 0x13d41c841e98a1a) (w 0x94412b850d0db6 0x375c59c800703d2 0x4342cd83bf03d3 0x166c28681e90052)) (q (w 0x43608681b3021a 0x2f143c081731ac9 0x7fc5a288bd1c8e 0x9e41428b390a1a) (w 0x12ac164423384fe 0x78c0d189cd047b 0x76c11982251136 0x7a2086c10d000e))))))) (q (q (q (q (q (q (w 0x78e28681db139a 0x78c014c029077d 0x43608681b30a1a 0x8343c08e471ac9) (w 0x2d1403388bd178a 0x9e413f850d03fe 0x434115888f050a 0x1c0ed800d1672)) (q (w 0x9e413f81fe80cf 0x27444e88ad021b 0x76c03385ed0be6 0xed40144067800e) (w 0x1c0ed82330456 0x3952014c50d001a 0xf340fa80651c92 0x26a2032c0e7187e))) (q (q (w 0xe54015806503e6 0x17e4285803f046e 0x9e444f885b0b36 0x16fc370850f04fe) (w 0x273411e88548057 0xfbc50140658346 0x21b43d9810302fe 0x13f428d87df013b)) (q (w 0x19414287c10d66 0x76c003802b1136 0x19c2df86e10a1e 0x39e0068029111e) (w 0x39c61e816110e9 0x1c015889b00ca 0xa444780670dc2 0x19a014c1db001a)))) (q (q (q (w 0xae01485e301aa 0x17cc01588a70219 0x3440ed80070052 0x17dc2f983db0052) (w 0xa60ed80670052 0xf0c09b8d151779 0x23146dd402b8b36 0x27043dd40678c7a)) (q (w 0x1aa407240d18052 0x3544e087c481ab 0xa4003828501a2 0x18b41ab40d183b6) (w 0x34406987e101ab 0x1c13b8dd705f6 0x5c0148b390dfa 0x19400b40d18052))) (q (q (w 0x5e068802903b6 0xa42ae86fd00cd 0x35417d4017802e 0x17cc1008879114a) (w 0x5c2f185ed0bee 0x1bf4003827703b6 0x39405b40178052 0x225413b802b1122)) (q (w 0x10a40d2402b866a 0x21cc4808c8f010a 0xe413b818d0056 0xa1413d84870dfa) (w 0x5c098800703b6 0x1841b1402b8052 0x61c45e8369121e 0x22440268e1b1cba))))) (q (q (q (q (w 0x21cc2fc86210496 0x18f438687190cc6 0x9e437e82770056 0xe442b889504fe) (w 0xa1400b827b090e 0xae014800703b6 0x178c2f687190261 0x5c13d84870056)) (q (w 0x1c13b81db050a 0xa401c80310052 0x8c412982d2800f 0x5cc690830b0666) (w 0x214c44482d5002f 0xb4a014c0070d6a 0x9e40b9802b9712 0xc24497832d045e))) (q (q (w 0x220c42988890052 0x1ef2014c1db000e 0xa4438895d02f6 0x1c0ed8883014e) (w 0xafc5b540298652 0x243c2f4890f063a 0xcbc0b98203061e 0x2e2400388531112)) (q (w 0x76c354817304aa 0xa429981731b32 0x31400388871106 0xc243f98029800e) (w 0x1ef401487088063 0xca405380310f92 0xa600381db1106 0x21c4288830b01e1)))) (q (q (q (w 0xdbc35f8b790db6 0xccc1848279172a 0x214c4448231065e 0x76c44180290c7a) (w 0x1c4418173000e 0x9e401588708063 0x1ecc10b828b045e 0x2224440803102d2)) (q (w 0x1c0ed888310a6 0xc60d1834e8057 0xc2c3438d99063a 0x2e5435f81410db2) (w 0xccc19782790612 0x1aac42988890462 0x76c44180290056 0x1c4418173000e))) (q (q (w 0x1f246f4814e809b 0x2e543fa83090486 0xd1c2ce83ef027a 0x18f427484fd0206) (w 0xac400381db1106 0xa4053802b009a 0xae19480071106 0x2214330862103f1)) (q (w 0xb4c43880090bfe 0xccc23f830f04ee 0x2e240098231065e 0x22242b1856102e6) (w 0x1ef4014863d10a6 0x1c0ed888302f6 0x10c44f289508013 0x30c448780310f22)))))) (q (q (q (q (q (w 0x36642bd8b890d0e 0xcbc19982790406 0x14cc42988890462 0x5cc355800703b6) (w 0xac44180091102 0x2744b24009800e 0x1acc0ed8007042e 0x240b4857709fa)) (q (w 0xca4053802b0a66 0x2600380291106 0x1c73b89c10f79 0x2c1a014c1db0012) (w 0x39dc3de80090dfa 0xb5a015c00703b6 0x121c04c80c713f2 0x574012404d831a))) (q (q (w 0x9635488c306a6 0x21c401888b71109 0x322402687db004a 0xccc19782770612) (w 0x1ef435488890462 0x1f6a012c4071cee 0x1834012816b0186 0xac299855f0ab2)) (q (w 0x2437e8e770f7a 0xa4003888103b6 0xb52012c007110e 0x13638980298612) (w 0x40c132886d07dd 0xa46ad40658a52 0x1343de80650fb6 0x15742ac860d0053)))) (q (q (q (w 0x1c012802b0abe 0x9635b81db0012 0xa7435f8d410cc5 0x13631e8219195a) (w 0x32241148d5b0e0d 0x41b686790556 0x215457f82c90c4a 0x22140d181f90062)) (q (w 0x220420385230d56 0x14cc2af855d0026 0x39dc3de8487009a 0x16fc0ed86fd1112) (w 0x2401287730c7a 0xa4009404d800e 0x1dcc026802b0abe 0x2400386b7004a))) (q (q (w 0x2e84199400983b6 0x2140bf817313f2 0x29c28583ad0826 0x5ec3de84850652) (w 0x17b444385f3110a 0x76c00485f710e2 0x148c0094025800e 0xa631e86fd0ee6)) (q (w 0xeb401480251105 0x221c43888850a16 0x242f685f70be6 0x1f6a004c00703b6) (w 0xab417b85331592 0xb5c36381e500ba 0x76c37f843d083e 0x2441f831f0d6e))))) (q (q (q (q (w 0x960038883000e 0x66c12486050b69 0xb04174822d10e2 0x1a4c34282b71456) (w 0x2a3c44281cd054e 0x1bfc1c28cb50d8e 0x2c18f81db0bda 0x1c35b8009107e)) (q (w 0x20fc37f841f0282 0x220435b88870012 0x2722012c007004a 0x73400582fd1ab2) (w 0x17fc34988711a1a 0x16444c78de5110a 0x9431e875b063e 0x1c004883f0dfe))) (q (q (w 0xa6c6d8402583b6 0x24420f87d10696 0x1adc2b586ff1266 0x20fc39f883f063e) (w 0x1e0038009004a 0x238a004c7691849 0x21c66584d90682 0x6ec10840258932)) (q (w 0xae0bc808c8053 0xcca026c2b90035 0x397202ec2310b3e 0x14c2032c2150692) (w 0x1a7415a40678c5a 0x24625987e0811b 0x1a0204ec4b31135 0x2d8c1018b891676)))) (q (q (q (w 0x30e4318006814f 0x35a062c1090035 0x1a141d140d195f6 0x14ac24c86b505ba) (w 0x30c2b185610026 0x37f2069c1df000e 0x1c06980d58812 0x2fac3e940d38786)) (q (w 0x1dc092405d80ba 0x101c299805d02ce 0x30c2b185610026 0x35406980051672) (w 0x12f203bc3c3000e 0x129c35a84c3021e 0x210c061855d000e 0xf0c061855d00ee))) (q (q (w 0x1dc1f380d480ef 0x333203bc3c3000e 0x34e35084990216 0x158c2b0801300ee) (w 0x211203bc0070186 0x41406880d58632 0x13f420380a700ba 0x17dc59c85330aee)) (q (w 0x158c2b0801300ee 0x17600280070186 0x108c33f872105ed 0x60425c8ccd167e) (w 0xbf2068c6ff020a 0x3443d680d7854a 0x4c00384990d6a 0x2fac1e185630ac2))))))))) (q (q (q (q (q (q (q (q (w 0x13f42bd846108aa 0x1bfc06185330aee 0x2f7c4e8405d80ba 0x41407a88c70442) (w 0x1f4c23f80990a56 0x353c0b681730f6a 0x39629981670026 0x14ac082807d01a1)) (q (w 0x1f406b895480fb 0x4c00384990d6a 0xf0c06185630ac2 0x158402e80e50dfe) (w 0x34c00380c30ac6 0x158c2b08013000e 0x1a74666405d8186 0xc64050889b01c2))) (q (q (w 0xcbc199830f04fe 0x34c20384991086 0x1c2b185610026 0x157402e80770bee) (w 0x17420240778186 0x1f7a068c0c30aba 0x210c03b816b021e 0x1c25384c301a2)) (q (w 0x30c2ae805d0786 0xa84043864e80bb 0xcbc184849a80ef 0x17441e8409000e) (w 0x158c2b0801300ee 0x2faa068c0070186 0x19643ec80e58a66 0x39e02e80070186)))) (q (q (q (w 0x21c1a08ccb0035 0x344003846d01ce 0xaec259887681a3 0x2fac3ec40e7820a) (w 0x1584009853301ce 0x1c02e80c30ac6 0x14cc5f5809081cf 0x4c07385d1057a)) (q (w 0x1c06185630ac2 0x5cc5c5409181a2 0x17440b9883c81a3 0x1f43ec40e781a2) (w 0x17424c86b502da 0x30c2b185610026 0x254254407d800e 0xf7c1d98269023e))) (q (q (w 0x17444aa808508f2 0x4c003807d06f2 0x59c06185630ac2 0x4c003809101ce) (w 0x17406185630ac2 0x1584009800701a6 0x21d203ec0c30ac6 0x157402e807d00ee)) (q (w 0x30c2b185610026 0xaf404e4085800e 0x1f4003805d10ea 0x21604280c30aba) (w 0x21d40428111027d 0x15742b1805d00fa 0x223202ec0070186 0x4043d0407d81d6))))) (q (q (q (q (w 0xe541c1408581ee 0x2460308543079e 0x25602e854510fd 0x150a04ec31b10e1) (w 0xe940f084b1174e 0x10c042811c8187 0x22cc29c87770352 0x1f2c041817f01a7)) (q (w 0x2cdc23084570ada 0xdfa073c35100ba 0x15ec2bb846108ae 0x22cc44680e701d7) (w 0x1514073c00500ba 0x43617781ca81e3 0x3c4075c4e301d5 0x39c353800500ba))) (q (q (w 0x14c0a3811c81e3 0x367441f82df0612 0x20c0bf82a30196 0x15ec22a84610f7a) (w 0x39c35380f10a8a 0x39e6ce888c80a7 0x367441e40f180ba 0x21c404a8bbe821f)) (q (w 0x174561405380a6 0x3ac0298545012b 0x17400280950d4e 0x17409c409580a6) (w 0x27402980950fb6 0x34a029c05d00a6 0x174048811d159a 0x75404240918a66)))) (q (q (q (w 0x14048409581c2 0x15c42b781670b46 0x25645980948123 0x118422b87cb022e) (w 0x174048850d0ae6 0xae4013409182ce 0x9e35e849105b6 0x24204ec17300a5)) (q (w 0xea4029850d119e 0x15bc16f409180ba 0x11542b240d38612 0x15140b885730f7a) (w 0x5cc41f80c1052a 0x14c0b3802701a6 0x174048888d0d4e 0x34e02e8b728123))) (q (q (w 0x3ae02980910a8a 0x45445f82b91225 0x32c0708037095e 0xa7c35e8083023a) (w 0x11540b3895501a2 0x34c07583d90ae6 0x24428380530122 0x1ae40e7403780a6)) (q (w 0x1746318aeb00a7 0x311c0e78c5c8123 0xc240aa40cb8d7a 0xdc0658181004e) (w 0xcc10540278d4e 0x24404e80268067 0x14c1354027806e 0xdc013891d0676)))))) (q (q (q (q (q (w 0x14e0c08344804f 0x20fc17a80330771 0x165c0f083dd01e2 0x21c457685eb110e) (w 0x9e01b85e3004e 0xce15382750cd9 0x34840b983590435 0x9b43d040379672)) (q (w 0x18c04a40918d7a 0xb3c048836701c2 0x36fc45889a10f96 0x18e286805d0302) (w 0x4745d3806117a9 0xf740cd80850f42 0x17e43168dc50b6e 0x22ac03183c90b2e))) (q (q (w 0x21340c08e471c5a 0x1740138005006e 0x18e0958bdc806f 0x18d41cc866f1649) (w 0x1ba44874091942a 0x18c26e4095943a 0xda031c395073e 0x367443f403798da)) (q (w 0x1740e1409d80ba 0x31b45614037806e 0xc7201bc05d006e 0x39a065c9ad15fe) (w 0x3092069c05d006e 0x2446a78289008e 0x1d143ac84570872 0x87c487876917da)))) (q (q (q (w 0xc5c57482630ea6 0x14042888b9b1112 0xb3c1b3804c808f 0x353c3de818105b6) (w 0x1502026c6bd0a8a 0x6841a4876906ee 0x49c7248aff0f2e 0x1b0410a82a91cba)) (q (w 0x132073c5010a22 0x223441f88710612 0x2e6c070805d006e 0x9c00280d3008e) (w 0xdc02e888d10e2 0x13608287e0808f 0x243a069c17f12b5 0x11f400940eb8e36))) (q (q (w 0x63425240f188e2 0x456286888c8223 0x4ae2ab855b09c9 0x8e01182390395) (w 0x4a06cc70301b1 0x81209bc4db019a 0xec423a41398c5a 0x4fe07d8542827b)) (q (w 0x19b2046c1090119 0x712084c2a71226 0x18141bd85ad0102 0x13dc34a89108283) (w 0x51e1d886b911be 0x49409080f70a85 0x2c8c250838682ab 0x11ac1d583fc82bb))))) (q (q (q (q (w 0x7441ba81fc82c3 0x61e292801282db 0x4ae431855b0256 0x13020d0c8e709b1) (w 0x16f41a641a98cfe 0x6ce17b864103ce 0x28aa0ddc62d0181 0x3041a241c38bde)) (q (w 0xe820e2c2a5012e 0xe940f082dd0a92 0x3ec06241cb8d76 0x73e09183f7018b) (w 0x2c20eac18302a9 0x8ec04b89cb00aa 0x1560a780f5044e 0x12ea04bc0c90975))) (q (q (w 0xec34e80fd070e 0x22c0c183f308a6 0x229201dc1050cbe 0xaf4455408b857a) (w 0x190c26340b190fe 0x15b461640f58156 0x14d429d8c12829f 0x78e352857283b7)) (q (w 0xb9a0f2c0371119 0xaa4364831502a6 0x172a0a9c6c10d4e 0xb62028c5c900a2) (w 0xdc44c41e983b2 0x7ce003888d1146 0x7d6458805d1125 0x1a9c5a3825b03f9)))) (q (q (q (w 0x1ebc44f41fd8d82 0x17442041ff8c26 0x1744514201909a 0x26402a4205911e) (w 0x12e458c84ba8133 0x524166420d8932 0x85600284888293 0x85e35e82b90f05)) (q (w 0xf2a0d3c593034d 0x7c622e851103e2 0x75e36081d712f5 0x1a9c5a3825b0889) (w 0xc4c18042198d82 0x1a9c0738b448437 0x56426540e78bee 0x39c4068abb0872))) (q (q (w 0x14176853d0f5e 0x3d20acc5f7001a 0x1bf436585f908de 0xbb40738752843f) (w 0x243a073c5f7001a 0x2bc032806b02da 0x10ea0b6c5f7032e 0x39c0b681a31c92)) (q (w 0x37b405c81970ec2 0x39e1cd85f7001a 0xc746128e5302c9 0x1dac1cd800d0d56) (w 0x117400e41658eaa 0x762fb800502ca 0x53c06781d31455 0x2d1472485110a2a))))))) (q (q (q (q (q (q (w 0x17dc006800515d2 0x9bc0e140cf8736 0x2c6c004414f9506 0x37e409383490f2e) (w 0x345a28e5d00be 0x1bda004c39b0bee 0x17343198675194e 0x2ba093c39b1506)) (q (w 0x69c10781d700d6 0x37b405c819701ce 0x2be1cd85f7001a 0x1e9436d863b1945) (w 0x5943aa83e900be 0x2bc1cd85f70012 0x2bfc1b68e0c8013 0x260048d4b1496))) (q (q (w 0x17e455805d1121 0x18dc0e884f50dc5 0x21cc02e887e81cf 0x1fa402e87dc82db) (w 0x896003888c834f 0x15ea113c5111b9d 0x1b6a119c53b1636 0x15d441e423788d2)) (q (w 0x61a11dc8750473 0xaf40ee8c0d0a3e 0x125c42041878542 0x17cc498884683bb) (w 0x524050423d8bda 0x273420a80308143 0xc635585f303f2 0x340a4c48d0525)))) (q (q (q (w 0x84c10d889883f3 0x84e4498895000a 0x84c420843303b9 0x86e06182138af2) (w 0x299211fc21503e9 0x63c38187e3089a 0x7d411f884701b2 0x227206cc2130436)) (q (w 0x30e10980d90186 0x366090813f0249 0xf9407a870b0781 0xa8403b86fd030e) (w 0x22c403bc0870902 0x72c025813113da 0xd4a07ac0c30986 0x1448f8ae30842))) (q (q (w 0x7543f141218d56 0x2e241188c890242 0x1f140b78e051686 0x2abc02588ad0222) (w 0x229406180f510f2 0x6b416040f58396 0x1cf43c889510ce6 0x38141188c891862)) (q (w 0x22b408887c502de 0x72c02580f50b36 0x10cc42340f58186 0x12c0e5813101ea) (w 0x6aa025c0c30986 0xa7c10840c39862 0x14fc0be40f58106 0x842090c1810316))))) (q (q (q (q (w 0x6044d84131805a 0x5be0c08154827f 0xb1a0bec3290091 0xc8c07083c504c2) (w 0xb7415382d70246 0x1adc52581cd0802 0xf3424e8ad4830f 0x46e03085430236)) (q (w 0x3ec1f182ef0741 0x46c35b8123097e 0x3640c388450d3a 0x3174426883d0736) (w 0x21e208dc1cb108e 0x14456804b002e 0x2ce405641878396 0x1be2056c11b000a))) (q (q (w 0x292c0e680d902ce 0x8c428e81648357 0x5ac5c482531366 0x145d98d5b02be) (w 0x153c31d84c482cb 0x1d143ce835b02be 0x59c118833108b2 0x2ce41cd81ab01b2)) (q (w 0x100c06281a882bf 0x25420b5c6b70de6 0x18cc028866f0b26 0x1e44270816b00a3) (w 0xa0c61886fd0156 0x2e2419783330612 0x3643dd81671686 0x2ce40af887f0222)))) (q (q (q (w 0x13c4547806682bf 0x11bc04b40678d3a 0x6420783f90b06 0x19c49781b5052e) (w 0x318c34e86fd01b2 0x15e40af85e3155e 0xcd408d8187015a 0x41409140198396)) (q (w 0x59c29f8beb0fa6 0x1dc2bc4067824a 0x21c0e5884d00ce 0x258413940678032) (w 0x25e00281c10a22 0x14ec2bd845b0185 0x8c459c8253012e 0x21c6458333065e))) (q (q (w 0x4c204bc0d902ce 0x21c25382a100ee 0x3640b3833304ee 0x6403380970af2) (w 0x31409140198396 0xa8404381ce80cf 0x1f8c6c587c480ef 0xbbc43b409790f2)) (q (w 0x73412081270422 0xbd465a8db1070a 0xc7c2c086910a86 0xd5404b86b70dfe) (w 0xc7c21386ff037a 0x1f2a04bc2f50396 0x4146c78d4f022e 0x2b600c84330af2)))))) (q (q (q (q (q (w 0xbbc56381db1155 0x145407a81f11366 0xe6c00287e90266 0x30e0e588b110fe) (w 0x21fc06181810159 0x15e42538097005a 0x6421981cb066a 0x150c014801a812f)) (q (w 0x318c17a83e70d22 0x72c04b85e3155e 0xf041e940298032 0x377c27e81450afa) (w 0xf9c348801b0702 0x15e4043813f0396 0x25e06c81670866 0x363c3f481770f95))) (q (q (w 0x15e406c818b012e 0xa4043813f0866 0x1400b40198032 0x5e00c816d112a) (w 0x14437b857f02d5 0xa0c61886fd0f22 0x2e2419783330612 0x3643df81671686)) (q (w 0x226400b888f0222 0x7d40b685eb112a 0x21040e583350032 0x226435b80770032) (w 0x5e00c817d0032 0x660e58187108d 0xd6a014cc69021d 0x233c28480b9008a)))) (q (q (q (w 0x1cb41cd8551032e 0x3640028849107a 0x27b462e404593da 0x640148579008a) (w 0xdca00cc0170396 0x48c07d83e30046 0x21c15e82a107f6 0x5c4f680190396)) (q (w 0xe5c6b481ec8033 0x140417b833903b2 0xbd4467834509fa 0x1bc0908a530fc6) (w 0x2764184825f189a 0x14f4360800519b2 0xbda011c1cb10f2 0xa602982d703b2))) (q (q (w 0x72c0418d4f0f89 0x294c0c0811d0a7a 0x21e40118c4d04d6 0xa43ec40238396) (w 0xbd466c8309189a 0x19a011c02318d2 0x15e4011808700f6 0x6600b80190866)) (q (w 0x8e00b81af01b1 0x1efc184829f0051 0x1f746c78d4f1736 0x5c3708873189a) (w 0x6401188410152 0x4fc62687dc808b 0x21040548045010e 0x5e00c80170046))))) (q (q (q (q (w 0x15e42f183430e45 0x8444685fb001a 0x221a00cc1cb002e 0x5242b4402398da) (w 0x8c6ce853d107e 0x11600c80170396 0x1142bc89ed078d 0x12a022c019002e)) (q (w 0x6400b81cb0046 0x313401487da8047 0xbd400b8cd90612 0x14f40fc80450032) (w 0x13e2014c0230032 0xe6c0cb80b91bda 0x8c00c80050bd6 0xa42bc80391112))) (q (q (w 0x15e40228575002e 0x23ec3aa40198052 0xc4c56b845f02a6 0x2254011c6c1000a) (w 0x22041b586db0a2e 0x5c01088990d82 0xa60e58019066a 0xe7c1bf80b50799)) (q (w 0xfc400184ab003e 0xe7431a823104c6 0x21cc2f5802913b2 0x145c28287dd01da) (w 0x225400286db1bae 0x220467c888f1126 0x5c01088990d82 0x2262014c0190396)))) (q (q (q (w 0x12e2bc804598da 0x2204010802903ba 0x5e0e58019002e 0x1054189802314a9) (w 0x6636086d9119e 0x8624c810517a1 0x4040ca88e307e9 0x8e043812301ee)) (q (w 0x2b5c41f89ef0fa5 0x59c35e80250d82 0x5c0118087024a 0xa342d780728053) (w 0x414193838f0322 0x1a1415b8b65096e 0x286c6cf81230742 0x12fc663835f03be))) (q (q (w 0x37f424d886318f2 0x15ac013849901b2 0x5c35e805d0396 0xe84500810c80a3) (w 0x14e0ef84910412 0x25bc080871d04ee 0xd7c49d81830246 0x72c02e815502ce)) (q (w 0xa402880170d7a 0x174007805280cf 0x210a029c0170d7a 0x38143d640739606) (w 0x1de08883130126 0x77c02984ad12a5 0x375c41f4053802e 0x5c0e580531bfa)))))))) (q (q (q (q (q (q (w 0x34dc2a140538fa6 0x20e00b86bd0396 0x1cc041807700a5 0xa6014805100ce) (w 0x4940918167139d 0x812029c0170d7a 0x130c011805103aa 0x150c0294023802e)) (q (w 0x4443e540518572 0xcbc68b8175040a 0x69c02882db0612 0x130c01482010046) (w 0x8e00b86bd00ba 0x36c416d833d1491 0x84427b81d9007a 0xbd415081610962))) (q (q (w 0x21c09181250d7a 0x21c091884f0053 0x1740b786bd004a 0x9601181cb002e) (w 0x94013846d1bf9 0x9601180170396 0x127a013c07b0051 0x1f7c19484251bae)) (q (w 0x72c02e802702de 0x9c1af8023002e 0x5c0e5805d004a 0x21c04140178046) (w 0x5c011818f024a 0x16642e1869a802f 0x377c6e988e28047 0x218c2b38d9f09f6)))) (q (q (q (w 0x1745e980c5004b 0x9e24c8cc718f2 0xa608283d50391 0x3aa013c6bd004d) (w 0x230406880e11b32 0x367c59a84df0052 0x5c0028b650ace 0x39c04885330d4e)) (q (w 0x1742698847001e 0x331c00b86a71672 0x218c29986bd0932 0x3e6ce8027107a) (w 0x23043da82cf0859 0x14cc5b28d9f1a9e 0x3c4e280c5107a 0x218c6638d9d004e))) (q (q (w 0x3e35e805d0932 0x74c01980030589 0xa040ce81f7039a 0x34c40a38847012a) (w 0x15ec2bb8d9908b6 0x17400281711642 0x1a9c59a85451672 0x26ec03a4003802e)) (q (w 0x3dc27b848b032a 0x239c0d082cf01c2 0x1f4c00187b501a6 0x1af402e85450da2) (w 0xe0078d9d107e 0xc01b8d9d107d 0x5fc2314003801e 0x1cc38987c1059e))))) (q (q (q (q (w 0xc42180170626 0x5c13c83108007 0x94053816c801f 0x1424c8c79198e) (w 0x5cc59c86bd002e 0x9602e88a30986 0x79406989e30f95 0x228c0b98017004a)) (q (w 0x394431402580ba 0x3752013c05d1146 0x69c013888d00fa 0x228c2618173004a) (w 0x111c0c9402580ba 0x1e447684f716ca 0x3dc08081e511c6 0x228c35e8085020a))) (q (q (w 0x2192013c02500ba 0x5c00280c50086 0x25aa014c0e11672 0x9c014888d00fa) (w 0x228c0b9802501c2 0x130c001820100ba 0x9600780188007 0x2f1c56e80550111)) (q (w 0x197c26b8cc7041a 0x126445080210a4e 0x860c1811f002e 0x60c1c482650025) (w 0x1b4c0a08022804f 0x12840978023802e 0x28e40ca8d0b0572 0x33402e813700f2)))) (q (q (q (w 0x1af40108183023e 0x2ce400c40298006 0x169c04c400f801e 0x1c45c881950026) (w 0x1f2c73c82cf02ba 0x17400b80291cee 0x60c08f86bd019a 0x118a014c00f0006)) (q (w 0xce08080030306 0x39dc00b40298052 0x10e6b38016807b 0x2234095831900bd) (w 0x69c02e80171bae 0x3c35e80cd0986 0xb82007c0290006 0x53434c813505e2))) (q (q (w 0x16402b861f09b2 0x1af4066801519ea 0xa62b5893b023e 0x4bc09b8d0b0045) (w 0x6c04482b90942 0x1af4066805d002e 0x4b468d4023823e 0x231c26c82470d32)) (q (w 0x5402c80570052 0x24ec08f86bd019a 0x1b6c27e80030ad6 0x174007884d0d82) (w 0x4401788c6802b 0xe240a180548023 0x8c6e980f1004e 0x13f400a80110036)))))) (w 0x17442686c10db6 0x1af4010811f019a 0xc007856b1276 0x118066))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8052408797934819377209528872771625),(1,1008924526916730933),(2,67),(3,2089172),(4,2150190459931999951794699552260137),(5,1581108),(6,6980034645),(7,968379479980777525),(8,968379483537866805),(9,14631420108),(11,434216),(12,572015431154835502),(13,9798992004),(14,17614360279956638956293083340093095977),(15,8295763047532366175352370523185173),(17,37388898624450483517290795017109012533),(18,69826102435893),(21,53330743664669),(22,139649050722388),(24,3726634162241231298601),(26,14765695028),(27,64987585124550677579341877),(28,15100207189),(29,557139516457749766244853325969),(30,4362510353),(31,15504023604),(33,35737684910097),(34,1144031959606542421),(35,532378297340557845359315623989),(36,117656200593472),(37,1144037465016418389),(38,1026937823028871196),(39,2576128493783278118354723858382920),(45,14429716615),(46,2089175),(49,2743293865886245016945506692978156251214569490),(50,3689754181594427965499),(52,123153825923159),(54,134154714423348),(55,67076719624269),(63,125904617898024),(67,13490004008),(68,7379346223155702169641),(69,1035945025773289572),(70,125908511531141),(71,9408875422614624305193),(73,8523358237),(76,36557989135376006770405184756063019061),(78,968383877557583937),(79,123708816728197),(80,450401747736051732),(81,4462617919213631675222523984871477),(82,7933059333877411152004),(83,32040113216937033826902048),(84,117660696969302),(85,140202833731774),(87,314468810313127509985860165673),(88,1144031411797000264),(91,125908443381812),(93,1153061707440578720),(94,6174449700),(95,125906698272808),(96,12953575596),(98,14295408774),(100,117112150016204),(101,32946032750835767664033833),(102,135255031505111),(103,17614360279956638956293083890318647319),(105,110511455895697),(106,68916630895757570582421545),(107,140754602696849),(109,8523427206779434082451),(110,56630687997993),(111,1416263397510015100891964621844779838797611040),(120,123709689569425),(121,572014332582895624),(124,10000425012),(126,1099002018432000147),(127,117107988783156),(129,10537312308),(131,10000310324),(132,135248453812275),(133,14295408692),(137,117107988668468),(138,1144030862041161821),(140,436899197473005597),(144,7121168345324046589980),(148,262470492369517729969126883367),(149,1031448024357462229),(155,1108009217821343945),(156,8449478083852761333900),(158,8560329705424642711685),(160,76775276079239887086592041),(163,1144041313979261129),(165,14295498899),(167,42540468350019121186389754427230986278),(168,9445881507353623904449),(172,2576128493783278104836226448457769),(173,15101239453),(177,67077122334797),(178,2150192940648778019780334931320861),(180,4362502177),(182,109959619199048),(187,53332622417937),(189,53330676359185),(194,140750441652369),(196,7933000780483373375529),(203,572014332448677958),(204,1044926384022028328),(207,8523364146483743998084),(210,1148541615004549206),(211,85770363387932),(216,95118829191208),(217,1044962120096522397),(219,90718635196456),(220,9408879935014238224577),(221,130307497402559),(223,125905692565556),(224,29319845731931171890667552),(225,3800452665382795550758),(226,7121289977153300078733),(227,1026915284114505769),(228,1098998719897116820),(235,4685909891719534911533),(236,11745419304),(239,11208286248),(240,15503515688),(241,6815129815607733939395512234418209),(244,1107989973884592168),(245,125351036977204),(246,40545916528959929167898539037855129670),(249,67707668218695688320106549),(253,125904013918248),(254,572014330435149832),(255,123153826013271),(256,105561572687936),(257,6510305312),(258,123153758814294),(259,1144049559577722932),(261,1044931881714614312),(263,4685941398223551012872),(266,8523661377),(267,118210453405843),(268,572012681570410537),(270,69521425950594337068081193),(271,9408879935014976536776),(274,14228111444),(275,15053020599040051101762),(276,35667148993257142550298631),(277,140202094542912),(278,12483674284),(281,3837386691425358962720),(282,134151425646644),(283,6174449709),(284,123708480487488),(285,109957605818432),(286,68010010358603671449108521),(290,50583239565331),(298,35737148137504),(305,69822545502228),(307,314470321470447075263718572076),(310,9076834030386760695849),(312,1153051262549614759),(313,2150158270771006118245676328681492),(327,11879702568),(328,69825297309743),(336,15638011944),(344,1466420),(345,12550823988),(350,15369674953),(357,103365100077108),(360,1098976176620339252),(362,16510337076),(367,69826907979838),(369,53332153114692),(373,1148541613930717344),(374,69825498636335),(375,15638241320),(377,1108019661637845044),(379,106115557081245),(382,1153061705292841105),(384,4685950432362250117182),(385,125905154768936),(396,959323902012989481),(398,4021840609816753848364),(400,122060220301364),(405,631423173033967626705810300936),(411,32946918298147842523758608),(412,33551455035463848864268334),(415,118211795755143),(420,32946918338680239438708780),(429,88859885128365020432375848),(434,1044945626281066536),(437,69826907742255),(443,11953940565911115702276),(447,32039965697035886888763408),(451,950345842971263121),(456,1148544355662299164),(471,604184865318429929678664278057),(483,1013427578131185728),(484,15503728812),(488,864746109674258496),(491,135800760025172),(494,1044962122311327879),(496,628933389016735290321900470288),(502,1153061709118496958),(504,15053020595190753755202),(511,7248551965),(516,17114652712),(521,140203236565158),(523,9408969986661927780404),(524,77380661339775981498007756),(525,14295531572),(526,8523669551),(538,633895123882191651588742643753),(539,8522967784083983884328),(540,8523472967),(544,1071984268623085695),(545,4021840607618468773892),(552,127008962699471),(559,15053115179580162408514),(562,14429986973),(577,1013427027905683604),(593,1148548761762775212),(601,117104766787625),(613,51682885550102),(616,103363018915880),(618,14899929286),(625,139645896450142),(628,53332488675393),(629,3837314620635906121735),(632,17114169384),(634,554003234286264358),(635,9372053998112517767366),(639,123705862881296),(645,140203236565190),(649,436891499951816733),(662,77380661308244186030014624),(667,1153045214564884673),(675,572010484829167648),(678,1108019661637836852),(682,118206560108584),(692,963886881375584320),(698,15101075528),(700,15034138720),(714,81922609545268),(716,15436906723),(722,1044961022799355956),(765,1144038014773264510),(781,17114218668),(796,1648378493358686254),(808,1031448024021835924),(809,959377232287211665),(812,14295769245),(815,123709353918621),(835,32040113279991276968091689),(847,16443547700),(848,16443416628),(868,69826907979835),(869,9408879935014238273736),(871,12751806599),(899,3099179116718851145732),(904,1751958533056086060),(906,1842008532686258180),(910,1008892638194090080),(913,1144040764491153513),(916,1107994921686679684),(917,436896997912944672),(918,123705863176220),(919,959364588843016244),(921,262471398990104467996261335084),(927,17114341428),(928,1153045213960839328),(933,3350823),(936,1783483730447679532),(945,140750441676957),(947,3252549),(955,14610298737421724516418),(956,3837359656632179826705),(960,3318097),(963,1098976177224319028),(970,73751559406502079957729332),(979,963850593599782998),(983,69826371133527),(998,124805576818740),(1041,118207835955252),(1043,117109935079476),(1049,10738622516),(1050,123704789999668),(1053,1031441425809973298),(1066,468429891147571241),(1068,127008694149255),(1070,125357748199465),(1071,8117526774614707970100),(1073,14899929301),(1078,16510214196),(1086,15369019444),(1108,97867675975782),(1120,66498779337648090234650756),(1121,463922444504735766),(1126,123709353599112),(1127,1040476),(1128,15503581236),(1140,69826908110910),(1145,8523726910),(1151,14429765684),(1156,127008023134343),(1159,262470492037476332793191841836),(1162,135253286101044),(1166,53332018634781),(1169,8560257636834548449415),(1174,4685941398223551012902),(1182,106113677393948),(1187,112710479159430),(1190,495452590638293065),(1192,200119304355884),(1195,8188076061),(1197,110511657222289),(1207,69823350833184),(1213,572010484829143110),(1218,1099008066954502308),(1219,8523710556),(1223,140203303690433),(1226,122407650382625127550009410),(1238,29140413947945),(1251,1108012517295775942),(1254,55531511652393),(1256,7674624745370176069774),(1257,9224480056518695886995),(1260,8523726942),(1268,572010484829118496),(1270,8523538497),(1276,13825794191),(1285,14430027923),(1286,3800484189480675614761),(1294,314470321470415540720478142508),(1299,11208491143),(1302,8523653165),(1312,1310853),(1315,127006345150639),(1320,1810559),(1322,8523595838),(1328,126457259827241),(1332,14966317118),(1347,1144019871287713966),(1360,1062976521022120100),(1373,4095636594410358423596),(1374,12819341489),(1379,463922444504809545),(1394,14942340133497879494722),(1395,9371972920119111884869),(1400,140202833838287),(1405,1031444175731146949),(1407,55528894382121),(1411,140752589668497),(1415,127008492937417),(1421,468430991934496847),(1427,14161526950),(1434,69826908004411),(1436,107),(1442,753723),(1443,572024230804594735),(1444,4058752127208505663561),(1445,53332153114644),(1450,262470492148165809933201719312),(1452,1026879545892315177),(1458,139653010940109),(1472,8188108845),(1473,69823350923296),(1491,14429765779),(1493,1144020420103487504),(1497,4362469405),(1503,53332622876704),(1506,14905446628855839596585),(1507,120960574365829),(1548,17047404663),(1559,1107989973884280967),(1574,8523620381),(1588,572013784035156041),(1590,8523620437),(1592,53332153073729),(1595,69825297309758),(1605,53332421566496),(1620,609138438975003871660595593416),(1635,135254360342735),(1637,14295834757),(1640,292768063391268881),(1644,69825498636350),(1659,13490192519),(1669,127008023060627),(1670,127006345150630),(1671,126459138875433),(1674,1049465172316979241),(1678,15100780692),(1699,6510256196),(1703,53332622778385),(1709,4362584093),(1712,53332622712861),(1733,53331213131793),(1735,139652338819167),(1737,1144031959606591520),(1742,8523620417),(1743,1144037465621504206),(1764,572004986935435337),(1771,5704687645),(1775,120960574890117),(1782,572013783632502857),(1802,76775866208406612676559014),(1815,1040492),(1826,1810483),(1838,884795),(1843,12818325536),(1844,14905541226988472623148),(1845,55531042054173),(1851,4362412049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x375c41f812b01a9 0x3c00887d3002e 0xe00186bd019a 0x20400d8d0b04d9) (w 0x622007c6bd002e 0x5c02c807900ae 0x22746ce88b08023 0x111c27b86b9002b)) (q (w 0x1741d984d507ca 0x4400b85ed0bc6 0xeec22884f68043 0x84530885d0d72) (w 0x2982010c05d002e 0x17cc24c89090116 0x52013c0170bda 0x174040801b1a16))) (q (q (w 0x6a014c0170bda 0x67a017c0811a16 0x52017c02f027a 0x13da00ac0170bda) (w 0xec458783e5088e 0x1740108029002a 0x4449140158bc6 0x50468740118bc6)) (q (w 0x17409b8011005e 0x5435e80170bc6 0x26401140118d7a 0x60c04f8529128e) (w 0x4c23d80930fb2 0x27443a80cd0256 0x130c2fb816d0d7a 0x21742cb83dd08a2)))) (q (q (q (w 0x5c0088a610bc6 0x1740a340118006 0x20f411e85ed108e 0x4400b80030bee) (w 0x31b462687da8007 0x220c6eb87de8023 0x3c05240118022 0xc24c833f1996)) (q (w 0xc2328010801f 0x15d40014011801e 0x24740d340158786 0x130c00888a3111a) (w 0x3c001846500ba 0x2f1c091400f802a 0x2d946cf80c51182 0x1264431833f198e))) (q (q (w 0x11c46740118d7a 0xdc36089570fb6 0x130c2b5801103e6 0x56001800f00ba) (w 0x3cc0028733119d 0x8600b806b041e 0x39742a585170691 0x83c01086c9168a)) (q (w 0x1074002806b01e6 0x8600b86a7141a 0x233c31a89ad0e65 0x144ec81090d92) (w 0x8e00b841d0d4e 0x243c22f801f04c5 0x1428b837f00ca 0x243a00fc54b0aa6))))) (q (q (q (q (w 0x8dc5a28063032e 0x154c2a5801f048a 0x283401080230a66 0x1af400b8005083a) (w 0x228c00788751672 0x145c5a2401f80ba 0x860028abb0672 0x165c2fc83dd0e39)) (q (w 0x864030889b023a 0x154c2a5802103fa 0xd1418482df11d2 0xf24117829b05fe) (w 0x24f400b801f113a 0x1a9c6eb87df0006 0x44441805d1146 0x54007800300ba))) (q (q (w 0x4c04d80c68023 0x2e9c1db829913f2 0x3c4505826d042e 0x49402d80890036) (w 0x440c780cd1482 0x1af4001800f002e 0xebc06d8afa8023 0x9c046869d0036)) (q (w 0x217422885970bc6 0x3c00b801114c2 0x21c4636823a802b 0x442fb816d002a) (w 0x130c0018329001e 0x8a43834003802e 0xb2433c82ab06da 0x5c0d18aff10aa)))) (q (q (q (w 0x1b6c2808128801f 0x2bc0ac81d7125a 0xbb43608017000a 0x26b433c8dc88023) (w 0x43cf87510c72 0x27641488005015e 0x5600b8c77062a 0x33c33c89ad0039)) (q (w 0x15e200fc1c304ba 0x5ec00b40219b3a 0x1405388728047 0x5cc0018895002e) (w 0x9c0bf8652804f 0xc3ee80230f7e 0x1c02288808047 0x8e0018023004f))) (q (q (w 0x8c3ee86591081 0x12c44040298006 0x15e4011822b0052 0x88c70a40238006) (w 0x2bc405180570442 0x3243d38387119a 0x12ec07e868b0d32 0x60c34e86510716)) (q (w 0x414001856b0152 0x5a014c5270cbe 0xa4448402f8966 0xc01187dd005e) (w 0x30641b580188053 0x210401480070bf6 0x2254011856b0152 0x1401540198006)))))) (q (q (q (q (q (w 0x62014c0190047 0x6343a0402f8126 0x226437e8b07034a 0x6402187bf005e) (w 0xa600180290af2 0x2a400c8c4d0091 0xa601480031082 0x640148dd71101)) (q (w 0x72457d40198006 0x11c401d402f8d3a 0xc43e140338a4e 0x5ec00683c3057a) (w 0x1eea01bc0170032 0x5ec00280370d0e 0x6459c80030af2 0x1b2c43c4037802e))) (q (q (w 0x322c5aa842f1636 0x31c40b984e90816 0x21fc0bd8003000a 0x2ce400b80191b3a) (w 0x2744251403b857a 0x11cc0f3844b089e 0x18f436584130a16 0x14343803a808b)) (q (w 0x6459c80030af2 0x256c43b403b802e 0x6400680170062 0xec343817f020a) (w 0x2ce40018579000a 0xde01b80170032 0x1aac00b800f0061 0x1f82023c019001a)))) (q (q (q (w 0xde02380370076 0x1eec00489c70f89 0xc24196828504f2 0x16402b822f05c2) (w 0x1a2c34c88cd0146 0x2bec25d801b0066 0x149c07e81c90716 0x1408281830cbe)) (q (w 0x6400b83291672 0xce34e82bd006e 0x2ec3a0852d0025 0x943f4403b8dfa) (w 0x13fc3d684870076 0xdc59c8033007a 0x9473b87c2804b 0x22aa019c0170966))) (q (q (w 0xcc243803b13da 0x12cc01287e10306 0x9600b8019006e 0x1a2c34c8c2f1199) (w 0xe2c07e84bb0036 0x149c32f81050d3a 0x75c2e3892c8067 0x80c4f4890f0672)) (q (w 0xbb40028171166a 0x1aac29e806f0f5e 0xde00c86c1002e 0x6043b186ff10fe) (w 0xaf441e887b0f76 0x11e37f8762807b 0x1ed400a81210f96 0x1aac29f8d4f0f8e))))) (q (q (q (q (w 0x1bc00840498032 0x4600c86c10a7a 0xf3c195839b0721 0x1de4230806b06c2) (w 0xf2025c019002e 0xc2bc80250092 0x19e42e3804e807b 0xc7406581d7125a)) (q (w 0x1b0403787af05da 0x5c71780190a7a 0x33644678501062a 0x21ec3b186ff10fe) (w 0x640018579107a 0x13e0bf82bd0b36 0xd140e281390181 0x2b1c33c89ac80a3))) (q (q (w 0x5c00c80050012 0x22c42fc81b28013 0x14417b824f0012 0x34426802d1756) (w 0x440bf80b30032 0x2b1c00f8b488013 0x7e00c80171186 0xc00480450721)) (q (w 0x262cd801f02fe 0x24424804709c5 0x14fc0bf80190d56 0x9400c803d009e) (w 0x2615e80030af2 0x5c006803107a1 0x9402486590032 0x4144ad883c803f)))) (q (q (q (w 0x211201ec65902fe 0x64355800d001e 0x2400f803d008f 0x12601280030af2) (w 0x3437f800f1155 0x440c280190d56 0x9400f803d0092 0x245ac80030af2)) (q (w 0x20400d4009802e 0x7e0a5812519ee 0x1f6415e80310fc1 0x2400c8017001a) (w 0x4402587e8807b 0x1bfc17e40498fca 0x1f4c00882a50fd2 0x1a7402487ad0fca))) (q (q (w 0x940018579007a 0x3c3f040118012 0x34004803d0022 0xf42004c0190d56) (w 0x196400b800d0632 0x31da007c019004a 0x11bc42685870a66 0xcc017830915e2)) (q (w 0x149c32f81050e5a 0x6401280090cb2 0x9432c800f008e 0x461758150801f) (w 0x14dc29980150fd2 0x1f9400c86ab0e06 0x1cb43e9801f0fb2 0x2600780250012))))))) (q (q (q (q (q (q (w 0x2c6c19b400f8046 0x14cc0bb85730f8a 0xc7c06b86f507da 0x1afc1e886b70dfe) (w 0x255c01882370162 0x3428a83ff189a 0x3c00c8009002e 0x13aa007c0030af2)) (q (w 0xaa438a8aff06ee 0x243c3b380e901c6 0x9e41f8877704e6 0xccc28982550e56) (w 0x1408c81791672 0x15e40048017001a 0x7e00780190006 0xe6c00e81d10b99))) (q (q (w 0x3c55088470047 0x18845a282371672 0x66c4ab866f07fe 0x14544e68845017a) (w 0x1aac00480030af2 0x7e00f8019002e 0x1f140a781d10039 0x1a744c286ff063e)) (q (w 0x313400f87c30f96 0x273459c800f1b16 0xffc3108b45046e 0x15e428a80bd0336) (w 0x1aac00480170006 0x1aac011401d8032 0x22c2011c0170032 0x35a012c8ab1542)))) (q (q (q (w 0x7c00e80250dfe 0x66c1ff8621189a 0x255c3378023017a 0x14544e68237168a) (w 0x3c00b80091672 0xc72007c0030af2 0x28409d82551706 0x38bc467836b0a3a)) (q (w 0x7600b80190d56 0x4c27a848310f1 0x3840f785590c66 0xb041f686f50de6) (w 0x254433986bf0586 0x9fc38880ab0f22 0x2ecc1858309061e 0x1adc59c86fd1ab6))) (q (q (w 0x15d41e8801d0162 0x240078319001a 0x2b92009c0170032 0x1d4436f80010a3a) (w 0xc3c13f8bc50c42 0x356c5d9830b004a 0xc64009800502ca 0x5c35580091672)) (q (w 0x7400c800d005a 0x600480170632 0xc6400981650f89 0x6402180171672) (w 0x121c01d401d8012 0x87c00e401f831a 0x10c000801f0f86 0xc6400983c30006))))) (q (q (q (q (w 0x600b8009001e 0x6435585510029 0x5659c80130013 0xf3433c83611075) (w 0x64009839b158e 0x940dd8434803b 0x184299801d1162 0x1c0c0c781250a6e)) (q (w 0x3400a884d005a 0x5c00c800f0632 0x2445540158002 0x2ce418c8013002a) (w 0x39142c24015802e 0xd8422a85331076 0x1ac1e683cf003a 0x5c42387b50736))) (q (q (w 0x7600c8013001e 0x4637e818f0021 0x44422821f0039 0x400a86fd003e) (w 0xc6400983c30006 0x2872000c017001e 0x2232007c94d1bda 0x34000800713da)) (q (w 0x121422040118032 0x34003888d054a 0x400885690032 0xdc3de40138006) (w 0x15e43d786330026 0x223443885750c0a 0x442b48889000e 0x6400680010006)))) (q (q (q (w 0x1c004888c8023 0x6400680011112 0x4401888848013 0x6400680170012) (w 0x75c55d40018002 0x175c6548395085e 0x178c00186c90d76 0x29842cb86ab0bda)) (q (w 0x18cc176853d057a 0x5c00080290f5e 0x1eec0bf80448013 0xf44015817b0fb2) (w 0x298400480b10372 0x129c0018005057a 0x5c00085f30bee 0x19644f683d08013))) (q (q (w 0xa42538c4d0fc2 0x5c00485f30bee 0x34c3e140118002 0xac0bd87e1009a) (w 0x44058898f07a2 0x14004885d1a1e 0x17cc2fb84a70bc6 0x1062004c0170002)) (q (w 0x27b401440118dfa 0x2c4253857507a2 0x15e415e8a61043e 0x17dc2f980030012) (w 0x2c2009c0170002 0x314241801113da 0x217468788590902 0x15e42ba83d10026)))))) (q (q (q (q (q (w 0xc25380290012 0x42f985f70bc6 0xc0138009802e 0xce40ab89e88023) (w 0xe544bd84cb0926 0xb7c03786330bae 0xbb43d785970d76 0x223444386c10a7a)) (q (w 0x42f685e3000a 0x240038c19002e 0xf82009c0110006 0x364c0b884c9072a) (w 0xd8422189871b1e 0x2d2c171823701de 0x44009848d0a1a 0x42f685f30bee))) (q (q (w 0x240038c19002e 0x8542fd40118006 0x17dc2ba83c7000e 0xc00480110af2) (w 0x4600080170bda 0x22ac01c8c6d0af1 0x1c00888851122 0xc00085f30012)) (q (w 0x1af41034001802e 0xe000810b00ba 0xc12004c001016d 0x4177807f0b4a) (w 0x4e21c81ec8023 0xce200ac0010015 0xacc00840138026 0x4641387cd0596)))) (q (q (q (w 0x1d2c19c85eb06b5 0xbb40ff82270a02 0x1ebc03785770e56 0x5e360856b0a7a) (w 0xc0c085800b0021 0x42c10340118002 0x2200cc0010d7a 0x26540e040038006)) (q (w 0x80c19780b11cd2 0x5a430d82550466 0x21ec43c8a61037e 0x2c15e841b07a2) (w 0xac401f84a70b36 0x7600880050002 0x1bc27e85010025 0xbb429e8c69119e))) (q (q (w 0x42c2fb86c10f5e 0x186c01640138002 0x1a7c20d81bf0026 0x7400082b1094e) (w 0x130c00880050af2 0x233c01640038006 0x56c01a808f09fa 0xc00084a70836)) (q (w 0xe0008011007e 0x82c0cc8abd0d9d 0x2c100401183be 0x2c42040138002) (w 0x4168400b8002 0x7e00082ca803b 0x3fa011c00101f1 0x408340258002))))) (q (q (q (q (w 0xa60008112804f 0x1a7a015c0010d41 0x4158402f8002 0xce00087868063) (w 0x105a01bc0010f29 0x439740398002 0xf600088228077 0x217a021c0011065)) (q (w 0x443e40458002 0x12600088d0808f 0xbca025c0010e7d 0x4085404d8002) (w 0xfe000803e809f 0x2452028c00111fd 0x420d40538002 0x15e000859480ab))) (q (q (w 0x20d202cc0010205 0x4190405b8002 0x17e000830280bb 0x5a2030c001036d) (w 0x401a40638002 0x196000806c806b 0x21b2033c0010361 0x411a406b8002)) (q (w 0x1c600080be80db 0x1342039c00103f5 0x42a640758002 0x1e6000855480ef) (w 0xb5203dc00103d5 0x1c44c40018002 0x15c177801080fb 0x15e039807100be)))) (q (q (q (w 0xbc023806d0035 0x1ce03c806d80be 0x342f1801100d9 0x1cc004807100be) (w 0x1ca426a401180ae 0x29a435e8031008e 0xbc00080770612 0x399c000402f8d7a)) (q (w 0x22023c6bd00c6 0x22c202bc04713da 0x894008803f01ba 0xc02b80070006) (w 0xba02bc0470012 0x15a2004c009002a 0x130c00a88470bda 0x15c008803f0006))) (q (q (w 0xc02b80128007 0x72001c0030012 0x26015802900c2 0x2400d80250099) (w 0x1af4015803100f2 0x220c00c888e8023 0x2102009c6e11b3a 0x1b84009883f0032)) (q (w 0x8c013801a8027 0x7603c80870246 0x7c17880670459 0x1d400d8023007a) (w 0x2c3c10e8050803f 0x210a011c6bd00d6 0x4e009804718da 0x5400980211081)))))))) (q (q (q (q (q (w 0x8615083648027 0xec43b81d9051e 0x96001803118d2 0x3c3c081e30aed) (w 0x28b40378e6904ce 0x276418686130c6a 0x3e360853d14aa 0x18c2a380251109)) (q (w 0x3584002800f0fc2 0x21e2007c0030a7a 0xa3c01080170092 0xc4031803b03b2) (w 0x78401b8d0c802f 0x13c00b87e30062 0x5e29e8d610056 0x10dc29e8bbf110d))) (q (q (w 0x5c29e86af00c6 0x192007c005001e 0x31a42b4883d0056 0xc42284c30bca) (w 0x5c21b8846802f 0x4c29e86af001e 0x1abc12a80de801f 0x14f4360806f05da)) (q (w 0x1400981ff00c6 0x18841388b26802f 0x1046ef80451a2a 0xec0e38a471c5e) (w 0x13f401880550066 0x313418487d3119e 0x14f400b804f14aa 0x1b843828013001e)))) (q (q (q (w 0x15a2010c0030056 0x5c00188450be6 0x3c00984c30042 0x1a4009400f802a) (w 0x29a4011400f801e 0x1af40008309003a 0x2244023807a8027 0x27b403d40178006)) (q (w 0x6a00bc0170006 0x14c02e401d944e 0x295429986bd09aa 0x58c48740218626) (w 0x2d1c21f854b0602 0xc4c4b788f314aa 0x1b043538b811706 0x840318895002e))) (q (q (w 0x16468e4005800a 0x39ac00982388043 0x6441f80210fa6 0x5c00786e1002a) (w 0x7a002c0050016 0x1af4000806b150e 0xd2005c01500f2 0x27b4002401394a2)) (q (w 0x5400983c6802f 0x1400b84c3001e 0xcc2788898800b 0xc40158011009e) (w 0x2c03e400f800a 0x14194800f000e 0x6c01c89d28017 0x1541eb804c801f))))) (q (q (q (q (w 0x14253802b009e 0x1c391800c8023 0xca40058011044a 0x2e00280030b7e) (w 0x1adc018832503d1 0xac062800e8027 0x77c16e400f8d6e 0xc4004803b001e)) (q (w 0x1a004c0130d6e 0x3e00288b10022 0xc400781e11151 0x2e194800b000a) (w 0x1400580151099 0x166402580088017 0xc00582250812 0x129c0034009800a))) (q (q (w 0x152004c00b0012 0x2e002888d005a 0x132007c0050449 0x3c027802b002a) (w 0x129c005c00b0d6e 0x14cc08a8576801f 0x1400780630046 0x2b9c6a340118012)) (q (w 0x1f442682050022 0x2c45585f3001a 0xc0048005001e 0x16c021801c8023) (w 0xc2466887cb031a 0x18c35e800100a2 0x17cc006807d109a 0x2400280111156)))) (w 0x1c001800b001e 0x15001e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h28 h30 h44 h60 h62 h64 h75 h76 h81 h91 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4005,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1016,(R u101 Z1898 101),(R u120 Z2680 120)⟩,⟨⟨(R u76 Z182 76),Z4114,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1194,(R u120 Z2054 120),(R u121 Z2932 121)⟩,⟨(R u76 Z496 76),Z1543,(R u62 Z2332 62),Z3300⟩,⟨(R u76 Z815 76),Z1753,Z2470,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u101 Z1936 101),Z2753⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,(R u120 Z1226 120),(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z1588,Z2359,Z3375⟩,⟨Z897,Z1782,Z2551,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u37 Z1974 37),(R u120 Z2839 120)⟩,⟨Z400,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2169 u108 108),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z695 u30 30) u142 142),Z1647,Z2390,Z3495⟩,⟨Z928,Z1817,Z2600,Z3909⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u21 Z1145 21),Z2029,(R u120 Z2908 120)⟩,⟨Z459,(R u91 (R Z1393 u75 75) 91),(R u37 Z2278 37),Z3211⟩,⟨(R (R u15 Z745 15) u143 143),Z1712,Z2420,Z3560⟩,⟨(R u91 Z971 91),Z1867,Z2646,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4019,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1036 u92 92),(R u37 Z1906 37),Z2689⟩,⟨⟨Z190,Z4118,Z190,Z190⟩,(R Z1206 u56 56),Z2059,(R u121 Z2936 121)⟩,⟨(R u76 Z500 76),Z1553,(R u62 Z2339 62),Z3318⟩,⟨Z819,Z1757,(R Z2484 u108 108),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4039,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u101 Z1940 101),(R Z2776 u56 56)⟩,⟨⟨(R u15 Z308 15),Z4143,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u57 Z1242 57),Z2124,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u15 Z621 15),Z1606,Z2370,Z3417⟩,⟨Z903,Z1791,(R (R Z2563 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2850⟩,⟨Z404,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2191 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨Z718,(R Z1655 u92 92),(R u15 Z2395 15),Z3505⟩,⟨(R Z933 u81 81),Z1822,(R Z2615 u179 179),Z3913⟩⟩,⟨⟨⟨Z157,Z4093,Z157,Z157⟩,(R u85 Z1158 85),Z2042,(R u57 Z2919 57)⟩,⟨Z476,(R u85 Z1475 85),(R u37 Z2290 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u15 Z779 15),Z1726,(R Z2434 u79 79),Z3639⟩,⟨(R u91 Z982 91),(R u37 Z1873 37),Z2651,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u37 Z1911 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1216,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨Z504,Z1562,(R u62 Z2343 62),Z3323⟩,⟨(R Z827 u79 79),Z1762,Z2488,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4043,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R Z2804 u126 126)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4153,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3013 57)⟩,⟨Z651,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2380 u126 126),Z3447⟩,⟨Z920,Z1799,Z2586,Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u120 Z2891 120)⟩,⟨(R u1 Z411 1),(R Z1338 u92 92),(R (R Z2195 u44 44) u171 171),(R u121 Z3150 121)⟩,⟨(R u15 Z725 15),(R u37 (R u1 Z1666 1) 37),(R u15 Z2401 15),Z3521⟩,⟨Z943,(R (R Z1844 u44 44) u164 164),Z2627,Z3944⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4103,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1168 85),Z2046,(R u57 Z2924 57)⟩,⟨(R Z480 u12 12),(R u85 Z1487 85),(R u101 Z2307 101),Z3258⟩,⟨(R u15 Z786 15),Z1732,Z2444,Z3651⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u60 Z2661 60),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),(R Z1931 u166 166),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,Z1222,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R u15 Z530 15),(R u91 Z1580 91),Z2347,Z3351⟩,⟨(R u21 (R u1 Z849 1) 21),Z1771,(R Z2537 u81 81),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R Z2829 u56 56)⟩,⟨(R Z375 u136 136),(R u121 (R u91 Z1277 91) 121),(R Z2165 u108 108),(R u121 Z3039 121)⟩,⟨Z678,Z1640,(R u15 Z2386 15),Z3488⟩,⟨Z924,Z1809,Z2591,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),Z2018,(R u120 Z2903 120)⟩,⟨(R Z429 u137 137),(R (R u91 Z1389 91) u92 92),(R (R Z2220 u75 75) u108 108),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z731 15),(R u101 (R u65 Z1692 65) 101),Z2411,Z3546⟩,⟨(R u91 Z967 91),Z1854,Z2642,Z3949⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4107,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1187,Z2050,(R u57 Z2928 57)⟩,⟨(R u76 Z488 76),Z1532,(R u101 Z2316 101),Z3262⟩,⟨Z793,Z1749,(R (R Z2459 u64 64) u176 176),Z3668⟩,⟨(R Z1012 u148 148),(R u101 Z1892 101),(R u120 Z2674 120),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1018,(R u101 Z1901 101),Z2683⟩,⟨⟨(R u76 Z184 76),Z4115,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1196,Z2055,(R u121 Z2933 121)⟩,⟨(R u76 Z497 76),(R Z1548 u126 126),Z2333,(R u120 Z3310 120)⟩,⟨(R u76 Z816 76),Z1754,Z2476,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u62 Z2770 62)⟩,⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R (R Z2998 u124 124) u126 126)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u91 Z1592 91),Z2362,Z3380⟩,⟨Z898,Z1785,Z2554,Z3824⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u85 Z1108 85),(R Z1983 u167 167),(R u120 Z2840 120)⟩,⟨Z401,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2170,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z705,Z1648,(R u15 Z2391 15),Z3496⟩,⟨Z929,Z1818,Z2606,Z3910⟩⟩,⟨⟨⟨Z148,Z4089,Z148,Z148⟩,(R Z1154 u151 151),(R Z2032 u56 56),(R u120 Z2909 120)⟩,⟨Z465,(R u21 Z1458 21),(R u37 Z2281 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R u15 Z748 15) u143 143),Z1723,Z2425,Z3613⟩,⟨Z972,(R Z1868 u108 108),Z2647,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4020,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1037 u92 92),(R u37 Z1907 37),(R u120 Z2692 120)⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,Z1213,Z2064,(R u121 Z2937 121)⟩,⟨(R u76 Z501 76),(R u15 Z1556 15),Z2340,Z3319⟩,⟨(R u76 Z820 76),Z1758,Z2485,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R u120 Z2791 120)⟩,⟨⟨(R u15 Z309 15),Z4147,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u57 Z1245 57),Z2135,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u15 Z622 15),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2373,Z3418⟩,⟨Z904,Z1796,(R (R Z2565 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4074,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1112 85),(R u101 Z1995 101),Z2852⟩,⟨Z405,(R Z1335 u92 92),(R (R Z2192 u44 44) u171 171),(R u57 Z3124 57)⟩,⟨Z719,(R Z1657 u92 92),(R u15 Z2398 15),Z3506⟩,⟨(R Z934 u81 81),(R (R Z1839 u44 44) u164 164),(R Z2616 u179 179),Z3917⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,(R u85 Z1159 85),(R u120 Z2043 120),(R u57 Z2921 57)⟩,⟨Z477,(R u85 Z1478 85),(R u37 Z2296 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z780 15),Z1727,Z2435,Z3641⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R u60 Z2655 60),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u37 Z1912 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨Z505,(R u15 Z1563 15),Z2344,Z3325⟩,⟨(R u21 (R u1 Z836 1) 21),Z1763,(R u57 Z2490 57),Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u37 Z1960 37),Z2806⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,(R u121 Z1268 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2382,Z3449⟩,⟨Z921,Z1800,Z2588,Z3901⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4081,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1131 21),(R u101 Z1999 101),(R u120 Z2892 120)⟩,⟨(R u1 Z414 1),Z1339,(R Z2217 u108 108),(R Z3155 u126 126)⟩,⟨(R u15 Z728 15),(R u37 (R u1 Z1672 1) 37),(R u15 Z2402 15),Z3524⟩,⟨Z946,Z1847,Z2630,Z3946⟩⟩,⟨⟨⟨Z173,Z4104,Z173,Z173⟩,(R u85 Z1169 85),(R u120 Z2047 120),(R u57 Z2925 57)⟩,⟨(R Z481 u12 12),(R u85 Z1488 85),(R u101 Z2310 101),Z3259⟩,⟨(R u15 Z787 15),Z1734,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨Z995,(R u101 Z1889 101),(R u60 Z2662 60),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4028,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z289,Z4133,Z289,Z289⟩,(R u120 Z1223 120),(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨(R u76 Z602 76),Z1583,(R u62 Z2348 62),Z3352⟩,⟨Z883,Z1773,Z2541,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R Z2830 u56 56)⟩,⟨(R Z376 u136 136),(R u121 Z1280 121),(R Z2166 u108 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z684,Z1641,Z2387,Z3489⟩,⟨Z925,Z1811,Z2592,Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),Z2020,(R u120 Z2904 120)⟩,⟨(R u65 Z440 65),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R Z2221 u75 75) u108 108),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z734 15),(R u101 (R u65 Z1698 65) 101),Z2413,Z3547⟩,⟨Z968,Z1857,Z2643,Z3950⟩⟩,⟨⟨⟨Z177,Z4108,Z177,Z177⟩,Z1188,(R u120 Z2051 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u76 Z489 76),Z1537,(R u101 Z2317 101),Z3263⟩,⟨Z797,Z1750,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1894 101),Z2676,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4015,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R u120 Z2685 120)⟩,⟨⟨(R u76 Z185 76),Z4116,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1199,(R u120 Z2056 120),(R u121 Z2934 121)⟩,⟨(R u76 Z498 76),(R Z1550 u126 126),(R u62 Z2335 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z817,Z1755,(R Z2482 u108 108),Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4037,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R u62 Z2771 62)⟩,⟨⟨(R Z298 u69 69),Z4141,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1228 120),Z2112,Z2999⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u91 Z1597 91),Z2366,Z3412⟩,⟨Z899,Z1787,Z2560,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u120 Z2841 120)⟩,⟨Z402,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2181,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z708,(R Z1653 u92 92),(R u15 Z2392 15),Z3500⟩,⟨(R Z930 u81 81),Z1819,Z2610,Z3911⟩⟩,⟨⟨⟨Z151,Z4090,Z151,Z151⟩,(R u85 Z1156 85),(R Z2034 u56 56),(R u120 Z2910 120)⟩,⟨Z466,(R u21 Z1464 21),(R u37 Z2284 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),Z1724,(R Z2430 u79 79),Z3632⟩,⟨(R u91 Z979 91),(R Z1869 u108 108),(R u60 Z2649 60),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R Z2697 u124 124)⟩,⟨⟨Z258,Z4123,Z258,Z258⟩,Z1214,(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨Z502,Z1557,(R u62 Z2341 62),Z3321⟩,⟨(R u76 Z821 76),Z1760,(R Z2486 u108 108),Z3773⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4041,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1957,(R u120 Z2792 120)⟩,⟨⟨Z333,Z4148,Z333,Z333⟩,(R u57 Z1254 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨(R Z643 u5 5),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2376 u126 126),Z3420⟩,⟨Z906,Z1797,(R (R Z2567 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u101 Z1996 101),Z2858⟩,⟨Z406,(R Z1336 u92 92),(R (R Z2193 u44 44) u171 171),(R u121 Z3143 121)⟩,⟨Z720,(R Z1658 u92 92),Z2399,Z3517⟩,⟨Z936,(R (R Z1842 u44 44) u164 164),(R Z2618 u179 179),Z3941⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4101,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1166 85),Z2044,(R u57 Z2922 57)⟩,⟨Z478,(R u85 Z1481 85),(R Z2299 u173 173),Z3247⟩,⟨(R u15 Z781 15),Z1728,Z2437,Z3644⟩,⟨Z989,(R u37 Z1876 37),(R u60 Z2656 60),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z286,Z4127,Z286,Z286⟩,Z1219,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨Z510,(R u15 Z1569 15),(R u62 Z2345 62),Z3327⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2511,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u37 Z1961 37),Z2823⟩,⟨⟨Z371,Z4161,Z371,Z371⟩,(R u121 Z1271 121),Z2160,(R u121 Z3037 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1634,Z2383,Z3471⟩,⟨Z922,Z1801,Z2589,Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1132 21),Z2011,(R u120 Z2893 120)⟩,⟨(R u1 Z415 1),(R Z1340 u92 92),(R (R Z2218 u75 75) u108 108),(R u62 Z3166 62)⟩,⟨(R u15 Z729 15),(R u37 (R u1 Z1677 1) 37),Z2403,Z3525⟩,⟨(R Z957 u27 27),Z1848,Z2639,Z3947⟩⟩,⟨⟨⟨Z174,Z4105,Z174,Z174⟩,(R u85 Z1170 85),Z2048,(R u57 Z2926 57)⟩,⟨(R Z482 u12 12),Z1527,(R u101 Z2311 101),Z3260⟩,⟨Z791,Z1735,(R (R Z2457 u44 44) u176 176),Z3663⟩,⟨Z1001,(R u101 Z1890 101),Z2663,Z3993⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R u21 Z1057 21),(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u91 Z1584 91),(R u62 Z2349 62),Z3353⟩,⟨Z894,Z1774,Z2547,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R u120 Z2837 120)⟩,⟨(R Z377 u136 136),Z1288,(R Z2167 u108 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z689,Z1642,Z2388,Z3491⟩,⟨Z926,Z1813,Z2593,Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),Z2022,(R u120 Z2906 120)⟩,⟨(R u65 Z441 65),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R Z2222 u75 75),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u15 Z736 15),(R u101 (R u65 Z1703 65) 101),Z2414,Z3551⟩,⟨Z969,(R Z1865 u108 108),Z2644,Z3951⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4109,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1190,Z2052,(R u121 Z2930 121)⟩,⟨Z492,Z1538,Z2329,(R u120 Z3298 120)⟩,⟨(R Z803 u12 12),Z1751,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1895 101),Z2677,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1031,Z1905,(R u120 Z2686 120)⟩,⟨⟨(R u76 Z187 76),Z4117,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1205 u56 56),(R u120 Z2057 120),(R u121 Z2935 121)⟩,⟨(R u76 Z499 76),(R Z1551 u126 126),Z2336,Z3317⟩,⟨Z818,Z1756,(R Z2483 u108 108),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R u62 Z2773 62)⟩,⟨⟨(R u15 Z305 15),Z4142,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1235,Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1603 u79 79),Z2368,Z3415⟩,⟨Z901,Z1788,(R (R Z2562 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2849⟩,⟨Z403,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2188,(R u57 Z3117 57)⟩,⟨Z714,(R Z1654 u92 92),Z2394,Z3501⟩,⟨(R Z932 u81 81),Z1821,Z2613,Z3912⟩⟩,⟨⟨⟨Z154,Z4092,Z154,Z154⟩,(R u85 Z1157 85),(R Z2035 u56 56),(R u120 Z2911 120)⟩,⟨Z469,(R (R Z1470 u30 30) u157 157),(R u37 Z2287 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z777,Z1725,(R Z2432 u79 79),Z3635⟩,⟨(R u91 Z980 91),(R Z1870 u108 108),Z2650,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4022,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u37 Z1910 37),Z2700⟩,⟨⟨Z262,Z4124,Z262,Z262⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨Z503,(R u15 Z1561 15),Z2342,Z3322⟩,⟨(R u76 Z822 76),Z1761,(R Z2487 u108 108),Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z1958,(R u120 Z2795 120)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4149,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R Z1256 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨Z650,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2379 u126 126),Z3445⟩,⟨Z908,Z1798,Z2583,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u101 Z1997 101),(R u120 Z2888 120)⟩,⟨(R u1 Z408 1),(R Z1337 u92 92),(R (R Z2194 u44 44) u171 171),(R u121 Z3144 121)⟩,⟨Z723,Z1659,(R u15 Z2400 15),Z3519⟩,⟨Z942,(R (R Z1843 u44 44) u164 164),(R Z2619 u179 179),Z3943⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4102,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R u57 Z2923 57)⟩,⟨Z479,(R u85 Z1482 85),(R u101 Z2304 101),Z3257⟩,⟨(R u15 Z785 15),Z1729,Z2439,Z3645⟩,⟨Z990,(R u37 Z1879 37),Z2657,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1049 21),(R u37 Z1915 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z287,Z4128,Z287,Z287⟩,(R u120 Z1221 120),Z2086,(R u121 Z2943 121)⟩,⟨(R u15 Z525 15),(R u15 Z1573 15),(R u62 Z2346 62),Z3328⟩,⟨(R u21 (R u1 Z847 1) 21),Z1770,(R u121 Z2516 121),Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1962 37),Z2824⟩,⟨Z372,(R u121 (R u91 Z1274 91) 121),(R Z2164 u108 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z671,Z1636,Z2385,Z3475⟩,⟨Z923,Z1808,Z2590,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),Z2016,(R u120 Z2901 120)⟩,⟨(R u1 Z420 1),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R Z2219 u75 75) u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1678 1) 37),Z2409,Z3545⟩,⟨(R Z962 u27 27),Z1851,Z2641,Z3948⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4106,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1182,(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨(R u76 Z486 76),Z1529,(R u101 Z2313 101),Z3261⟩,⟨Z792,Z1737,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),(R u60 Z2667 60),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4033,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,Z1225,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u91 Z1586 91),Z2356,Z3357⟩,⟨Z896,Z1775,Z2548,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u120 Z2838 120)⟩,⟨Z398,Z1296,Z2168,Z3105⟩,⟨(R (R Z692 u30 30) u142 142),Z1646,(R u15 Z2389 15),Z3493⟩,⟨Z927,Z1814,Z2594,Z3908⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4087,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1144 21),Z2024,(R u120 Z2907 120)⟩,⟨(R Z455 u75 75),(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2276,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1704 65) 101),Z2416,Z3559⟩,⟨(R u91 Z970 91),(R Z1866 u108 108),Z2645,Z3952⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4113,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1193,(R u120 Z2053 120),(R u121 Z2931 121)⟩,⟨Z495,Z1540,Z2330,(R u120 Z3299 120)⟩,⟨(R u76 Z814 76),Z1752,Z2465,Z3690⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2679 120),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
