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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (lf 401453) (lf 14966989007) (lf 17248919761)) (node (lf 86321394720901) (lf 1466515) (lf 531472590289027094) (lf 8255283293)) (node (lf 10738630792) (lf 4362477601) (lf 8523604047) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 8486466157489704943750) (lf 128108608413863) (lf 117658213859356))) (node (node (node (lf 4630585349) (lf 15772221512) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 123709085573321) (lf 811091)) (node (lf 26940249612297) (lf 16510337202) (lf 14832853203) (lf 9445881521099733975230)) (node (lf 6241394717) (lf 1614019) (lf 436900847076114464) (lf 3227975)) (node (lf 1368103) (lf 8560226109437932765320) (lf 57731139051561) (lf 15301640227))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 1728595) (lf 1859795)) (node (lf 3422740499) (lf 3959857181) (lf 6510321693) (lf 3326211)) (node (lf 1318945) (lf 125907840344261) (lf 15504023779) (lf 3342701)) (node (lf 22542605918217) (lf 1925339) (lf 876643) (lf 15771959336))) (node (node (lf 9731907719) (lf 12953460909) (lf 50583239802948) (lf 17114783959)) (node (lf 117108525670547) (lf 69823350956091) (lf 1826911) (lf 3326241)) (node (lf 123705863938193) (lf 56629748359175) (lf 9003074085041039229092) (lf 109960827043856)) (node (lf 1044931881915957384) (lf 15906611405) (lf 69826438291503) (lf 109964048269376)))) (node (node (node (node (lf 286739) (lf 15436636262) (lf 286739) (lf 286739)) (lf 11879686309) (lf 16040714439) (lf 1153052362330144976)) (node (lf 112711552868493) (lf 3557187605) (lf 135254830145746) (lf 8188166236)) (node (lf 10738630792) (lf 141300197744801) (lf 140202833862871) (lf 3309875)) (node (lf 125905692598437) (lf 40136939708425) (lf 9076843046387410583718) (lf 10469859356))) (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (lf 7449468943) (lf 123709085573265) (lf 2023669)) (node (lf 114910844559497) (lf 516155) (lf 16846151899) (lf 17249067233)) (node (lf 720662262378037388) (lf 1613893) (lf 141302345490593) (lf 3244363)) (node (lf 10846892702916925472774) (lf 647245) (lf 128108608659625) (lf 17046683683))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 6107619411) (lf 16443547861)) (node (lf 1220629) (lf 4362510365) (lf 123709890978005) (lf 3227913)) (node (lf 4362346513) (lf 125907571875973) (lf 59930162520101) (lf 3309935)) (node (lf 468400752277372936) (lf 6241787981) (lf 1925347) (lf 13087703092))) (node (node (lf 13490004103) (lf 11879653521) (lf 134705007206597) (lf 2023639)) (node (lf 14295474325) (lf 8523341883) (lf 53332690001999) (lf 3260709)) (node (lf 15101075617) (lf 98531217821735768159698950) (lf 9003074085041038983332) (lf 126453501706256)) (node (lf 385059) (lf 1695823) (lf 17114718439) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 17046683715) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 1712209) (lf 1153052362061512880)) (node (lf 3154255887) (lf 99517749035156) (lf 1794139) (lf 572024230805094462)) (node (lf 102814874558611) (lf 1153027620231053472) (lf 1008928926708973774) (lf 3277119)) (node (lf 99517413499013) (lf 468418346611163144) (lf 7047274597) (lf 12080021539))) (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 114912724066449) (lf 2007219)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 6510321755) (lf 141304291655872)) (node (lf 2214780943) (lf 46734143692805) (lf 1013431976714698912) (lf 3211601)) (node (lf 11342766215) (lf 1695949) (lf 15638241481) (lf 13087604776))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 14295916691) (lf 2023543)) (node (lf 46732801187861) (lf 532509) (lf 123709890928797) (lf 3178773)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 486445941139456068) (lf 3219847)) (node (lf 128104447402149) (lf 5167947789) (lf 7315693613) (lf 123157382692916))) (node (node (lf 11342520453) (lf 3959857203) (lf 1098995421161226388) (lf 1007675)) (node (lf 99516339626117) (lf 140200686117051) (lf 6510338127) (lf 3227943)) (node (lf 417827) (lf 127008023060679) (lf 56631493189671) (lf 10469269532)) (node (lf 1433773) (lf 5436465167) (lf 17114718383) (lf 139650862661696)))) (node (node (node (node (lf 106662426886276) (lf 123158724870216) (lf 106662426886276) (lf 106662426886276)) (lf 3288719399) (lf 53331750395921) (lf 974899)) (node (lf 113261375774854) (lf 1098977826827436180) (lf 8255168603) (lf 141304358756543)) (node (lf 1946378261) (lf 565315) (lf 53332690051153) (lf 3260741)) (node (lf 810742502202318980) (lf 128106595147913) (lf 7047274537) (lf 13422362659))) (node (node (node (lf 13221666949) (lf 14362173526) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 123709085524113) (lf 2023603)) (node (lf 1543675923) (lf 1126004372998078618) (lf 53332555767885) (lf 3227907)) (node (lf 4228079639) (lf 97926090784102505085681668) (lf 1153045214430625952) (lf 3309923)) (node (lf 15503581351) (lf 1695939) (lf 1049465172316979368) (lf 123156577386536))) (node (node (node (lf 40134925950983) (lf 17047576702) (lf 40134925950983) (lf 40134925950983)) (lf 11879702673) (lf 1744981) (lf 8523800679)) (node (lf 10537312403) (lf 368669) (lf 1008927827197329564) (lf 3326229)) (node (lf 10805813393) (lf 47834058006599) (lf 486445941139210276) (lf 98965710602256)) (node (lf 128104447385737) (lf 15906513101) (lf 15906480301) (lf 15772057652))) (node (node (lf 110512261177481) (lf 1482931) (lf 52232641372183) (lf 17114816731)) (node (lf 5838659603) (lf 17114325179) (lf 8523604059) (lf 3195179)) (node (lf 55528357437477) (lf 118211393151111) (lf 4353900032388126785574) (lf 10469531676)) (node (lf 1925307) (lf 7449862223) (lf 16040960209) (lf 14228676692))))) (node (node (node (node (node (lf 286725) (lf 15301640259) (lf 286725) (lf 286725)) (lf 368677) (lf 16040730831) (lf 17248919729)) (node (lf 112709673787525) (lf 12550824083) (lf 531476438915268630) (lf 1007725)) (node (lf 1310868) (lf 35738289045536) (lf 123710025195735) (lf 3178801)) (node (lf 88255274414894044026257412) (lf 1646665) (lf 9076870068535266394310) (lf 123155772080156))) (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 3154436111) (lf 14027448521) (lf 811059)) (node (lf 44533509529617) (lf 16510238886) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 51129237020685) (lf 1630403) (lf 53332622934048) (lf 3342663)) (node (lf 25841275035655) (lf 1044945627757707400) (lf 7047028777) (lf 15435874339))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 35737416622097) (lf 5839167571) (lf 1859763)) (node (lf 12013707411) (lf 483381) (lf 6241820749) (lf 3350935)) (node (lf 2214830097) (lf 112713432342661) (lf 1053968771944571074) (lf 3162479)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 1007723) (lf 139649252048936))) (node (node (lf 92918464454791) (lf 11879686289) (lf 50583239802900) (lf 2089207)) (node (lf 117110136283283) (lf 4362592303) (lf 53332690034775) (lf 3178789)) (node (lf 123708011454621) (lf 56630687948871) (lf 8707908163813707907236) (lf 116557896908816)) (node (lf 1044931881915941000) (lf 14832738445) (lf 13503584176538450182222) (lf 116561118134336)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686285) (lf 13893165199) (lf 1153052362330144944)) (node (lf 112710479093893) (lf 29140480991253) (lf 135254360342726) (lf 2089087)) (node (lf 3959660571) (lf 106115624206496) (lf 140202833862863) (lf 3326259)) (node (lf 99517145063557) (lf 44535120437257) (lf 9076870068535266164902) (lf 15771861020))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 14027448465) (lf 2056437)) (node (lf 6493974569610265067656) (lf 483379) (lf 14967070875) (lf 17249067201)) (node (lf 990879889489084564) (lf 46734412161093) (lf 141302345474257) (lf 3293515)) (node (lf 10847144907794593103878) (lf 745549) (lf 15638257865) (lf 98967321215016))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 5839151123) (lf 16443547829)) (node (lf 46731190509587) (lf 532533) (lf 123709890977949) (lf 3326217)) (node (lf 6509830161) (lf 125908377247941) (lf 55531981545509) (lf 3342703)) (node (lf 468400752277356552) (lf 7315529805) (lf 2056427) (lf 109963242962996))) (node (node (lf 110512261111943) (lf 12953460881) (lf 1098999269653364932) (lf 2056315)) (node (lf 12147925125) (lf 8523341871) (lf 69825498701911) (lf 3309861)) (node (lf 1008911880453062800) (lf 118211393167559) (lf 1892455) (lf 9664552976)) (node (lf 483375) (lf 5436465223) (lf 16040911055) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 53331750412361) (lf 1153051262549885104)) (node (lf 3154239495) (lf 134152566751396) (lf 6376104027) (lf 572024230804963390)) (node (lf 119859250954395) (lf 1153027620231053472) (lf 1144037465621479630) (lf 3350935)) (node (lf 125906229502117) (lf 468418346611146760) (lf 57731273498697) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 15101206733) (lf 2056439)) (node (lf 7674638256168252850312) (lf 3959840795) (lf 6241869909) (lf 3162371)) (node (lf 4228128791) (lf 55530236715013) (lf 1153045214564941984) (lf 3293521)) (node (lf 15503532199) (lf 1679555) (lf 15638241449) (lf 109962437656616))) (node (node (node (lf 891803995215036551) (lf 15772467302) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702697) (lf 14698602707) (lf 1040503)) (node (lf 46732801122309) (lf 3557138461) (lf 123709890863261) (lf 3227925)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 486445941139456036) (lf 85771570872336)) (node (lf 97318121824393) (lf 7315628109) (lf 13429720636300764741676) (lf 125356405981236))) (node (node (lf 13490004101) (lf 3557187603) (lf 9003002017000365523092) (lf 8523833435)) (node (lf 117110136348821) (lf 12953575599) (lf 8523620447) (lf 3309863)) (node (lf 811043) (lf 118210990497927) (lf 61029808136231) (lf 92369446043676)) (node (lf 1532077) (lf 6375989319) (lf 140203773452495) (lf 13422362691)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 53331750363153) (lf 1007715)) (node (lf 1187857) (lf 134152566636692) (lf 8255135771) (lf 140203773386943)) (node (lf 51129237069845) (lf 581699) (lf 53332690051105) (lf 3293509)) (node (lf 1026915284316102788) (lf 114912455598217) (lf 57731273269289) (lf 14227767331))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 14027399313) (lf 2056419)) (node (lf 1812111379) (lf 4362559541) (lf 6510321749) (lf 3252619)) (node (lf 279240770828025870) (lf 97926681079912863791333380) (lf 1859683) (lf 3342691)) (node (lf 15503515783) (lf 1794255) (lf 1925227) (lf 125355600674856))) (node (node (lf 40134925950981) (lf 106114751766697) (lf 51132995625029) (lf 8523800663)) (node (lf 12147925139) (lf 11658630516849915559964) (lf 1008927827197264028) (lf 3244315)) (node (lf 12953329821) (lf 56630151028807) (lf 128108474179749) (lf 105562780467216)) (node (lf 792726454291169416) (lf 14832738501) (lf 1067481769849749676) (lf 139650057355316))) (node (node (lf 13490266249) (lf 12550840499) (lf 531476438915366982) (lf 17114816699)) (node (lf 5838659591) (lf 17114325167) (lf 69825364418639) (lf 3244331)) (node (lf 29139809902597) (lf 127008023044231) (lf 4353927054535982366758) (lf 13087506460)) (node (lf 128655344124076) (lf 7449731087) (lf 16040927441) (lf 14362001475))))) (node (node (node (node (node (lf 155655) (lf 15302418532) (lf 155655) (lf 155655)) (lf 7315234853) (lf 14027448463) (lf 17248886961)) (node (lf 95118293082253) (lf 1482805) (lf 1108007568553951430) (lf 1007709)) (node (lf 1212552) (lf 106115691323553) (lf 140202833862875) (lf 3244337)) (node (lf 99517413531813) (lf 44535120453701) (lf 9076870068535266394278) (lf 125354795368476))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 114912858284177) (lf 679987)) (node (lf 2951695233922430500872) (lf 16510337190) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 88521223348365) (lf 1728707) (lf 53332622835744) (lf 3162443)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 15638257893) (lf 876579))) (node (node (node (lf 2617434119) (lf 15772418144) (lf 2617434119) (lf 2617434119)) (lf 35737416605737) (lf 6107603027) (lf 1728691)) (node (lf 14161191059) (lf 483357) (lf 51132995575837) (lf 3178761)) (node (lf 4362346525) (lf 125908377215173) (lf 1876069) (lf 3211631)) (node (lf 468400752277372964) (lf 1679437) (lf 1941739) (lf 105565196386356))) (node (node (lf 110510650499207) (lf 106114751733905) (lf 46734747664404) (lf 16577781975)) (node (lf 10537312389) (lf 69823350956079) (lf 69825498701915) (lf 3195173)) (node (lf 12953329809) (lf 56630687883271) (lf 9003056068993060733092) (lf 117657408552976)) (node (lf 385069) (lf 15906480269) (lf 13503516619794991923246) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 1597547) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 16040845519) (lf 1071986469257216176)) (node (lf 918828891648401540) (lf 3557072917) (lf 135254830145734) (lf 69826438225983)) (node (lf 6107144219) (lf 140750441922736) (lf 140202699612375) (lf 3178813)) (node (lf 125906229469349) (lf 468418346611163204) (lf 9076870067985174806694) (lf 139648446742556))) (node (node (node (lf 11074084997) (lf 14227955796) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 123709085556937) (lf 2007267)) (node (lf 7674566190327676371080) (lf 483355) (lf 1810525) (lf 141304358772929)) (node (lf 990879889489035404) (lf 55530505183301) (lf 123709890896033) (lf 3342667)) (node (lf 11745435815) (lf 745551) (lf 15638257833) (lf 105564391079976))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 11215908654132681342992) (lf 14430150867) (lf 16443416757)) (node (lf 46732801122323) (lf 4362444829) (lf 121510733455517) (lf 3244301)) (node (lf 6510092321) (lf 125907840311429) (lf 59930430971973) (lf 3252619)) (node (lf 97318121824421) (lf 6241755205) (lf 1941613) (lf 116560312827956))) (node (node (lf 9731907717) (lf 7084346957107568115856) (lf 990909030104334484) (lf 1040507)) (node (lf 14295408773) (lf 11732696719620923932718) (lf 6510338135) (lf 3326245)) (node (lf 303139) (lf 127007486189767) (lf 61029942616135) (lf 15771762704)) (node (lf 876603) (lf 6376005711) (lf 16040911023) (lf 12885778496)))) (node (node (node (node (lf 1597575) (lf 116561655005256) (lf 1597575) (lf 1597575)) (lf 1062946280693858444) (lf 53331750412305) (lf 1007735)) (node (lf 9961593105863934074886) (lf 134152566751380) (lf 8255152219) (lf 572024230268092478)) (node (lf 119859250946194) (lf 140750441808032) (lf 1144036915530088654) (lf 3178821)) (node (lf 125905692565637) (lf 110514274869385) (lf 57731273498665) (lf 548899))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 123709085556881) (lf 2023651)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 51133398294557) (lf 3187075)) (node (lf 6375612439) (lf 55531042086981) (lf 9445746397716005126304) (lf 3318163)) (node (lf 127004935774343) (lf 1794253) (lf 128108474212521) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 14430134419) (lf 974951)) (node (lf 10182836931262867980292) (lf 434221) (lf 121510330736797) (lf 3277077)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 468429893160960036) (lf 9663963152)) (node (lf 128104984289447) (lf 14027432133) (lf 15906676941) (lf 126455917625396))) (node (node (lf 11342585993) (lf 3959840787) (lf 1098999269653250196) (lf 8523833403)) (node (lf 117110136283269) (lf 17114341567) (lf 69825364451415) (lf 3326247)) (node (lf 1351717) (lf 127007083520135) (lf 4353927054535982596166) (lf 98966515908636)) (node (lf 1925293) (lf 7449731143) (lf 140203773452463) (lf 13423370312)))) (node (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (lf 3288719375) (lf 12396576851988690042896) (lf 1007699)) (node (lf 26939175854089) (lf 12752142502) (lf 4501428942933745877018) (lf 9445881521099734106334)) (node (lf 2214830101) (lf 680003) (lf 53332689952801) (lf 3342661)) (node (lf 1026919682362613892) (lf 1044949476249747652) (lf 7047258185) (lf 14362001443))) (node (node (node (lf 1105927) (lf 139652339056726) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 15101206673) (lf 2056403)) (node (lf 3422724115) (lf 4362559517) (lf 53332555767837) (lf 3260675)) (node (lf 423372451980984334) (lf 97926681115943859833552900) (lf 6913040483) (lf 3178861)) (node (lf 1035923583082487942) (lf 1925327) (lf 893035) (lf 126455112319016))) (node (node (lf 40134926016521) (lf 11879686313) (lf 46734814781461) (lf 7986798679)) (node (lf 14295408787) (lf 1564735) (lf 995415378645057692) (lf 3293467)) (node (lf 15100813469) (lf 56630687899719) (lf 130307497435301) (lf 9664225296)) (node (lf 1044931881915957412) (lf 15906480325) (lf 1957999) (lf 12885450816))) (node (node (lf 7379454313395251101828) (lf 12148170899) (lf 423386199232135190) (lf 16846119099)) (node (lf 10805747849) (lf 1144019871287689390) (lf 6376054863) (lf 3260715)) (node (lf 55528894308389) (lf 7896134315035445444742) (lf 4353927053985891008550) (lf 109961632350236)) (node (lf 1417261) (lf 4058707078566841466894) (lf 16040927409) (lf 14362894422))))) (node (node (node (node (node (lf 286727) (lf 15435874371) (lf 286727) (lf 286727)) (lf 892973) (lf 14966972615) (lf 15638077617)) (node (lf 112710479126669) (lf 3557187621) (lf 122060220809414) (lf 893021)) (node (lf 1310856) (lf 141300197744817) (lf 123710025162959) (lf 3277107)) (node (lf 95119098552453) (lf 57729259987013) (lf 8781695141208057757862) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 15101206735) (lf 549504032302579762)) (node (lf 2951695242168969052172) (lf 135252682358950) (lf 14967070931) (lf 9408965512754617893054)) (node (lf 121506572181645) (lf 1859779) (lf 53332488618016) (lf 3195211)) (node (lf 56627600613383) (lf 1044949476249731208) (lf 128108608659657) (lf 1925155))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 5704933395) (lf 9224480056518695862450)) (node (lf 945853788618653843) (lf 4362510381) (lf 6241820701) (lf 3211529)) (node (lf 6509830173) (lf 117111478853765) (lf 59930162520133) (lf 3285391)) (node (lf 468396903785332744) (lf 5436448837) (lf 1958123) (lf 12080144436))) (node (node (lf 11342520455) (lf 12953460905) (lf 50583239688212) (lf 2023655)) (node (lf 12147990677) (lf 8523358271) (lf 6510338139) (lf 3227941)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 9003074083391570215076) (lf 123154966773776)) (node (lf 483373) (lf 8707854109071898083468) (lf 13503584176538449985582) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 1925315) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14966972559) (lf 1153052362329948336)) (node (lf 918828892453707908) (lf 29140413874196) (lf 1108007568553951430) (lf 572024230805094494)) (node (lf 10404369013426366930962) (lf 140750441922720) (lf 140202699579599) (lf 3326269)) (node (lf 125905424130181) (lf 468414498119122952) (lf 1908841) (lf 11274616867))) (node (node (node (lf 13221568645) (lf 15772319828) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 14027432137) (lf 2007251)) (node (lf 7674638247921714299016) (lf 1007675) (lf 53332555817045) (lf 17248821441)) (node (lf 4228128795) (lf 55531042054213) (lf 1153045214564942032) (lf 3178833)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 128108608430249) (lf 11274838056))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 14698586323) (lf 134705476960436)) (node (lf 46731190509573) (lf 532525) (lf 123709890928845) (lf 3326223)) (node (lf 35736342732817) (lf 125908377182341) (lf 59930162274341) (lf 3187075)) (node (lf 92919941079177) (lf 7315497029) (lf 7315693645) (lf 117659824472116))) (node (node (lf 110510650499205) (lf 1466419) (lf 1098999269653364884) (lf 1007707)) (node (lf 14295670933) (lf 12953575611) (lf 69825498701903) (lf 3211559)) (node (lf 319523) (lf 113812943986823) (lf 61029808365639) (lf 139647641436176)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 17114718415) (lf 15772155968)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 53331750395977) (lf 974931)) (node (lf 113261375783055) (lf 1098977826827436180) (lf 6376087635) (lf 572022031244836926)) (node (lf 2214830107) (lf 1597507) (lf 1843297) (lf 3227973)) (node (lf 125906229436549) (lf 114912455614601) (lf 7047274569) (lf 1597475))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 15101206729) (lf 2023635)) (node (lf 1204243) (lf 16845889723) (lf 6241869853) (lf 3195139)) (node (lf 6375612431) (lf 55531042021381) (lf 1153045214564843680) (lf 3162467)) (node (lf 11745419399) (lf 1925325) (lf 15638012073) (lf 117659019165736))) (node (node (node (lf 22541129293831) (lf 17046683755) (lf 22541129293831) (lf 22541129293831)) (lf 12953460911) (lf 14698569875) (lf 974935)) (node (lf 10182981046450943836164) (lf 434205) (lf 1008927827197329612) (lf 3293461)) (node (lf 10625756967207516209168) (lf 1630279) (lf 486444291670442020) (lf 92368640737296)) (node (lf 128104984289445) (lf 14832771277) (lf 15906676909) (lf 12080472116))) (node (node (lf 13490069641) (lf 11289668610479358230546) (lf 1761367) (lf 8255135803)) (node (lf 7822230220957683957892) (lf 140200686117039) (lf 6376087639) (lf 3162411)) (node (lf 29140078370853) (lf 127008023109831) (lf 4353927054535982596134) (lf 105563585773596)) (node (lf 1925295) (lf 5302181903) (lf 9372022478413690945710) (lf 14227767363)))) (node (node (node (node (lf 2483101701) (lf 13422649416) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 12396644407632502292496) (lf 1007667)) (node (lf 44533509398543) (lf 135252682358950) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 51129505521685) (lf 811075) (lf 53332622934096) (lf 3211591)) (node (lf 1026919682631049348) (lf 936859236700815496) (lf 7047258153) (lf 15033172003))) (node (node (node (lf 1543577607) (lf 125359358771296) (lf 1543577607) (lf 1543577607)) (lf 35737416622121) (lf 8265082710607389065360) (lf 2056371)) (node (lf 5570207763) (lf 532539) (lf 6510321741) (lf 3293443)) (node (lf 423372451980951566) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 1384489) (lf 1794243) (lf 909419) (lf 11275165736))) (node (node (lf 9740205138888510980100) (lf 106114751766673) (lf 51132995510293) (lf 17114783975)) (node (lf 99516339626131) (lf 4362592315) (lf 1008927826794610844) (lf 3244321)) (node (lf 106113677893777) (lf 47833655336967) (lf 9003074085041039229124) (lf 13087408144)) (node (lf 1044928033423917192) (lf 13758931085) (lf 69826438291535) (lf 13087801408))) (node (node (lf 9887797121271134789636) (lf 1532083) (lf 531476438915366934) (lf 1144052309766652090)) (node (lf 10738630792) (lf 1581121) (lf 8523604055) (lf 3309867)) (node (lf 55528088969221) (lf 8486430125394151096454) (lf 131407277777063) (lf 116558702215196)) (node (lf 3288703013) (lf 14027448519) (lf 17248936145) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ea42dc35d08f5 0xa9242ec36309d2 0xa6a14ec29d0c72 0x644148c2910c62) (w 0x9e415040f181e2 0xa9633686928537 0x118242fc44308fd 0x7ea430c6890c3a)) (q (w 0x1a4a178c2f105ee 0x11f2431c6170c3a 0x121223ec4830c2e 0x15a2241c6610a1e) (w 0x16122b1c5630c5a 0x1a722b4c6390c86 0x18f434e46178cc6 0x18bc23648658c6e))) (q (q (w 0x110c231446d88ea 0x219e330848888eb 0x121e24386370919 0x11c2246c50706d6) (w 0x15d2434c0f5068e 0x1d44393486b8a7a 0x21be356853290db 0x157a438c6210aa9)) (q (w 0xdc424548738b6a 0x21de336868e90eb 0x21e623d861d0d1d 0x11aa43dc4bd08cd) (w 0x19b4348487d867e 0x63442681fa90ff 0xdcc2434881830a 0x20fa442c5091107)))) (q (q (q (w 0x194c34848878b22 0x1dd4077877e9113 0x223607380fe9117 0x11b2447c25b03f5) (w 0x99c18a4891867e 0x225621b85389127 0x1f2a44bc2dd0605 0x20c244cc81501de)) (q (w 0x22763ed889b81de 0x1caa44fc6530d25 0x7bc1d786ff0e6a 0x228e0d882a29143) (w 0x21e2452c27d0529 0xc321fdc3f707f6 0xdcc00c487984ce 0x22a60c28290914f))) (q (q (w 0x1c02455c2dd0541 0x1f12380c1ef0d86 0x113423748ad82b6 0x22c633182a0915f) (w 0x1192459c1b10539 0x3a43e648b58886 0xa52445c88b01ce 0x22e632688b784f2)) (q (w 0x22ee1d183d50749 0x7ea45ec4e10a49 0x12ac28948bf8412 0x230e17c81fa9183) (w 0x1f1245ec8bd0911 0x229a462c7d102d2 0x99c0f148a78646 0x232629e8554918f))))) (q (q (q (q (w 0x232e0ae815b0fcd 0x402466c5031105 0x19cc34948cf82ba 0x18dc32282a291a3) (w 0x235633182a291a7 0x7ba46bc62508c9 0x10242fb46ff8dfe 0x127c1ed83c291b3)) (q (w 0x236e29b8539080e 0x78a46ec25d03c5 0x223246fc25b030a 0x19a415148e182b6) (w 0x16dc13381e091c7 0x128e251864691cb 0x402473c4d51121 0x1dc08348e980ee))) (q (q (w 0x23b6064810491d7 0x1592477c0e50211 0x19f432348f1868a 0xebc436874491e7) (w 0x5d40e2486d8bca 0x23de173830291eb 0x1d3435c48f9829a 0x23f600586fb11f7)) (q (w 0xebc00588fb0e51 0x23fe3a6872891f7 0x240632d84eb08f5 0x1542360c6c30d81) (w 0x191a361c4610c42 0x114c33e890384fe 0x241e03783a6920b 0x71206fc0df1149)))) (q (q (q (w 0x9fc0fd48a582fa 0x242e33686889213 0x243625e80d108c5 0xc3a487c175051d) (w 0xcbc3f0491185de 0x50418849138fd2 0xffc2ec83c2922b 0x245e19186110c16)) (q (w 0x836308820d0c11 0x7ea48cc6090bb6 0xcbc230491b8cf6 0x247e2e68688923b) (w 0x1ae635d86b90015 0x1aee119822d0619 0x2486147862508c5 0x1f4a479c45311e5))) (q (q (w 0x1a22491c7cb065e 0x24241504925879e 0x32423349278372 0x24ae13c82929253) (w 0x206a496c2dd0d21 0x7ba497c3370662 0x64c49548fd91fa 0x24ce20d85269263)) (q (w 0x1a2237dc6fb03dd 0xeba49ac4630c3a 0x235c14747298e52 0x24de194846491af) (w 0x118249cc61f0d25 0x1acc005493b8972 0x12f429146b38d6a 0x24f617a869e8d6b)))))) (q (q (q (q (q (w 0x148a48dc5cb1235 0xd3c2b2493f89c2 0x250e13180b09283 0x251622882810c8d) (w 0x2b24a3c1410a49 0x44417e494980da 0x253606484629297 0x11824a7c1470a45)) (q (w 0x113424449519226 0x206040894892a7 0x1dda4a4c07b0211 0x544291495585ae) (w 0x2566194846c92af 0x1a4a4adc44d08e1 0x154a4aec4ff05ce 0x11d24afc28f0c46))) (q (q (w 0x258e0688961898e 0x259630883d90c15 0x118a11ac2350131 0x4344504967898e) (w 0x7cc17e49698216 0x214096496b83e2 0x25be283848492db 0x25c622985030909)) (q (w 0x25ce33484550915 0x25d6197887108c9 0x25de18a82090521 0x15fe307857f0c25) (w 0x19a417a85090d41 0x25ee194856692f3 0xa8a4bec53d0aed 0x1784450497f80a2)))) (q (q (q (w 0x18842bc49818bbe 0x26162a085849307 0xa844c3c2330379 0x41a4c4c64511a6) (w 0x25fc4c3498b8096 0x261e24582a30542 0x98412b891103f5 0x138429b4911862a)) (q (w 0x263e2138536931b 0x264621385070a6d 0x264e21984d30a71 0x265628184cb0a65) (w 0x16324cbc07311dd 0xa924ccc5dd06ae 0x1604151499b85ba 0x68415145818916))) (q (q (w 0x41c0158102933b 0x26860738290933f 0x14f44d1c35d0af1 0x269e17781fa934b) (w 0x13fc4d4c6530549 0xac01682909357 0x26b62ee85828057 0x11ea4bcc6ad12f1)) (q (w 0x20724d7c35d1306 0x12024d8c5a30b32 0x8bc45f49b386ba 0x217e32b885e845f) (w 0x26a245fc0ef08e1 0x190c14949b589c2 0x113445f49b78c5a 0x1b0400549b98c9a))))) (q (q (q (q (w 0x26ee28484868d83 0x15042d286650b11 0x26fe02e8392937b 0xa8a4e0c2dd1355) (w 0xd742bd49c38376 0x271e32d895c938b 0xa5a461c2fb1185 0xa7a4e4c64b032e)) (q (w 0x8cc1514237846e 0xa6a4e5c2790536 0xb744d449cd8cce 0x27462848866939f) (w 0xa6a4e9c2dd0539 0x10f405a49d59186 0x276629e857893af 0x257632d866d12b9))) (q (q (w 0x26924eac66313a9 0x1abc48849a58cba 0xbd4331829a93b7 0x277e48d869e93bb) (w 0x278621b85ab0749 0x259a4d6c3571359 0x15042c149e381a2 0x279e017847093cb)) (q (w 0x246a4f4c37513c1 0x27ae35286a10be2 0x1c5a4f6c2d10ef9 0x23fe19d83af11fe) (w 0x1a924f7c2610629 0x66a351c6a30c66 0x8d2352c033041e 0x172c33f4235809e)))) (q (q (q (w 0x17de2e385f68cff 0xdfa1c0c3230701 0xc9c2a1437f8646 0xdf6191837c8a87) (w 0xd421aac32106a9 0xc841a943518642 0x176e2e285da86a7 0xa5246cc5c711b1)) (q (w 0x16f42e949f181ce 0x6a60b781a88ba7 0x9da0d5c16f0355 0xc6419e427782e2) (w 0xcee18c833a867b 0xd9a1b4c31b06d1 0x5b40c043678636 0x179e2df85e68303))) (q (q (w 0x178a19cc3190671 0x16fc2f245e38b7e 0x14fe2e0853e8bcb 0x23c20c1c16d0305) (w 0x56404048f18c92 0x250632489408103 0x269245fc64d117d 0x197442d49a58b26)) (q (w 0x217632e885c93e7 0x249a46dc32111b5 0x7d448b49278cce 0x262631b8988922f) (w 0x253a1fdc4fb07f5 0x19942c049f58982 0x26062df89808b03 0x2a4d9c65d1365))))))) (q (q (q (q (q (q (w 0x1adc00546bf8d7e 0x2e35e800a8d6f 0x7ba35ec6f703dd 0x1bf40f746f78df2) (w 0x1be6383827683df 0x9da37ec70904ed 0x1c941d742778e16 0x1c2639383ae8e0f)) (q (w 0xeba385c72b075d 0x1cec29f43af8e5a 0x1c9e39c853e8e4b 0x1d0a29fc7370a7d) (w 0x1d3c35e472b8e9e 0x1c1e3a787068d7b 0x1b9229fc74f0a7d 0x1d4435b46e58ea2))) (q (q (w 0x1bde3a886f68d6f 0x1b22384c7510e11 0x1d3436946c98e9a 0x1b9e3a686e68da7) (w 0x1c5a378c74d0de1 0x1d3439047178e9a 0x1ba63a386e88e43 0x2a38cc7470e31)) (q (w 0x1d1c0f7400b8e8e 0x1b5e39a86d683df 0x1c6a36ec7350db9 0x1cd4399471b8e6a) (w 0x1afe39a86be8e5b 0x1b3a385c7350e15 0x1c4c37646cf8e26 0x1bd638986f48ddb)))) (q (q (q (w 0x1b62365c7130d95 0x1c4c38746d98e26 0x1b8638986e08e1f 0x6213bc71304ed) (w 0xee400c4713901e 0xc9619280188773 0x62190c3210031 0x203400c47338f2e)) (q (w 0xc5e18b80188e6b 0x62191c3230031 0xecc00c4327864e 0xefe1df80188767) (w 0x6239bc7b10031 0x1fd400c4739900a 0x1d0e3fc80188e77 0x623a3c7df0031))) (q (q (w 0x1ff400c474d9026 0x1d4640480188e9f 0x623cbc8010031 0x1d7c00c47b18f92) (w 0x663bd80188ebf 0xf0a00bc0170785 0x541e140118022 0xf0e0b98724802b)) (q (w 0x14fa392c1730e4d 0x249c14e453f82e6 0xfee32d83fa8e4f 0x257a3bdc669130d) (w 0x5f42ac47c982fa 0x1fd603489e88fbf 0x1fe62d1859f1035 0x1ff62d88345074d))))) (q (q (q (q (w 0xe9a400c02d0335 0x20162d884370692 0x6cc404c6670b11 0x17542198608901b) (w 0x14142858014901f 0x249e31f82949027 0x257e0c6827d052d 0x11924c3c8c31161)) (q (w 0x3b439b49e981a2 0x16dc1d249f781ba 0xd743ea49f9886e 0x17a430549fb8f96) (w 0xd7c35c49fd8b5a 0x27fe23f847d0896 0x280627e84f70e15 0x280e427832f1045))) (q (q (w 0x213a502c18b052d 0x249a503c8230b3a 0xb443ba49278c56 0xc92505c2cb1413) (w 0x14ba506c8d30362 0x1f4a507c50b084e 0x8ba508c7cb0b3a 0x7840ef829f05f2)) (q (w 0x198c2f485ad0ad2 0x16b42b442f98366 0x6bc48d4a138bd2 0x27f434f85850bae) (w 0x16cc2a0865f0bd2 0x28560d98584835f 0x16cc2a08a178bd2 0x97c4d34a198cc6)))) (q (q (q (w 0x95618a830f04aa 0xa4a4d3c32908e5 0x1a940964a1b806e 0x186c3444a1d8522) (w 0x111447d4a1f8aa6 0x5d42aa48fb888e 0x3243108a218522 0x123a511c46708c2)) (q (w 0x69c47e4a2589c2 0x6840e248fd834a 0x13cc2914a2782ea 0x28ae16e830a9453) (w 0x1272468c4e511a1 0x139c2914a2d8ce6 0x5bc0b681c4945f 0x28ce06484649463))) (q (q (w 0x118251ac4af145d 0x13942914a37895e 0x19542ba4a39895e 0xdbe1b7839e9477) (w 0x1d1a51ec36b0905 0x28fe0088015002e 0x1d32520c32f0725 0x290e42c8011002a)) (q (w 0x13cc522c2e90d25 0x12ec2934a478cea 0x1c3638682da9493 0x1a9a525c4f10a49) (w 0xd41a94a4d85ea 0x170c3444a4f87be 0x294e171830294a3 0x1a42434c64d10d1)))))) (q (q (q (q (q (w 0x118252ac21b043e 0x1a5a52bc31d0632 0x1c0a52cc21b043e 0x1562381c24d0d7a) (w 0x1c1c3974a5b804a 0x121252fc41d14bb 0x154a530c66506e2 0xbd41864a638b82)) (q (w 0xaac3134a658d56 0x29462de8a5094cf 0x71a534c53d0c4d 0x1b0a535c16f02da) (w 0x15e2361c5cf066a 0x8644be4a6d808e 0xfe42ba4a6f843e 0x29b2539c3f314e3))) (q (q (w 0x17a43084a6d808a 0x29de29e855094eb 0x296a53cc10f0279 0x16fc3474a5b82fe) (w 0x19d444f4a7b8b86 0x17a4351489f85c2 0x16ac21d860c94fb 0x2a061b8858294ff)) (q (w 0xe82541c5e90b56 0x19544ec4a858876 0x14941f7868e93b3 0x16f45314a8789de) (w 0x1a042a4862694c7 0x2a2601d83208a93 0x29e2545c6870ab1 0x106c1c94a79843a)))) (q (q (q (w 0x5c00a8738951b 0x17a43534a8f8022 0x2a4e22688749523 0x26a254ac65512f9) (w 0x19a414d4a9789e6 0x2a6e0d081c89533 0x13cc3494a9d854e 0x19842f4858a953f)) (q (w 0x2a8e35583109543 0x2a9622680f308e5 0x28fa553c2dd0d25 0x98c3074a3f8fde) (w 0x2aae135876e9553 0x2ab62de85c10aa1 0x2abe23883db09b5 0x24b2558c6ab0f19))) (q (q (w 0x6841534ab38bba 0x2ade00b8322956b 0x2ae61e383cb10c1 0x174a55dc4c11451) (w 0x81c55ec70b0e7e 0x2b063a585e4957f 0x148a561c5cd0c25 0xbc434f4ac58976)) (q (w 0x16ac2f48584958f 0x8fc12286fe9593 0x17b40dc85849597 0x299413089ea8bdb) (w 0x1aac532c66305ea 0x4400a874e959b 0x1792567c83b002e 0x2b4634986950cb2))))) (q (q (q (q (w 0x17a424786410b05 0x1a9a569c5ab06e2 0x19945694ad58c76 0x19a41b9848a95a7) (w 0x2b660d081c695af 0x1d14170867515a1 0x1272568c7091142 0x11142304adb8232)) (q (w 0x1a5c30a869495bb 0x1aac17889ea8d2b 0x95c17889de8d2f 0x25924efc6ab04c2) (w 0x17a44ef85ab0bd2 0x110423049658d56 0x29862268a6095bf 0x2b862d583710749))) (q (q (w 0x11bc23883db06a5 0x2b9600780e315c7 0x148a573c0151511 0x13943854ae98982) (w 0x1a1c2914aeb89de 0x28de2228a3695db 0x290e42c80171485 0x7ea577c4090d4d)) (q (w 0x1492578c26104ae 0x106c3b14af38836 0x3cc07a801895eb 0x2be6135876c95ef) (w 0x2ade1b58373156d 0x21a257dc0e30645 0x19bc3444afd889a 0x22ec1aa83a295ff)))) (q (q (q (w 0x2bde0718af69603 0x1be21d806f0749 0x194581c43b0749 0x150e2e48542960b) (w 0x2c1e1d2802f0739 0xa52584c0e308e1 0x11541924a1b9436 0x2c361aa839e9617)) (q (w 0x4b2587c5ef1231 0x17c434f4b11810e 0x2c5607982949627 0x294a58bc6ed0301) (w 0x29bc18142438486 0x29c61ad8a7094a7 0x1492525c4131495 0x1c6c39f4a7394e6))) (q (q (w 0x9458cc5d30676 0x218258dc463040e 0x15d2430c5cf066a 0x29cc58ec3ef07d6) (w 0x2c7e3a285e694e7 0x1fca529c2e314a5 0x2c8618d8319071a 0x16dc1b881b31541)) (q (w 0x2c8e28684849543 0x160a592c2050301 0x2a0a593c5e90b56 0x16b450b4a838cc2) (w 0x2ca62768522942f 0x136626f83b509b1 0x23a26fc61d13e5 0x82c01883e3024e)))))))) (q (q (q (q (q (q (q (w 0x1cda047c0ad0166 0x25dc178412780d2 0x138423d420b8d5a 0x2cae1978a2292ef) (w 0xc3a4e1c6671385 0x2cbe3568b2d85ea 0x277a598c5d705e1 0xe3a599c65f0bd2)) (q (w 0x1341bf4b35865e 0x12242458507166f 0x2cee19488be9673 0x2cf6151804b0209) (w 0x27d259fc4c10ee5 0x1b40844b4189e6 0x2d16469848a9687 0xdfa5a3c0690649))) (q (q (w 0xbc41874b49880e 0x165c3de49ef93de 0x13cc35a4b4b8f66 0x1acc38a833a969b) (w 0x2d4604280b4969f 0x147a5a9c1410a45 0x260c4f94b5589da 0x26a416e829d0342)) (q (w 0x260e1ae85970cae 0x2d5e2eb81930ac1 0x2d6606c80e50e6d 0x2d6e0a684ed0a49) (w 0xeba5aec59d1655 0x2d0a5afc4130db2 0x196c1524b6181ca 0x8de11d823696c7)))) (q (q (q (w 0xff25b2c44d0915 0x113423543fb87f6 0x1a8411b891a87fb 0x155211bc8c30d46) (w 0xd142354b67865e 0x2dae21b861296d3 0x148a5b6c32f08cd 0x22225b7c4b109c6)) (q (w 0x10dc29b48898cda 0x124c24b846296e3 0x2dce25d8a56892f 0xa4414a827d1511) (w 0x2dde2638a5696eb 0x1de25bcc4ed129d 0x10dc2974b7796ee 0x1224314846e96f7))) (q (q (w 0x2dfe21e853496fb 0x17cc5c0c36d0b05 0x167c2aa4b838cbe 0x2e1e0c68290970b) (w 0x197c5c4c5e90d39 0x22e045812c9717 0x2e3628384210a61 0x23da5c7c6651501)) (q (w 0x142c3514b918292 0x4418b4b938bde 0x192c4af4b95802e 0xc6c2d1838e92bf) (w 0x5f45c24b978632 0x6625c2c31f0632 0x1ec0824b998422 0x21d633288749737))))) (q (q (q (q (w 0x1fda5cec34508e1 0xa40804b9f88ca 0x122a014c0e5025a 0x40a5d0c489080e) (w 0xf6c2384ba382d2 0x2abc2374ba588de 0x2e9e0a68522955f 0x121a5d4c24b0605)) (q (w 0x5341814bab86f2 0x2ebe1a2855e975b 0x4025cec6491739 0x2ec618c831d1466) (w 0x2d4a45dc3731175 0x18f42444b53895a 0xd041cf4bb38c66 0xd142364bb5885a))) (q (q (w 0x11540634bb781de 0x525dcc0db04fa 0x14ba466c48d119a 0x11442374bbb8a12) (w 0x2efe03d83a6977b 0x2e5640580151729 0x20125e0c5071755 0x2ed44664bc380e6)) (q (w 0x402466c06906e6 0x11445ce4bb58192 0xc6418d838e978b 0x140c2838b94978f) (w 0x100420186a29793 0x2f360b485369797 0xc5a5e7c4530911 0x115443a4bd181ba)))) (q (q (q (w 0x2f460768bd097a7 0xe725eac4230c21 0xdac21185b1068a 0x2f660df85b897af) (w 0x121c0348401073d 0x2f7603483b897b7 0x2f7e0338071062d 0x22ba5f0c4bb08c1)) (q (w 0xd141fe48af81de 0x25cc5ee83a287fb 0x2f764058ab7172a 0x21ee3bc887b0fed) (w 0x31c06480d901ba 0x2f2418b87ff0502 0x114c2448ad70956 0x2f76334831917ba))) (q (q (w 0xe9a5f1c2dd054d 0x2f765ee8be5885e 0x1dea5f3c2dd1539 0xc5c140845510ea) (w 0x2f765ee807b00d2 0x10b45ca8bc9179d 0x3b443d4be98cd2 0x1ffc08280c901ca)) (q (w 0xe9c1d183ff17d2 0x21ee18c8bdd00e6 0x41a5cfc0ef173d 0x13845e487ff128e) (w 0x104433484530912 0xffc2008486928f 0x1de24a3c947172a 0x1744f4875d0102)))))) (q (q (q (q (q (w 0x65c3d787c7172e 0x15943fb8317031e 0x113422a83790816 0x1224243862f0c82) (w 0x1fcc3348319063a 0x2dcc3fb437990f6 0x1ffc245844d13d3 0x19a41bc8bc9080e)) (q (w 0x1de40ac875c86f3 0xc6c1c686b50836 0x8ba5eec1410632 0x784151829d04fe) (w 0x201c3d781b303be 0x2fa640585970b46 0x11aa5d8cbdd1761 0x1ffc5d887f70c92))) (q (q (w 0x12242708bc9093e 0x251c1bc8b9508a6 0x19a443d87f317d2 0x133c4fa87fe86f3) (w 0x1224235877909c2 0x1134324847101d2 0x23b423249478cd2 0x1fdc18c831d11db)) (q (w 0xa8a1bcc379128e 0x6cc5ef8bb18502 0x165c2d188070f5e 0xde402a8bc71793) (w 0xde6334887b0fe6 0x19042b28b990abd 0x10dc1d3487b8c5e 0x2f7627687fe9733)))) (q (q (q (w 0xc6c5f5c4ed08f5 0x1fec5f6c657063a 0x2e5c3f9437986f2 0xde61bc87fe972f) (w 0x1fdc07782c90f8d 0x3243ee877908ca 0x41c082816902ba 0x2fbe1bc8319063a)) (q (w 0xc6418e80c9173d 0x9e43258295173f 0x2e5a5f8c2cb0f8e 0x2f7c18b87af00d2) (w 0x32423287f701ba 0x1f740b48103133e 0xde418c831d17e2 0x201a1bccbef00aa))) (q (q (w 0x3745e24b978cce 0x2f7e0348106978b 0x23b25f7c15d0205 0xc6418e8bc700aa) (w 0x127c2038b9491db 0x251c235848b0912 0x1fda4a3c669089a 0xde42c7894711da)) (q (w 0x4141cc8b4491db 0x11942bc80c90342 0xc7c18c831d0636 0x201c32a86690b1e) (w 0x3b418b48078b4e 0x11345e2847115ae 0x23b43f988070fee 0x16c41bc480786f2))))) (q (q (q (q (w 0x59c5ee847a91db 0x15402e81070eba 0x195c18e831b178e 0xde42c785b30f5e) (w 0x201c3fd88ed0fe6 0x1ffc0ae8b7686f3 0x28cc081480796e6 0x1fdc18c831d100e)) (q (w 0xde61bc8649100f 0x2fa2476c5d70ac5 0x19a415349479792 0x2dde0d085789467) (w 0x1de25e4cb850f5d 0x5045ca8ae909aa 0x13842368103093e 0x1134244848b080e))) (q (q (w 0x2e565f687fb0cd2 0x18c40838b5308d5 0x2e545e8897f009a 0x1134244848b09c2) (w 0x2e565f687fb0cd2 0x2f225eec2f50539 0x2e544f44bc980f6 0x1ebc21b8bbe93d3)) (q (w 0x200c2ce859f0fe6 0x2e564f487ff06f2 0x2efe1bc8bc91005 0x5743ee82c90ef1) (w 0x27a43ff8bc982d2 0x1ffc5df8b9897d3 0x1540834bf193d2 0x2fa45e3cbc717e7)))) (q (q (q (w 0x2e545f887f317d3 0x2fd632282a097e3 0x2fa65f8858f17d1 0x1ffc5df8bc9020d) (w 0x2fa43f949e993d2 0x163c5ca49e993d2 0x2efe0d982a2972b 0x2f26077864d052d)) (q (w 0xc7c18c8b9f1441 0x27a43e383791006 0xe40824379972a 0x1345a249e9805e) (w 0x144a510c6690096 0x19c5e84b95876a 0x2e7e0b48103020e 0x1de607489f50ef1))) (q (q (w 0x5043f98af30eb9 0x414081807b00ea 0x113424484e10ef2 0x1ffc5f687fb0cd2) (w 0x19a44a94779973e 0x1f25cfc4e115e7 0x40c510839502ca 0x1f1a4f4c9e9020a)) (q (w 0x1ebc4f480ef170a 0x19a424583790ef2 0x222c45c4779889a 0x116416582d10f8e) (w 0x276e0b489da9173 0x1de43fd4b859016 0x1f745c287ff17da 0x106c59047799172))))))) (q (q (q (q (q (q (w 0x5a40b287ff0eba 0xde41a287f3178e 0x22e43ee87791006 0x165c5cb89468ebb) (w 0xd143f9875d0b1e 0xde61bc87791006 0x18323aec65708f5 0x192c14b477987aa)) (q (w 0x36c14b480384f2 0x41a45cc64b031a 0x504083494780f6 0xde61bc88069643) (w 0x662403c5090d39 0x6842be4b85841e 0x107c39686f2972f 0x2c1c1ee8354978f))) (q (q (w 0x109c5874bd1873a 0x1d0a587c6a90762 0x20bc00a8011002e 0x36c075874297d3) (w 0x12241bd8b0a97db 0xa4a585c665090e 0x223a13dc18d04f6 0x110c240488f849e)) (q (w 0x1024026838097e3 0x160a5fbc39d074e 0x124c1d74bf98cbe 0x19945494bfb87a6) (w 0x240e33389029527 0x6a25fec03b0331 0x2ffe2ba8579044a 0x1b02600c5411019)))) (q (q (q (w 0xff2601c0cd01a6 0x114c59143fd8c92 0x52c2924b238cc2 0x3002603c41b180b) (w 0x133c43e4c018b52 0x30261f5836690fb 0x2722605c2cb0f21 0x19744d149c981d6)) (q (w 0x15524d1c17302de 0x110c3d0879b1676 0x1e6431385b11677 0x1e743d184eb1306) (w 0x5c431b86690cce 0x19b4329817302da 0x3bc14a4c0d8b1e 0x1e6c608c64d181f))) (q (q (w 0x19b431382790886 0x304e0b8865302e6 0xd5c609848b0f39 0x1104606816f0af2) (w 0x5cc336858f0c4e 0x1e72606c1710ca6 0x1e8c2c085a51676 0x5c43138441181a)) (q (w 0x194c13c817302da 0x1dea59dc58f0cda 0x110c3ce4c0d8b02 0x16dc2d5879b0ef6) (w 0x1e842aa8329117e 0x110413c816d0b62 0x5cc336858f0c4e 0x1e6a609c1710ca6))))) (q (q (q (q (w 0x1554194832f117e 0x22fa60ac17302da 0xdfa60bcbc90ab6 0x122c15181b10a0e) (w 0x19a42c0877b0912 0x305c3cd84430f3a 0x304c3cc8c150f42 0x2cec3cf86270882)) (q (w 0x163c13c817302e2 0x28122c0c66d0ca6 0x303a502c64d01ea 0x1e6c59dc64d04f2) (w 0x304e355869e981f 0x1b1260ac15315d1 0xfd402f85e70e56 0x71c2bb85790496))) (q (q (w 0x16ac3d186551462 0x5b4003800302de 0xe0c2c781e902e6 0x16dc3c740078b02) (w 0x5b45b34007800e 0x24c44ea41e982e6 0x1e640f487a10c96 0x1ea42c787a7000e)) (q (w 0x1e4a003cc0f0b02 0x16043d4800713ba 0x7a644b88b0800f 0x6c42c0c9c10539) (w 0x1ea406d80eb0e66 0x1cae334879d0cc6 0x1cac44bc629116d 0x303e0c582908e57)))) (q (q (q (w 0xad445b862f018d 0x1ccc148818503f6 0xa6c4e587a7181e 0x1cac13c82a30362) (w 0x36c0758732981f 0xa8c0d88c0f182f 0x272a395c2790e56 0x10dc3064c0f912e)) (q (w 0x26160dc89849833 0x14a60dc6671395 0x71c2bc805506ae 0x3ac399829d0472) (w 0x5cc0b6816f01b6 0x1e8c2cc8655181e 0x306e395878f1836 0x303c60d81b7182d))) (q (q (w 0x1ea4541879c836f 0x2892607c6530cae 0x19b4313868f0882 0x2a0c2c187a90bba) (w 0x199c0b9817106e2 0x1e8460dc541181e 0x1e642cc87a30b3e 0x12b448f4c1d8b46)) (q (w 0x1e6c1a28b690abe 0x19b431384410886 0x5cc0b885e90f52 0x19f400b4c1f8a82) (w 0x64c2ea873303f6 0xd14478855f032e 0x19ac31384430f36 0x6dc0b987a702e2)))))) (q (q (q (q (q (w 0x16140dd8c0f0c96 0x1e842a0858306da 0x1e6433380070b3e 0x1e3c2cc87a30b46) (w 0x13b43cf41b78e56 0x13843d488650d52 0x1104313847b0cda 0x160c1ab81b70c8e)) (q (w 0x199c0b98171183e 0x16643d18541181e 0x30743ce85a30f32 0x1e3c2cf87a10c96) (w 0x6de13c80070e56 0x253a33ec4bd129d 0x307625e8c0f89e6 0x1ea460e89db0f3d))) (q (q (w 0x2ca4edc7a713ba 0x297a60fc43d02ce 0x149c2228389078e 0x12f40a9846308ce) (w 0x92c3aa8c1f0f3e 0x15dc1fa89db0f26 0x1dc43d186550af2 0x39c0dd804f0f36)) (q (w 0x5cc0648c1701de 0x28c411e87a50f2a 0x5b40b781c700aa 0xa8c395878f036e) (w 0x71c02a810504f2 0x1e3c0db816d02de 0x276c3cd47958e56 0x22dc4f880ef0ee2)))) (q (q (q (w 0x1e7e3ca862904f2 0x1e4c1258b030ea9 0x15e43cc83570f3e 0x199c3ce87a31346) (w 0x5cc3ca86510cd2 0x71c02a8a31000e 0x1e3c0db816d02de 0x150454140078e56)) (q (w 0x1cae0088732836f 0x1cca3aaca21020d 0x1e560088015002e 0x2a023cfc44d1739) (w 0xf3c1c647a58a82 0x28c6518878e93b7 0xd42540c18503b9 0xd5c51243dd87ba))) (q (q (w 0x1cae00a872a944b 0x5cc0b884430c4d 0x19b4275868e9607 0x9ee325827a982f) (w 0x1dc260fc3850a3d 0x1c3c880e905ae 0x154c2e783389843 0x5cc0b680030aaa)) (q (w 0x167c4a4878e9847 0x35c36a87191846 0x1e4c3b8815b051e 0xc0b882cb05ae) (w 0x1c3c8816d0012 0x1e843cc879b1842 0x1e6c6108799173a 0x1614204837c8007))))) (q (q (q (q (w 0x1c6603380fe8013 0xa8c03882810e65 0x199c0d9871901fe 0x268e2cb89a29847) (w 0x1543c785a3038d 0x5b40b780ff1846 0x1e4c0ad89a30f46 0xb2c16b877102df)) (q (w 0x11043cd8c210006 0x5cc00387910c4e 0x1c605400382e2 0x302e00a87329347) (w 0x1e9c26a84cd0f29 0x26004880c8f2b 0x6be0d78b3113f9 0x108c2ab879512b1))) (q (q (w 0x17a44fe86110b9a 0x2e743d085910f46 0x1aac2c7817302da 0x1dc433687a904ce) (w 0x1e4c003879105ae 0x17bc5ea41739346 0x17540c78c0a8aaf 0x1e8c2c887a111e2)) (q (w 0x1e9c30886130bd2 0x155c228844f0c82 0x10bc39547958b1e 0x99c35585570f2a) (w 0x1144227858f0f4e 0x5cc064828e8e57 0x5c44d187930e56 0x1ea4003879102da)))) (q (q (q (w 0x1aac56341738cda 0xd142a0855f0bae 0x1e8432f85e90c92 0x1e4c2cc859f0f46) (w 0x1e9c0b9878f1346 0x163c33687a90cd6 0x2ccc35581ae82e7 0x1e8c3c787a10f26)) (q (w 0x165c2d1859d1346 0x1ea40b987990f4e 0x252451841738cda 0x5bc1858799047a) (w 0x19b43d4815b05ea 0xa3c06489a30f26 0x5c40b682d70ee2 0xc0b980070f22))) (q (q (w 0x26ac3d440038f36 0xc3a0b7c2dd05ea 0x19b40b787a90d56 0x3443b8815b1606) (w 0x5c44d1828f0f26 0xc003879102da 0x5be1ab8c008007 0x2a1c1f5861d1201)) (q (w 0x6be333898482e7 0xdfa001c6570005 0x2762395c4070366 0x306c3ce47718b22) (w 0x100c2fb47938006 0x1e623cac60b0c26 0x167c2d187a10f26 0x1e6601d83508f27))))))))) (q (q (q (q (q (q (q (q (w 0x1e6e0b3843d0a6d 0x11b43d0c649149d 0xa723d3c46f025a 0xa8a3d4c1070612) (w 0x25cc14084890e56 0x1ec038873308aa 0x1e7433481051442 0x5c414780c90006)) (q (w 0xe003879102da 0x163c2cc87930f45 0x412395c0030f1e 0xa3c0648a6b00aa) (w 0x1e440b880030f1e 0xe395816d000e 0xf0a003c31f0e49 0xc7c29f416d863e))) (q (q (w 0xc7e0778bec82e3 0x283a1e1c64d115d 0x1934552453f8d52 0x1cae2c88a948e4b) (w 0x24c2399c65f142d 0x19a45b2478f8c96 0x1e4e33488a28f23 0x2b923cec5bd17f5)) (q (w 0x130c43047a38c9a 0x228e3348b4490c3 0x2c3a121c1490485 0x197c4b248af877a) (w 0x25963268b1492b3 0x2cba4c2c6ab13dd 0x195c5f849a382b6 0x8de331823693b3)))) (q (q (q (w 0x162a4f7c65f1521 0x22e22c3c5870c6a 0x11443d1458b84fa 0x22e632d8c168f47) (w 0x1b0a4acc3b712b1 0x130c55c46c38986 0xe8c01c8b0093fb 0x16642cf8848941f)) (q (w 0x12bc25c83ae942f 0x14f40be85549463 0x2a4600b8ae694d7 0x29aa54ac9b11695) (w 0x29bc0e24aa58b22 0x2b1e0018b4e9573 0xd4a572c6a916fd 0x2b9e5d2803b0ab6))) (q (q (w 0x14f4581c35d0ae9 0xe3422089a6961f 0x213454749a788f6 0x2c56284879a951f) (w 0x6a2597c62108c5 0x58c29c40418082 0x6a6357843709a2 0x2cc603381b103bd)) (q (w 0x122c24484071181 0x2d162cf87c29183 0x2d2e009800d01ed 0x2bea5a7c4ad0a4d) (w 0x2bee23780f581ea 0x2dfe1d784b308c1 0x2f56261892508c1 0xc35986d101a9))))) (q (q (q (q (w 0x2fc60ff818297db 0x2d0a5fdc247083d 0x36c0814b4381d6 0x305e0b481089817) (w 0x149a502c2791409 0x130420d8c1b82a2 0x13cc276883c9843 0x3096574878a9847)) (q (w 0xa42613cc230a45 0x73c0824c2981de 0x2392615c0ef1852 0x11c4190835300ce) (w 0xa54322827d174a 0x63450280ef0c9a 0x1d4a472cc2b1852 0x2efa502c1470296))) (q (q (w 0x1d7a615c6310c52 0x1db400a8011002e 0x10cc2698534985b 0x38c4af87a2985f) (w 0x30c602884868f47 0x25c2619c04d090d 0x2c324b8c66506e2 0x1a3a586c00d00ca)) (q (w 0xd9a61ac67309ea 0x16741c64c378e46 0x14941e485229873 0x25a600189689877) (w 0x23f24c0c0031301 0xc35948fd8006 0x2e001800a8d67 0x23ea35bc0030d6d)))) (q (q (q (w 0xc36048fb8006 0x1ae600186b88d83 0x1bfa35fc0030d7d 0xc38046ff8006) (w 0x1bee00186fa8e03 0x1bda35ec0030d79 0xc0f746f78006 0x27fe00189fe83df)) (q (w 0x2282568c00315a1 0xc56548a18006 0x1c0e00187029597 0x2282001c0031805) (w 0x186449c4c038826 0x19c0d881e08c33 0x228419685509273 0x30f624f8512865b))) (q (q (w 0x169c3d24c3f880e 0x310635f86fe8f4b 0x30ec52f82491141 0x15a415142498a4a) (w 0x6cc2d485849887 0x8243064c458a82 0x1acc3624c478422 0x1bfc36d8a789893)) (q (w 0x1e5a53cc6bf0d72 0x211400b8011002a 0x313636083ae9897 0x19a42444c4f87d6) (w 0x772629c45518a3 0x21520eec1e1005a 0x14e262ac6530caa 0x18dc1504c5782d2)))))) (q (q (q (q (q (w 0x6542b14c598c8a 0x13ec1ac847a98b7 0xc0b64c5d8ca6 0x162262fc35d06be) (w 0x318633281b506f6 0x23ea631c0b917d9 0xcc429384630826 0x138c3944c658656)) (q (w 0x196c4684c6789d2 0x31ae10f85e498d3 0xa744c381ad1211 0x31b646186a69213) (w 0x2efa637c32b1899 0x12ec5d34bbf8cce 0xd1c076846c98e3 0x72c02e8af898e7))) (q (q (w 0x2be60be859d047a 0x2be463ac2670f81 0x2e3c23a883a95f3 0x17242e385af18ef) (w 0x1f040be89208b5f 0x167c63a45af8b5e 0x31ee064810298f3 0xc1c2d784ad1129)) (q (w 0xc1457c882118f6 0x171c21b860895f3 0xc1c2d38c7d8b8a 0x11d263fcaf9109a) (w 0x14245674c8198f6 0x13844d488591902 0x320629c8537095a 0x17242e38a9b0b09)))) (q (q (q (w 0x157c3cc85609537 0x17454d86290f33 0x169413387c10b46 0xef41db823d185a) (w 0x11642e485c50782 0x2be44268c7f1042 0x17141db87989537 0x2a408347998b92)) (q (w 0xef41db8a9b1902 0xc1c18282dd0782 0x16945208a8e8153 0x10fc20d805d0c12) (w 0x171c3e0826b185a 0xef462583070b8a 0x99c41083c1076e 0xc1c2d18c74860f))) (q (q (w 0x199c62243079042 0x2a6e25d84629483 0x16bc42685a718ed 0x312c1838c7b0976) (w 0xef41db85c70152 0x2a618285c90782 0x171432485a7175d 0x308c5b143078b92)) (q (w 0x11dc16e82f510b2 0x2be62758b628b5f 0x2bcc5d7c4e10549 0xb7417a88590ca6) (w 0x31de16b878a988b 0xb7417a89ab10b1 0x1341be4c7f9076 0x20bc6228c7e9903))))) (q (q (q (q (w 0x158c42640a98152 0x28563338a14988b 0x161263fc05d0395 0x5f40e54c838b4a) (w 0x321e0778102990b 0x32262c280510b05 0x321a645c5c90b8e 0x323605487d9060a)) (q (w 0x171c0dd897f0b19 0x3143894c8f8b92 0x172c50d82950c8e 0x39c3c54c918b92) (w 0x2b3a64ac9611927 0xedc27084ff0912 0x21644d483c1077a 0x323c648862f05ea))) (q (q (w 0x323e05487d905ba 0x3246394872106cd 0x20ec64ac0c91929 0x323c3148665052a) (w 0x323441780a90fb2 0x2a605487d904f2 0x323631486391435 0x16642c888810f81)) (q (w 0x20ba647c1f903ee 0x20ea64ac0ef192a 0x41c5108c979356 0xc1416e82f510b2) (w 0x21643bd8c969933 0xb7417a828111a6 0x32643898267037a 0xc144cf80a903ee)))) (q (q (q (w 0x325e0a585268153 0x157a63ac59918e9 0x17242e283450c92 0xa9427c89809933) (w 0x31fc4104c9b8d22 0xef41358c2d047a 0x15840ba83b70782 0x149a63fc5c50b92)) (q (w 0x1e2c64ec151097a 0xf041db83bd1896 0x32641cd88e1105e 0x2ff42088c7f18fa) (w 0x7d42af85610c12 0x1f042e485c50b8e 0xf041de826b185a 0x5d44bd439b876e))) (q (q (w 0x17242e281cb0726 0xa724bdc05d0836 0x1740e48c7f8342 0x8f41cd85b11042) (w 0x9ac61687c10152 0x31d41db83c1077a 0xd144bd88208737 0x119c06488b692f7)) (q (w 0x2ff44bd882f0976 0x312c2af85610652 0x8f41cd86af0c0a 0x1f042e485c503ea) (w 0xf041de826b185a 0x147a1cdcc75076e 0x104462584bb09e6 0x171c2d8860918fa))))))) (q (q (q (q (q (q (w 0x17141e083bd076e 0x208402e8a9c92f7 0x172c34f885912f6 0xca4233497b8b8e) (w 0x7140ba828d0ac6 0x181462584bb156a 0x1f64417897b0d5e 0x18a4318864b0c92)) (q (w 0x9ac6168c750736 0xf041de83b7047a 0x21343e080a90b8a 0x2a4331869e8737) (w 0x25ee35585cb0b8e 0x7dc14e8a210379 0x2aec3c54a9d8ad6 0x2a74083814102b6))) (q (q (w 0x2b3c4bd88590152 0x25ee1db83bd0782 0x1f6433482791569 0x16540e581c902fa) (w 0x1540b48106953b 0x8f44bd8845153a 0xf0456787c10152 0x25ee1cd83b7077a)) (q (w 0xa5a54ec2c30dfd 0x66a55ac279192a 0xa843148ab5191a 0x151405481f504f2) (w 0x7124bdc97b0736 0x1654054823d18fe 0x1f643e0839b02fa 0x3b460b439b92f6)))) (q (q (q (w 0xe6e133839a8b2b 0x191a4bdc5110d4d 0x17242e5844d0cd2 0x1a7a55ac64d04f2) (w 0x1b0461b4abb8cbe 0x31d60be87d8986f 0x321263fcb8f1041 0x16944108a8f00ba)) (q (w 0xef41db858f0b56 0x2ff42af4c858782 0x17140fa8bfd8ac2 0x199c2c24c8d8b92) (w 0xe6c42985c70b92 0x18a431882a0993f 0x5f442685611943 0x327c0d081c502ea))) (q (q (w 0x1f0405485c5047a 0x323264fc5c904ce 0x327c63c884d1942 0x31e614280a904ce) (w 0x30b2646c44b0c4d 0xedc11e826b190a 0xe6c42983c1077a 0x30b613387c118f2)) (q (w 0xe6c42980a91399 0x1c4a054cc2d0fb2 0x21321cdc0db01d6 0x3740824c2d865e) (w 0x191c326882e98f3 0x17242e584410886 0x1540b38106990b 0xdc441085a30392))))) (q (q (q (q (w 0x327c4ae883a993f 0x8f42e485850342 0x1aa442c87ef0f82 0x171c2e2843d0c12) (w 0x7dc0fa80a904da 0x199c2c14c9f8cce 0x327c650c5c70b92 0xca41978c44993f)) (q (w 0xb745d64c458b8a 0x1f6413c8c849947 0x329e11e88f8994b 0x2a43f78c9f108a) (w 0x5f46524ca990b2 0xc1c426859f038a 0xdf423d8443105e 0xef423b865709da))) (q (q (w 0x16140d08c8b06ae 0x32962e385c90cbe 0x40407280d90645 0xb443c54cab82b2) (w 0x168c0e480551956 0x329441d83711042 0x197c2c28c8b0342 0x327c4228ca11952)) (q (w 0x1fbc11e85c90b8e 0x2a40fa826d0f82 0xb443f74c8b83ee 0xa046064c9f8152) (w 0x32ac036832308aa 0x7d41368c9f0f16 0xdec64580a903ee 0x1e2c11a8080981b)))) (q (q (q (w 0xef44b98c9f0e26 0x16340dd860704da 0x199c2e485c7181a 0x322c0fb80a903ea) (w 0x1f6459d882e8c0f 0x72c1c7817d065e 0x1f62606c84d0f82 0x329659d8ca18596)) (q (w 0xf2424983ed1899 0x11ec240838d0172 0x110c197846508c2 0x20ba654c80b0b76) (w 0x303402d8ca9194a 0xef41ab837d007a 0x1f0405487ef047a 0x303641d884d1042))) (q (q (w 0xcbc23280c90521 0x9e46428bc9105e 0x7140ba817d0fb2 0x195c606858d0342) (w 0x171c33386071076 0x163c3e0823d0b92 0x169442685ab1042 0x2f262d686079916)) (q (w 0x7dc42688810ac1 0x22062e485c503f2 0x28562e485c71429 0x30363ec8c930521) (w 0x181e3038bc91429 0x1db25e4c8d30911 0x27c46504c8b84d2 0x18e4314814f0f16)))))) (q (q (q (q (q (w 0x2a43f7823d0606 0x2a43f782e71916 0x322e2568460829f 0x53e0a7866310b1) (w 0x2a4649c2cb0fdd 0xebc07c86c0994b 0x32b613c829e9953 0x2206426864b1101)) (q (w 0xa8a657c95d0fdd 0x1f640a78cb184f2 0x81c2a9414f994a 0x32644104cb38406) (w 0x32662c88597109a 0x171c2e58661100d 0x21344dc8c74900f 0xca46228563105e))) (q (q (w 0x17140e5838f02ea 0x214c2cc823d17e6 0x26a2622c8210c0e 0x32d62708c7585ce) (w 0x59c6228357090e 0x20ea622c0a90fde 0x19b46228cb7938e 0x2a413687ef108a)) (q (w 0x53c3e081f703ea 0x25cc5828320988b 0xa9a037c39d00de 0x7dc1408b0585fa) (w 0x2b265cc66903f2 0x7dc04c88f70282 0x2a43f7823d077a 0x9b421e8395006a)))) (q (q (q (w 0x1c4c05481f703ea 0x32e4389890706e6 0x3114345806f06e6 0x7dc0fa826d087a) (w 0x1be054814f108a 0x32da483c2cf1141 0x2a43f7866d00de 0x2a465387ee80df)) (q (w 0xcbc535406f80de 0x1fbc11e8ca294d7 0x1822622c29d0152 0x171c21e8ca38d52) (w 0x31144224ca78b8a 0x9b40378859194e 0x2a40fb81f5029e 0x53e624805e80df))) (q (q (w 0x1a22624c0d90e25 0x1ba653c66f0966 0x16cc0374cb78c0a 0xb2c1688c0c9973) (w 0x1c4a606c0a90fde 0x25144cf810700c2 0x11ec221882f0c92 0x13840b385c90b96)) (q (w 0x171c2e586630d3a 0x201c41d835d0cba 0x16c4410860710a6 0x7dc0fa8cb904da) (w 0x211465b806f0152 0x2ed42314cb9988a 0x327c3c54bb58886 0x12b45da882f09a2))))) (q (q (q (q (w 0x20ec0b38077112a 0x7d413685b9100e 0x2ed6054860703ee 0x1bc5da81d71819) (w 0x32e46228845196e 0x18a431c829280df 0xa4e3348bc883af 0x181c4298659175e)) (q (w 0x40231cc06f10b2 0x18e25d7c48b166e 0x216405487ef05ce 0x48423a463980de) (w 0x39c077878b105e 0x8f418182950192 0x18e441d80a90fde 0x2a43f7862905ce))) (q (q (w 0x7dc582806f10b2 0x1be03780a903f2 0x1bc090cca50fb1 0xb2c13c87d880df) (w 0x1be05487ef00de 0x74e02581d30379 0x18e60de80510f21 0x122a582c0510915)) (q (w 0x1bc1de8b0506fe 0x2ed622686610c0e 0x2f260ea81cd0ac1 0x1bc0d084ed135d) (w 0x181c42985970caa 0x17242e28bc8988b 0x1aa430b4bc980de 0x15e4310847b09c2)))) (q (q (q (w 0x1bc0d085c70b96 0x214c1ae85970caa 0x20ec62288450c0e 0x271a30bc821176a) (w 0x6841ae85790c36 0x185c42c865500de 0x20842cb80a90fde 0xa925dac60710a6)) (q (w 0xdfc24284e105ce 0x1fbc1de86690362 0x1bc31c844d0152 0x216432a81f70c0e) (w 0x20ec30388530c2e 0x19245e44617976a 0x2a9459d87d88c73 0xe7c1948345109a))) (q (q (w 0x7d4136843b03a6 0x7dc30b81bd00a2 0x214c3e080a900de 0xd5c4fc4bb58c0e) (w 0x7dc0e981a10ee2 0x181c429806f0c2e 0x2f265da8639109a 0x179c622c7010e95)) (q (w 0xaa46598227193f 0x16ec3b681550606 0x25f41fa853d047a 0x2f2442287710caa) (w 0x75464c80a90fde 0x214c5da8639109a 0x9a403781a10c0e 0xafc4c04bc9976a)))))))) (q (q (q (q (q (q (q (w 0x1494102849307a6 0x10442aa85510a4e 0x5541d183a50652 0x185c0fb81d31016) (w 0x1db43b883570a7a 0x2a43f7897d04d2 0x6840ea8c990caa 0x2f2431c884d00de)) (q (w 0x8165da860710a6 0xd5c10289f91089 0x2ed431c884d0ee2 0x1bc0e981a10c2e) (w 0x816303885303ee 0x27e41368b0d0379 0x7d42a2877106ae 0x68442980a9076e))) (q (q (w 0x7dc303806f03a6 0x31ea1e9c437040a 0x188462984650a52 0x1442bc83810e26) (w 0x2e641d2832906ae 0x21342d8880518fa 0x6841de843707a6 0x19540fb806f03a6)) (q (w 0x814417860710a6 0x185e028837e8a53 0x18e60ea81cd0ac5 0x23c2b186050a71) (w 0x10f40ba81670202 0x18e43e0826d038a 0x7d4006804f06a2 0x2a411e85c5076e)))) (q (q (q (w 0x181c03781d30342 0x3282027c20503ee 0x9b60ea808f9102 0x7dc426804f037a) (w 0x1fbc294860700de 0xbf45fa404f8152 0x7dc05481f90916 0x13c4d2883b0cd2)) (q (w 0xef429488210c2e 0x1bc0d0860710a6 0x23c3e0404f8d16 0x163c2cc8591011f) (w 0x1fbc3038853009e 0x5d4606404f8152 0x8f42cc8529838a 0x181c429806f0342))) (q (q (w 0x20160a081088c73 0x1fbc31c826d0f81 0x20ea136c06f0152 0xf4c410835d1376) (w 0x684136877106ae 0x2164303885300de 0x3282027c845009e 0x14a43e0426d8c96)) (q (w 0x1bc0d0823d03aa 0x181c42988210b2e 0xf4c136879887a7 0x9b605487ef040a) (w 0x192c3e088f50ac1 0x8f42e485c51102 0x4842a2806f0342 0x23a090c26d0b62))))) (q (q (q (q (w 0x9b42d881210b32 0x1fbc30388530a8a 0x74c507408f8152 0x1dc41ab820503ee) (w 0x181c429808f109a 0x1f6414881d50342 0x48603781cd194a 0x48441084bb16d9)) (q (w 0x81441782910192 0x1f64027808f109a 0x48603781cd194a 0x5040a9888d0f15) (w 0x1bc0e980a90fde 0x148a0e9c1f70c0e 0x1d2c51885e70d1a 0xc0c11382a90e02))) (q (q (w 0x1f040e2817903a6 0x16ec65287d90242 0x814417823d1016 0x1dc432a897d07ea) (w 0x2a43f7804f0b22 0x181c429808f109a 0x2602027c06f0342 0x184083406f8962)) (q (w 0x2a6275851e811f 0x1c4a090c0e90205 0x74e083899f1442 0x171c2e586631279) (w 0x81616e8a9683ab 0x2d72136c8810f81 0x13ac4c143d38976 0x155459285508a53)))) (q (q (q (w 0x13bc2ef868e8c0f 0x1a362598adc8c73 0x1af439e474b865e 0x22362b981c68f33) (w 0x155247aca5d083d 0x1dc249ec17f066e 0x22224c1c1a706ca 0xc1c4264a5d8552)) (q (w 0x10e621c8530860f 0x2c3633784930d11 0x1ae2592c6290541 0x1ab40ea4bb5803a) (w 0x2f2625c852683ab 0xe325fac4f310b1 0x1bfa606c3ed07e6 0x2932172c2e505c2))) (q (q (w 0x29362e385cb0cc6 0x20ec33482fd0535 0xc1e183882098fb 0x7e40fb8caf18f9) (w 0x110c5ea41f98d16 0x13c357831298fb 0x74a4e0c9c102d2 0x5a44e0883b1816)) (q (w 0xbc23641d383f2 0x21140e98ca083f3 0x36463b4ca58fde 0x267c0818a210e26) (w 0x5a44e0883b020e 0x211465281d30fb2 0x41c033839a83a7 0x10f42bf49c18206)))))) (q (q (q (q (q (w 0x6f4125876d0d52 0x7dc02a804b0392 0x1f040d0804f0b8a 0x325433181050546) (w 0x20820fbc2790fde 0x1ec0d08853134a 0x213408282a3177e 0x9e433181f7170e)) (q (w 0x74c42c8845192a 0x74c42c884503aa 0x7dc64987d883ef 0x74c42c884503aa) (w 0x20ec354880683ab 0x21140e9885903aa 0x168c2ce826c83a7 0x306441041d58b1e))) (q (q (w 0x17142e385a303ef 0x74c2c78845009e 0x171c2cb81f684db 0x163c422804f0b8a) (w 0x285442941f783a6 0x163c13687c103ee 0x5543b641d383a6 0x74c208843b0a4a)) (q (w 0x31a411f824883ef 0xb9c47c814d14e6 0x227c32b880b0b76 0x16c4426853d0706) (w 0x7dc30685ab10a6 0x171c02781d309d6 0x300a136c7c10b8a 0x31a4122823f1876)))) (q (q (q (w 0xb9c47c814d16b6 0x13ac44f880b0b76 0x2164136882103a6 0x2c9445b426d8f82) (w 0x74c13c85af192a 0x201e51589a88aff 0x15fc3f74845809e 0x7dc306426d84da)) (q (w 0x29cc4f982488aff 0x218c634861b14b2 0xb9c4e388f9029a 0x227c32b880b0b76) (w 0x2efc42981d309d6 0x926136885904f2 0x2114592c1411589 0x239441781d309d6))) (q (q (w 0x216413682490fde 0x9b630d85768493 0x17142e385b70afd 0xfbc450457f809e) (w 0xb1c52c8c3b108b 0x5345ad869518d2 0x16ec44f82e711f2 0x216427586571016)) (q (w 0x92612487d903a6 0x309247cc04f0615 0x74c47c814102b6 0x1fbc42c81d309d6) (w 0x1fbc0e985af0492 0xb744bd42498492 0xf041de85c70b96 0x145c12484770cc6))))) (q (q (q (q (w 0x12c445045af83a6 0x30ec122823f057e 0x2d6c1f583030a46 0x9e4642847b029a) (w 0x198c32b880b0b76 0x1f0465081d309da 0x16be2d787ef0492 0x214c4f9857f1041)) (q (w 0x172413c8c850e66 0x74c12484ed0cc6 0x1fbc65085af0fde 0x15fc2888a4c8aff) (w 0x11dc28b83c1077a 0x29fa124c24903a6 0x15fe02785c50b8e 0x16be11082270aed))) (q (q (w 0x4122e5c14d03a5 0x1c408248f981da 0x20bc33e878a92f7 0xbd44d4885894ff) (w 0xf0c5a981029833 0x1e2a5a9c1d301de 0x74c0a0815b0d6a 0x162c6168392984b)) (q (w 0x19c3b687130836 0x74c02a807100ea 0x20bc61289c0985b 0x172c56249c191ca) (w 0x20ec0e98ab5105e 0x1fbc16587d90492 0x76c137890e956b 0x19c02781b10f26)))) (q (q (q (w 0x32407280d90e26 0x31a620a88a0921f 0xcc42334c858486 0x3bc0738a7e992b) (w 0x192c45b4a7f83a6 0x3fc016819b1943 0x29fc14881f5184a 0x2d4c4174a7f956a)) (q (w 0x29fe124883b14fe 0x270653f89c11569 0x309418582dd1831 0xe7a53fcab5009e) (w 0x56c0904b538822 0x29fc4178c770243 0x270655a89c10fb2 0x15fc44189890911))) (q (q (w 0x20ec33489c109c2 0x30c41cd457f8492 0x270427082491076 0x213425d8b2a94ff) (w 0x208453f82950c96 0xc0c125876d0afe 0xa6c15182dd0b96 0x92441d866904f2)) (q (w 0x21c22bfc1d30f82 0x15fc3ec45cb865e 0x394624457f8fde 0x29fe0aa8ba890e3) (w 0x2fd22bfcc930afd 0x13840e98a4d949a 0x2fd22bfc9c10afe 0x2ad6417844d10ce))))))) (q (q (q (q (q (q (w 0x92441d81d30afe 0x29222bfc9c109c2 0x5040ac876d0836 0x208461680ff17eb) (w 0x74c2bf80e71736 0x55420d8b4e9833 0x1d4046876d025a 0xedc0fa80ff00e2)) (q (w 0x2fd40e941f583a6 0x243c5cd882103ea 0x1f642bf82491076 0xe7a0fac7ef1832) (w 0xca4632882106e6 0xe6c233803d00ce 0x20ec40585bb0192 0x21321cdc1d30492))) (q (q (w 0x208430685b31656 0x149c208839b1736 0x15fc02785c50b8e 0x1e2c25e87ef02a6) (w 0x1f620a9c1d303ea 0x7d43c581530592 0x138452641538fde 0x2ad40a981d31382)) (q (w 0x1384124883b03a6 0x13b40fb41539382 0x20843068b8f1076 0x1f042cc85a310a6) (w 0x13c2e485c50b8e 0x7d60e981530b1e 0x1c4c3c580d91735 0x1ec0f1818f0592)))) (q (q (q (w 0x213444088210fb2 0x24e442985910b2e 0x54c2c7804f142a 0x34c35c41f583ea) (w 0x216425d80a883ef 0x183430584110d56 0x163c02785c50b8e 0x21c2124c1d302a6)) (q (w 0x54c2c7804f1272 0x1fbc124883a8737 0x31fc429424983ea 0x17242e385990b46) (w 0x18322bfc1530b1e 0xe6c07f8075087e 0xedc2e3815b128e 0x145c02785c5077a))) (q (q (w 0x1f040a9858f03a6 0x144c629439b8afe 0xdc64786ab01ee 0x2e6c0f188530c16) (w 0xef42e3807b171e 0x13c2e485c50782 0x54c2c781d30a2e 0x1f62027c57f0f82)) (q (w 0x13c41081d518ee 0x7d43f782490736 0xc1a027c45902a6 0x3264429859f0b46) (w 0x54c2c7804f105e 0x74c50a87c083a7 0x13c4178c9910a6 0x722027c1530b1e))))) (q (q (q (q (w 0x54e1b380430092 0x318a0e9c2cd05c9 0x217c23d81d5808e 0x7d61bc84430cae) (w 0x3540a980b913b1 0xebc39486d90e42 0x9c0e5424986f2 0xace159849c860f)) (q (w 0x170c0f686f90c4d 0x1c7419d8b7e8737 0x11ec1fa8876876f 0x17041cd43bd89f6) (w 0xfac25787288783 0x149423d8c3b0a46 0xd9a257c4430cae 0x15fe39183af0e96))) (q (q (w 0xace30f82b30df9 0x16ee3c689dd0eed 0x6aa158c2b10df9 0x17160e381cb0432) (w 0x171e26584d3147d 0x1ee2024c049038d 0x195c61a45c989da 0x7240f281aa8df3)) (q (w 0x7962e28bf10306 0xebc389c6f50b89 0x1db62df857307ea 0x1afc37786eb03c9) (w 0x268c427478b8d6e 0x7223e0c785107e 0x2b1a3ecc1c717e2 0x21523f7c0210712)))) (q (q (q (w 0x202e15186670cc6 0x227c56581d30605 0x20862b9869483a7 0x21dc53d83f51141) (w 0x1afc37e482f8636 0x19b463e83ae8dfb 0x171241dc4f509f6 0x1bdc1fc86ef0aea)) (q (w 0x71c0e582191142 0x26a4113882e8aeb 0x29a41b3482f90ee 0x1ca436087210182) (w 0x21dc33683f5075e 0xf341bc84b3008e 0x217c32b847b08c6 0x110c232832f066e))) (q (q (w 0x214e02789d4909b 0x21662d584370739 0xa540dd80db0f2d 0x210413c880b1436) (w 0x220642c87d490e3 0x248c654835706c6 0x11c1b18ca8921f 0x280c42c88549273)) (q (w 0x1e1a4e0c5450652 0x275644a885902ba 0x57450ac0e71439 0x1aa44ea4a1b8efa) (w 0xde449c89c11436 0xd5c1e68329095a 0x11ec19783370a8a 0x243c42f84430cae)))))) (q (q (q (q (q (w 0x11c1e6832906f2 0x217c221865708f6 0x243e25983370a8a 0x17a42c1862d10e1) (w 0x24e4420865f0b56 0x243c3e88819108e 0xde442684b312c2 0x11ec1ab8463079a)) (q (w 0xcbc19b885f0cae 0x16ea426c44308ca 0x243e17f8169142a 0x24e63c188cb1429) (w 0xe6a487c2ff121e 0x170431380c10016 0xde419b884d0b86 0x195c23d804708ca))) (q (q (w 0x7921cdc85f0886 0x1c1c39486e30de2 0xde407c8ac6909b 0x286e37a81e493ab) (w 0x23fc1c4835d03c9 0x28fe1d786f50dda 0x84013888d1921 0x21dc1fa8a3f0662)) (q (w 0x1b8c50d4a4d8966 0x293250dc17102da 0x11ec02383cd06f2 0x293642f84430cae) (w 0x275602383cd13a9 0x286c31384951099 0xe241ae878b0182 0x5b224ac9d506b2)))) (q (q (q (w 0x1c4e0e385710e26 0x213632580e7116d 0x27563e287e90b76 0x12cc50dc2bf1141) (w 0x1bbc15f86f6956b 0x91455a83630b8a 0x9c0e581c70432 0x275424a83cd0042)) (q (w 0x11c1e684430cae 0xcc41ac8c4c892b 0x29344b084949657 0x11ec231846506f2) (w 0xe6c42f84430cae 0x9c4468366892b 0x1ca451f87210662 0x11ec023887707ea))) (q (q (w 0x223642f84430cae 0xbfc2dd884d0f81 0x1f6c4d187748b77 0x22342ddc5bb0fa2) (w 0x1f0625983cd06f2 0x23fc1fa88770b75 0x12cc3e080210712 0xf341bc849512c2)) (q (w 0x195c23d846308ca 0x1e2224ac39b0886 0x9bc325896113e2 0x110c32b85c10c4e) (w 0x12543eb884b0b86 0x694450439b8736 0x84183449586c6 0x10ec2d383a0860f))))) (q (q (q (q (w 0x208c3b7885500ee 0x56c50a47c1909e 0x223617a82a0909b 0x110c23184bb0735) (w 0x28560dd85888737 0x18cc3358aa70541 0xbbc17981fa8c67 0x313251fc04f0542)) (q (w 0x293606784b5098a 0x2a9e00e80230395 0x1bc42e282e71041 0x71c11f82450df6) (w 0x11c00e8023154e 0x740118ad89043 0x131c13c81f511aa 0x9e446a4b4f8fe2))) (q (q (w 0xd8c42b8ab496ff 0x68413c880b11aa 0x23d41c94b8f8986 0x9145c74bf586b2) (w 0x8c55381c7047e 0x11ec1bc81f5003a 0x17a5c7c4430cae 0x6ac56581c9014e)) (q (w 0xd8c09e82e305be 0x29341f583f706b2 0x2c36386ef0782 0x48c08d86b70d7e) (w 0xde45c780cf023e 0x195c23d80470172 0x189a08dc85f0886 0x21da08fc5c30b82)))) (q (q (q (w 0xde426184b30eda 0x7401181c7008e 0x11ec142839b03ea 0x131c32b885f0886) (w 0x74e0a281d28247 0xb1416c82270df5 0x1ae41e088771352 0x195c23d80470016)) (q (w 0x318c1bc885f0886 0x2e40918461004a 0x11c1bc82850736 0x217c221865708f6) (w 0xfde12086fa8247 0x208463186bf03a5 0x227c05c804706f2 0x48c1cd87d70f8a))) (w 0x217c221865708f6 0x3a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,222108194734179),(4,4990047236500344315685011329433734),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,120957017759877),(21,12147826821),(32,1324083581899038729),(36,3837242545447534395399),(39,235),(55,2576140873485902440565880637571116),(64,936835043887792261),(69,8117490718327281188997),(71,10738606215),(84,572010485164728400),(111,134152566579347),(120,99517413433477),(122,959376134184804486),(141,246385371101296419590376248674654487912469),(143,64878367359026),(144,14295769245),(145,448185073791672894705178943529),(147,7416347802642181816360),(167,21763099804354644795244548),(169,807168341448865030987638505513),(182,224307217989731),(183,127008962322503),(184,213861857525859),(185,38387748641262869798314016),(192,10773132750418941878276),(193,10773348927599370608644),(212,1013427027637182621),(213,1324114368627269638),(215,1071984270167023791),(219,1148544913942175945),(233,3894638630141552728088245669625897),(234,21460868502579972841578500),(235,16577372324),(238,1044931881915957381),(242,48855051566222284086320996748709904388),(244,1148515765876817952),(247,1806001728584532012),(250,28412966877247168575610884),(251,119989023840511190087385094),(252,990909025943101573),(258,12818833505),(261,631420150497895528918162866324),(262,1153052362061512877),(279,1053947328648847525),(282,13825794191),(283,9445881512302029979820),(289,4362461201),(292,649855940684398061813355949069501236170217301732237680644),(298,1153050160420618385),(310,4538430527368699109414),(315,1842004136921817106),(317,125906632220841),(328,12148048020),(329,14899929254),(333,16510337205),(334,1556646),(338,69826907979838),(344,1819488887564034066),(345,1000283964893958988116212998162),(370,14905541226988472623148),(376,1148546560793501868),(380,1148546563343458440),(387,468412297619251205),(395,80273342496835),(399,99515802632276),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(406,1204384537726240838788763832915610642992709676),(412,11953868503918762827780),(413,11953940561512800755716),(414,11953940565911115702276),(424,954875284611965060),(425,1026932878649892996),(426,1026937276964839556),(435,12027736546106405347334),(436,12027736550504854511622),(439,7674777890300112208007),(444,67),(446,963883583378350214),(447,1035941177416278150),(448,1035945575865442438),(461,415979288739577498482359214100),(471,15053020595190753755202),(473,112709740839044),(475,67792777968062397151519314978296840196),(476,113809252466820),(478,572022029701234767),(479,120406322233476),(480,14757926742553046450194),(481,120960709206197),(489,815207064401518665),(494,1067469673342738564),(507,119687567112827634096349201),(509,38387453479846891496267846),(510,1031445275377049801),(540,8302034753246343725201),(566,120960574849172),(570,50583374045204),(574,51682885550102),(577,1148536116574019782),(579,14899929286),(582,123709488226505),(586,144296839210555928168030771995941166981159),(587,52232909922324),(593,74357940935342691024781490),(599,980480551227332701892322541600),(620,123160135106716),(623,553999385324347465),(660,572013784035156041),(671,140202833838287),(673,15436906723),(676,35667333523754324494532645),(683,9445881511201511907504),(689,1062977070777794724),(692,1071984270166614182),(698,723417223406414272396168302601731627726755276753735843846),(703,67792777973018993122619759036782362630),(704,11141111895),(707,1071984270166769830),(709,125906229469331),(714,1013427027099844741),(727,4353900032388126728239),(733,7121010720986959872028),(738,88859885123832280323784710),(739,8302030241949530955840),(740,1008898681883779112),(741,3837377677628765970468),(745,1639370194458083372),(749,130307430383788),(753,1648386740300070990),(754,1648378493358686254),(755,1648386740299874350),(758,1108013067185963183),(763,1144045712428351662),(771,722988418740655753939327975428),(779,1035941177416278183),(780,69825297104947),(793,1130501371528659038),(796,4686022498754864357455),(830,53332622876701),(831,139654822838458),(838,6107603012),(842,69826371108926),(843,9408947491757964665004),(849,1153061708313116862),(850,125355601207437),(857,1751936540138848260),(858,436900846605959197),(859,1769950938648330244),(860,1787965337157812228),(861,140750441799847),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,57181383336013),(868,3252489),(869,3350793),(871,3350799),(873,3252501),(875,3318037),(876,3350805),(878,3318043),(880,3350817),(882,3219749),(883,3252517),(884,3285285),(886,3350821),(888,3252519),(890,3350823),(891,1769972931565568044),(892,69826371084375),(893,1783483730447679532),(894,19949416080169151068422148),(895,1819512527466643500),(896,1842030525603495980),(897,32038895664264827462058000),(899,14352044320389790793794),(900,14499618272979467206722),(901,14942340130748496445506),(902,14314961663464090992668),(903,3350845),(905,257521754969624567618824372230),(907,3252549),(908,92919471177863),(909,3318085),(912,3252551),(914,8117535783463230546077),(915,128658364154028),(916,14610298737421724516418),(917,60480052568102),(918,3318097),(921,140203236540585),(922,80273342496875),(923,756685010740740136),(924,1026900988382969956),(925,900800198816596040),(929,954843394345042004),(931,864771401797632064),(933,55531444805705),(934,1143994578694602878),(935,963850593599782998),(936,1035908187637710950),(938,14429716615),(942,51682885648454),(943,657604719426961424),(952,56631627399206),(956,8781713156154913759408),(957,1035946125889519784),(965,17282032998591435869878471911140278276),(967,15369412781),(968,14430150854),(969,118209446748295),(970,77380624464302782478155950),(971,1008886589873487968),(972,1643872141999194156),(973,140752589668497),(974,15053034108739421585474),(975,1031442526463664276),(976,1103499020117516429),(977,959376683940782227),(978,9076870067985376272585),(979,66498779337645888527114388),(980,141300197539976),(984,810728206269186100),(992,628933389016735290321900470288),(996,3984965149811403989012),(1004,722988418703555085364703068164),(1007,3984965149812410720297),(1015,247610980067397176060280905734),(1018,127008694149255),(1020,125357748199465),(1022,1031441426616492168),(1024,1026915284316102793),(1025,125906229428372),(1026,9933226017),(1027,869291495844208734),(1028,1044962122311188646),(1029,97867675975782),(1030,1044962122311188649),(1031,9445804950009323200717),(1033,9408893443614701092999),(1047,314472436758558472995097493548),(1053,123315119551120691188899906),(1058,2251609936497483573855380341899308),(1062,8412706195644597207197),(1065,17114243244),(1068,1040455222471213252),(1069,4353895523839958990921),(1070,463924093772251215),(1071,51682885672982),(1072,6778691661),(1073,69825297276990),(1074,1153061708313116883),(1075,140202632470738),(1076,959382182841196677),(1077,4353927054535982620742),(1078,274854729019115366590001463342),(1079,9408852909568585900192),(1080,9003020013801051045984),(1081,73753182891143743537709225),(1082,127008023134409),(1083,69826908110942),(1084,140750441922729),(1085,70126147096801536703266948),(1086,9003024534998502449353),(1087,69826908110910),(1088,68009493836261012756283444),(1089,122060220735623),(1090,1148541614467653767),(1091,1026943867390058592),(1092,8523726910),(1093,81919253839900),(1094,140204242903218),(1095,1053948428160475305),(1096,990909029768831124),(1097,140750441750688),(1098,1153045214430568608),(1099,16577372308),(1100,900801844728102964),(1101,1144013821154672724),(1102,1143996227424780340),(1104,262470492037476332793191841836),(1105,14430027942),(1106,3837377660034230853670),(1107,968384434159108228),(1108,99517413531796),(1109,16510238783),(1110,810736454149341236),(1111,1148545463630962895),(1112,17114316978),(1113,12752068743),(1114,47834460618772),(1115,16376045716),(1116,69826371133527),(1117,8560257636834548449415),(1118,9076766473640215183392),(1119,117112082825397),(1120,9372053998112517800091),(1121,140203437580460),(1122,810736450055700532),(1123,1044941227764777096),(1124,468430992873914404),(1125,88521222914112),(1126,8634107674520226177159),(1127,123705595429000),(1128,572022030372397118),(1129,1728678),(1130,17114218662),(1131,382843355278901268),(1132,1144045712428294318),(1133,77379886544987041975279776),(1134,1044930232648499336),(1135,8560158544446727987336),(1136,106115020071048),(1137,14429864102),(1138,117110941851817),(1139,959379434061930644),(1140,110511657222289),(1141,13490192529),(1142,1044961020786090148),(1143,87971467427973),(1144,8560320698775009566884),(1145,74357940935341591244529842),(1146,262472305868950137102397882384),(1147,69823350833184),(1148,14295302277),(1149,262468981064678267941168398340),(1150,2150190453584585897409895756611588),(1151,2150183033198643116711202311913476),(1152,572010484829143110),(1153,9224471042172615540923),(1154,9076897086833690337467),(1155,262470492037476332793661702190),(1156,1148546560592019625),(1157,8523710556),(1158,436895898602479645),(1159,564567155955470666310483705884),(1160,140753193410720),(1161,8412616123095850721344),(1162,1153027620231053345),(1163,77380034150470326601253037),(1164,77380034159485224383807692),(1165,140204578291884),(1166,454914145604223049),(1167,15905800284),(1168,414377898519330836),(1169,8412616116498780954676),(1170,67076383940677),(1171,16845807764),(1172,81919790981188),(1173,16376045732),(1174,860257356004376686),(1175,1026930671908069381),(1176,134155788001453),(1177,436899746289025041),(1178,59379802611732),(1179,108307600261140),(1180,564568365877414460917960671260),(1181,436895898602676292),(1182,3837377684775725506565),(1183,122602056810528),(1184,8560320698775009263749),(1185,7674624745369370738828),(1186,9224480056518695886995),(1187,13490266272),(1188,110512261300372),(1189,76773873955536453938405523),(1190,81919790981202),(1191,53332622934045),(1192,68916151280405058473836608),(1193,135254830145749),(1194,105563585773621),(1195,436900847075696657),(1196,1148544912331448513),(1197,1098996520874180756),(1198,8523538497),(1199,1031423831812767891),(1200,47834460299284),(1201,47834460495901),(1202,117110136520861),(1203,46734747344916),(1204,262466865186185465618499870747),(1205,139650863194285),(1206,8117346603139205333137),(1207,9076811512392852299974),(1208,1040455223679312073),(1209,14430027923),(1210,3837377677628094578708),(1211,1004367593928802374),(1212,1148555359034204353),(1213,11342610565),(1214,4353927054535982620710),(1215,135253286338695),(1216,314470321470415540720478142508),(1217,463926292795170823),(1218,140203437596832),(1219,140203437473964),(1220,126457998540934),(1221,11208491143),(1222,1153045213624926303),(1223,1153045214564835488),(1224,1153045214095073440),(1225,1153045213423599773),(1226,9445746396066401747101),(1227,110511657296005),(1228,9076838540034976899143),(1229,105011884245086),(1230,16510238759),(1231,1310853),(1232,12148048029),(1233,140202833617053),(1234,463926292795432998),(1235,332152148205239737023341769194789487059014),(1236,8523595838),(1237,8523538494),(1238,9076843046387409870919),(1239,35667149065321336745304102),(1240,126457259827241),(1241,463918595878494230),(1242,14966317118),(1243,15235195044),(1244,118211795779765),(1245,140202833797318),(1246,1040457422433992870),(1247,3837283095438514528273),(1248,628941549339804665363735158853),(1249,15503605895),(1250,35667370430758768689618982),(1251,69827176357953),(1252,125906229543045),(1253,16510263471),(1254,15503704245),(1255,12818833502),(1256,140202833797330),(1257,1359935),(1258,7084117232837393285148),(1259,8301827554674377588872),(1260,47834460635158),(1261,4021858626415561875526),(1262,17114341557),(1263,9408947493957793226929),(1264,1040455222471213192),(1265,46734747541533),(1266,9076870068535266418886),(1267,9002970490149545255045),(1268,7932996276335802646676),(1269,9445881518899099844780),(1270,109961632350273),(1271,1148555359436914878),(1272,134152566751389),(1273,463922444504809545),(1274,6510329885),(1275,959359089606967336),(1276,1013420430365892744),(1277,8486403092793753395252),(1278,5704917069),(1279,982960057972650308992139182084),(1280,14942340133497879494722),(1281,9371972920119111884869),(1282,85771571437601),(1283,1144039663100477545),(1284,98966516015156),(1285,12080873537),(1286,116009819324548),(1287,70126110207819738898407560),(1288,1026930678283706420),(1289,1148544910586355878),(1290,9076843046387410583687),(1291,126459138875433),(1292,140203236565161),(1293,262470492037476332793661603884),(1294,68916889100670197430460564),(1295,486445941139406884),(1296,14429528199),(1297,6678189784575616131140),(1298,1108003719926767687),(1299,752191854459879465),(1300,69825498677280),(1301,106114684551231),(1302,4685896383670841393178),(1303,53332488708128),(1304,123314344747336099095494722),(1305,118210252128422),(1306,53332421550112),(1307,53332421550148),(1308,572010485097603104),(1309,495453140528414790),(1310,1148536116574019785),(1311,135252883685548),(1312,130857387729065),(1313,1144034165945630846),(1314,572024230804963387),(1315,69826908004411),(1316,53332018855968),(1317,53331616145440),(1318,2150165700526935801809428260470790),(1319,125357748953229),(1320,876636),(1321,35667149065325183559393312),(1322,572024230804594735),(1323,6174711875),(1324,572022030170726447),(1325,3984965149810598518789),(1326,8523726907),(1327,262470492148165809933201719312),(1328,1040453574143418569),(1329,58830852235300),(1330,140754602934465),(1331,549504032302579771),(1332,4501537035372787810354),(1333,31435871794169839217975337),(1334,4353900032388126400519),(1335,4353900032388327940143),(1336,35667149065323536305479753),(1337,35667149065323536439697440),(1338,9445881511203122577584),(1339,486445941273698372),(1340,9683496604854182252543147880195922846789358632964),(1341,69826908086366),(1342,1153061707843354814),(1343,436884902143926289),(1344,8560104498502420471974),(1345,1148544913740849353),(1346,8560194582591139094664),(1347,4686022498754461556768),(1348,108312969494662),(1349,468429892825415716),(1350,3837359656632179630088),(1351,1026940575633997924),(1352,8634058124478226407589),(1353,127008023158985),(1354,126457260343401),(1355,8523620414),(1356,14429962421),(1357,53332018872340),(1358,1819512527131099180),(1359,572024230804987966),(1360,1148544913002537129),(1361,1148524020603682976),(1362,463926291520200745),(1363,468400752277233669),(1364,9445804952206936744081),(1365,1144020420103487504),(1366,58830852235332),(1367,73752740119739232385466516),(1368,1157531217576312860),(1369,1076465322825826422),(1370,2150165700526935846865768452309036),(1371,70730204196258027646017668),(1372,292185285143143893822542757924),(1373,9445881521099197178046),(1374,269902968788186869195566759980),(1375,32947139744651717431099458),(1376,1837529677708247086),(1377,1153049061915754605),(1378,53332622876704),(1379,247610980104290664207699984388),(1380,9408947490108965724326),(1381,14905446628855839596585),(1382,17114579137),(1383,981902380337037398),(1384,21103644601263457654040081686669410348),(1385,1148544913472413897),(1386,9408947493957323702462),(1387,118211594494087),(1388,752158315127275528),(1389,36875705900513246224556053),(1390,50583642480708),(1391,116004651442244),(1392,1040449725382860936),(1393,73752887671172173986431108),(1394,9408852909568585629841),(1395,604185166959516967586600624276),(1396,53332622442525),(1397,122408425186410819356295234),(1398,59929894043680),(1399,77078245480477032680317118),(1400,128655813984433),(1401,14899929301),(1402,7822068058931142991945),(1403,959366236432547868),(1404,69825498636350),(1405,73752592523266994566766726),(1406,968391031363379333),(1407,7248511067),(1408,70126110207819738898301060),(1409,35667370430758769427931209),(1410,1108003719927357575),(1411,1044949476249747589),(1412,9002970490152766840979),(1413,127008492937348),(1414,7248535643),(1415,35667370430758769629257801),(1416,8117490718327281189009),(1417,9445881521099733713071),(1418,1153061707440644241),(1419,15089670863666976956420),(1420,32946918275626545650696196),(1421,269901155104287026273338327109),(1422,4353900032388126875727),(1423,1765480330611507246),(1424,1114145),(1425,140202431144134),(1426,88517196365909),(1427,9408947490108965724358),(1428,53332488675360),(1429,144294679154210597108698960016868626284550),(1430,140754602696864),(1431,54432000286740),(1432,127554691563655),(1433,1148546563343655089),(1434,3837377677628094857224),(1435,1035941177416278153),(1436,74357424422001728391020681),(1437,1745077),(1438,135251876806791),(1439,756690505815531560),(1440,8523620381),(1441,99516540919941),(1442,1144006672785416293),(1443,950370032092782724),(1444,1035950523265114246),(1445,954862087519248519),(1446,572010484694515741),(1447,2141117924430041118007019330422916809306218517),(1448,62870636653085369849487496),(1449,905332389907071057),(1450,53332488675408),(1451,9003056068993060610221),(1452,756691059061342248),(1453,53332153073729),(1454,815207064065974345),(1455,685850821877394178768682688578),(1456,87971467501701),(1457,69825297309758),(1458,135254360367302),(1459,3837377684775725768740),(1460,9003042553245503996105),(1461,9445795942809799827632),(1462,454914145604149268),(1463,53332421566496),(1464,1153045214564786336),(1465,6510256195),(1466,1098986623121653894),(1467,6161744002556537618502),(1468,53332488675357),(1469,1153045214564942025),(1470,8191345278856858321044),(1471,17114243238),(1472,74357719601440902302261449),(1473,9408884439714182586569),(1474,810740302977540228),(1475,125906229469332),(1476,9445881521099734048990),(1477,1153061709118496990),(1478,8302025743298712903840),(1480,69823350833169),(1481,1153061707440578750),(1482,1144037465621381325),(1483,6161744005855072501830),(1484,1044958822098567304),(1485,13490266260),(1486,1031441426750709908),(1487,14430150751),(1488,135254360342735),(1489,15101075604),(1490,1098995421161300116),(1491,53332622934081),(1492,292768063391268881),(1493,122060220784775),(1494,53330676531248),(1495,609136020496080757307890466964),(1496,16510140563),(1497,16846143703),(1498,14647012043646870560774),(1499,1031445275242733749),(1500,118209647952019),(1501,9445881507354093740240),(1502,1098999269652856979),(1503,15503605929),(1504,123709488226439),(1505,125909182521477),(1506,125908377215123),(1507,10884011393588319059984),(1508,436895898468458528),(1509,1153061706366836926),(1510,1153045214564843713),(1511,135254830178519),(1512,71637415128354257066598598),(1513,127008023060627),(1514,67075914219597),(1515,1031442526463713481),(1516,1049465172316979241),(1517,7933032307332180639879),(1518,17114341542),(1519,13490192519),(1520,53332018872388),(1521,135251876954175),(1522,1044947826982289544),(1523,74355505415598933929173000),(1524,981901280825409620),(1525,531478088182808646),(1526,19949194611137382822494212),(1527,15100780692),(1528,10773348927599706152964),(1529,1310729),(1530,1182081068939323718610052077244168261102338056),(1531,72241878047169870420320452),(1532,9408911461862038323398),(1533,831924723608170158329017245737),(1534,604186074354943536044875022504),(1535,727944410248868925175312482310),(1536,127008962560169),(1537,17614238560735380151456110419145769004),(1538,53332622835729),(1539,53332622778385),(1540,12027736547755672788998),(1541,12148015251),(1542,468426593351049284),(1543,69825498677277),(1544,14295670962),(1545,9408965512754617655486),(1546,53332622712861),(1547,123708011348104),(1549,436899746758762513),(1550,69825498619933),(1551,3579091739247060246597),(1552,53331213131793),(1553,139652338819167),(1555,1144031959606591520),(1556,14295670948),(1557,16443564201),(1559,9445746397714998100125),(1561,122060220211335),(1563,252563344724350999821138575364),(1564,454907547729051716),(1565,53332622811168),(1566,1144037465621504206),(1567,1144037465621504199),(1568,262463237744553761983627837444),(1569,1108016365787996326),(1570,1652879341253935148),(1571,1071984268623061157),(1573,1008926177124515936),(1574,262470492037476332790507159556),(1575,2150158271677700505475193753354244),(1576,14899929298),(1577,14899929235),(1578,17047535735),(1579,1153045214430625985),(1580,1728702),(1581,8707908163811694452869),(1582,572004986935435337),(1583,2028486098790218399601680219283477),(1584,8560329705974398263431),(1585,19949194611138482535448580),(1587,119687567288493311217205314),(1588,17614238560735380151424580822902341649),(1589,1648378493358686257),(1590,77078245480485830585467052),(1591,17614096571487847391846150224063021060),(1592,53332622876737),(1593,120960574890117),(1594,8523595841),(1596,14295392392),(1597,1310741),(1598,67076048461901),(1600,963883583378350217),(1601,9076870067985376362662),(1602,17614238560735380151424584671998345233),(1603,14295670944),(1604,9076870068535266394247),(1605,121501739794500),(1606,4501537032623068954643),(1608,2150187984958800258232302042628102),(1610,414377899861377029),(1611,53332488618001),(1613,2576168112700459826848980846198828),(1614,436895898468065297),(1615,38085258972469627871150124),(1616,15369412756),(1617,9408911464061128679632),(1619,7248502869),(1620,2150158273491163044391430826016772),(1621,896302647241408646),(1622,135252682383526),(1624,16510263462),(1625,57181383442477),(1626,14966317121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeba33ac6751489 0x1a5434983f50ce6 0x94197878a8ce7 0x10dc2d8839c8d8f) (w 0x1e2e02789108edb 0xd742e2482182d2 0x5a463d489f8712 0x48c1cd87d103a6)) (q (w 0x12cc161882e8247 0x11941e6847b02ee 0x74e32b844308c6 0x9c425982d5105d) (w 0x195c23d81d3051e 0x110c2318465079a 0x1ca4259849c83a7 0x21dc5ea813907ea))) (q (q (w 0x1ae453d866d1352 0xde402380d3019a 0x110c42f847b03a6 0x1c2a091c1230cae) (w 0x186434782b107ea 0x171209cca7b0c3e 0x71c37d84950de2 0xac6099852483a7)) (q (w 0x27cc2b98a5f0d2a 0xfac158457390ba 0x1bd438482b18ce6 0x91c2b985c50dde) (w 0x296425c867503a6 0x2a9c0e38461146e 0x7d400e80250046 0x11c53d83790cfa)))) (q (q (q (w 0x217c221865708f6 0x2a6a2b9c1230736 0xac4518461f8886 0x19ca158ca7b0972) (w 0x148c28f8133078e 0x187c00182b108c2 0x11ec0238a7b06f2 0x15cc42f84430cae)) (q (w 0x15045fc41238246 0x2232158c5a50bd2 0x12cc59544b98cc6 0xde40bd817d158e) (w 0x1a1c3e44573879a 0x1adc377889f158e 0x11c2318465079a 0x217c221865708f6))) (q (q (w 0x86425981d28ce7 0x840e381cb0402 0x15cc14782710ce6 0x118c23283cd06f2) (w 0x110c32b847b008e 0x1c2c003457390be 0x20be1ac835d0ce7 0x23fc38a836302e1)) (q (w 0x1a14313882f0676 0x3e42b94171879a 0xb2c3f6457390be 0x198c137888d0e2b) (w 0xe6c2b98857023e 0x15ce09184430cae 0x211a417c15d1129 0x230a446c7f11746))))) (q (q (q (q (w 0x12cc39448c3809e 0x91c1fb49118986 0x1e244d187ec87ef 0x1fa2522c84310ae) (w 0x2e3e41f87851346 0xfdc10c814f038d 0x30661bc86b90df6 0x7ac1578a690355)) (q (w 0xb7c17186fa94d3 0x88c0a781c8984b 0x46437d813d0122 0x1ae46128145057a) (w 0xe243634c2586f2 0x2d3c3e246c786ba 0x30b65bf87c4969f 0x1f9c3f088590fd5))) (q (q (w 0x1f4444089229863 0xca461889dd0652 0x884111813c9103 0x11ec1ac8910986b) (w 0xde406986b90886 0x4f2624c0d1148a 0xfdc10e821b02ae 0x8ac09980a6843b)) (q (w 0xde40e4814f0122 0x55c09880a48123 0x23f460c81c4814b 0x27409e413186f2) (w 0x15c40a781c50142 0xaa415686270e26 0x29461a40a1855e 0x1b7c04881c1014b)))) (q (q (q (w 0x29e2048c3790d72 0x2441fb821b02ae 0x189c338810f0df6 0x1b340bb828b00fe) (w 0x2e435c86df0db6 0x201461a409186f2 0x43c1fb81c50356 0x15452286b90db6)) (q (w 0x1adc37785c5029e 0x110c32b847b008e 0x244161837910be 0xfac1fa8363000e) (w 0x312426184b31222 0x34c35f86b90192 0x291402383790172 0x110c32b847b0596))) (q (q (w 0x722048c0d110be 0x19dc37d821d014a 0xa2c03f86270936 0xcac44f8b2b02ee) (w 0x110c1c4838518be 0x1ae436f86cd01a2 0x11c06986b70dde 0x4c203fc3790172)) (q (w 0xa3414480a105aa 0x1fc56383a9186e 0x11c069809108c2 0xb2c52283790172) (w 0x217c221865708f6 0x1a1c3ef407f81a2 0x1a0c313409188be 0x5f450f85470512)))))) (q (q (q (q (q (w 0x48c03f809108c2 0x1fe22186570ae6 0x171412583c9178d 0x740118aa70726) (w 0x46c3eb8a4d03ea 0xd641ae86c708c2 0x2b2a048c3790886 0xde435f8c25057a)) (q (w 0x7d400583c1059a 0x11ec02380b906f2 0x28642f84430cae 0x1f2c3ac816711d1) (w 0x1184125811b0fa2 0x2440508025154e 0x15cc05c80c90246 0x110c32b847b008e))) (q (q (w 0x1182048c07f10be 0x110c1ac86c7149a 0x29626381f48143 0x1afc37582030305) (w 0x4f208dc04706f2 0x53c11382290286 0x30dc47e81c912fa 0x1ae437d83ad021a)) (q (w 0xd8c440414f86f2 0x189a10ec3570407 0xacc0a782298cee 0x152c19a821d075e) (w 0x1b0408d854502f2 0x11c00583c10d7e 0x1f4208dc44306f2 0x68461689dd182e)))) (q (q (q (w 0x46c0e581c500aa 0x8a437d411b911a 0x30dc1d78a6f0566 0xf0435f86b90d82) (w 0xcd4101814f8016 0x7fc5f885450a96 0x1afc37583570886 0x80460c41ff86f2)) (q (w 0xde400583c10407 0x1ae4382824c843b 0x274389422986f2 0xaac157813d0c4e) (w 0x42c11481430552 0x27610e81e703d6 0x22041b1853d029d 0x151419a820303ce))) (q (q (w 0x118408d81ff013a 0xf04050888d014a 0x3241bc81f50016 0x11ec02383570172) (w 0x2e42f84430cae 0xd741d786f50355 0x1ab444a409d86b2 0x243c3e887cb118a)) (q (w 0x27444685bb0a8a 0x12b45a784c30966 0x29140e384610432 0x740128023154e) (w 0x48c1bc800b019e 0x11ec02385730192 0x1fc42f84430cae 0x19bc56d400b8122))))) (q (q (q (q (w 0x118203fc4c70886 0x195c23d84bb183e 0x53425740918886 0xde405c80d30d72) (w 0x110c32b847b008e 0xfac1e383b6813b 0x294428f80d30006 0x24425d846308c2)) (q (w 0x195c42f847b008e 0x24600583790886 0x1482050c4bb0015 0x1b1c5638147078e) (w 0x11c01280b906f2 0x118423d802503ea 0x2c221865710be 0x24605080910736))) (q (q (w 0x118423d802503a9 0xde4221865710be 0x302416181308143 0x287c48e851f0ba2) (w 0xc06687230976 0x11ec0238a9b01a6 0x195c0be885f14c6 0x24400583790886)) (q (w 0xcdc03f8c4e814b 0x294423080a10a3e 0x11ec02384bb10c2 0x110c32b885f0172) (w 0xe6c048800b06f2 0xd7c595400b814a 0x3ec001407f8656 0xcac03f83af0902)))) (q (q (q (w 0x13f427b80cd0886 0x120402180488123 0xebc001804981f6 0x29622184fd09ee) (w 0x2e12085c94b018d 0x3ec24040338066 0x48e5c7884e8237 0xcdc3ce82730d81)) (q (w 0x118c23287c9051e 0xde422184fd02fa 0x53e2f48aba8287 0xeba0eac4ff1489) (w 0x1b040ea81e789fa 0x8aa0eac37904e6 0x32a20e0c1c30382 0x47c0b8848109fa))) (q (q (w 0x12ec4f1865703aa 0x125c23184c30596 0x756221837908ca 0xe440e48241083d) (w 0xd7c02c87310346 0x7d647f87091142 0x7fe32b82870091 0x15ec19d871b000d)) (q (w 0xfe401f80450722 0x7d4313848107da 0x47c161868502e2 0x754024817703fe) (w 0x118c26184bb0cae 0x110c1bc8465092e 0x5a4515888883ab 0x16fc42187ed148a))))))) (q (q (q (q (q (q (w 0x7d40e9857483eb 0x9c416a823d0432 0xa3c0e381cb0c46 0x754000817b0042) (w 0x125c25d84c30596 0xde432b846308ca 0x2920e9c44313c6 0x74a0eac4c306f2)) (q (w 0xde404841f58512 0x320a0ffc443023e 0x80e32f85410bd2 0x87633182f50d41) (w 0x12041118135014d 0x17141b381c500be 0xb5437f81311832 0x1afc32b828d0586))) (q (q (w 0x1adc37786b30d8a 0xea41e383d106f2 0x1c7439181ff0676 0x33406983790006) (w 0x195c22181f5023e 0xa3402440a783a6 0x74c32b8443014e 0xc0f340a78016)) (q (w 0xa340ea41e786f2 0x7d408f80a708c2 0x110c005865703a6 0x1240528142814f) (w 0x29c0be86c314c6 0x2c1bc84430cae 0x29e27e8910814b 0x12044d9838903c9)))) (q (q (q (w 0xcec36080c10287 0x46e1af811a83a7 0x1baa0eac00111fe 0xe443ec833b0e36) (w 0xfb4240803f008a 0x12020fac00107e6 0xd7c02c87d9008a 0x7d438588ff0dd6)) (q (w 0x13f462681f58002 0x1bcc0a141ff89ee 0x7d447f80b90dd6 0x13f401281ff1402) (w 0x5d4024414389ee 0x212c05e86fd1006 0x3241bc81ed023e 0x88e2d2855e83db))) (q (q (w 0x13c0b4820b061d 0x88e2a082228417 0x7ea114c04f05e1 0x13c46d41fb809e) (w 0x93602787268457 0x8ba138c04f1231 0x13c4c3422f809e 0xa2e02782f8850f)) (q (w 0x952008c04f0021 0x13c00a4255809e 0x5e0278016802b 0x277a156c04f1025) (w 0x13c34b42af809e 0xaf60278af08567 0x2cca166c04f1309 0x13c55b42f1809e))))) (q (q (q (q (w 0x8de027823685f3 0x223a19dc04f1199 0x13c5484385809e 0xe6e0278c6c8713) (w 0x60a027c04f1211 0x2a1d4c6d50dd2 0x1f5a1dbc1bf09da 0xfc3ec41ed83da)) (q (w 0x4ea022c481008a 0x11208cc119023a 0x1b5438386e907e6 0x406a81ed0da2) (w 0x82a022c379000a 0x192c14a41ed8d5a 0x1f5c08f884b04de 0x26cc05c80d48417))) (q (q (w 0xde41d788ff0db2 0x32843f443c1804a 0xf1c566888c878f 0xf463548b70878f) (w 0x1f4446287db0f96 0x195c0a1832b078e 0x2c2708379014a 0x11841db80c9037e)) (q (w 0x2c27f8443098e 0x5a43c143c7837e 0x328409143f782b6 0x126e31f82a0883f) (w 0x1f143ed86ad14c9 0x1e2a20fc41f0fa2 0x13fc20f44af8d5e 0x2c27080a5078e)))) (q (q (q (w 0x82c1db80c9037e 0x6fc05286570886 0x259c4ea43c78192 0x6fc05283c70886) (w 0x107e0df800b09fe 0x6fc05289610b75 0xf1e1e3861f083e 0x27c220fc0110f61)) (q (w 0x13fc1e345218c96 0xb441e3c1bf0016 0x15d665087848ae7 0x3ec63145bb8192) (w 0x328441f467786f2 0x794121805e8d2f 0x1b9437b86f50d96 0x7961b3871f0e46))) (q (q (w 0x1402483a901a9 0x16ec5f7869686cf 0x1db43e943a98192 0x15ac1d489fb0fa2) (w 0x12041ab836703ca 0x50c19582cf0cee 0xde4052800b0cae 0xca415f8573076e)) (q (w 0x6fc1e38461004a 0x6fc00584fd0886 0x7142b880068287 0x1a1456581830c4e) (w 0x1c2c37382bf059e 0x2f424083f31222 0x195c2218bed18c6 0x124c1e38379014a)))))) (q (q (q (q (q (w 0x1e26181bf0016 0x8fc12284fd1569 0x1140038aa70307 0x110c0a184930986) (w 0xde4052800b0cae 0x82c2b983c7037e 0x6fc05286570886 0x5c424040078192)) (q (w 0x1bcc07c871703a6 0x7fc39483af0dd6 0xde40fa84fd1402 0x125c23280a50cae) (w 0x1c23184c30016 0x72a022c1bf0886 0x119401380210306 0xf1c00384630986))) (q (q (w 0x110c0df83790016 0x9bc2904027808a 0x1f5c08f884b0f12 0x29432b8443004e) (w 0x1e0df800712c2 0x9e0e4803f0901 0x464240821b02a5 0x1ae4049898301f6)) (q (w 0x195c39488a10e42 0x12437e8626807f 0x1264586854f0a8e 0x1240bc803e808b) (w 0x195c16287290d72 0xde4052804509fa 0x33c06581bf0016 0x1184003891d0d86)))) (q (q (q (w 0xfe32b82c50886 0x248c022c8c516e1 0x46665982da8127 0x4620a1c4951571) (w 0x324429e86270ce2 0x120406a8005017a 0xebc33b86d30e1e 0x2fb20b8c3790e52)) (q (w 0x151c0248627017a 0xde424c8b0d0a9e 0x60c27e81708307 0xfc0df800b014a) (w 0x118419b891d0d86 0x11d400384430cae 0x5c649c87d0807f 0x2560ab80950275))) (q (q (w 0x72404f80a30275 0x29a404a89bf00ba 0x1b8416d81eb0552 0x324436786f50e1e) (w 0x2ec24083f30afe 0x195c22180050172 0x130c005849306f2 0x5e42a8853d0c46)) (q (w 0x131c22f86870ab2 0x6fc052803f0976 0x13f43834095800e 0x296c04a80d50da2) (w 0x2c24983790d0e 0x29400384c70986 0x222204ac03f037e 0x71404fc2250442))))) (q (q (q (q (w 0x1712051c66d14aa 0x74011893d0a7a 0x1bfa05dc0d50002 0x174431382750286) (w 0x4ee29e85530d02 0x50e29e81eb0231 0x50c450867114cd 0x324429e813b02f2)) (q (w 0x1c2c07c870f0902 0x142498379075e 0x55e35e870c8287 0x24e3e286af0125) (w 0x2c32b84fd0285 0x254232832f0986 0x29401f84c70886 0x1df20a1c007037e))) (q (q (w 0x1aa41fb8b71109a 0x5c44e08c310126 0xd5c19783290a8a 0x1ae44c180fb0902) (w 0xde432b84430e52 0x6fc052800b09c2 0x50c27e8007066e 0x1194261800b0926)) (q (w 0x12ec2638443012a 0x24e0df803f095a 0x14f431382750231 0x31ac52e86fe8233) (w 0x28c0d581c50402 0x120406086270a96 0x195c00281191922 0xde438587490cda)))) (q (q (q (w 0x189c15582768147 0x28c36080490a96 0x19b441d86f50e1e 0xcdc197809309f6) (w 0x131c261809508ca 0x195c221803f0926 0x6fc1bc80a50016 0x5d4531403f800e)) (q (w 0x2942024c0e70522 0x1f5c0248789098e 0x6fc052803f0093 0x29fc02f403f800e) (w 0x6944be81c9044e 0x3541248701000a 0x1b243698acb059e 0x1c2c48e82bf066e))) (q (q (w 0x2f8430f8c67075e 0x110c27484e30976 0xde4052800b0cae 0x24e0df80070d86) (w 0x2b2c121805f0391 0x1ca438588a10d92 0xfcc02fcc91092a 0xde400280b90902)) (q (w 0xfcc0d18026812b 0x1b5c38386bd1596 0xde406a8bed0da2 0xcdc1678183012a) (w 0x11d448e8461057e 0x29400586570886 0x9e0df80070d86 0x2563e889a10f05)))))))) (q (q (q (q (q (q (q (w 0x5e415f837900bd 0x3e42408c910276 0x1424983790e16 0x2c32b844309fa) (w 0xfc01381bf0d86 0x17e003832f066e 0x12040a982bf1595 0x1c8435c80fb1306)) (q (w 0x13f432b87290e16 0x110c19b832f00be 0x124c00386c306f2 0x6fc005803f004e) (w 0x4ec2a4855080bf 0x178c0e040a38a7a 0x90c181813717ea 0xafc4508acb05c6))) (q (q (w 0x28c6488a8b02f2 0x12041f9870b0e92 0x195c00280b9017a 0x1bc405d40058926) (w 0x119400280a70da6 0xde4052844300be 0x9c04980070d86 0x13fc0df800b007e)) (q (w 0xfc16881bf0016 0x1c0df80a50092 0x5c00a8750800b 0x18ac49540078022) (w 0x9e411b821d030a 0x32c1b286b88017 0x118c3948481019e 0x9e32b84430d86)))) (q (q (q (w 0x208a01fc1ed0f71 0x110c0648949123a 0x12623a80050f86 0x14221894d007d) (w 0x2e355800b007f 0x1eac4f189a30ee5 0x17e00284430f72 0x13b4462896307ed)) (q (w 0x28e35588928127 0x1384005805f0126 0x5a4024400b89da 0x2e276800b108e) (w 0x12603d85b71731 0x247423087e10652 0x143d684430fce 0x107a005c4ed0016))) (q (q (w 0x24e00b805f802a 0x1eca01fc4ed007d 0x13b404887b916e2 0x56c1bc84e10d56) (w 0xfc3d580d10ee6 0x110c3e1846308c2 0x20fa01fc0050cae 0x3240f684ed170e)) (q (w 0x231406883f6814b 0x29c17a8312814f 0x294355826709da 0x23b2052c00b007e) (w 0x1f6a053c5b30312 0x25244118b870122 0x1184276884702d2 0x110c06480a5109e))))) (q (q (q (q (w 0xfc1bc800b0cae 0x2443f0403f88ea 0x198c46189ea8123 0x1f744a48090814b) (w 0x1f1406887771196 0x195c2218461170e 0x143d687e90192 0x11d4005803f09da)) (q (w 0x4400b87368017 0x2465368bfe807f 0x1eca05dc5e904e1 0x1bfa05ec91d07a2) (w 0x1dca067c2bb058e 0x4de0ae811985a2 0x1eec4018193050d 0x1f0c3dc8137017a))) (q (q (w 0x13b427080050886 0x9e400584750192 0x2540c28286817b 0x1ec1458841004e) (w 0x9e41428a571032 0x8da09bc443123a 0x57438c873b01e2 0x32406a877d016e)) (q (w 0x207209dc279050a 0x4ec01389271712 0x1b6409b8b9b0d52 0x13841f98479075e) (w 0x11840128a5709da 0x324221891d017a 0x2072013c66308ea 0x23540d087711736)))) (q (q (q (w 0x2f413c8027177e 0x11d40648443123a 0x9c5cd8822804f 0x11d40648443123a) (w 0x3c44614027817a 0x1c640d98739053e 0x15d41e0815d1092 0x75435c80b70196)) (q (w 0x20fc33184fd0e52 0x2f45c38027109e 0x9452b80c909da 0x11d4221865708c2) (w 0x2522013c279050a 0x1eec40d878502ba 0xb4434b82950c96 0x1401383350656))) (q (q (w 0x118423a80c909da 0x13dc13c84430016 0x2de16587aa804f 0xb2c2a28b9b1245) (w 0x9c05b40bd816e 0x1f5205bc0050016 0x2e41e0848102de 0x1ca40ea86b90196)) (q (w 0x1f4c01286570886 0x32e0ae8a0a8173 0x2e419587cb1292 0x295c3e884fd09ee) (w 0x110c2308027017a 0x2c27684750192 0x2c16580b7000a 0x9e35482368017)))))) (q (q (q (q (q (w 0x120205bc07b13f1 0x16dc5b540b986be 0x6342da81de817b 0x4de0c2885281e3) (w 0x1ee409b84c70129 0x4de276800b000a 0x9c09dc78f1439 0x143b980e702ba)) (q (w 0x83c429402784f2 0x230a0a1c12d0522 0x39c331829b1152 0xd745cd877c82a7) (w 0x6840d987870ee2 0x5be5c3878516fe 0x640b8c1b111a9 0x9e40b780db01d6))) (q (q (w 0x1384263802702a6 0x9e09b800b095a 0x1f4209bc6ad1125 0x154145416f89da) (w 0x10441c6839313f6 0x25243e586a90a6a 0x30044fd41798f56 0x1b0407c848106ae)) (q (w 0xcbc491833103aa 0x110c4a487cb02f2 0x143d584ad09c2 0x1f44263877502ba) (w 0x130c24983af0cae 0x9c3e3800b09da 0x1ec4033810682f3 0x60e0ae80d901ca)))) (q (q (q (w 0x1dd40c184fd02f1 0x143d5800b098e 0x9e01384ed0fa2 0x1e5a0bcc2cb1195) (w 0x28a0d1c0d901ca 0x143dc802702f2 0x2c25d84c70f06 0x6ae03d828a82f3)) (q (w 0x5e40e0c2cb0fcd 0x5e6013800b0976 0x74e129825d03f5 0x7563b989a30f59) (w 0x7960b4815d0eed 0x252407d80b90fc1 0x195c22180c90006 0x30043f540b986f2))) (q (q (w 0x1f820f5c91306ba 0xe0c0f541ed928e 0x1ae20f5c35703da 0x3e407d81ed0662) (w 0x2e445a81eb0902 0xde432b8443026e 0xebc0f2800503aa 0x2c24984c30e52)) (q (w 0x5e427e8379004e 0x2c26380270596 0x192c0c6892a804f 0x5e613c8bbe8173) (w 0x21541ae853d17fd 0x208c427811b02f2 0x5740738949170e 0x1f6c27e89110de2))))) (q (q (q (q (w 0x143e186570886 0x1e3425d88471022 0x7b6013800b098e 0x21520fac9471045) (w 0x26cc1ab81ff9802 0x280c35c80f90902 0x46c1c188110662 0x1192105c4430cae)) (q (w 0x7d4105811b03ce 0x110c0b184fd1222 0x143e184930cae 0x12ec42384c31022) (w 0x9c00584c70f1a 0xb2c3f8400b83da 0x9c0f6800b03cf 0x108411c80968017))) (q (q (w 0x213a013c39f00a6 0xd5c5ff853d01e2 0xf40d888b3004e 0x1ec5cd80db0e9a) (w 0x1194194820b1046 0x215442386570886 0x143e18279177e 0x1eac4ee87ac804f)) (q (w 0x56c0814053800a 0x3c60a08102812f 0x7b623a80c90a46 0x7b2027c8c3009d) (w 0x86e005820b8976 0x4400b80150031 0x8e610688c2846f 0x3245c38b9b12a1)))) (q (q (q (w 0x14c4ee844308ea 0x1f1409b87d08493 0x50a029c053118a 0x1dda0a1c8cb01ce) (w 0x12b44ee8143098e 0x14e10d80530492 0x2820a1c66f0939 0x286221846305a2)) (q (w 0x9263dc81530f05 0x2efc3be835d0f0d 0x54e5cd827902a6 0x214c073815d0275) (w 0x140a9813b8ee6 0x5c613c817082a7 0x39c06d80eb0032 0x12b4002813b02a6))) (q (q (w 0x11ec0028249098e 0x28426384430cae 0x2efc14087b08277 0x2e6c07f89fb00e2) (w 0x5743d581830e32 0x131c09d87d10eea 0x195c221847b0142 0x2c10d8053000a)) (q (w 0x1e0c0d1810280a7 0xbd4459896307ee 0xb2c00287b90fce 0x1f82050c21b00a6) (w 0x268c3c3413b826e 0x24740918c010fd6 0xd641af86b91222 0xde4221835706ba))))))) (q (q (q (q (q (q (w 0x7544a4813b08f6 0x2c00286570886 0x34c06680c90436 0x28402980d103ca) (w 0x4ee1408bbe8247 0x110c23281eb08f5 0x7940ea81370cae 0x2840058961000a)) (q (w 0x14e02982cb0246 0x7ea01fc015007d 0x82c42340a185de 0x2032091c0530016) (w 0x4de5df86430b5a 0x1f0c1ab835d10aa 0x195c221847b000a 0x48c0b4800b03ea))) (q (q (w 0x14c00287c30fe2 0xd740ff8a028247 0x21520a9c3570706 0x11ec411835d02f2) (w 0x2c32b84431736 0x32400280530f86 0x9a0eac4750307 0xd8c38587290de6)) (q (w 0x204432b844308f6 0x59c0bc88550306 0x12d44118b9b01d6 0x7d40ae878d098a) (w 0x82c42380050f86 0x216c0ea80530016 0x195c221817910aa 0x1402987c30016)))) (q (q (q (w 0x60e09d874c804f 0x3fc1ae807110aa 0x2e6c0ae88230e32 0x3443c6809d108e) (w 0x217c00287c30192 0x14c01387db08f6 0x2c22186570246 0x86c05b8846804f)) (q (w 0x11ec1ab80050f86 0x208c00584430cae 0x9c232815300a6 0x2c02987c308f6) (w 0x2e00286570886 0x15bc648402789fe 0x3e409c807f0c4e 0x1a3c1fa8319008e))) (q (q (w 0x1194221865708f6 0x11d442f84c30966 0x14e00584430cda 0x9ec2da838503c5) (w 0x225c14d407f831a 0x28204ec9a905ba 0x32402940a185e6 0x9c005809d00a7)) (q (w 0x1dd425e81ec813b 0x40c3e288c502b6 0x9c029809d004e 0x2761988c6e80a7) (w 0x14e005895d00a5 0x1c2c33a82d50dfd 0x89c3368c7d0966 0xde423d887707ea))))) (q (q (q (q (w 0x3102091c4430cae 0xb5433a80cd01a6 0x11c113812308c6 0xde442f847b10ee) (w 0x2c32b84431352 0x1ca2005c02700a6 0xf241c640278de2 0x195c27f868e80a7)) (q (w 0x48e00585bf0b86 0x6840d9857710a1 0x195c15185c10b7e 0x215c33180050f7e) (w 0x2c3eb82790246 0x48e0b184ae800b 0xb2c25d87ed1086 0x16f44f186890f12))) (q (q (w 0x2c22180050b86 0x89c1038156800b 0x4e664081e08017 0x182a0a9c01b0d7d) (w 0x2e9a0eac30d1566 0x57c18541eb89da 0x158401c83dc83db 0x134c00b41f58aca)) (q (w 0x58c44941ff8996 0x17541a085628417 0x2e1c4db81f48437 0x132c0ff805e8493) (w 0x10240e9813880bf 0x2efc09b827f0ad2 0xffc1c041378366 0x161a09cc3a3074e)))) (q (q (q (w 0x18d42b241d38bba 0x55420e41ff8c52 0x9d64bf832282ab 0x9de26184b31141) (w 0x12213dc7990ba5 0x8ae21b80b70456 0x184a145c4330a71 0xd8c626429f885e)) (q (w 0xd5c0e942ab86ca 0xb6e20d839083a7 0x272068c0d10f19 0x1974581409d8632) (w 0xcd603d88de8663 0xcde1a481970ac9 0xd663dc859f107d 0x1eaa1afcb45109d))) (q (q (w 0x1cea1b2c7d30b3e 0xd9e00b8011002a 0x2372124c18d0491 0x17ac52143a98312) (w 0x199c62143b78bd2 0xf1e2f58b808783 0x7ea1e4c4230125 0x56407f43d18bda)) (q (w 0x10262fa81ae87bb 0x1e9222fc0590391 0x9e44e444758cca 0x86e2d8821a88f3) (w 0x21da240c6a91629 0x192c19b44958ca6 0x125e33385ec866f 0x23ea1e3c5ab078d)))))) (q (q (q (q (q (w 0xde45f64499863a 0x12d632e8b0e895f 0x29aa1cdc6630735 0xc6c3f744c58b42) (w 0x13f632c863889ef 0x26ba2a3c64d15f5 0xc6447f45498cba 0x153e18d8c908a97)) (q (w 0x922155c31b0555 0x18fc31942498c96 0x4de2d681368aa3 0x13da25ac5930969) (w 0xcbc23244f78086 0x10b421080108ab3 0x34606887da8843 0x14141568017083d))) (q (q (w 0x1fe43d9441f8a16 0x1eec2c887bc885b 0x1664420456f942e 0x16743dd45718f72) (w 0x2152216c7f9085a 0x1a522b9c7c30b32 0x164442a457585ce 0x16443ea457f909e)) (q (w 0x221c42045a18fa6 0x13e1d4804e8b77 0x20721d4c56d08f5 0x21222b6c59d0b22) (w 0x15b62b6881b0b2e 0x11b22f1c35717d5 0xaec56545ed806e 0x17160bd85c48577)))) (q (q (q (w 0x22059c4010165 0x2502004c1b30cce 0x20322fac541031e 0x28b2311c3270646) (w 0x1bfa319c4f50892 0xe3a160c2c105a6 0x5c190463986ae 0xd2e1a7834b002a)) (q (w 0xde435986d101ad 0x1ae407d89fe81af 0x1a064cc847a8ce3 0x1a52342c2c90f05) (w 0x1e5a340c8630d02 0x2b0234bc0dd01da 0x28412646b38e02 0x1ade203837c849b))) (q (q (w 0x1f7a362c2190e05 0x14145c546c78652 0x1b2e4ce89a48d93 0x1b364f986210661) (w 0x8aa367c4491899 0x195c0b9422b82d2 0x1b46256894e82e7 0x1dda369c1470f19)) (q (w 0x9640fd46d5828e 0x1b5e0a3877484b3 0x11ea36cc4e1129d 0xc4a18dc31b063a) (w 0x7bc388431d82ca 0x1b6e2f987bc83df 0x19c64ff80f90ce1 0x215a0b9c1730a49))))) (q (q (q (q (w 0x13ac0b946df94f6 0x6844e9886282e7 0x1b86275854913e6 0x179634782270bc9) (w 0x11ec23f80470a9d 0x153e074846c808f 0x1a52372c1650eb1 0x3743a6469585d6)) (q (w 0x1ec2da83a68dcf 0x12d442846e9868a 0x89458f46eb8b7e 0x1bac25a89a50e12) (w 0xe34010833c8dd7 0x16d4478433d8722 0xf641ea855e8de7 0x1fa42ce87e087ab))) (q (q (w 0x1c162ce87848dfb 0x1c363f585970fc1 0x1c3e42a85971045 0x1c463ea85970f95) (w 0x137e4e384ff09bd 0xa9a389c0ed10f5 0x58421c47198096 0x1614028837c8873)) (q (w 0x199c65647218b06 0x222c08447238366 0x129625284d68e4f 0x214440f8aa11071) (w 0x7ea398c7bf10ae 0x19ec24b8583122e 0xbc455d863b0cf2 0x125e17a86ab0bd2)))) (q (q (q (w 0x1f5c3ccc3c31059 0x1e7616584ad0976 0x1e963f6883914a2 0x11d43df85a3103d) (w 0x20b223ac5e91432 0x2ab4194832f0e4a 0x1c943c7884a8e4b 0x207c3eb84ad0f12)) (q (w 0x2a0c1658a5105a2 0x2e2c351863b1186 0x142442885e90d52 0x12ec3cc472590ae) (w 0x1c944218a51095a 0x20e442b89dd0fda 0x1c943d288428f1f 0x298a392c8390fda))) (q (q (w 0x16943ccc84b02fa 0x21443348725092e 0x1e3a392c83910ae 0x20e442b885108ea) (w 0x1ccc3df47a59096 0x11d43d287d70e4a 0x215c428884b0a82 0x16b424b44759072)) (q (w 0x214441c88570cd2 0x1c9639287bf0e2a 0x11d42cf859d0e61 0x1c943c787d688eb) (w 0x185c14e447588ea 0x1cc603988f88e4b 0xa4c0d086550af9 0x26ec1ab85c10b7e))))))))) (q (q (q (q (q (q (q (q (w 0x166451d457d8a12 0x1e3e22684848e67 0x121c1498357172d 0x170632a85c10b7e) (w 0x1e760a6879d0a45 0x1e243d2c15b133d 0xa0458289f50e6a 0xbd425c829d18b2)) (q (w 0x1704270879d0fda 0x11d42be88430cd2 0x122223ac83910ae 0x19a4150864509c2) (w 0x24b4329868b0dbe 0x15f632985bf0b86 0x27922e0c4551671 0x18bc24245c38bd6))) (q (q (w 0x20e42be84748f3b 0x10bc2fb8c4688eb 0x6622bec1f10762 0x12dc06b47d98bae) (w 0xde435c87291222 0x11b4389846a81af 0x1c4e1e785d2896f 0x2c741f6862108f5)) (q (w 0x1fbe31484888fbf 0x1212402c5050439 0xcbc53b480d86d6 0x20ee329883c9027) (w 0x2162406c5071019 0x44003832105f2 0x122a426c015002e 0x10cc049485b8cd2)))) (q (q (q (w 0x1e76314879c90f7 0x121c24584a70a25 0x17cc1bb8bf8894f 0x11e4598873a8be7) (w 0x5e42b6858b031a 0x1adc35148818b1e 0x11ea35bc6a90562 0x1f2a0e9c87703a6)) (q (w 0x80a443c75900ee 0x11aa446c2b100a2 0x227e1a5888f899e 0x22a631886451749) (w 0x241a459c15115d1 0xa0406348cd857e 0xc9424248d588aa 0x1ac430948db8646))) (q (q (w 0x237e00287e491bb 0xc4c476c27f0579 0x13d44f948f18542 0x1c431148fb8892) (w 0x4ec0d981df1662 0x143c28680928c47 0x14e1e6805291ff 0x241e5798b490915)) (q (w 0xe32484c44d0cd2 0x1d7a487cb1d06b6 0xfcc45049118292 0x7de06681f69227) (w 0xe4248bc44708c5 0x13c428f49198b2e 0x1ab42848536924f 0x24e62588afe925b))))) (q (q (q (q (w 0x11b249ec4bb1269 0x1934235494b89a2 0x253e27088da929b 0x12b42608af708e5) (w 0x2c3423d49518c9a 0x5a443749638892 0x25f6076847090df 0x2d724c2c0e7119d)) (q (w 0x308c5744987898e 0x172e2e584609333 0x267620b84bf0a4d 0x1e522e1c3770b85) (w 0x1e560f882090422 0x17b24d1cae708e1 0x101405545ed8076 0x9fc0fd40ab816a))) (q (q (w 0x223c5214405947e 0x113428385030696 0x2b5c3a6488f8c92 0x1e7c01b844d178a) (w 0x504574479f9062 0x223c0268847020e 0x1e34579879109c2 0xdc06e80e90e9a)) (q (w 0x223c57949af9062 0x24cc3b7488f9062 0x5045cf85229267 0x113423784ad0202) (w 0x211c41889af0c92 0x127c1c449b3911e 0xd5c3068487081a 0xe4c1c7823d0822)))) (q (q (q (w 0x11bc0ba87c30396 0x157419489a3174a 0x208c324844d08e2 0x154418879f135e) (w 0x2a343b7455d9366 0xca42ae80751347 0x208c324844d08e2 0x211c418879f135e)) (q (w 0x15764d98055111e 0x122c24f84070695 0x1c3c332888f9616 0x11c4237803b0aba) (w 0x1e7c4188649089a 0x1134447455d935e 0x1334008479f8cca 0xddc4b7488f89aa))) (q (q (w 0x1324008496f8cca 0x21524d7c5ed099e 0xca443a89b39192 0x193444e89b915c6) (w 0x11340ba819d050a 0x20c42ae835f109e 0x122c61f84889383 0x11342f684710c52)) (q (w 0x145c4e080370076 0x141c3f749c19062 0x113401b89af08e2 0x290c5e0874c8fdf) (w 0x11c426784c901c6 0x1fbc0ce864d129a 0x226c0ce40e3889a 0x270442380e30076)))))) (q (q (q (q (q (w 0xe223f7c8310aba 0x2b8c264889b891a 0x19343f7846f174a 0x211c071803b033a) (w 0x1574418844d1382 0x140c2648b7c81c7 0x6cc51947ef889a 0x44c096816305fa)) (q (w 0x26be3a6837f018e 0x281c4d7837b1365 0x7cc1078389067e 0x12240cf840703e2) (w 0x18c432684690916 0xca442781750c52 0x83e3f7844d0076 0x83c5d2889b15c5))) (q (q (w 0x83e01d844d0fde 0xe2642a857f1191 0x213c226817510ea 0x144c24444698652) (w 0xd4c31483b1076a 0x1134107846915c6 0xdec373420f8076 0xec22686650916)) (q (w 0x213c0ba8389041e 0x20c42ae80e30652 0x281c549857e8077 0xe263268b08841f) (w 0xe240cf820903c1 0x1e32234c1a10e9a 0x1f6c266871b0582 0x6c0c585ed0672)))) (q (q (q (w 0x21ac1e7822508d2 0x14f42aa85530af2 0x10bc42a8c551486 0xd5c1b5837106e6) (w 0x16dc03d83a3074e 0x213c226817510ae 0x1574071803b041e 0x1d32160c3831062)) (q (w 0x9bc3c680e10f26 0x11a6064828f05ae 0x1b9e332837b0915 0x5d401b84691139) (w 0x24ca234c83101c6 0x4223c9c14102be 0x1004206860d03b2 0x21ac1128c9e8213))) (q (q (w 0xddc42a853d0af2 0x10361f4885706ae 0x1e4c20681090f39 0x133413388471486) (w 0x1e343f884d109aa 0x174416b82cb0586 0x193450f87db0b9a 0x11a42368471095a)) (q (w 0xb04411844d02ea 0x213c071803b041e 0xa2a084c8310aba 0x82446e420f899e) (w 0x67c26783e107ae 0x2e840bc849f1486 0x11c423580370912 0x1f6a0bcc5ad089a))))) (q (q (q (q (w 0x5e4326828b8596 0x7740c141798fe2 0x6cc0bc82670dce 0x4243288c550b5a) (w 0x1574071803b089a 0x309c423403b9062 0x426228838881c7 0x149c29183ed0839)) (q (w 0x60e034874c82f3 0x4b425684d101c5 0x37a071c15901d2 0x38c35280330c92) (w 0xb403a80610e9a 0x208c5e2818281bf 0x92c0e585a306be 0xa2a071c0550f86))) (q (q (w 0x1ec033874d0f46 0xb406f876f01c6 0x3a408040df82ea 0xb3c2588c688307) (w 0x7ac5ad8c3b0486 0x211c611876f057e 0x204442b815d02b2 0x1e3406f8183107a)) (q (w 0x37e418803b05a2 0x17b4268814d108d 0xa2e0a0818283bb 0x37c0ba83010395) (w 0x1dbc03b88230b46 0x774145805501c6 0x1f0c06f883102ea 0x7760a2878c81c7)))) (q (q (q (w 0x772071c0df01c6 0x5243b741dd8516 0x37c07181dd00ea 0xb5c3c640df9062) (w 0x22740eec0e901c7 0x1e32145c1031062 0xa2c0a0815b1332 0x37c3f8803b108e)) (q (w 0x20c464387da8077 0x37c3f8803b02d2 0xb040ee8ba28583 0x20c406f87f10076) (w 0x37e0b4828a8077 0x40c0ae82d10f19 0x22720eec0df0fe2 0x37c3f881dd0596))) (q (q (w 0x7762818bce81bf 0x25f2145c37110b1 0x133423742c1868e 0x1036074846e8713) (w 0x189c0bf844b0d9d 0x3a44a5441d8aaa 0x11a626885308897 0xde01b80c30645)) (q (w 0x29d22aec1491751 0x27f429345ed8d52 0x2bac37f46518976 0xa7e2ec829e8d4b) (w 0xcc1f384cf02dd 0x159c2af85b30bf6 0x14ec2ea86490eba 0x12d419887d30c42))))))) (q (q (q (q (q (q (w 0x16cc309416f8bba 0x21ac3e945fb8baa 0x177405e85fb13f6 0x10cc309858f0c1e) (w 0x5ba05ec7d50cba 0x1f2c4fd85b90696 0x17a43ea83b50762 0x5be2c780050f9a)) (q (w 0x2f40b781691129 0x163c00287cd099e 0x10cc30785e90c26 0x11b40928a0a8d9f) (w 0x133c19f889507ce 0x1b3c3e6816f0f8a 0x184c2c78005017a 0x2f6219860f0bd2))) (q (q (w 0x4961d883bb09b5 0x112433781170939 0x130463387290a46 0xbe41b5801082df) (w 0x10041eb809285f3 0x222c237449d893e 0x1b3e22c84ad0982 0x22a3aec4c90125)) (q (w 0x109c43d408b89a6 0x1e7626980928f27 0x2644617805f0a65 0x14e4281879280bf) (w 0x140c3ce47a38a66 0x58c4c8805f0f46 0x1d6402e891880bf 0x10dc21e87cb13f6)))) (q (q (q (w 0x12523cec7d50822 0x204630485dd131a 0x173448584ad0a71 0x1eac0b4879d1022) (w 0x222416e83108f3b 0x1e7413386110bba 0x27ec5f989188f3b 0x1e7420884370f96)) (q (w 0x13fc43b479d8faa 0x1abc0b4879c9023 0x2644107875c8f3b 0xe3a42cc1690f46) (w 0x4d44d4487b86c2 0x1d6438989be826b 0x1af4208843d0e7a 0x1f5c2ee85e10c12))) (q (q (w 0xb74187489b8b9a 0x166444d888911bb 0x145c46286af0f56 0x95c2fb489b85fe) (w 0x1f2c21b8b6b0c12 0xb1416c85cd1136 0x17c25687750d12 0x19b446287a31322)) (q (w 0x151428b868b05fe 0x1f543ce87cf0d5e 0x173440987ca80bf 0x1774270860b16e2) (w 0xc4416e88891352 0x95e2cc86af02d2 0x1f4c12b88590f99 0x17c3ce87cf0d5e))))) (q (q (q (q (w 0xa8202fc7d50f56 0xaf433480a104fe 0x1e743e7805f04c2 0x95e1bd879080bf) (w 0x246a188cbcb0a6d 0x184404985f1053e 0x19ec33c82bd0aae 0x17c6476830c8aaf)) (q (w 0x21da42cc15b0629 0x26b423d489b8bba 0x23b627f8657092a 0x138427580450fa1) (w 0x1f44592878a808b 0x125c3ed80451042 0x1f2c2c782ff0cce 0x142cc87d50b46))) (q (q (w 0x1f44462892c808b 0x17a42dc491985fe 0x281429149338c26 0x1f4442c831d0976) (w 0x1a844bc82bd09c2 0xbd4150863f04fe 0x1143e787db0cc2 0xa0e14180c6808b)) (q (w 0xa2c4b8833f0125 0x1d724a5c44d12de 0x19241fe8bd710fa 0x1d76226894b0b42) (w 0x21f6324889f0125 0x2844332896f03ba 0x1d76226875d0e22 0x30c24484a90c8d)))) (q (q (q (w 0x11bc3cf84708187 0x1994324844d0186 0x19942e140c38a82 0x170e2ea82228953) (w 0x30c25480930696 0x1eac63085f50f62 0x1f2c38885a30a82 0xe722fac6490b1e)) (q (w 0x1e7e5308371093a 0x24c2668c1b0ee9 0x104421d842f0eb2 0x1ba41fe8bd7095a) (w 0x1e7c3ea85990f56 0x163c2fa834507fa 0x10be03d8ae087fb 0x104421d8c050eb1))) (q (q (w 0xd9453084e1085e 0xff61fe8a110b42 0xff61fe875d0fa1 0x219a007c00f0185) (w 0x30843ac40c391fe 0x1f3c00287cc885f 0x1ba632483528beb 0x1d62379c18f0de5)) (q (w 0x1eaa3aec43b1836 0x1c4450885a31432 0x6ac1b2479f8f96 0x7ac3e241ab8b42) (w 0x1f442c784ad092e 0x1ec02745a18cc6 0x16843ea85990f56 0x1e7c62887cf0356)))))) (q (q (q (q (q (w 0x1f3a027c58f093a 0x13c3ed80a918a2 0x1f4424e84ad0822 0x13e1eb84d70942) (w 0x6ae158888d06f9 0x282a26bc7111422 0x168602787930996 0x168c3e288930f55)) (q (w 0x13c296852b0f96 0x13e02784370b42 0x13c295c4c90f25 0x24c2018a408a5b) (w 0x1f2c2d187ab07ae 0x1f6a2d0ca110e22 0x16841dd84d70152 0x14b43e884ad0822))) (q (q (w 0x135e02783fd0f9e 0x1f4425684110eb9 0x13343ba84d70a5a 0xf5c26b83c9009e) (w 0xf265aa87d0809f 0x10dc3ac8c970fa1 0x119a26bc4110876 0x2162296c0c90656)) (q (w 0x13cc3ed85a18d56 0x5343e2475d84d6 0x149c28f86d70eba 0x1d6236bc4ad0822) (w 0x104429386d70296 0x128462846d7895a 0x1b5c3e8849d0f26 0x120e4328482893b)))) (q (q (q (w 0x12b4208852b0791 0x12743e780050f9a 0xffc241404f809e 0x175c11143c98806) (w 0x120e38b833c8807 0x11ba24ec54f0ee9 0x15d2250c46d0dd2 0x289c2b0452b89e6)) (q (w 0x1b5e012854a8aeb 0x121a38bc46108c6 0x1cc5a3475d86e2 0x219627987da8f3f) (w 0x24ea44fc3b11729 0x169425448ff8656 0x17962f286928953 0x104c34783f50719))) (q (q (w 0x104c28f469389de 0x12524a5c4ef1277 0x26a415486890016 0x222c4a4400b8cda) (w 0x14dc02785329293 0xace33082b2809f 0x25be14e89cf0fb5 0x1c5a4bec6691761)) (q (w 0xbe2271c44309c6 0x122c4a980c70956 0x18c4314846d067e 0x2b5a38bc44d08de) (w 0x279a4a9c7cb089a 0x3b40fc498d81da 0x27a463a87c483f3 0x18a42458b391856))))) (q (q (q (q (w 0x1ec406e8ae308da 0x21f404984cf03f2 0x2bcc27085070a06 0x1343c8487d889a) (w 0x27443ed479190fa 0x325a3c8c44d0f22 0xa043bd487d8836 0x1ec03988750f62)) (q (w 0x266622687cb12a6 0x144c25c8ba70f89 0x25cc1bb84e1093e 0x12b44848af30502) (w 0x26b64cc83830a2e 0x18a419486390915 0x3744d6846f08da 0xff402a844d0f62))) (q (q (w 0x138460346399332 0x26640308c330eb2 0x106c0a588bc935b 0x1b44c687590c52) (w 0x11344cc89ad0c72 0x25cc26782f880db 0x18e606e87170fde 0x1e4403480730f62)) (q (w 0x2312036c06d0fa2 0x10be3e28165085e 0xb1415f88ad0ee9 0x12c434482070dee) (w 0x179c3a287090cde 0x50453987d70f8e 0x19be32a83c50202 0x89433789f51115)))) (q (q (q (w 0x195429e886b0ee2 0x1a2c06183fd00da 0x13844e887d108b2 0x1984245835710ce) (w 0x27d43ba40c3889a 0x1f2c60387591956 0x30c3ea837106f6 0x1f44330848b00da)) (q (w 0x113443384e113a2 0x11ac368888a8187 0x1f4c324834b08e2 0x19845d084590186) (w 0x143427089d10fa2 0x233a061c44d10ce 0x10bc4a943fd81d2 0x41c076888b0646))) (q (q (w 0x1b422c8c79020a 0x1b622686690916 0x1b4337ccb50fb5 0x24a036c0c315e6) (w 0x16bc34840c3899e 0x140c28380928da3 0x1e463558a7c8e2f 0x29dc52982071141)) (q (w 0x132406147ef8caa 0x574072808a8187 0xd41ef83508117 0x1f2c073877c806b) (w 0x1f7e1f587de90cf 0x2e842458399166d 0x18b43148ac88733 0x22f65a58b9a915b)))))))) (q (q (q (q (q (q (w 0x16b40d98569054d 0x195c41d45698cce 0x1bae2b586ea9077 0x179433a82271889) (w 0x19b427a86f916c6 0x8419c44f58cb6 0x11ec31080908043 0x101c577409188fa)) (q (w 0xdd450a433986fa 0x115c251437d8cce 0x192c06288b688af 0x191c15b89cc8947) (w 0x9e42a086670946 0xb443bf42b78c96 0x7ea37cc7e30947 0x192c2a081b916ae))) (q (q (w 0xade3338cb1056e 0x254e32581930531 0x65c19b81f50531 0x168c41142998c96) (w 0xa6419143378f86 0x199c2c285830376 0xa6615b82790a82 0xdf4190498d8bd2)) (q (w 0x254c2b2803903ea 0x192c13c85410326 0x25fc4044039856e 0x9e42a086670376) (w 0x1d3432d881086fb 0x177415b837d0e9e 0xa6623c898d0532 0xdf62b289410641)))) (q (q (q (w 0x26e214ccb3b0531 0xa6415b837d1512 0x28521bec64b0a82 0x42404c66706f6) (w 0x17ae190834d0bd6 0x19ac329894f0d1d 0xecc1928647076e 0x23cc2f58565032e)) (q (w 0x6e42ee803903f6 0x9e433385890b06 0x20241be82b70c96 0xf421dbc5410532) (w 0x15941a6801111e6 0x199c01c8323032e 0xdf415b864b04f2 0xedc1bb85411012))) (q (q (w 0x28201cc5a50532 0xa9a0cbc64b1262 0xc2a14cc58d0d36 0x5243b342b785ea) (w 0xce01983e68293 0x50e22284b30285 0xdf626484cf007d 0x100a117c27f045d)) (q (w 0xe8a1dbc649068a 0xf4619183210b56 0x2b921f3c33f17c9 0x12c4601440382c2) (w 0x163661d85230a4a 0x276a2f5c95d0f9d 0x14e029890b0796 0x20465b1822710ed))))) (q (q (q (q (w 0x2da2115c6af0455 0x5a449648f38c92 0x201633c8804925b 0x2cd21e4c50f0791) (w 0x198c24b49318b3a 0x1ace2df86b2892f 0x172a3efc65d0fbd 0xc6c33845cb865e)) (q (w 0x12de32484b68637 0x2eba338c88d0d6d 0x8c404c46b79742 0x1f2a04cc0b5015a) (w 0x2cc419140ad9102 0x2dc23c858b031a 0x2841c28a808463 0xbbe0d9872305de))) (q (q (w 0xbbc17a81970afd 0x10dc2f643858b1e 0x142c786228b17 0x1ec3fa83d08c47) (w 0x4ee311818f0276 0xce2ea80330435 0x63e357816916e1 0x11842318a510dad)) (q (w 0x110c33388ec8c47 0x1b5e2a080050b1e 0x18a40ff87d90445 0x13fc36f80468fb3) (w 0x329c58d8adc9103 0xeae22183ab0966 0x5400883230561 0x118a4a0ca43002e)))) (q (q (q (w 0x17a465140d181a2 0xcc25684d301a2 0xf1c4a083410baa 0x163c22180390cce) (w 0x4ec2a08437000a 0x19e436440338dae 0x1abc0f340d18d52 0x1b5c01980d10fb6)) (q (w 0xcc265882f0072 0x34401c87db01c6 0x2252019c6d70066 0x1abc0b4818f093e) (w 0x31f41de86228277 0x574168878683cf 0x14d2364c59916e2 0x1b5e18181411916))) (q (q (w 0x20be3f585990f59 0x8242b183290dae 0x175c5b5823d04ba 0x141435082dd1186) (w 0x1aa433188050cf2 0xe0236bc4370b1e 0x11dc11880b7117a 0xcc1dd858f08b2)) (q (w 0x5744a34231800a 0x257441742318462 0x188c26387730246 0x15cc3368c7d077a) (w 0x15141c185990462 0x195c22186d70922 0x2202118c0050066 0x188e3368c7d077a)))))) (q (q (q (q (q (w 0x195c36b823110aa 0xcc1c18443000a 0xea443b42318922 0x195c36bc4ff0753) (w 0xd5c194876c9103 0x1384256847b08c2 0x1abc0b4818f112a 0x12b429f48bd8886)) (q (w 0xca41a08461007e 0xd5c05b876d0ae6 0xcc221847b0752 0x195c00285990462) (w 0x57427f878c816f 0x131c29785310d52 0x251e2708437095a 0xb2c4ec82d10ced))) (q (q (w 0x1243b6882f06ae 0x118c2308329004a 0x195c45e80b7128e 0x2de00280330886) (w 0xca445a80c91735 0x19b40f346778092 0x251c36486a90ae6 0x1ef4221800509c2)) (q (w 0xeac01980b70cee 0x79e32b83830a8a 0x1c26183e9008d 0x1db4194834108c2) (w 0xeac0f3847b06ae 0x15141c184430cae 0xcc05b88510462 0x11c45e87ea808f)))) (q (q (q (w 0xce32b8033016e 0x329c1d5854d15b9 0x15ba023c0050966 0x2de00280330cee) (w 0xe0c22180470c45 0x1a2c32b80b70ad6 0xd5c4bb852e83cf 0x9c43048bd107c2)) (q (w 0x79c1af85e90d52 0x110c22c86570cee 0xcc21b80050b1e 0x8b42c24033816e) (w 0x2de32f863b1236 0xd9c4a0859d151d 0x34410684270866 0x1aa4345858f0bd2))) (q (q (w 0xd4401781e283cf 0x29c0c486130866 0x2a542b6825d0bae 0x29e354858f03ce) (w 0x1fac16580b90e21 0x1c21985fb04ce 0x10b2003ca950ada 0x79e2f485690ce2)) (q (w 0x1f8416580b90f95 0xd9c21985fb04ce 0x2a542b680070b2e 0x230c285850503ce) (w 0x29c3548477014a 0x1e22c80050066 0x29e3be85970f0d 0x47e08f86730c4d))))) (q (q (q (q (w 0x6d60da84ff03a5 0x74e0198477026d 0x1eaa0f3c0390f95 0x79e0f385a30072) (w 0x22d419487d911d9 0x110c2a0800d0b1e 0x8b600281e7050a 0xc0b682890c4d)) (q (w 0x19b40f3822d06f2 0xf42b584430cae 0x1401981d30a8a 0xcc00281d3066e) (w 0x6d4503416d800e 0x110c32b816d085a 0x1c01980050b1e 0x242c16a85d282db))) (q (q (w 0x33400180d70e82 0x30404e40d781a6 0xe1c25989d9023e 0x110c32b88b508c6) (w 0x306002859d18fa 0x1423b81370859 0x110c08d411f8066 0xeac311411b8cae)) (q (w 0x195c08d81379046 0x15ac01980070886 0x1efa08dc11f0a8a 0xc6406041b58012) (w 0x110c1de866d116a 0x243e140c18cae 0x47c2a0816d0b1e 0x168c23b8033000e)))) (q (q (w 0x240f341d3800a 0x11dc0da80c101ae 0x15042a2856b0b1e 0xef400285a306f2) (w 0x195c3368c7d0886 0x47c08d816d03a6 0x110c32b81370066 0x15142b58033000e)) (w 0x9823e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,6980034645),(3,140202832748629),(4,127008693215317),(5,38387305905897049524961308),(7,8523427206779434082451),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(16,11953868503918762827785),(19,10884056434532395089986),(20,120957017759877),(21,12147826821),(25,123708547719253),(26,116561655931021),(27,896314743211597958),(28,15504023733),(29,139649050722388),(31,981897982156013608),(32,1324083581899038729),(34,77378373709265926932037673),(35,50033618231368),(36,123708548612265),(39,9445746397713320378420),(41,572014332448677958),(47,574473699764948415595441807412),(54,118211795648564),(55,2576140873485902440565880637571116),(63,8449514115399096279176),(64,936835043887792261),(69,123708816728197),(71,10738606215),(72,727944410248868922977430323240),(73,981897982156111924),(74,1008896482927345692),(75,12953297044),(76,62871743399174749788635270),(78,262470492295739760873408970758),(79,8523210791),(80,12953575596),(81,140200685936800),(82,140754602934444),(83,1035937875927834652),(84,572010485164728400),(85,7637744768020833730696),(86,900812841253666868),(89,67405252188283597323616392),(91,77078282337941882249027756),(92,15369412777),(93,77380661339775981498007756),(94,5192928279289788487903876957790260),(97,8302030245798761365556),(101,123707139039297),(103,1819512527936462894),(104,140203236532443),(111,139653077254228),(113,139648446742581),(120,1212449),(122,959376134184804486),(132,117111143178387),(133,5152252032179510946872818614304915),(140,92369446248488),(144,14295769245),(145,15101075613),(146,123160135065756),(147,7416347802642181816360),(152,144297005627689582487645614026992335765508),(154,69823149383703),(156,70126184003803232857030790),(157,123709756612801),(161,51683154108442),(164,1008885487811174433),(167,1153061709118496958),(169,1824030971037630470),(170,831925025839625061987854589985),(171,32038895664266476729499676),(183,980480551227301171746524643357),(184,140199880630407),(185,572010484829118496),(188,101553347930352102320373776),(192,10773132750418941878276),(193,117108727062664),(199,123709957939393),(203,125907034955957),(209,1008892638194090080),(212,1013427027637182621),(213,9408879935014238273736),(215,1071984270167023791),(219,1148544913942175945),(224,123158187999285),(234,633896635297630505564520792182),(235,16577372324),(238,135255031505111),(242,123705863176220),(243,8523427196330918617140),(244,1148515765876817952),(245,53332488675393),(246,869299193499590801),(247,1436706559140151340),(250,604184865318429938479321612437),(251,14647097636781151133702),(252,120960574365829),(253,12483674284),(255,1112516666678870180),(257,140203236565158),(258,12818833505),(261,1153045212618367133),(262,1153052362061512877),(263,1153045213960839328),(269,125907840344228),(270,1153061709118423233),(273,1099008066954502340),(276,140200686117036),(277,123708548587689),(279,105015374389413),(282,13825794191),(283,981897982155915292),(284,9445881514501724569791),(289,4362461201),(292,8560320691077555593385),(294,15503728812),(298,140750441676945),(299,127008023158919),(300,102266461061265),(310,4538430527368699109414),(312,9445804950009255952588),(314,1107994921686679684),(315,262471398990104467996261335084),(317,32947139744644019507281964),(321,945858736420978835),(323,17114218668),(325,1040455223410761924),(328,12148048020),(329,14899929254),(332,631423777496863938071231873190),(333,16510337205),(334,1556646),(335,9445777913566272553133),(338,69826907979838),(341,262474421489161483201370275844),(342,1148541615004549255),(343,1148553160883183793),(344,140203236565190),(345,1148539965200146604),(347,140200685994144),(349,14905446628855504052265),(350,12953534641),(352,1098995421161267333),(358,17114341536),(365,3837359656632313847816),(370,14905541226988472623148),(375,1044962120096456873),(376,140203236270257),(380,981902929958609095),(387,468412297619251205),(392,77380661308245834894655648),(395,80273342496835),(397,14647246270964299276292),(398,1153027620231053457),(399,99515802632276),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(406,1204384537726240838788763832915610642992709676),(408,4058752127208774099017),(410,8560194579841353621673),(412,631424986976031819071848169606),(413,1031448024156020871),(414,802216581217963559589350285382),(421,1031444175731146949),(425,1026932878649892996),(426,1026937276964839556),(428,1026943871617933408),(431,1144039660952993897),(434,1026919682362122292),(436,12027736550504854511622),(439,7674777890300112208007),(444,67),(446,8302030245798761267240),(447,1035941177416278150),(448,1035945575865442438),(450,7121303499497859432553),(452,9002997513400737833108),(460,9076847549436544041097),(461,1148555359906676908),(468,38387748677300463782781010),(471,15053020595190753755202),(473,112709740839044),(475,1040457422299799725),(476,113809252466820),(479,120406322233476),(480,130857454854310),(481,120960709206197),(483,1108012517094449353),(484,1153061706769506511),(488,8523301065852391047300),(489,815207064401518665),(490,9003056068993060839629),(494,86321596080264),(499,1044952225297277064),(507,106113677393948),(509,38387453479846891496267846),(510,123709353599112),(513,9408852909568585605265),(514,135252883652780),(516,1148545463832322223),(518,1098999269653364893),(526,91302018030893905061950196819489469876257242032185350),(527,9408852910117267865652),(528,1013429776953188485),(534,125357748715625),(535,6641552986211915038749),(540,8302034753246343700625),(549,123709353918621),(555,74357940935342691024519315),(559,3837251556495415623687),(564,8302034749398522790045),(566,120960574849172),(570,876630),(572,15369412741),(574,51682885550102),(576,140202833797265),(577,982955826953629079724622422086),(579,14899929286),(582,123709488226505),(586,8523726942),(587,140203303690433),(588,32039670540121858879045636),(589,16846340286),(590,8117526766917052170268),(592,66498779337648090234650756),(593,116558702215233),(594,1008927826794610843),(595,9372053998112517767366),(596,127008962699471),(599,1918587496001439842308),(602,495452590638293065),(603,70126147137343280272277672),(604,17114341554),(610,3800484189480675614761),(619,941362835119374388),(620,123160135106716),(623,572013783363952705),(625,17614299425299583487190228511790563400),(634,38387305941925298331828268),(635,3689691127350883926025),(638,572024229798355023),(656,125906229543069),(660,572013784035156041),(661,69826371133505),(662,671086927717965897),(671,140202833838287),(673,15436906723),(675,8117526774614909689990),(676,3837386689776091471910),(677,262473514794756239832910438404),(679,120960574849181),(680,137997233078366),(683,5192928283823518579398113192476724),(684,454910297112125460),(686,35738288988177),(689,1062977070777794724),(694,126459139653737),(695,126459139391593),(696,1035951070872674400),(697,1144040760464621673),(698,4949492321115697447272464794386473),(702,76775349870719781553152165),(703,1144040764491153513),(704,11141111895),(707,1071984270166769830),(709,9408884439714115428528),(710,2150175606767148711559750597574688),(714,1013427027099844741),(720,140200685994141),(727,4353900032388126728239),(733,1035953273654026336),(736,74357424422001727719497865),(737,1099005318041018564),(738,727940178934488086356751859717),(739,8302030241949530955840),(740,1008898681883779112),(741,3837377681477190885412),(745,1639370194458083372),(749,130307430383788),(753,896281203543040082),(754,110621398517237324282839118),(755,1648386740299874350),(757,963869284827144244),(758,9408884439714115485872),(760,140750441922739),(761,9408884439714182652111),(762,963886880570277940),(763,1144045712428351662),(771,722988418740655753939327975428),(779,1035941177416278183),(780,69825297104947),(783,53332153114644),(793,572007736318550042),(796,1013428127954182291),(808,53332018831392),(823,1144036912978731060),(826,69826907979835),(830,53332622876701),(831,139654822838458),(832,4990044759106894469259077324824638),(834,1008892084880941109),(838,6107603012),(841,314473646569884865102522949700),(842,69826371108911),(843,1008923424519667808),(849,1153061708313116862),(850,2576128492272046993798201285656620),(857,4095636594410358423596),(858,436900846605959197),(859,74357424376962982666829972),(860,1787965337157812228),(861,140750441799847),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,57181383336013),(866,32038895664264827327799312),(867,7268503610982702424105),(869,9076599781630398881865),(870,4058752127208505663561),(871,9002970490146122342452),(872,314473646569911890550188687407),(873,1144000075715584033),(874,864776896872185889),(875,4686004477209529213010),(876,122602056810525),(877,9408915951713541472296),(878,3318043),(879,139645896450142),(880,4685941425714831745097),(882,869293694933958672),(883,127008023134343),(884,9039863975001919627396),(885,2555838656236901012812690897838146),(886,3350821),(888,3252519),(889,8449626716386238996613),(890,3350823),(891,1769972931565568044),(892,116561118724180),(893,1783483730447679532),(894,1026930679089012800),(895,1819512527466643500),(896,1842030525603495980),(897,32038895664264827462058000),(898,1026906483994468380),(899,14352044320389790793794),(900,14499618272979467206722),(901,14942340130748496445506),(902,1035937878343753792),(903,1144040762612105321),(904,1035937877538447412),(905,1639370194458026028),(906,12885778485),(907,8302039254097393516596),(908,1107989973884280967),(909,3318085),(912,609138438975003871660595593416),(913,127006345175209),(914,1035941177416278206),(915,720650712807538716),(916,14610298737421724516418),(917,60480052568102),(918,3318097),(920,14295834757),(921,495452590436827177),(922,80273342496875),(923,756685010740740136),(924,1026900988382969956),(925,900800198816596040),(929,954843394345042004),(931,864771401797632064),(933,55531444805705),(934,1143994578694602878),(935,963850593599782998),(936,1035908187637710950),(938,14429716615),(942,127008492937417),(943,657604719426961424),(950,1031448023216472260),(952,56631627399206),(956,8781713156154913759408),(957,1035946125889519784),(965,17181450400),(967,1108007568553976006),(968,1148544913472233662),(969,1013429776953016372),(970,9445877007603427811493),(971,1008886589873487968),(972,1026879545892315177),(973,140752589668497),(974,574473699764948415592690016308),(975,116011966808201),(976,1103499020117516429),(977,77379554481079564081823796),(978,12953297029),(979,66498779337645888527114388),(980,141300197539976),(984,810728206269186100),(992,628933389016735290321900470288),(996,3984965149811403989012),(1007,468430991934496847),(1015,1182081070102621328855738443698704366390689824),(1018,127008694149255),(1020,125357748199465),(1022,1031441426616492168),(1024,1026915284316102793),(1025,125906229428372),(1026,1153061707440677057),(1027,869291495844208734),(1028,1044962122311327879),(1029,97867675975782),(1030,9076811512392852299977),(1031,9445804950009323200717),(1032,572022030171037743),(1033,3984965150914137202761),(1040,17181712577),(1053,17047404663),(1058,2251609936497483573855380341899308),(1062,68010121102126211715899494),(1065,17114243244),(1068,140750441808029),(1069,14430126278),(1070,463924093772251215),(1071,51682885672982),(1072,6778691661),(1073,69825297276990),(1074,1144013267908943924),(1075,900801843922632732),(1076,959382182841196677),(1077,4353927054535982620742),(1078,274854729019115366590001463342),(1079,1148541614937571521),(1080,9003020013801051045984),(1081,73753182891143743537709225),(1082,127008023134409),(1083,69826908110942),(1084,140750441922729),(1085,3837386678229943779335),(1086,53332488560657),(1087,69826908110910),(1088,572014883949437010),(1089,122060220735623),(1090,1148541614467653767),(1091,810723254305456144),(1092,8523726910),(1093,81919253839900),(1094,140203236565127),(1095,995412629462950021),(1096,990909029768831124),(1097,140750441750688),(1098,1153045214430568608),(1099,16577372308),(1100,900801844728102964),(1101,131400163311710),(1102,1143996227424780340),(1103,139653010940109),(1104,262470492037476332793191841836),(1105,14430027942),(1106,3837377660034230853670),(1107,968384434159108228),(1108,117111747141780),(1109,16510238783),(1110,1148552610657673382),(1111,1148545463630962895),(1112,17114316978),(1113,53332622417937),(1115,16376045716),(1116,69826371133527),(1117,8560257636834548449415),(1119,117112082825397),(1120,9372053998112517800091),(1121,17114325164),(1122,810736450055700532),(1123,1044941227764777096),(1124,468430992873914404),(1125,88521222914112),(1126,32039854985043497655476270),(1127,123705595429000),(1128,572022030372397118),(1129,1728678),(1130,118207835963539),(1131,382843355278901268),(1132,1144045712428294318),(1133,9076798001589674623108),(1134,140750441676863),(1135,963875880353570880),(1136,106115020071048),(1137,14429864102),(1138,117110941851817),(1139,959379434061930644),(1140,110511657222289),(1141,13490192529),(1143,87971467427973),(1144,1153056757490630816),(1145,1031445275242807497),(1146,262472305868950137102397882384),(1147,69823350833184),(1148,14295302277),(1149,572013783632502857),(1150,2150190453584585897409895756611588),(1151,436895898602676297),(1152,572010484829143110),(1153,9224471042172615540923),(1154,9076897086833690337467),(1155,74357424376964632605687942),(1156,1035946126091026566),(1157,8523710556),(1158,436895898602479645),(1159,35667149065323535231688772),(1160,5387097861545668386849),(1161,2150170653798176453410861072367660),(1162,1153027620231053345),(1163,50583239294995),(1164,77076954037239142440239156),(1165,140204578291884),(1166,454914145604223049),(1167,15905800284),(1168,414377898519330836),(1169,8412616116498780954676),(1170,67076383940677),(1171,53332488618063),(1172,81919790981188),(1173,16376045732),(1174,1148541614467711169),(1175,1026930671908069381),(1176,454910296508121096),(1177,5192928280196888784582656652607656),(1178,59379802611732),(1179,108307600261140),(1180,7248552027),(1181,436900847076106313),(1182,59380138156052),(1183,122602056810528),(1185,7674624745369370738828),(1186,9224480056518695886995),(1188,7416352313934833156124),(1189,572010485164662857),(1190,990909030104334517),(1191,9076766438458326548575),(1192,64383048409795003325096029),(1194,105563585773621),(1195,436900847075696657),(1196,1148544912331448513),(1197,1098996520874180756),(1198,8523538497),(1199,1031423831812767891),(1200,47834460299284),(1201,531484135765237830),(1202,117110136520861),(1203,46734747344916),(1204,262466865186185465618499870747),(1205,139650863194285),(1206,8117346603139205333137),(1207,1144013272539447348),(1208,1040455223679312073),(1209,14430027923),(1210,3837377677628094578708),(1211,1004367593928802374),(1212,1148555359034204353),(1213,11342610565),(1214,14429765779),(1215,135253286338695),(1216,314470321470415540720478142508),(1217,463926292795170823),(1218,123707206115464),(1219,815207063596113949),(1220,126457998540934),(1221,11208491143),(1223,1153045214564835488),(1224,1153045214095073440),(1225,1153045213423599773),(1226,9445746396066401747101),(1227,110511657296005),(1229,105011884245086),(1230,53331481927712),(1231,1310853),(1232,12148048029),(1233,628917065935527240566311518216),(1234,463926292795432998),(1235,332152148205239737023341769194789487059014),(1236,8523595838),(1237,8523538494),(1240,126457259827241),(1242,14966317118),(1243,15235195044),(1244,118211795779765),(1245,140202833797318),(1246,1040457422433992870),(1249,15503605895),(1250,35667370430758768689618982),(1251,69827176357953),(1253,16510263471),(1254,15503704245),(1255,12818833502),(1256,140202833797330),(1259,8301827554674377588872),(1262,17114341557),(1264,1040455222471213192),(1270,109961632350273),(1271,1148555359436914878),(1273,463922444504809545),(1275,959359089606967336),(1277,8486403092793753395252),(1278,5704917069),(1281,9371972920119111884869),(1282,85771571437601),(1283,1144039663100477545),(1284,98966516015156),(1285,12080873537),(1286,116009819324548),(1287,70126110207819738898407560),(1289,1148544910586355878),(1291,126459138875433),(1293,262470492037476332793661603884),(1295,486445941139406884),(1296,14429528199),(1297,6678189784575616131140),(1298,1108003719926767687),(1300,69825498677280),(1303,53332488708128),(1304,123314344747336099095494722),(1306,53332421550112),(1307,53332421550148),(1308,572010485097603104),(1310,1148536116574019785),(1311,135252883685548),(1315,69826908004411),(1316,53332018855968),(1317,53331616145440),(1319,125357748953229),(1320,876636),(1321,35667149065325183559393312),(1322,572024230804594735),(1324,572022030170726447),(1327,262470492148165809933201719312),(1336,35667149065323536305479753),(1339,486445941273698372),(1343,436884902143926289),(1345,1148544913740849353),(1346,8560194582591139094664),(1347,4686022498754461556768),(1348,108312969494662),(1349,468429892825415716),(1354,126457260343401),(1355,8523620414),(1356,14429962421),(1357,53332018872340),(1358,1819512527131099180),(1359,572024230804987966),(1361,1148524020603682976),(1362,463926291520200745),(1363,468400752277233669),(1364,9445804952206936744081),(1365,1144020420103487504),(1367,73752740119739232385466516),(1368,1157531217576312860),(1374,269902968788186869195566759980),(1375,32947139744651717431099458),(1377,1153049061915754605),(1378,53332622876704),(1381,14905446628855839596585),(1383,981902380337037398),(1384,21103644601263457654040081686669410348),(1385,1148544913472413897),(1386,9408947493957323702462),(1387,118211594494087),(1388,752158315127275528),(1391,116004651442244),(1394,9408852909568585629841),(1396,53332622442525),(1397,122408425186410819356295234),(1398,59929894043680),(1401,14899929301),(1402,7822068058931142991945),(1404,69825498636350),(1406,968391031363379333),(1408,70126110207819738898301060),(1410,1108003719927357575),(1411,1044949476249747589),(1413,127008492937348),(1416,8117490718327281189009),(1417,9445881521099733713071),(1419,15089670863666976956420),(1420,32946918275626545650696196),(1424,1114145),(1425,140202431144134),(1427,9408947490108965724358),(1428,53332488675360),(1430,140754602696864),(1431,54432000286740),(1437,1745077),(1438,135251876806791),(1439,756690505815531560),(1440,8523620381),(1441,99516540919941),(1445,954862087519248519),(1446,572010484694515741),(1448,62870636653085369849487496),(1449,905332389907071057),(1450,53332488675408),(1452,756691059061342248),(1453,53332153073729),(1454,815207064065974345),(1455,685850821877394178768682688578),(1456,87971467501701),(1457,69825297309758),(1458,135254360367302),(1459,3837377684775725768740),(1462,454914145604149268),(1463,53332421566496),(1464,1153045214564786336),(1465,6510256195),(1466,1098986623121653894),(1467,6161744002556537618502),(1468,53332488675357),(1469,1153045214564942025),(1471,17114243238),(1473,9408884439714182586569),(1477,1153061709118496990),(1478,8302025743298712903840),(1480,69823350833169),(1481,1153061707440578750),(1484,1044958822098567304),(1485,13490266260),(1486,1031441426750709908),(1488,135254360342735),(1489,15101075604),(1490,1098995421161300116),(1492,292768063391268881),(1493,122060220784775),(1494,53330676531248),(1497,16846143703),(1498,14647012043646870560774),(1499,1031445275242733749),(1500,118209647952019),(1501,9445881507354093740240),(1502,1098999269652856979),(1504,123709488226439),(1505,125909182521477),(1506,125908377215123),(1508,436895898468458528),(1510,1153045214564843713),(1511,135254830178519),(1513,127008023060627),(1514,67075914219597),(1516,1049465172316979241),(1517,7933032307332180639879),(1518,17114341542),(1519,13490192519),(1520,53332018872388),(1521,135251876954175),(1522,1044947826982289544),(1523,74355505415598933929173000),(1524,981901280825409620),(1527,15100780692),(1531,72241878047169870420320452),(1532,9408911461862038323398),(1533,831924723608170158329017245737),(1534,604186074354943536044875022504),(1539,53332622778385),(1541,12148015251),(1542,468426593351049284),(1543,69825498677277),(1544,14295670962),(1545,9408965512754617655486),(1546,53332622712861),(1550,69825498619933),(1552,53331213131793),(1553,139652338819167),(1555,1144031959606591520),(1556,14295670948),(1559,9445746397714998100125),(1561,122060220211335),(1564,454907547729051716),(1565,53332622811168),(1566,1144037465621504206),(1571,1071984268623061157),(1573,1008926177124515936),(1576,14899929298),(1577,14899929235),(1578,17047535735),(1579,1153045214430625985),(1580,1728702),(1581,8707908163811694452869),(1582,572004986935435337),(1592,53332622876737),(1593,120960574890117),(1594,8523595841),(1596,14295392392),(1598,67076048461901),(1602,17614238560735380151424584671998345233),(1604,9076870068535266394247),(1606,4501537032623068954643),(1610,414377899861377029),(1613,2576168112700459826848980846198828),(1614,436895898468065297),(1619,7248502869),(1621,896302647241408646),(1625,57181383442477),(1626,14966317121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c091895d0fd5 0x2a5405c871105ae 0x1c019870f0ada 0x30600480050b2e) (w 0x1c3c06086d71039 0x110c01980070012 0x2132003c657000a 0xa2c25489710682)) (q (w 0xc9442d40098ad6 0x105c5e440338646 0x1f8c00387e48183 0x89c1f786b281af) (w 0x26a424a851f1302 0x47e07582908237 0x88a070c0e11779 0x141c2984137869a))) (q (q (w 0xfd424a416d8852 0xfb424a41b587e6 0x13ac56241d387de 0x884113857a845b) (w 0x14cc1eb85368463 0xc661f180b48517 0xac219bc15b0f15 0x36c13a434d8bc6)) (q (w 0x31421a8c27901d6 0x111c04e436789c2 0xe1e2338463088a 0x27421d5c27911c5) (w 0x164453b43bd88aa 0x12cc26188f487c7 0x1304445810487df 0x12ce0f587ab00f6)))) (q (q (q (w 0x1f141258be70ab9 0x11bc31486310972 0xd943d5888700aa 0x114406e807b178a) (w 0x1f2c03980690f62 0x7ac3e8454d8f9a 0x12e43e28a0909a2 0x1ec403687cf0502)) (q (w 0x1f2c3e6807300d2 0x176a2a6c54d095a 0x50a109c21307ca 0x17844c08157021a) (w 0x125433a83c50ba2 0x12b427087171216 0x1f340b487a3009e 0xbfc3e387d700da))) (q (q (w 0x30a086c6af0caa 0x1f343c7852f06d6 0x1f6c02286610a12 0x1eac2d587d5021a) (w 0x43635785b7086e 0x173c4c089690c65 0x242c24a881105b2 0xb141f4850b0fb6)) (q (w 0x1dd425680c309c2 0x5a40d48895009e 0x1abc08687cf0bea 0x19542c787c70fae) (w 0x2a061c5ab0faa 0x2a086c523028e 0x12c43198523022e 0x13ac408411789d6))))) (q (q (q (q (w 0x269c260888a82af 0x14a42f341a98a3e 0x1f7c20b870b0e92 0x112419882250352) (w 0x1f5c4f985490c42 0x19741ae87cd0f8e 0x1f145ee896e8353 0x83c20f804e8663)) (q (w 0x32c462441f8d52 0x32c02745698fa2 0x2dea027c6a90a12 0x59447540cb8d52) (w 0x178e0ae85308b0b 0x1f322f3c4e118e1 0x17ee25684bb0a9e 0x228212cc26304b1))) (q (q (w 0x534514460989e2 0xdcc03b8caa8c27 0x18ce20985248c47 0x329a338ca250a45) (w 0x19ce3a083af0ba6 0x121a33bc0851285 0x4da364c3770a0e 0x17546288b0b0c5e)) (q (w 0x1774357880e826f 0x138465a88770f8a 0x1f6c32985a5026e 0x199c0ee86c90126) (w 0x13844cd82a0826f 0x267c3d88b0b0502 0x194c33388c50eaa 0x4dc3e846d78fb6)))) (q (q (q (w 0x1c5e4ae87da826f 0x1ec40dd89cf0539 0x267c3ed810301ba 0x1f3438b88c509fe) (w 0x1f4409b87cf000e 0x98412641378fb6 0x231416e86af0626 0x1f444ae89ab0f8a)) (q (w 0x1c5e03687cf0fb6 0x1d2c02e81d311e9 0x1f2c49189311872 0x24c1ab8371078a) (w 0x1b5c65a81dd090e 0x1c5c3e685f50d92 0x1f4409b87d306ca 0x1f6c33387c70fae))) (q (q (w 0x12ec3094137837e 0x184e09b87db0f9a 0x1c243a284f30bc9 0x1f5c3e5874b1296) (w 0x2184336856b0f8e 0x1f3425d86530fa6 0x2a2f2c7db026e 0x1614279875912ae)) (q (w 0x1f6c3eb84bb0bca 0x184c3e287cd026e 0x179625d851e8017 0x175c130889b0c19) (w 0x21942f284110b4a 0x184c3e2800b049a 0x1f6c09b86530f9a 0x6542eb85668017)))))) (q (q (q (q (q (w 0xa740dd87b1069e 0x2d8c2a882dd128a 0x1f3c27586530cce 0x150403687db026e) (w 0x1aca0cac00b0c92 0x1546329894b0cea 0x11cc43683290d25 0x1f2c2a884ad097e)) (q (w 0x6ec3d8873101da 0x55c31886450502 0xb74150829d1172 0x6541b281171352) (w 0x1f1c3eb824d03fa 0x6fc32986670ad6 0x19b409b87cf09d6 0xbfc3ed800b00da))) (q (q (w 0x6563108552826f 0x19b409b89c70f89 0x1f6c005806d0f9e 0x17742d683c08017) (w 0x19b414e82dd0d22 0x2c3d581b30ca6 0x284c405400b8fb6 0x6cc005856b0d16)) (q (w 0x1f4436784d6826f 0x27841d2862d0c82 0x17d42d585e917f2 0x1f3c00283830a9a) (w 0x10dc5ad87d086cb 0x12ac35344d78822 0x114406e8679018e 0xcfc3d880930502)))) (q (q (q (w 0xdd426b83a7068e 0x16ac2a6836506da 0x142fa86670706 0x1eac2cf800b0bd2) (w 0x1a9a063c1370f9e 0xd9631e844112ee 0x1f441b6c569083d 0x5fc1998a8a86eb)) (q (w 0x12c420987290636 0x5340f58b5b1876 0x1f2c2cf865709da 0x1f3c3e387d7018e) (w 0x1eac2cf85f506ea 0x1dd2063c00b026e 0x2c5968859085e 0xabc2d587cb0f8a))) (q (q (w 0x31c3e286ab092e 0x31e00586670bd2 0x344354880f0125 0x246c48143338bd2) (w 0x150432483b703f6 0x31f21bac5a70812 0x13a435384e30cd6 0x110c25d847b09c2)) (q (w 0x1f441b283750f9a 0x17a4158833306ae 0x1f5c1c185a71706 0x1f3c32b800b0cce) (w 0xcce06387d30a82 0x246c2eb8c470ac1 0x6ac0dc833907fe 0x80c44685a50562))))) (q (q (q (q (w 0x192400585410cce 0x4dc19981e70bea 0x2c2f480c70fa6 0x2a0c3208874818f) (w 0x1a9c31f88b083cf 0xcce00586670bd2 0x11634586ab0089 0x1f440228c710f89)) (q (w 0x1f3419984e10a12 0x4dc3d5800b00da 0x1e6c3ac40c7818e 0x1d62199c6a90aba) (w 0x176405e82630aba 0x1aa4199850b0126 0x43a049c7cf01a2 0xfc409f813d01f2))) (q (q (w 0x163425886dd14be 0x2d6c60a8c3b0dfe 0x92c11f82bf0a46 0x1f440a684ed0606) (w 0x1f3403687cf0126 0x1eac0fe87c70fae 0x19443048c708127 0x2f60a68a35057e)) (q (w 0x1f1c3eb8303047e 0x24c3d5814d03fa 0xb7446182f50f8a 0x43e0058137018e) (w 0x24c00384810f9d 0xb7446182f50f8a 0x1f440058137018e 0x1eac2ae8759021e)))) (q (q (q (w 0x31c16e82f50f8a 0x2602005c00b026e 0x13e416782bf17aa 0xb9c3e388891352) (w 0x1f6c00587d50cda 0x19a42448441009e 0x24e284866e809f 0x2f0c2be80490331)) (q (w 0x1262d8821b0682 0x1f42027c093009d 0x2f2049c04f18e2 0xf1452f82cf0486) (w 0x121c5e782f90a4e 0x24c27084f109ce 0x53433487c70fae 0x13c3e884bb0706))) (q (q (w 0x87c13686888127 0x294c18185d30432 0xafc16788a105c6 0x2f6385873f0caa) (w 0x28d40608a4b0976 0x53404987cb0e22 0x1f1c3eb804f0fa2 0x7aa027c00b0faa)) (q (w 0x1f3c00387d10976 0x1b42f5404f809e 0x1f4a049c04f0f9a 0x146437581a90c92) (w 0x12b43e787c70826 0x1f3403684b1097e 0x1f3c2cb81eb16b6 0x1fba063c7cd00da))))))) (q (q (q (q (q (q (w 0x11b43e98329057e 0x12c43ef888b11e6 0x2d6c60a8c3b095a 0x13b43e387d703d6) (w 0x5343e6806d0f9e 0x43c2cc84b2821f 0x1b43e780c70f96 0x13c3e6800b0faa)) (q (w 0x1f7c1d740c78126 0x31e06387d0821f 0x4de10c821f0af5 0x4f632a82310606) (w 0x24c3ed851706d9 0x24e02787cd018e 0x1eac50680ed12f5 0x13c3e6809308a2))) (q (q (w 0x4fe1fe8a08818f 0x2c4fd81a98f3e 0x24c22687cf08a2 0x6a2118c04f0f9a) (w 0x13c3e6809308a2 0xca42258a0a8353 0x1f2c09f8055071e 0x1f5406385990352)) (q (w 0x8c402787cd0016 0x1f5427689f2818f 0x11343e784410016 0x1f4402787cd0126) (w 0x3e4155413f818e 0x7ac61d847f0962 0x1f4c3b8814d09da 0x6c43d8801b0de6)))) (q (q (q (w 0x1f5432a87d70342 0x114432084410016 0x1f34049844d0f9e 0x1f2c06387d1009e) (w 0x234c04941a9827e 0x12b424e41a98352 0x1f3427681eb182a 0xd143f787d28463)) (q (w 0x8c461d84b10652 0x53427682bf03d6 0x6a43d5859910ba 0x31c3e8813f0f96) (w 0x24c220844d0f9e 0x1f1c3eb804f0f9a 0x1dd2027c00b0faa 0x3e435c816f0242))) (q (q (w 0x1f1c3eb885d08fe 0x1f1400587d50caa 0x11dc2fa84ed009e 0x1f7c343851e8127) (w 0x24c312861d083a 0xf8c46485cf02fe 0xd143e9853d1306 0x19543e387d70652)) (q (w 0x1f542cc85f509da 0x1a22049c4770016 0x31e25f851f0796 0x52c0a388870e4d) (w 0x4fe27685230282 0x4fc26085fb0ee9 0x166400283830126 0x1f6a049c00b0faa))))) (q (q (q (q (w 0x15240d08bdd0a52 0x166404987cb02df 0x13c3e2800b0faa 0x1c440b7409389da) (w 0x1f1400587d50f96 0x27f452f416f809e 0x147c42e814b008e 0x1f3425d8443158a)) (q (w 0x6a627687c70fae 0x13043ba815b1291 0xe0c0d48459027e 0x1f5404987ab02de) (w 0x13b402787c50016 0x4fe35587da8127 0x1f6a0b7c0a30fb5 0x52c29184f3008a))) (q (q (w 0x13cc0b787aa808b 0x52c25d8523008a 0x24c3e7806d0f9a 0x31420b7c04f0f8a) (w 0x1f6c0d4c2f518b2 0x24c3e784e109e6 0x4fa118c04f0f8a 0x1d643eb8255021a)) (q (w 0x1b43e684bb02de 0x13c3e280930f9e 0x1f14372810d8462 0x155c10e413f809e) (w 0x1f2c3ed85b70d56 0x106c27084f30f56 0x149c29180450822 0x4340a0813f0976)))) (q (q (q (w 0x24c3e7806d0f9a 0x1c42022c04f0f8a 0x1eac02787c50456 0x24e00587d50b32) (w 0x27cc3108b770661 0x1f6c049810d89fe 0x1f5432a89fb0cc6 0x19a43e787cb0016)) (q (w 0x4fe02780450fa2 0x198c3ed879d0b62 0x1f3c02787c50016 0x5be02287d10cd2) (w 0x1f6c3ce80c30b71 0x13c3e2800b0cc6 0x1143e886690f9e 0x4fa0b7c16f0fa6))) (q (q (w 0x1f6c3ce816f0b6e 0x2c33486630f9e 0x1143e8804f0f8a 0x11dc20f85f4827f) (w 0x13c3e2809302d2 0x1f4a0b7c0450fa2 0x432061c0c30b62 0x1e7406187cb13f6)) (q (w 0x1f5432a816f0fb6 0x24c02787c50016 0xe62049c0450fa2 0x41c4cf87b1018a) (w 0x2c46287550206 0x1c0433940c3809e 0x4fc02280c2818b 0x752061c0930f9e)))))) (q (q (q (q (q (w 0x1dd426386890b9a 0x195402f82670416 0x19b4357800b0faa 0x13c3e280450fa2) (w 0x24c3e7806d0f9a 0x1e4c48c400b8186 0x1f3c00587db100a 0x1143e886af0126)) (q (w 0x2d52005c04f0f8a 0x17543064045897e 0x20cc33e8780809f 0x1b661182a480bf) (w 0x30ec29282011089 0x14ac52c88d10cea 0x24e173814d0606 0x2fda061c50b131d))) (q (q (w 0x198c18982af0bfa 0x1414437410d85ea 0xf34492413f8992 0x14142858ace82df) (w 0x130425d877e83ab 0x87631788b68417 0xa9434883f91579 0x2c01c87e88457)) (q (w 0x90e38984668463 0xaae24784411535 0x11b2157c3cf1631 0xcc625686870d8e) (w 0x1984199c50d179d 0xd9626788908673 0x1fa1b6c0db1735 0x9cc646437580f6)))) (q (q (q (w 0x144025839e84e7 0xa7435d8404871f 0xa821ccc0a10cd2 0xf842ed43b78be2) (w 0xf3e3578820879b 0x19a417a849b12f1 0x14e409184dc87c3 0x10dc357813b02d2)) (q (w 0x1e04003877e8247 0x2b3c0038be88277 0xbd40b488f087e3 0x26a220ec6af0cc6) (w 0x5a429b84e111ba 0x116421b86af01be 0x17da06fc123083a 0x17642d5860f07c2))) (q (q (w 0xe640f88261053e 0x48e1d884370d5e 0x7c641b80071055 0x14541ed89590219) (w 0x1abc0b4818f112a 0x48c1da83b1086e 0x111455e40df81be 0x5f4231846702de)) (q (w 0x19b449a8921040e 0xbd45148822821b 0x12f418a830d0282 0x208a091c2610efa) (w 0x19a440b418f969a 0x21e454a83b7000a 0x273214fc1230142 0x208c16b800b040a))))) (q (q (q (q (w 0x1df412681230d56 0x19a410282a08247 0x9e416b800a861b 0x2b2186c30d0efa) (w 0x142218a95121a 0x1aac411830d102e 0x2b63be8123053e 0x31c08d812f0285)) (q (w 0x13cc4d486750a46 0x194c48582070cda 0x208c3f981238976 0x2b40ad878b0d56) (w 0x1df2056c3cf1032 0x374081429f9682 0xc5616b877c861b 0x2054081889901d2))) (q (q (w 0x56c14f4399815a 0x1e4427088b2853f 0x1df414f882305ea 0xe640b2876102b6) (w 0xa9214fc3cf1032 0x56c18a439989e6 0xed65828bdc862b 0xc541f0cb3b0015)) (q (w 0xf8440a4315902a 0x9cc18388fc883f 0x206c29e8aa5114a 0x18d43348bfd102e) (w 0xa8430286030c52 0xb0c16a823d04c2 0xa1440f87f30616 0x1aac411866d0f66)))) (q (q (q (w 0x195454a841f0f16 0x2b414f8315103a 0x1e2c3558823040a 0xf3c05683151032) (w 0x816102830a883f 0x206405683151046 0x107c13f82bd079e 0x107c13f82bd056e)) (q (w 0xc2a15ec0ad062a 0xb7454f441f84ce 0x28c411866d083e 0x207432a8315057a) (w 0xf3c40c80ad053e 0x45c063811a8147 0x130433682d9058a 0x45e5e981bc815b))) (q (q (w 0x46e18f80331736 0x220c1c7889f06a9 0x19a415189cb0236 0x64408f429f84f2) (w 0xdcc21184a6823f 0xa8c4e5811b053e 0x40a08dc2790cd2 0x6460a08a0501ce)) (q (w 0x1384629888311b5 0x46c25d81910a46 0x10140cb8c11023e 0x19a42c289cb0536) (w 0x1dfa14fc68b04f2 0x222c081815b1676 0x64429184bb0982 0x2c14f8c230b0a)))))))) (q (q (q (q (q (q (q (w 0x9ac403429f8d16 0xf3c14f80a2857b 0x1459d8826853f 0x3bc5ce431586b2) (w 0xa6c0028637104e 0xc5401c81970ae2 0x209c2dd8004862b 0x16dc47282ef06ea)) (q (w 0x16dc19a42ef862a 0x45e08b8032862b 0x227c2118355071d 0x45c1b98883094e) (w 0x65c08f8c11062a 0x2a641d589cb080a 0x9e417788330cd2 0x28c1e7868b053e))) (q (q (w 0x2774423429f8016 0x65c1c2835e85df 0x20f4002803a866b 0x9e415183ab03ae) (w 0x220a0ebc29d066a 0x45c25d8191127e 0x9e4608811b0b0a 0xc5408f819705e6)) (q (w 0xec614411b8142 0x2e42b9411f9062 0xe41af41918afe 0x64619a81910e46) (w 0x20f4334811b0535 0x75c08f8191000a 0x27741e780a305de 0x1ba051c00b053e)))) (q (q (q (w 0x324198406f897e 0x46e0be8a1f0f92 0x287a08fc2cf0e01 0x420c8c17d0662) (w 0x4a20ebc4d30996 0x32cc196429f894a 0x7942e3853285df 0x113c1c443158eee)) (q (w 0xcc625d8a22865b 0xcd63d9832f0f69 0xc921acc421160d 0x4643d6435f8022) (w 0x1f94168878086eb 0xd7e00a835e870b 0x14bc29b815d09b9 0x3821c4c3bb0762))) (q (q (w 0x19641d440e189a2 0xea62218be0871f 0xfa09cc3470271 0xd2c23543bb8a06) (w 0x108625d887c883f 0x1a74307866b123d 0x114607488e6885f 0x2a5223fc9510015)) (q (w 0x952240c58f092e 0x4843da449d8d56 0x129626087730976 0x12ce56b82f518b1) (w 0x1cdc25fc2810971 0x1d5a259c7a50966 0x6a42708c07093a 0x127625987b302b6))))) (q (q (q (q (w 0x22a2259c6b50f69 0x2f7425c8b0513ee 0x1384259844d0cc6 0x1dcc0a387730352) (w 0x1434287803e8967 0x6a624e84b30352 0x6a43db84a516f1 0x265c1408126893b)) (q (w 0x49e0ad84b901fe 0x1430f84810192 0x6a424e87730f6e 0xd7436d86a68967) (w 0x223c28f839109c2 0xbc3ab84730836 0x1ecc240873716c2 0x191414080550096))) (q (q (w 0x3fc093863f0c62 0x56c07484b917ba 0x1edc25282f50cc6 0x1ed40d4849d0ee6) (w 0xdf2017c7c30966 0x49e29b85390a16 0xdf401f85050a65 0x5a41078127084e)) (q (w 0x1f0c01787b90d5a 0x10cc5e7803e824f 0x19840b4892d1322 0x1ed400387b70a12) (w 0xbc3dc86ad024e 0x1c3da402f8f86 0x1ed40908b3e824f 0x23a20d4c0df0f72)))) (q (q (q (w 0x52c3b9875701d2 0x6a42918141028e 0x37c3dc84f30f6a 0x50c45041a9805e) (w 0x81c175812f03a6 0xa94291851f018e 0x19d425d866d1216 0x6a4097c65309e6)) (q (w 0x37c3dc87bf0f5e 0xdac5ed40df805e 0x6a64b883588287 0x1eda1acc4f3005d) (w 0x242a1bec7b5000a 0x12ec0298481957e 0x24a24ec4ef09ca 0x12da049c65309e6))) (q (q (w 0x16ac2c544a5868a 0x3ce079800a8967 0x262225bc0070f6d 0x3144149848700a2) (w 0x130627486328527 0x2a073c0e70015 0x12c4291427d84fa 0x138e0a3877e89af)) (q (w 0xf22124c5a90491 0x2a1e4c92d0d5a 0xa5c0054185830a 0xa6e14d800a852f) (w 0x2a14ac2950015 0xa4400540ef81de 0x3de14280f68523 0x2a06dc0db0015)))))) (q (q (q (q (q (w 0xa1432740eb81d6 0x14ae326800a89d3 0x2a29cc64b0015 0x9e4005418b8316) (w 0x6360c6800a84f3 0x6620c9c1930015 0xa140ce4199850a 0x67e142819e833b)) (q (w 0x2a2a6c8e10015 0x277400545519256 0xae015800a8aa7 0x2a2abc8bf0015) (w 0x22dc00545679372 0x15c6429800a8ad3 0x2a2b9c9b70015 0x2a64005458592be))) (q (q (w 0x169e434800a8b17 0x2a2dcc9650015 0x2dd400545e5976e 0x17c65dc800a8bd7) (w 0x2a18fc31f0015 0x200c00545f595fa 0xf0e1e1800a8bef 0x2a2a3c5470015)) (q (w 0x302c00545fb91ca 0x180e5a1800a8bfb 0x2a304cb5d0015 0xa145a540f581ea) (w 0x18964e5800a8c27 0x2a23cc4790015 0x21c400543d387a6 0x18ce5bf800a8c5b)))) (q (q (q (w 0x2a290c5210015 0x2e4005407f80fe 0x18f644b800a8173 0x2a325c9a10015) (w 0x2614005464d9822 0x19be4a6800a8c9f 0x2a0b8c1710015 0x65c00541098212)) (q (w 0xe601c800a832f 0x2a024c2850091 0xd4400543ab8756 0x1a4e4c3800a86a3) (w 0x2a10ec21d0015 0xcc4005436d86da 0xa1614284a48663 0xe42005c2490015))) (q (q (w 0x4d2124c1d3036a 0xb5c3c041358266 0xbd43568310894b 0xf3c41943118a16) (w 0x1134324841e8d3b 0x9b630a826c883f 0x28f208fc2bf023d 0x31cc0194615889a)) (q (w 0x1a9e31c844d15ae 0x203235ac66d1935 0x159a35dc44d0cd2 0x4411b832105ae) (w 0x134431c86bb002a 0x8de35384c9099e 0x1fa231cc9f31029 0x87462846a78012))))) (q (q (q (q (w 0x180e0b386028d77 0x21ba363c2790ef5 0x1b3e284892d07ae 0x1b5e1978a8b0b95) (w 0xd042ea85b10abd 0x39406c83b28db7 0x14e407785688dbb 0x1bae29c85688dcb)) (q (w 0xbfc37580e70709 0x39c0ac81028dd7 0x154c607883c8de7 0xf3c4198825097a) (w 0x1e0437286eb0fca 0x1f940b2810301ce 0x106424047118dd6 0x54427784e50a4e))) (q (q (w 0x20e43c0805f097a 0x22c441e88330ff6 0x151413c81970a42 0x1bac3f283cf104a) (w 0x17e38887650dca 0x1aac17a8663076d 0x2e7220cc7e502a3 0x1e7c3fe448181d2)) (q (w 0xf5c26d44bd978a 0xf5c211835e8a43 0x2f1422784bd07af 0x1b942d882848dcb) (w 0xf641ff835e850b 0x19242da88730746 0x1e7c2278641068a 0xa1614284bd178a)))) (q (q (q (w 0x12f414283d70bc9 0xdba142cbc5089e 0x504594435f884a 0xe74034832286df) (w 0x2814293439d874e 0xf6616b878287af 0x1044256848107ae 0xe7421d843711e6)) (q (w 0x2f1432482c10b62 0xa161a282850aae 0xb062eb81930ac5 0x2c4a1a2c63515a9) (w 0x1b43f843d78d56 0x1a7a036c2dd0142 0x1941af42298452 0x2b627580ac80cb))) (q (q (w 0x2e4a1afc43708d1 0x24c3e144258d52 0x113e135830a8877 0x135a234c2cb0f59) (w 0x89c24a448189ca 0x2af435e8aeb11a2 0x174c4a5873d0e7e 0x1e9a25ec6530d0e)) (q (w 0x25c3d644d782b6 0xb5c3b980e90596 0x2abc24f8af2812f 0x25e04b83e08bcb) (w 0x24a31ac0930f59 0xeea372c7af0f7e 0x315c29989910866 0xdf41ddc6af02d2))))))) (q (q (q (q (q (q (w 0x25c06f856b152a 0x4ba375cc750f5a 0x25c3da87af0f7e 0xaa410384bc8e23) (w 0xa9425d890b018e 0x1c443dc42a98cda 0x1eb2375c6eb097b 0x1ed4375802f18e2)) (q (w 0x10cc2974711812e 0x14fc01f452f8a12 0x1aa429786610666 0x1ee437587c30667) (w 0x1c443dc84b70e22 0xfa297c0970f6a 0x17a406886a9101e 0x1c3db84a90b4a))) (q (q (w 0x1eb2375c0970f6a 0x1edc1dd871198ea 0x12f404b87b5000e 0x25c63887b4897b) (w 0x1bac3d687b90e2f 0x1ef425e87c3005e 0xb2c01c44bd8a5e 0x12f41ac87ad0a5f)) (q (w 0x6bc48281fa86b3 0x175401f86650a82 0x15042c183770bae 0x314c54441af8cca) (w 0x13840d7855f0ac2 0x19942a08c89097a 0x18bc1b384bc835f 0x17fc29941af835e)))) (q (q (q (w 0xb5c3b9815d0a62 0xd643dc84bd09c2 0x3fa0d7c039035e 0x16940d7406180c2) (w 0x17841758888835f 0xd660d787bd05d7 0xd9e19584170719 0xeec299815d06e9)) (q (w 0x12ba1ddc4bd09c2 0x47400e86bf153a 0x2f540608393088e 0xe1c55e832b082e) (w 0x12744858361040e 0x165c27284ef0976 0xd845da411d8cda 0x27f402984470726))) (q (q (w 0x1c4c2e9846708c2 0xe4224ec5971216 0xfcc1f6857b0082 0x130c24982771302) (w 0x1bec3a086ef093a 0xafc167811f0dee 0x1abc3d685970cb2 0xd6408e87b90776)) (q (w 0x25c3da87af0f7e 0x6bc3de84bd0a8a 0x138421b85e28083 0x131c3b984bb0f72) (w 0x1ecc25e80970f6a 0x8f45c8411d8082 0x177421c860d0eae 0xb9c3dc8889086e))))) (q (q (q (q (w 0x37c3d684e109e6 0x17342d880df06ea 0x1ecc25e811d1216 0x86413640418082) (w 0xbe208ec65914aa 0xb41d183a707aa 0x114c320862f0aca 0xc921a4c5b10692)) (q (w 0x138422a83491106 0x12f42708c51097a 0x2f60a680bc8693 0x12ec3d787bf09ce) (w 0x25c3da802f0f5a 0xd8400e84ae86b3 0xb441c98467088e 0xcac47f841706ce))) (q (q (w 0xb2c1ac83678976 0x6bc3de84bd0b2e 0x1ecc020802f0f5a 0x13c404b87b50692) (w 0xccc3dc41af897a 0x10602087c3035e 0x1edc25e80070b91 0x10604b87b50082)) (q (w 0x9ec3de8a950b5d 0x17342a287bf0446 0x1114194832b0456 0xb144b384670c42) (w 0xbc329866d05b2 0x1efc49a81190f5a 0x10425685450f5e 0x1ecc3b982d70a72)))) (q (q (q (w 0xdd208cc0970f6a 0x46608c80c91746 0x2d6428382cb0d75 0x132c01f85071756) (w 0x6be08c804109a6 0x1eda093c097024d 0xe1a0d7c127035e 0x11542474223807a)) (q (w 0x2d64081422b8cd2 0x1c3db85071756 0xfc0d787ad02c6 0x1ed408c84d30996) (w 0xba08cc041012e 0x1ebc3df81af825e 0x4643dc80970f6a 0xd2601c833388d2))) (q (q (w 0x136401a83db053d 0x139c27880bc853f 0x1ebc3df8367017b 0x25c38b84ad0f6a) (w 0x1041a487bd152a 0x4643dc87b30666 0xccc0d787ac8667 0x25c3da87af0f7e)) (q (w 0xe1a08cc1190f72 0x24a414b41af83ee 0x15c416081930652 0xb2c29c82790b62) (w 0x1f0c08c8041095a 0xa5e04b87b50dca 0x46414b80df0f59 0xa5c09387b8852f)))))) (q (q (q (q (q (w 0x134c265803e824f 0xb0614b87b90082 0x142426e80490d8d 0x19a414981dd1312) (w 0xcec0048041012e 0x49c3db82970f72 0x123416040098232 0x1ee409387b70012)) (q (w 0xfa004c119052e 0x10626984cb091a 0x1eb41738cb30d69 0xf142b7867501be) (w 0x14c42708503007e 0x14f45c687af072e 0x1ef432c80090f76 0x2f4c1de87c312e6))) (q (q (w 0x2d644cb81010e6e 0x1c42020c04102ba 0x121c3e184e101be 0x1060208373110a) (w 0x37c3d681e70875 0x1043dc87af0f7e 0x1efc06f86348093 0x46602087b90f5e)) (q (w 0x12ec36180bd18e1 0x1ef43dd87af0f7e 0x1ee400480490ade 0x1eb404b87b50082) (w 0x24ea020c119005e 0x6043718707181a 0x119c2e582cf0046 0x28dc25d82cb10c2)))) (q (q (q (w 0x1a2c01787ad085a 0x1eec19a87af0f7e 0x1ed402087b30012 0xa3458b402f812e) (w 0x28dc23383af0046 0x10b42e785d10b96 0x1efc25d890b1296 0x243dd83350f5e)) (q (w 0x1f0c04b87b50f66 0x1ed2017c041005e 0x243dd809710c2 0x466004842c8093) (w 0xfe4c88993007d 0x8c23284410d8d 0x1a341d786ed0c0e 0x1954464890f0596))) (q (q (w 0x1ebc3df856b0a7a 0x25c19a87b30f6a 0x10408c80090f76 0xda449841278092) (w 0x1c7c3038001003e 0x11141d787090dda 0x24c200fc62116ce 0x193a149c39307d6)) (q (w 0x1efc00f829300aa 0x1ecc23b87b50f5e 0x243dd8097066a 0x49c024802f0f72) (w 0x1ee200fc0410232 0x1564064802f119e 0x25c3da80090f76 0x7c02a80410f66))))) (q (q (q (q (w 0x1bb41678180824f 0x1a340938293075e 0xcd43d787bf0046 0x1eec00f85590092) (w 0x25c3da81190012 0x1ed436b80410f66 0x243dd80970f66 0x7e16580410232)) (q (w 0x58c3578995007d 0x7c3d6802f0f72 0x25c3da84b7003f 0x37c0f587ac8047) (w 0x1ee425d837d085a 0x2400f87b70046 0xdd400fc0970f6a 0xb5c304402381be))) (q (q (w 0x8c3d9802f898e 0x25c3da80090f76 0x117a004c01f0ee6 0x62c148401f8b46) (w 0x1ca447a84828047 0x177c27d83fa807f 0xde4097404183a6 0x25e05c80088093)) (q (w 0x204a05cc4ad085d 0x10c25740df8b26 0x761c9838d003a 0x20f2021c29f0259) (w 0xde409141198832 0x49c1f08824824f 0x58e34e82ff0232 0x17aa0c0c37316c9)))) (q (q (q (w 0x74e07785670a56 0x5a4619849f09b5 0x3bc08181050242 0x74c1e1856707b6) (w 0x3ac08241d382c6 0xa7e0f18008852f 0x1f214bc02b052d 0x26a4270879b1126)) (q (w 0xb7408386af02d2 0x5a41c186af061e 0x17f420e874d0146 0x17f43cb42c182d2) (w 0x2302187c2970582 0x17c431e84550d16 0xa5c160879701b6 0x182440c433382c6))) (q (q (w 0x20fc148819b1736 0x7cc19c81128337 0x14e419988470336 0x232c1fb84c7052a) (w 0x17c441382ff061e 0xb043cb80db04fa 0x44e14b816303a6 0xb641138bd50189)) (q (w 0x182424a89a9058a 0xd52062c66d098e 0x50e0a183a50b62 0x1004062881900d2) (w 0x122c253844107d2 0x209c421800d06f2 0x1a2c243889f09c2 0xeaa062c3f70cd2))))))))) (q (q (q (q (q (q (q (q (w 0x211a062c0c500a2 0x58c08980c50aa6 0x2c41f40c583a6 0x168c2ce88410012) (w 0x1a4c41f400b8b2e 0x99c004419b8a72 0x89e0ba897483e7 0x154214bc18d0011)) (q (w 0x39c3c182270336 0x12c41f80ff0192 0x206400583ab032e 0x3142c5882717be) (w 0x2e0b181d30226 0x3163fc89bd1361 0x44c00581690ea9 0x30843c6400b82c6))) (q (q (w 0xa52089c8230ede 0x9f41e9884f0a72 0x2a5c3a688311046 0x65c06d8032832f) (w 0xbd416e802b0c9a 0xeaa015c2790b16 0x45a015c02b0096 0x1a41d5858b05e6)) (q (w 0x2c0b1802b00e6 0x45e1c180a28057 0xe1a0cbc55318a9 0x51c433419b8826) (w 0x82c36c888a83a7 0x89e00580e701de 0x74c5b684131579 0xf2c1038463088a)))) (q (q (q (w 0x148c1bc89350b7a 0x74e06484e10a3e 0x89a103c2f50b15 0x3bc105811703a6) (w 0xaaa0e9c00b01ce 0x58c064866906a2 0x303c44e42278016 0x30843b18165059a)) (q (w 0x3bc105888b102a 0x2c0e9822701ce 0x2a5c41841d3822e 0x89e2c582f505ba) (w 0xf0c226854d0bc9 0xaae28b82270a56 0x5040b28af50a4d 0x64c10889328583))) (q (q (w 0x1aac1308291085e 0x149c27084110566 0x198416681410a46 0x44a0c9c2ab0976) (w 0x48c41141138246 0x56c0b281128567 0x74c155819301fe 0x58c1bc802b022e)) (q (w 0x30743c2402b8016 0x63c3be4113909e 0x64e607877c831f 0x1fc0c588a71601) (w 0xdb403d85b7118e 0x74e103816280ff 0x1cec3a184210ebd 0x8e0758022840f))))) (q (q (q (q (w 0x15dc16282d91301 0x213c42484450656 0x118c2338b2f0f0a 0x1a9440342ab8c12) (w 0xb6439585cf0bc2 0x20ac160890b058a 0xaac418877f1052 0xaae1058a5106f2)) (q (w 0x13f401e892f0931 0x118c233866d0d86 0x208c40d881d0e76 0x32406d82ab1132) (w 0x6840cb8a510522 0x231c0ed85ad0b66 0x58c03f802304ce 0xac2fd820b03a6))) (q (q (w 0x64c41140238016 0x89c30481128327 0x634089c20b0326 0x58c2fd807f0046) (w 0x8e005802b03a6 0x303c0c9c7050ef9 0x163c0f1818d140e 0x99c0e9820b0046)) (q (w 0xac2fd816300fe 0x268a011c54d0016 0x20c44118a071406 0x161410341979452) (w 0x1fc0a080fd032e 0x1c403380550bf6 0x1fc089419780ea 0x1fe06d85850bf6)))) (q (q (q (w 0x44e3a681230e85 0xf342ed83e50259 0x8ec29384110c1a 0xc2c0c281d903f6) (w 0x161403f864b0222 0xde408980db0be2 0x1c403385fb04ce 0x58c0158023032e)) (q (w 0x205203fc00b03a6 0x61405041138566 0x1fc502864b0616 0x8c0cb807504ce) (w 0x58c005802b03a6 0x56c10288308047 0x99c011820b0976 0x74c005802b0bf6))) (q (q (w 0x8e0b2808e8017 0x9e413a821d091d 0x12015c00d0026 0x1fe39c87430b3e) (w 0x1f2047c4ed104d 0x9e459e8a3f030a 0x414148802d0c7a 0xb608b810302ca)) (q (w 0x20c20b1c5990009 0xde417f8553015a 0x3bc413882d1116 0x2b600583cf005a) (w 0x231a0cbc70f0009 0x15b454a8067031a 0x2c39d80050b1e 0x15ac01680db01d6)))))) (q (q (q (q (q (w 0x142cb80ad022e 0x1e0a056c00b015a 0x39c064861f12ce 0x2c0038443005a) (w 0x19e03380088017 0xc7c41582791385 0x2b401680ef0016 0x134c2198c568017)) (q (w 0xcc33083b4805b 0x45e2eb860e815b 0x284179830511b2 0xd4c08387a9053a) (w 0x229c61e843f08d6 0x2c145b28ba1113e 0x5a401180ad0912 0x19a463c8033020e))) (q (q (w 0x18c413a8b648047 0xcc37380230c52 0x301c3a9402398f2 0x6360ef8008815b) (w 0x18420e9cbd307a1 0x17a40d582f107fe 0x7662d286ab0562 0x1aac32f849b0d3d)) (q (w 0x8520efc2f50bd2 0xfe435941e384c2 0x81e03a8b20840b 0x504075807101fd) (w 0x89c2fe8910844f 0x5c610381710282 0x3bc3c189bb0275 0x12c02880ff01ce)))) (q (q (q (w 0x5143128633037a 0x198c0a0814d02e2 0x5260a6814880a3 0x4ea0b8c0e70205) (w 0x51400c4207828a 0x3c4113c0eb01b6 0x9e402889c302e2 0xeac10341718282)) (q (w 0x3c407782271316 0x1c3b142078282 0x73c40042278eca 0xa8c29c864b12d6) (w 0x39c13c85690536 0x81c07380f0839f 0x210426f883281e3 0x1dc33386691032))) (q (q (w 0x211c07380ff039e 0x5140a681490f06 0x5c40a082ff01e2 0x173c0b783e281e3) (w 0x5263548bba828b 0x2b420b8c0330e9d 0x2f8a0e7ca870902 0x16dc00442078cd2)) (q (w 0x75628481d48477 0xf5a133c15916c1 0x57c12a42ab85ee 0xace32d881084ab) (w 0x9ea0abc65b02ad 0x16fc436427b8b7a 0x47610f811c8583 0x42a162c4bb07dd))))) (q (q (q (q (w 0x1674149410b8502 0x1061b180408527 0x13d2048c65d0121 0x96c00442d9875a) (w 0x97612e800884b7 0x220c3c1870011 0x93c0044185830a 0x9961328008849f)) (q (w 0x22179c5b30011 0x16d400442f78b52 0xc3e2d68008860b 0x22134c2690011) (w 0x94c00441cd839a 0x946128800884a7 0x2203ac0750011 0x1ec004407980f2))) (q (q (w 0x1c6038800880f7 0x22031c0630011 0x62c004406b80d6 0x6b60d680088317) (w 0x220d9c1b30011 0x74400441898312 0x6c60d8800883a3 0x220edc1db0011)) (q (w 0x6fc0de400983c2 0x6660df8198837b 0x1f20cec1bf0339 0x230c036407d837e) (w 0x6fe485874c80db 0x15920f0c4b1145d 0x66218fc539052e 0x8462b2855f0422)))) (q (q (q (w 0x22195c1b30b11 0xb2c3a3433383e6 0xd2603d83a2866b 0x1e611d80791509) (w 0x1cec1a4c23b0691 0x1b421aac3230642 0x1f8a1acc6530bc2 0xd8e3f487e1050a)) (q (w 0x15921b3c1b10e8d 0xa7a1b4c2f30c92 0x28418540fd81fa 0xcd41bac15b06db) (w 0x1d7c0c48c9d0032 0x1e414f84110f2e 0xc7c03d83a10eda 0x16442cb87390e76))) (q (q (w 0xc8c19383210b1e 0x26943a740798e86 0xc841a480330e76 0xdf60d083230e72) (w 0x6241be81b30ea1 0xe5e16b80188727 0xc7c165874706ea 0xe4c0d9875106fa)) (q (w 0xc840e881cd064e 0x74632f8b26839b 0xa142ab819d0691 0x1d1c0f98078833b) (w 0x1d3c00285990596 0xc8c0ce87430066 0x1d3a1bec321064a 0xe4e019829702c6))))))) (q (q (q (q (q (q (w 0x1d3c33085e70909 0x1ce42c883a3800a 0xdf400587470726 0xc94190819d0e86) (w 0xc9c19181d10ea2 0xc8c19283a2833b 0x166418f873886fb 0x1d1c1be858f0b22)) (q (w 0x7443a883210016 0x8a21bec3270646 0x18ac2eb86010bf2 0x158c0ff83a10e8e) (w 0x1ce403d82cb0aca 0xc842c785910b32 0xc9c19181d10ea2 0x5c20cec37d033a))) (q (q (w 0x6760ce81d1800a 0x7fe16581510e8d 0xc840ce87430aae 0xbd41db419d864a) (w 0x1d1c0f5874e8453 0x7fc23f800b0ace 0x7ae3cb83250642 0x72c3af805d0041)) (q (w 0xb74185823d04d6 0x228437f88d10e36 0x5140be8aa506b2 0x13f439a83170a7a) (w 0x8633686550b32 0xcc39d86e10e9d 0x56c0108739050a 0xb5416582c30e8e)))) (q (q (q (w 0x11642cc82d70032 0x452010c1ff0e9a 0x56c1858129056a 0x23416b801901d2) (w 0x1d1c0f9800900ea 0x6242ea83bf0596 0xbcc1b4855f039a 0x23619383210c92)) (q (w 0x11cc3a784ad0151 0x4a619086290cca 0x22e4347894f0e9d 0xc9c09485830bba) (w 0x4a63368323064a 0x1ce42ee84b502e1 0xb0c17741cd8ea2 0x7cc30685cd1272))) (q (q (w 0xd640e682710d62 0x4a43a8853d09fa 0x19b4610801901d2 0xc5c0f5874d0ca6) (w 0x23439c859d0e6a 0xee428b83b3087e 0x7363af841b0706 0x1d3429489090e9d)) (q (w 0xe0c28b875103d6 0x2140cf829e83ff 0x5640948411016a 0x194c16b801901d2) (w 0x7343a6826900ea 0x2340ff830f03d6 0x112c1cb408d8a2e 0x2340e6c7970253))))) (q (q (q (q (w 0xc8419183490e76 0x1ce4142873a811b 0x1d420f5c59f0b46 0x192410885a50042) (w 0x73404683270642 0xc8409441cd8642 0x4a401087968253 0x10440544021811a)) (q (w 0x16ac0ce839d0e9a 0x2a6190854f095a 0x7fe3a682f1056d 0x287c2e7894b0581) (w 0x1a1c0ca8c5c84e3 0x22e416c82710d66 0x2a439d81ff02ae 0x640ad80210ea2))) (q (q (w 0x1e5c16182d705aa 0x7ac39a83170252 0x1ce40be833502e2 0x11c200cc08d039a) (w 0x64077852b064a 0xbcc18f40198642 0x1d0c30483548043 0xc9c01087390032)) (q (w 0xcc1f8408d8642 0x1d0c04684bb0f2e 0xee41df83b30032 0x151403f8170811b) (w 0x7203fc08d0032 0x2fc16880d516be 0x1d2c5b6891d02fe 0x218425d832f0b96)))) (q (q (q (w 0x173415881be803b 0x163c2cc855f0ea2 0x1d3c3cb80050976 0x1ce429c803307e2) (w 0xefc1dc808d00fe 0xc9c19083230766 0x1d3203fc0190e86 0x168c39d812f033a)) (q (w 0x643a18735062e 0x23600c874303a2 0x2343cb800702e1 0x2db2046c0190e86) (w 0x2a625d85cb051a 0x1e43a886670655 0x163c165874703e6 0xc9c019874f000a))) (q (q (w 0xc8c03f80190e86 0x8043624019811a 0x275a03cc1cb038e 0xd74048407f82c2) (w 0x1c44be8018811b 0x35603d818c817f 0x2482094c1b10031 0x5f4552845b08ba)) (q (w 0x97412981fa82c3 0x5fe0d888a282e3 0xe9209cc00d0271 0x16520cac07b0476) (w 0x44400c419d80e2 0x6fe0dc81bb03f6 0xa8c16e86430d01 0x73633381b3053a)))))) (q (q (q (q (q (w 0x74608380670031 0xc6c000805b0b89 0x36400c40018de2 0x40c4cf875503d7) (w 0x19c01141ff82b6 0x9c60d8829c84a7 0x11345b28ba10e49 0x28840f542b78cd2)) (q (w 0x620f5c1070206 0x2c8c62542d981ba 0x17d4084879685df 0x239c1968c4a8213) (w 0x4aa079c52b01e6 0x1f9a178c2cb1196 0x6f218bc2cb03be 0xa044be88b105f6))) (q (q (w 0x1ec034801917a6 0x121a18fc10500e6 0xdc432286410532 0xa0a14cc66110ea) (w 0x143c62841118222 0x20cc22683391896 0x232c35b4283904e 0x14ac33082cb062e)) (q (w 0xa0c074844d174a 0x6f2141c8271066 0x18bc31643179106 0x5aa190c56b10ea) (w 0xc8e082810300ea 0x3ba193c07111f1 0xbfc3c1832305ae 0x8d41ef80ae8647)))) (q (q (q (w 0x8ec1348009074e 0x2be0b584310762 0xe7a195c1b117b9 0x312c19f866f0a42) (w 0xcd630a844d1646 0x2abc1b8854308ad 0x229c07a828504fa 0x169c19a83730a8e)) (q (w 0x3d622686610a56 0x185419f839505dd 0x9f40c0810884fb 0x256a07ac66101ea) (w 0x28840114109869e 0x11b20c0c44d001a 0x1134129427d8dd2 0x15f40cc4253801a))) (q (q (w 0x6c434b81048333 0x5c2177c23b0666 0x5c6471800904fe 0xcd61a085b117c9) (w 0xa421a0c4070c2d 0x241a0c5c0eb0316 0x6cc05f4349889a 0xa8411981bc86ab)) (q (w 0x22119c28112fa 0x8be14e82a3045e 0x9fc14e81ad03f5 0xa7a143c2871186) (w 0x13fc046435984ba 0x23ec02983af0dea 0x10442187ff06ba 0x206403d82ee811b))))) (q (q (q (q (w 0x1f9c0028827011a 0xc3400c408d92ba 0x4c41fb801b17be 0x32cc13982c305ae) (w 0x20fc29e898302fa 0x19b44218819050a 0x23432b8005104e 0x4c64ae87e70016)) (q (w 0x23ec39484ff0635 0x104098835d00a6 0x9ce42187ff0cae 0x72c0d28bfb1141) (w 0x16c16181c70722 0x210c383872f02f6 0x23ec02982730ffe 0x234020813106ba))) (q (q (w 0x2364ae87e70016 0xa1441384431101 0x15ac2dd85971032 0xa5c2fb408d811a) (w 0x2c4ae87e68263 0xb541fa86b28397 0xacc43b81cb08fa 0x195c04684ff0cea)) (q (w 0x1bfc0a987968397 0x93415081fd0502 0x6ec0e580fb01f2 0x19d43f382dd0b02) (w 0x13fc4e389ab0566 0x199c33688430ffe 0x23632b808d1082 0x167c40c81b31159)))) (q (q (q (w 0x1441f85bb0b3a 0xf8414a88270a72 0x3e6046884704f2 0x1e0a07dc07501fd) (w 0x3bc073882712c2 0x2207cc0f90192 0x22920a9c1b3061e 0xb2c07c41cb8b3e)) (q (w 0x77c42340f98fce 0xa1440c4273811a 0x195c39589c5107e 0x304a14ac005104e) (w 0x18fc0d082950bba 0x198c17a84b917ba 0x21042cc808d108e 0x21641ec427384e6))) (q (q (w 0x23442386ab03e6 0xf02139c2730016 0xa5618785e90366 0x3e2177c91b0735) (w 0x8bc0c640f984e6 0x21dc2d78912831b 0x14f44c0869110d6 0x2102139c66d0cb2)) (q (w 0xda642387e703be 0xcca114c6610451 0x1ae035823b0362 0xaac34f85e90379) (w 0xbd414e84b90c7e 0x19c1aa429d8cc2 0xd04629415382a6 0x1c405f801912e6)))))))) (q (q (q (q (q (q (w 0x5c00c40bf80ce 0x1aea008c011002a 0x109c1c4401586a2 0x2f0c19d8018802f) (w 0xd0c19c84dc8557 0x65403d88a71732 0x5741de84370476 0x2de10680b68667)) (q (w 0x42106c5e90bda 0x2f6219dc3c90672 0x109c2f78611022e 0x83c09f8010822f) (w 0x141429a413f82d2 0x132400843418992 0x2f341078533084e 0x6740e8434382d2))) (q (q (w 0x420cec169061a 0x5a44c88995005a 0x19c0388018805b 0x8bc0c3812880e3) (w 0x7461408070830f 0x4a2117c0db0ad1 0x8bc2b4863301d6 0x6c403181da8253)) (q (w 0xdf60d883aa80c7 0x2aa1c4c07516a1 0x237c3f14393810a 0xe5e07c8832872b) (w 0x1e121cdcbb30d41 0x15c404b81850c96 0xe741978330873b 0xde405e881c873b)))) (q (q (q (w 0x194429182d1073a 0x1423a82cb0976 0x14e409440bd829a 0x2f42b682cb073b) (w 0x119c0648042817b 0x10e25d8329006a 0x192c3b8820b0ce1 0x4a40c281a10c5e)) (q (w 0x15c407883ab1052 0x20ac1658661073a 0x2dbc50d4129817a 0xb1c4ce84c1027a) (w 0x20b40a6859706ba 0x1b2c414413d8fee 0xe86331839d04f2 0x20ac0948825027a))) (q (q (w 0x85205ec0bd102a 0x175c0c48563006a 0x249a01ac2f304ba 0xd414341298826) (w 0x1fac2cb80a90fd2 0xd605e87e30fc2 0x14e4098857303e9 0xf4c3f482f3052e)) (q (w 0x2f43f087e3006a 0x6143498094806b 0x7041ce8571107e 0xd601a88271032) (w 0x4204ac1ef05d9 0xce400b815d0516 0xdfa05ec5090d52 0x121c00b864512fe))))) (q (q (q (q (w 0x19e41f8413198a2 0x4f635484250d42 0xb444f686090f09 0x52425683db0042) (w 0x274400886410866 0x1aa419c80bd002e 0x8601a85090596 0x232409d81750c95)) (q (w 0x17c41a832f0d26 0x7c440b80070b2e 0xd400382cb0042 0x142435481308043) (w 0x2f437c41318cc2 0xe8205ec021006a 0x20ac05e88250596 0x35a010c021102a))) (q (q (w 0x8601080350262 0xd600c807111dd 0x2cbc2098a710a3d 0x4c63558228817b) (w 0xb5c053413b8042 0x1435581f310b2 0x4ec01082ff0832 0x30ec22480268293)) (q (w 0x51c52586390122 0x20b442c877f011e 0x165c1ae88270fee 0x20940f986ab102a) (w 0x4ec01081491056 0x96c1278404804f 0x5a433182f50626 0x2c01080270d5a)))) (q (q (q (w 0x2bc17c40218042 0x6240c38a0f01b2 0xce411d825d01fa 0x1984083831f050e) (w 0x14da013c02100f6 0x10dc3548b7b0666 0x9e01080270a12 0x942a589fd16a9)) (q (w 0x11c1d4861f10ba 0x12ec22187ed0706 0xe543f287e70b22 0x8416587eb01ae) (w 0xb2c3f14025804e 0x6141ac4025804a 0x198400a89ba804f 0x9c14340158a12))) (q (q (w 0x8411d802500f6 0x9613281ec8043 0x1fa2010c1510041 0x632013c7e10152) (w 0x150440481b306aa 0xa54010404785ee 0x17cc2198010811f 0x14245c5863b041a)) (q (w 0xc0a048c0d10d52 0xb8c06740af8576 0x336066891681fb 0x26209dc1591621) (w 0x21c03b82990376 0x5263bb87e10eb6 0x33435c82c30df5 0x3c40f4418786f2)))))) (q (q (q (q (q (w 0x3ac19241bb84f2 0x314418f8c531106 0x1ddc073802a83d3 0x18943198147037a) (w 0x32520f6c00b0cc2 0xbd418e41ef954e 0x304525870a83eb 0xc1c46b420d946a)) (q (w 0x42127c17b01a6 0xb2c0dd425d8db6 0x1e1c35583368377 0x7c04e42878fd6) (w 0x119c15784450252 0x5ec146893d1536 0xb0c04a8221038a 0x5ee25d80cd05aa))) (q (q (w 0xb0c11082d50129 0x1f8204ac17b114a 0x5ee24b87e9036e 0x16642d1859f050e) (w 0x1a2c16b80950b1e 0x25623b8475011e 0x254110c6610535 0x2b1204ac1bb05ba)) (q (w 0x1064276885f0266 0x20ca04ac1bb012a 0x21042cc80050452 0x2543f381df0d56) (w 0x24f204ac08f0376 0x119a0ddc4bb0486 0x77e25d893d055e 0x206441f81b7072d)))) (q (q (q (w 0x1984284839a836f 0xa6a114c2dd0d52 0x90e33182dd0596 0x53c25985ab016d) (w 0x2de21b86a90bd2 0x90c00382290831 0x19e412e4095812a 0x285c4d8862b0c76)) (q (w 0x198428480910d42 0x163c21286a9011e 0x7c405b88168453 0x23c2cc85a30452) (w 0x8a616580f0816f 0xa2e04a825d8606 0x18840b784f70af1 0xa3423184670c3a))) (q (q (w 0x23f40e581c50392 0x12ec066824f0586 0x11d404782210caa 0x15d214bc7dd000a) (w 0x1a242d282030b9a 0x88425d808f004e 0xd14315866b1506 0xa5c3f585e913de)) (q (w 0xa5e098828b0fce 0xa34233838b03bd 0x23f40e581c50392 0x12ec066824f0586) (w 0x1b040d0801e83bf 0x4a401386730406 0x5241c180a903de 0x52c20881df0fd6))))) (q (q (q (w 0x334291851f0282 0x1f7425d822105ae 0x1423a808f0fce 0x441e284e10516) (w 0x52614b850d0a1e 0xde416b81df050d 0x4c40a441df811e 0x7be09887e68293)) (q (w 0x1fa40ba85d70429 0x72c0e2808504c6 0xb0c0a588fd0eb6 0x1fac0ef8527049e) (w 0x1ddc25d80cd16e6 0xe1a0efc08f05ae 0x6840e2801f051a 0x1f8401381290406))) (q (q (w 0x11d446181df15a6 0x7e04784bb000a 0x7a013c0590139 0x3240cd401f85ea) (w 0x6f401e802b0a4e 0x1423a866103da 0xf4c3f4402b8c66 0x7a43f0802b0072)) (q (w 0xae25d808f05f6 0x1d6a00fc01f0016 0x230c0a585d91552 0x143c008869b0d32) (w 0x148c20882f50a1a 0x7c0cdc4e10a3e 0x25412e81ef0976 0x1f8292))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052408797934819377209528872771625),(1,15089819494550180372486),(2,6980034645),(3,15100207189),(4,1044931881714384936),(5,1581108),(7,8523427206779434082451),(8,14631420108),(10,140202833797172),(11,1153045214564876495),(12,9798992004),(14,17614380564842122612747295941626069033),(15,631417127814497131428755931180),(16,140203169316904),(17,7933059333877411152004),(18,869299192224423976),(19,2150158272886700121074967832051721),(20,120957017759877),(21,347124904697483273545367788777593310281780),(22,1153045214094958749),(23,55531042054173),(25,118207298977924),(26,720662261841051688),(27,896314743211597958),(28,15504023604),(29,139649050722388),(31,1182081069604059418390190195560087866774667280),(32,69825901289551),(33,554661218047874865082946822229),(34,53332153073741),(35,1108012517295841320),(36,69826102698069),(39,8781695140107338227888),(40,1148544353179172897),(41,572014332448677958),(47,125908443381812),(48,87970863521927),(49,792723704102576168),(50,932355636938809479),(51,9195020328),(53,110513871708200),(54,7896066745642435485760),(55,314470321470447075263718572076),(56,9799016488),(58,9731907624),(60,262474722761255071392771211272),(61,13490004008),(62,7379346223155702169641),(63,8301827553025110147208),(64,936835043887792261),(69,123708816728197),(70,123153825923159),(71,17114497064),(72,1148545463832289495),(73,572015433302425665),(74,1148534458916790320),(75,15368355880),(76,62871743399174749788635270),(78,262470492295739760873408970758),(79,8523210791),(80,12953575596),(81,12952600628),(82,140754602934444),(83,1035937875927834652),(84,3837377684225969954869),(85,7637744768020833730696),(86,5756032722676344234012),(87,122105418783589237266915360),(89,67405252188283597323616392),(91,9408852904069013774422),(92,633902378211985196395276140720),(93,77380661339775981498007756),(94,2393581855892487406927855835750420),(95,1035946125218095144),(96,436895898267099168),(97,1153061707440578720),(98,7933000780483373375529),(99,67076719624269),(101,1148541614937571529),(102,50583239565331),(103,1819512527936462894),(104,140203236532443),(106,1044945625609961512),(107,1013427578131185728),(109,10000425012),(111,486445391383535689),(112,1099002018432000147),(113,139648446742581),(115,10537312308),(117,10000310324),(119,14295408692),(120,4362502177),(121,67707705139246668746326068),(122,631417127814501688359462371380),(123,7822122130718134927413),(124,15033172055),(125,87970863521832),(126,1819512527936544821),(132,9003042550496724418693),(133,628937015646912955181771686035),(134,2576128490760520793405639545397268),(135,8275485593014081778220100504617026),(136,945858736622305427),(137,9371900862523127693378),(139,5192928277476399767500127567454249),(140,117656200593472),(141,7858799421341408075817),(142,572014334193311791),(143,224857241952302),(144,14295769245),(145,69825498619970),(146,123160135065756),(147,8523620437),(148,53332488609865),(151,572015433302581314),(152,17114521793),(154,8523096087),(155,4353900032386247565359),(156,70126184003809830262341765),(157,990904628500660369),(158,631423777275484989841345183934),(159,9445881507353623904449),(161,35727302772601214019479857439511208068),(162,67077122334797),(167,1153061709118496958),(168,2089153),(169,127008022855720),(170,831925025839625061987854589985),(171,69825498636335),(176,3800484189481346703401),(177,56630687997993),(182,8302025743298712567953),(183,8187912261),(184,1044953322191126568),(185,572010484829118496),(188,101553347930352102320373776),(189,77077581330132529253515328),(191,118210788646952),(192,118211795755143),(193,117108727062664),(194,95118829191208),(195,262471096758536963352227266564),(196,125905692565544),(197,8925904936),(198,1108013062823149608),(199,76774168945773310303076384),(200,64380760617170762719469609),(201,1026930676673093660),(202,114362699792424),(203,9371981927318366642261),(204,5152306513026551402355797151621161),(205,77077249216668414102962240),(206,123709353893928),(207,1026915284114505781),(209,1008892638194090080),(212,70126220946838673094656133),(213,9408879935014238273736),(214,11745419304),(215,8052379083746471807875246555832326),(216,11208286248),(217,15503515688),(218,8523472967),(219,9408879932257807892552),(221,13429680098955309187092),(222,1035923583015108649),(223,8523170473009478852740),(224,123158187999285),(229,454892702644117542),(230,8522967784083983884328),(231,1416263397510015100891964621844779838797611040),(232,12013609000),(233,8523364146483743998084),(234,1148541615004549206),(235,1013431426018943109),(236,9408879935014238224577),(237,792724804889280552),(238,135255031505111),(240,6510305312),(241,1062955626542694540),(242,123705863176220),(243,140203236450505),(245,118208238690436),(247,1148541064710979648),(248,1035951623716372582),(249,12953460776),(250,1153061705292841105),(251,14647097636781151133702),(252,120960574365829),(253,12483674284),(255,14429986973),(257,140203236565158),(258,4095636603756207259692),(259,118209446723647),(261,116558702321757),(262,122407650382620728362549280),(263,1153045213960839328),(264,604184865318429929678664278057),(265,15906668685),(269,125907840344228),(270,14161182772),(272,140202162503732),(273,40805157536115261268631572),(275,1013427578130792464),(276,532513),(277,122060220711059),(278,572010484829167648),(279,16375767092),(280,1040437073750261812),(281,9076834030386760695849),(282,13825794191),(283,123709488275657),(284,9445881514501724569791),(285,15638011944),(289,17113292863),(292,572014332582895624),(294,15503728812),(296,97318524297256),(297,968391030826131496),(298,140750441652369),(299,127008023158919),(300,12483698833),(301,106114751766568),(306,106114751537192),(307,10537279621),(308,11879456808),(310,554003234286264358),(312,12751790120),(313,21103644626026188297274718012517597228),(314,1107994921686679684),(315,262471398990104467996261335084),(316,1466420),(317,4021840609816753848364),(318,74054823978167353392398468),(321,77077286042583875346677844),(322,15369674953),(323,1148544355662299164),(325,1148534458916806704),(328,11007066164),(329,3726625152293264719880),(330,17114652712),(333,16510337076),(334,9445881501854722998313),(335,1044931881580167208),(338,69826907979838),(340,2576158205553257499089438752972866),(341,1031448024156020882),(342,1148541615004549255),(343,4021840607618468773892),(344,140203236565190),(345,69825297309743),(347,1035946126091026622),(350,869282698744553566),(352,33551455035463848864268334),(354,32039965697035886888763408),(358,17114341536),(364,117107988676740),(365,3837359656632313847816),(370,14905541226988472623148),(373,8523669551),(375,1148548761762775212),(376,8117274542246028116021),(377,15638241320),(380,981902929958609095),(386,128108474212392),(390,14295498899),(391,15638257704),(392,1148541613930717344),(394,77379554490081816338759708),(395,69521425950594337068081193),(396,66800826302577616448790664),(397,14647246270964299276292),(400,69823731192474285978157108),(401,8265100697510858989608),(403,14295277608),(405,140200685658152),(406,1098998719897116820),(408,3837377684225969913908),(410,125907840344200),(413,1148541614467678401),(414,802216581217963559589350285382),(416,77380661308244186030014624),(417,1153045214564884673),(420,9076834030391190421638),(421,1031444175731146949),(422,77077544427583856064520274),(424,135253286101044),(425,1026932878649892996),(431,8302034749398053027997),(433,864746109674258496),(434,1013427027905683604),(435,7084301905715446415400),(436,1008875592609431616),(438,106114684649632),(439,88517196349527),(442,106114684649629),(444,67),(446,118206560108584),(448,1035945575865442438),(450,117660630351958),(452,62870636653085369849487400),(455,4685945929314257789010),(457,62568405198181712555810952),(458,963886881375584320),(459,15034138720),(460,69826908004414),(468,53332153114692),(469,14429765684),(471,15053020595190753755202),(483,1108012517094449353),(487,1843393),(492,123155772080181),(494,86321596080264),(496,1744948),(499,1044952225297277064),(504,8302016735550037934284),(507,106113677393948),(510,123709353599112),(513,9408852909568585605265),(514,135252883652780),(516,1148545463832322223),(518,1098999269653364893),(524,140202094542912),(527,8449599697538193727694),(530,140202833731774),(549,123709353918621),(551,106115624075409),(552,117111747322013),(566,120960574849172),(570,876630),(572,15369019444),(574,51682885550102),(579,14899929286),(582,123709488226505),(586,8523726942),(587,140203303690433),(592,66498779337648090234650756),(593,116558702215233),(594,117658213859381),(595,9372053998112517767366),(596,127008962699471),(601,1148544913673625776),(602,495452590638293065),(607,17114341523),(610,3800484189480675614761),(619,66498779337645890741706900),(625,954848889419759649),(628,134705476960309),(635,3689691127350883926025),(638,572024229798355023),(660,572013784035156041),(661,16443416628),(662,671086927717965897),(663,15504023617),(668,16443547700),(671,140202833838287),(673,15436906723),(676,3837386689776091471910),(686,35738288988177),(689,1062977070777794724),(692,16375775284),(696,17114169396),(703,1144040764491153513),(707,1071984270166769830),(710,2150175606767148711559750597574688),(720,140200685994141),(732,117109935022132),(736,74357424422001727719497865),(737,1099005318041018564),(739,8302030241949530955840),(741,3837377681477190885412),(758,9408884439714115485872),(760,118207835955252),(766,10738622516),(769,123704789999668),(777,954848892909838389),(780,69825297104947),(783,53332153114644),(785,968384434159198353),(786,16510214196),(793,17114120244),(808,53332018831392),(825,1010191112280821755587106193452),(826,69826907979835),(827,7674624745370176069774),(830,53332622876701),(831,139654822838458),(834,1008892084880941109),(842,69826371108911),(846,117660696969302),(849,1153061708313116862),(851,69823768085962437826478144),(857,4095636594410358423596),(861,122060220301364),(862,1751958533056086060),(868,127008694264015),(870,4058752127208505663561),(871,1148541614467686593),(873,1144000075715584033),(874,864776896872185889),(878,112710479159430),(879,139645896450142),(883,127008023134343),(889,10537279540),(892,116561118724180),(893,1783483730447679532),(894,1026930679089012800),(895,1819512527466643500),(896,1842030525603495980),(897,32038895664264827462058000),(901,14942340130748496445506),(902,1035937878343753792),(903,1144040762612105321),(906,12885778485),(908,1107989973884280967),(912,609138438975003871660595593416),(916,14610298737421724516418),(918,3318097),(920,14295834757),(921,495452590436827177),(933,55531444805705),(934,1143994578694602878),(938,14429716615),(942,127008492937417),(956,8781713156154913759408),(965,17181450400),(968,1148544913472233662),(970,9445877007603427811493),(972,1026879545892315177),(976,1103499020117516429),(992,628933389016735290321900470288),(1018,127008694149255),(1020,125357748199465),(1027,869291495844208734),(1028,1044962122311327879),(1029,97867675975782),(1053,17047404663),(1072,6778691661),(1073,69825297276990),(1082,127008023134409),(1085,3837386678229943779335),(1086,53332488560657),(1087,69826908110910),(1089,122060220735623),(1092,8523726910),(1098,1153045214430568608),(1103,139653010940109),(1104,262470492037476332793191841836),(1107,968384434159108228),(1109,16510238783),(1111,1148545463630962895),(1113,53332622417937),(1116,69826371133527),(1117,8560257636834548449415),(1121,17114325164),(1125,88521222914112),(1126,32039854985043497655476270),(1130,118207835963539),(1140,110511657222289),(1147,69823350833184),(1149,572013783632502857),(1150,2150190453584585897409895756611588),(1152,572010484829143110),(1156,1035946126091026566),(1157,8523710556),(1162,1153027620231053345),(1165,140204578291884),(1168,414377898519330836),(1179,108307600261140),(1194,105563585773621),(1198,8523538497),(1201,531484135765237830),(1205,139650863194285),(1206,8117346603139205333137),(1209,14430027923),(1214,14429765779),(1215,135253286338695),(1216,314470321470415540720478142508),(1221,11208491143),(1230,53331481927712),(1231,1310853),(1234,463926292795432998),(1236,8523595838),(1240,126457259827241),(1242,14966317118),(1271,1148555359436914878),(1281,9371972920119111884869),(1282,85771571437601),(1283,1144039663100477545),(1291,126459138875433),(1295,486445941139406884),(1304,123314344747336099095494722),(1306,53332421550112),(1308,572010485097603104),(1311,135252883685548),(1315,69826908004411),(1316,53332018855968),(1317,53331616145440),(1319,125357748953229),(1322,572024230804594735),(1343,436884902143926289),(1355,8523620414),(1357,53332018872340),(1358,1819512527131099180),(1361,1148524020603682976),(1362,463926291520200745),(1365,1144020420103487504),(1368,1157531217576312860),(1377,1153049061915754605),(1378,53332622876704),(1381,14905446628855839596585),(1387,118211594494087),(1388,752158315127275528),(1391,116004651442244),(1394,9408852909568585629841),(1396,53332622442525),(1398,59929894043680),(1401,14899929301),(1404,69825498636350),(1416,8117490718327281189009),(1440,8523620381),(1449,905332389907071057),(1457,69825297309758),(1458,135254360367302),(1464,1153045214564786336),(1465,6510256195),(1488,135254360342735),(1490,1098995421161300116),(1492,292768063391268881),(1494,53330676531248),(1504,123709488226439),(1511,135254830178519),(1513,127008023060627),(1514,67075914219597),(1516,1049465172316979241),(1519,13490192519),(1527,15100780692),(1539,53332622778385),(1546,53332622712861),(1553,139652338819167),(1555,1144031959606591520),(1559,9445746397714998100125),(1565,53332622811168),(1566,1144037465621504206),(1577,14899929235),(1578,17047535735),(1580,1728702),(1581,8707908163811694452869),(1593,120960574890117),(1596,14295392392),(1602,17614238560735380151424584671998345233),(1619,7248502869),(1625,57181383442477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7c20c8bad1065 0x106200fc005012a 0x88204ac00503de 0xa2c002841905aa) (w 0x66c0154149803e 0x12ec0a4802b85ea 0x106400f809505aa 0xc5200fc0050516)) (q (w 0xc5204ac5090d9e 0x1aa400b80950676 0x106400a82d70a12 0x7c002828b002f) (w 0x28c16b8286803f 0x163c0bd80958fd6 0x23c2cf85a30b32 0x168c2cc80948147))) (q (q (w 0xd343f44095811e 0x167c2c784970fce 0x10642218657011e 0x8c2051c0950146) (w 0xa2c0514149892e 0x2c3f4419b803e 0x142462982aa83bf 0x16640f88a171362)) (q (w 0x7a60cd801f011e 0x24440b84370471 0x168c2c781e90bd2 0x1c05b86a9011e) (w 0x2ba00fc19b003e 0x2461bc814d041a 0x149c0bc84130ce5 0x1c0439683010ca2)))) (q (q (q (w 0x2dcc25d82bf0dfe 0x23f402b81c6815f 0x34c14681f7050e 0x1af4381873d0376) (w 0x3341bc82d70df6 0x23c161801f0402 0x13dc0e340578976 0x2a6c5ea8461051a)) (q (w 0x15dc13681370c42 0x86425d80cd0caa 0x57c55140b7843e 0x2dc3b487870fd6) (w 0x7c11e80570482 0x23c16b800508ea 0x15c05b87ea826f 0x7c047813705ea))) (q (q (w 0x5e202bc00508ea 0x74565872d029a 0x2bc15f82cb10c2 0x1423a84bb16e6) (w 0x2de122823f0496 0x56431980610379 0xbec168878301ce 0x2dc3b382cb0442)) (q (w 0x4de00f808f0496 0x195429e81610c4d 0x24843418289050e 0xb5c02b817d143e) (w 0x88202bc4bb011e 0x12ec02b802b8056 0x5e202bc13703de 0x2b2c028872d003a))))) (q (q (q (q (w 0x2bc15f82cb10c2 0x92c11f82450976 0x15c20c88330ff6 0x7c047800508ea) (w 0x8fc12280ae803b 0x210442880518496 0x742cc859f012a 0x4200ec01f011e)) (q (w 0x15e31586790b86 0x147c0088411009d 0x1de2027c4e10a1a 0x246c02b80110bae) (w 0x13c20489ef0cf2 0x17a425d85a50952 0x13e00f823d003a 0xe441c684e7004d))) (q (q (w 0x183409484110a3e 0x13c461817b0bae 0x12ec2f4823d019a 0x7c05b841908ea) (w 0x16942a28005011e 0x52400e82b106ae 0x2dc00e85450b4a 0x148a013c08f003e)) (q (w 0xbd43c884e1122a 0x13e25d87e90d56 0x1df202bc1e70fc1 0x1aac30585ab0b42) (w 0x5f450f85cd00ae 0x8f416b804f0152 0x106425d801d0bd2 0x14047801f016e)))) (q (q (q (w 0x2dc20c802b004e 0x12ec002801f011e 0x1a2c2978368804f 0x5644b6402b8ad6) (w 0x131c3c1857101ce 0xb2c1258767095a 0x1a2c1b4808f003e 0x13e013801d0ad6)) (q (w 0x1d2c46681c30525 0x218411f832f0b96 0x15c190881880af 0xac41f82cb009e) (w 0xda442187ff003e 0x20cc00e856b0d16 0x9e0478005004e 0x142015c52f0039))) (q (q (w 0x9c2cf802b1096 0x9c051808f003e 0x9c2d1859f036e 0x2b0a00ec08f003a) (w 0x15141c180df17b2 0x561658014804f 0xb2c02f402b803a 0x9e11e8027106a)) (q (w 0x2dc403b831903a9 0x59c0138817112a 0x10f43548007047a 0x7c047824b044e) (w 0x9e00e802b03e2 0xcbc45080550525 0x329c15f807f10c2 0x17341098835070a)))))) (q (q (q (q (q (w 0x17b430788170b4a 0x8f401385e90966 0x91411f82ff0d52 0x10f400387fb1072) (w 0x23c125802b044e 0x1c00b801d003e 0xb2c3794017803a 0x1be41218a7f0ec6)) (q (w 0x5c047882705fe 0x4f200ac015003b 0x1be416e815d185e 0x1aa417f80170aba) (w 0xfc200fc08f003a 0x1be42658117185e 0x23c0b38ae516e2 0x5c00e86a905fe))) (q (q (w 0x5c00f876304c6 0x198c35480a5002a 0xb7414d4015803a 0x39c09d401f8aba) (w 0x7c3b184a309a6 0x142428283f1003f 0x5c16580150a16 0x56331808f003a)) (q (w 0x8f421e80b90805 0x157418187630df2 0x1aa417f86a305ba 0x542f48663011e) (w 0x5c16580f1003a 0x142c00f8010804f 0x5406882cb004e 0x23c00e80170cc6)))) (q (q (q (w 0x540a887e2802b 0x316456b4015802e 0x5e35582f5053a 0x1cc42458c79114d) (w 0x42200ec44d00f6 0x4c40e0401f8c92 0xc0c171811e804f 0x292c1d7870b1596)) (q (w 0xae4ce81e1057e 0x4ea027caf30029 0x3b400c405181d2 0xa8c318840c80af) (w 0x4426a844d0cc2 0x54027850f0a1a 0xa54484407f8362 0xe0c00a807f011f))) (q (q (w 0xb2c574877680ff 0x5040338106812b 0x1fc02784e1012a 0x19e1c18015011e) (w 0x116423b82830645 0x1f9c0278509002a 0xe0c027850900ce 0x19c195808e80cf)) (q (w 0x2e92033c383002a 0x1fe295844d01de 0x143c286801100ce 0x1d6a033c015009e) (w 0x106c015809500a2 0x138429184ad0a4a 0x143400880670e2a 0xde400a804f0a1e))))) (q (q (q (q (w 0x19e07484d680a3 0x1d4c047c26b03e9 0xe0c00a844d00ce 0x12b4292841b15d2) (w 0x1aac02784e10a46 0x3a4096405180a2 0x1d6c3bb808709aa 0x446038147029a)) (q (w 0x19a043c4e10282 0x23c502406789aa 0x4400a844d00ce 0xe0c027850f0a1a) (w 0x143402880870d56 0x1fc00a804f0a1e 0x143c2868011002a 0x70403f4051809e))) (q (q (w 0x54287850d0022 0x4c4027850900a2 0x8ec03d83e680a3 0x14416587e0810f) (w 0x14340088087011f 0x28e00a804f0a1e 0x4843be84e115d1 0x2960288015009e)) (q (w 0x1ec63c87310031 0x28c00a8253014a 0x114427080948147 0x143c2868011011e) (w 0x2552047c015009e 0x5c05240958596 0x1b5200bc08f0146 0x5343f0408f829a)))) (q (q (q (w 0x1df2051c08f08a2 0x144226814700ce 0x13c287850d0022 0x20c16c4067802a) (w 0xe7c1b980990202 0x114450280770862 0x4400a8067067e 0x504027850f0a1a)) (q (w 0x4400a80170146 0x144027850f0a1a 0x1434008801500fe 0x9c00bc04f0a1e) (w 0x3d2013c04f0a12 0x5c40c802701e6 0x13c284850f00a2 0x3943a64017802a))) (q (q (w 0xd5c115402781b2 0x13e02a80710722 0x14600b84f31045 0x1c2033c18f1029) (w 0xc3c0d9817112fa 0xf401380fe80ef 0x215c2738729035e 0x1dbc03a8159007b)) (q (w 0x292420d84130a32 0xb1203fc0c1002e 0x1494291841b0826 0x215c418807f0107) (w 0x13cc03fc379002e 0x28e179819e8133 0xcc1b3806302e2 0x56403a80ff01b2))))))) (q (q (q (q (q (q (w 0x1b7c04140a584d2 0xde400b80990107 0x24a04cc07f0ca6 0xb7401240af905a) (w 0x2bc3f182a5004b 0x13cc292841b0ec6 0xde403f86530132 0x26604987e080ff)) (q (w 0x1fc40a80511589 0x2be00b80e280ff 0x194c041807f09e6 0x1fc00b8379015e) (w 0x2be16b877e8107 0x1fc033807f0106 0x14b401e4067802e 0x138400b804f01fe))) (q (q (w 0x3241118026807b 0x4a41bc803c809f 0xf628e851b0282 0x3ec027c857009d) (w 0x147c20d84130ede 0x50400b803d0976 0xa841408034807b 0x19a01ac66904e2)) (q (w 0x99c052407f829a 0x52c01a875b12d6 0x201a041c141002e 0x13cc04180a583e6) (w 0x1fc033803d0282 0x1f8402880a4807b 0x5c01e8823029a 0xa9201ec0670282)))) (q (q (q (w 0xe22028c2dd0a36 0x52c28f87630822 0x1f8c050825b09e6 0x50401a8051029a) (w 0x20e0c4829e80a3 0x20c4329805100cd 0x1b4a01ec017007a 0xf42798051802e)) (q (w 0xa0445540b780ce 0xc423180f710c6 0x1d407f80b50192 0x281404782650cd2) (w 0x82c28f84110282 0x19c01e8051016e 0xc6033803d09c6 0x281c01ec665008d))) (q (q (w 0x24a028c0170e1e 0x19e1bc847708ea 0x19a437e80470e19 0xd416e8398808f) (w 0x194c018804702b6 0xd6018805100fe 0xb240c9803d014d 0x54c5a080a6807b)) (q (w 0xf4028804703e6 0xc2a018c031006a 0xde4049403582b6 0x1862023c475007b) (w 0x2e82028c26f040e 0x3f203fc4630882 0x11d4048814d041a 0x8cc3a6409188ee))))) (q (q (q (q (w 0x2f402740a78cd2 0x99c05380610192 0x315442a887d0ede 0x13e25d801702b6) (w 0x3fc4be805515b1 0x20240ba80270e9a 0x16942eb8c5b0ac6 0x213c027824d0a82)) (q (w 0x145c0ad80a90086 0xc41bc80910fe2 0x27456f4043802e 0x2460be85ca809f) (w 0x177c1ad861b0e65 0x1a54450409d89fa 0x69c0e340a79302 0x13c24740a980b2))) (q (q (w 0x10a027c35706c2 0x12ec04882a909e6 0x11dc23a803106f2 0x208a021c0430ca6) (w 0x44a048c017007a 0x10e021801706f2 0x5c021812701c5 0x2d60ac88e88087)) (q (w 0x4205bc2d31141 0x20c205cc429086a 0x103c05940bd8976 0x140c283841e8167) (w 0x24104819e8183 0xb6357802c8013 0x34626a84cd0021 0xb0c06fc2d50df5)))) (q (q (q (w 0x12340ee801081df 0x3ce2eb81e281e3 0x1c207ac3710351 0x3b400f40f781ba) (w 0x20e1828082803f 0xcd410d80730331 0x19041e340ed8b62 0xdc43328875094e)) (q (w 0x40c06c807081fb 0xdac0ca4109820e 0x4740e441178846 0x133c008411d834a) (w 0x2bcc28380c1023f 0x4a6311848a8183 0xdb2098c59b0a91 0x63209bc26b010a))) (q (q (w 0xc3c0d982a303a2 0x37402b413d8cce 0x51e0ae810880af 0x213a0a4c2851091) (w 0x8e20a9c823050a 0x147a0afc4250bde 0x10c418415582aa 0x211c021883c82c3)) (q (w 0x7220bac0151062 0x19b43298a55013e 0x16fc45c884282f3 0x1fc400b87e482f7) (w 0x20cc00b88468313 0x11b43d0846e831f 0xa0451f4193889a 0x27c0e541958cd2)))))) (q (q (q (q (q (w 0x27e336865314aa 0x1acc0da813508f9 0x13ac45c82c30b1a 0x57a09ac37902ae) (w 0x1aa40d585a5084e 0x66e0ab8a9c8333 0xb0c02e811d1141 0xfe2d18053007e)) (q (w 0x66c01f82c304e5 0x23ec02080530e16 0xfe1ae85a3000a 0x9ec19e8963021d) (w 0x1c741ae80050cae 0x105c02240418e02 0x1062d183790082 0x1a3a01fc2d5007d))) (q (q (w 0x1162f081a504da 0x43e40b80171045 0x4763c680170f01 0x1f820cdc0151061) (w 0x6a640c819f879e 0x32c45784c9023d 0x1f92065c23b050a 0x1a9c3f5411f879e)) (q (w 0xe3a0d7c5990b3e 0x6de00281b58886 0xe5c0ddc2cb023d 0x1e1a0e0c077037b) (w 0xb2c3f5802d05ae 0x2102016c1bd0382 0xb60de802d00ee 0x41a03bca4f0259)))) (q (q (q (w 0xe0207bc10301ee 0x32c1d2815f055a 0x10dc11d80870d52 0x6743f5408780f6) (w 0x3e409e81f10596 0x2b2016c02d08ee 0x2b60ad816509da 0x422065c15b0305)) (q (w 0xb6c3ad40f982b6 0x46203ac05500ea 0xf743ad410385fe 0x25407484ed180e) (w 0x4f43f5835d00ea 0x3dc465809480eb 0x4f438687e100ea 0x3a408240758596))) (q (q (w 0x5042768ae90eee 0x21c1cb4119820e 0x1ec09e87f10232 0x41203ac2cb00ea) (w 0x3ec3b7408780ae 0xe5c0748c23180e 0x38c0ad8075033a 0x3ee03a81511046)) (q (w 0x494293838116a5 0x641a38c73095a 0x32c09e832b097e 0x5040ce839700f6) (w 0x22cc3b7411981ee 0x59408c8c230f1a 0x32c0ce839701ee 0x1d603a80fb00f6))))) (q (q (q (q (w 0x40c03a82cb0fc9 0xb2c3f5407580ea 0x207c04c40fb827a 0x25204cc3790a52) (w 0x2641cb80f702ba 0x35204cc07501f6 0x41406e83670012 0x1ec142823b0272)) (q (w 0x1d44ae8099027a 0xb5c05680a48013 0x26609e881d09d6 0xb7416b80350ef9) (w 0x26429481f315f2 0x1ec03580868133 0x240ce83970132 0x20e401e400980ea))) (q (q (w 0x2a5c0128764807b 0xb5c3c08c23180e 0x1a7403a868b102e 0x9600482cb0fca) (w 0x9403d80cb0949 0x2600482cb0fca 0x38a012c1971061 0x1fc40f9808306ea)) (q (w 0x1403d857f0596 0x240108831004a 0x1244154025827a 0xe5203ac85100d7) (w 0xb2c27587e3036a 0x94004813d00ea 0xe5c4ae80d680eb 0x1d6012800900ea)))) (q (q (q (w 0x4f4428806b0059 0x1dfa016c0250012 0x2be416e82d7006a 0x1d401281f30012) (w 0xb401284eb036e 0xe5c1e78074804b 0x49c41e4025804a 0xb2c08f802d872e)) (q (w 0x9400488250042 0x229c0bf4009827a 0x41406c80e50066 0x2404a802180f6) (w 0x9442ad8062804b 0x3a417e835302d6 0x18c413f889f08d6 0x25fc61e8105031a))) (q (q (w 0xc9c5d080bf0362 0x242415b8af316ca 0x145c018844d01ee 0x243348017027a) (w 0x6344b580a2806b 0x8f40d8827103b6 0x41447b80e50346 0x50405f88cb02ba)) (q (w 0x19a409e80170212 0x9601280350012 0x1c2031c6850fcd 0x24334813d0b82) (w 0x96012809480d7 0x8401a8147031d 0x472010c00908ee 0x62401080358592)))))))) (q (q (q (q (q (q (q (w 0x860048477004a 0x101415083090f29 0xa7c25381ad006e 0x7cc11d811702e2) (w 0x1ec08281070cd2 0x7403d81050c26 0x2400b80f90cd2 0x242200ec021027a)) (q (w 0x4f400e803104a6 0xf62004c0210012 0x26004802101f2 0x5a4083807b00d5) (w 0x191a004c0090042 0x229a00ec54309d2 0x30f42558c7311aa 0x15c010caf30a26))) (q (q (w 0x2e845b2801715ae 0x9f41964025889a 0x19a4012403181d2 0x1ddc61d80b6804b) (w 0x291c2488031011e 0xde444f8513187a 0x11404e84e10ca6 0x5c1a487eb001a)) (q (w 0x24329847708ea 0x1384334844d1742 0x19c01287e115e6 0x1d6c1338954801b) (w 0x227c61e8c070942 0x95c02b87e109c2 0x2e840338025001a 0x19a400b844d15e6)))) (q (q (q (w 0x144001828e801b 0x5dc0e281a1034e 0x3f43f580a7048e 0x148c61d84151462) (w 0xde40a58a390a4a 0x13cc23b8475002e 0xe0048653148e 0x1104019893700c9)) (q (w 0x99c06480d9094e 0x1d6c05a86230252 0x13cc33e87770006 0x19c3f18669002e) (w 0x24c3f14003801a 0xde400680030086 0x7aa001c47708ea 0x15743b3826702b2))) (q (q (w 0x1f9c00482e700c6 0xac08740038006 0x11345b28ba10042 0x11d4334800906f2) (w 0x5c4238477029a 0x149461d8c84801b 0xbe2010c14d06f2 0x121c5e7870b078a)) (q (w 0x28d401084e109e2 0xb8c16f82c7019e 0x2d43b7824b0606 0xde400681611062) (w 0x53423a86690012 0xd400b884708ee 0x10040a1400d88ee 0x1a444184a7113e))))) (q (q (q (q (w 0x3640728161114e 0x211c334802701d2 0x11dc01a800d002e 0xe23b80030312) (w 0x4b2006c05910f5 0x57411b84d10326 0x5b409d80108043 0x3b400e402582ba)) (q (w 0x7aa00ec0090cfe 0x9e072800302ba 0x191408a82b5054d 0x12c2e3848b0256) (w 0x7740098bc1009a 0x145c46581010cd2 0x75c256807e8027 0xc28b88cb0052))) (q (q (w 0x72015c6690596 0x115408880f117a6 0x2400c807d0502 0x40433481dd002e) (w 0x2a40bc8186803b 0x12b4364828d0fd6 0xa40eb802b0fc2 0x232c3f6801b00e6)) (q (w 0x15416a80030a2e 0x2400b82cb0fe2 0x9428385c68037 0x6c00c801d18a6) (w 0x1f8c08081dd0026 0x145c46586690042 0x19ca001c2cb0006 0x1740bc87010492)))) (q (q (q (w 0xa009c00906f2 0x8ca001c095004e 0x24039801917a6 0x12c062401b8cd2) (w 0x86004804d00d2 0x210442a88510125 0x10042538665004b 0xde41b98487074a)) (q (w 0x242cc858f002e 0x12a425340278042 0x26c43fc866506f6 0x9e00b8009004e) (w 0x113437381491361 0xa600485990b3e 0x2f4c012c3790049 0x166400b80730032))) (q (q (w 0x2f4c00c402b8012 0x3d40e9403180e6 0x166401240318062 0x100425340258012) (w 0x941b8875d074a 0x163c00b80270056 0x163c01088ba804b 0xc40768a168043)) (q (w 0x163c00b80f10042 0x19a401286690012 0x1b74588801c8043 0x1df40ae808b09a6) (w 0x77406080110592 0x11d433480911032 0x202425484770b46 0x26c42c787f90a82)))))) (q (q (q (q (q (w 0x7600180090042 0x16643f5801701f9 0xc2d187e1035e 0x2ba001c01d0012) (w 0x761ec83790246 0x604398801b0045 0x7200dc003089a 0x6e00d800303fe)) (q (w 0x47200ec3cf0005 0x7fc23b801b05ae 0x41200dc01d0006 0x30f402b84a103f2) (w 0x2bcc0c08ba1113e 0x1d8a00ec669089a 0x1dfc603815b057a 0x44c02182d709e6))) (q (q (w 0xde428b801d02ea 0xc00d801708ee 0x43400681f68043 0x4c13b86fb02de) (w 0x924262866d06f2 0xb0c004805d05aa 0xb54450400d85d6 0xde426182c30027)) (q (w 0x2282011c4f90a02 0xb54161804f00a6 0x140427c8023019a 0x1d9c135880709c2) (w 0x19a41bc82eb001a 0xb5c1fb847708ea 0x211c00d88190006 0xb0c359400d802e)))) (q (q (q (w 0x169440481a28047 0x15441f80ff0a82 0x14040118179013e 0xc2c16e82a510fe) (w 0x210412681fd04c2 0xc1fb8009001a 0x211c32982d70f06 0x5c00e8827002e)) (q (w 0x36010801b0006 0x8d400880890161 0x6544be837704be 0x6405c89730466) (w 0x267c083875500fa 0x24006816903ba 0x3633480030036 0x64108800f0695))) (q (q (w 0x163c014801f0c92 0x26c43fc84a90a82 0x3e00d8009001a 0x3c40a812f0351) (w 0x342d1810f103e 0x11dc00182ff0036 0x4d2001c00906f2 0x241bc803f05aa)) (q (w 0xfc00080de801b 0x2d8c17482b306f2 0xb5402040018012 0x3e09882250586) (w 0x1f9200bc03d072d 0xc16587810242 0x6c01688248037 0x6e00182cb0832))))) (q (q (q (q (w 0x7641281231079 0xb5c00181bb0035 0x1924196834a8037 0x102c33b82ee803f) (w 0xac421581b9080e 0x862f481ab0406 0x30c10783410021 0x1c641fe40118d52)) (q (w 0x11bc00c86370c8a 0x3a4324834f01c2 0x4a011c4d10896 0x52c52381e102e6) (w 0x13ac063815706f2 0x4e00d866d0cae 0x56c3c586ab1046 0xa143f0881f0ec2))) (q (q (w 0x2b4166876e804b 0x301c3b5875b0002 0x9e00d865709da 0x92006c00d0035) (w 0xc1cb82cb004e 0x208c2758806804b 0x1f843c5826b0d56 0xa1400d8003072e)) (q (w 0x3cc050402982b2 0xec555830b026e 0x26c00d80050fe2 0x1b32015c00d02b2) (w 0x3e00d8009001e 0xc0158021050d 0x3e2a2800f02b2 0x3c3f682cd0dbd)))) (q (q (q (w 0x13b40ac801b0cae 0xb2c00d80250052 0x3e1428003072e 0x1d6c0a58aed0321) (w 0x13b4004800506c6 0x9c07481210036 0x23a43f040218596 0x96090815901d2)) (q (w 0xe4a013c1a51349 0x19e448d851104b2 0x17a40a786a30cf6 0x4b405580d08053) (w 0x161a015c08504c6 0x2cc0408605037e 0x1444215840f080e 0x9fc15c89ef0956))) (q (q (w 0x17a40fd891b0052 0x3bc10b8027050e 0x1b40ac84ed0636 0xe5c004801b0cae) (w 0x15402d802b0006 0x5f43f882c300f2 0x1e6407487e9001a 0x940ac809b0012)) (q (w 0xc1cb800f0042 0xac05040278596 0xb0c03c830b00aa 0x9ac355884f02fa) (w 0x243cc80e90596 0x3412a81590136 0xb2c0108025004e 0x3c3cc8003072e))))))) (q (q (q (q (q (q (w 0x1cc00c400f8012 0x86186810717be 0x1e1408d868706de 0xe5c004877d050a) (w 0x9600780030036 0x2b40068ab10f15 0x3c3bb8789004a 0xb2c00d8003072e)) (q (w 0x442558514801b 0x10dc1af8667078e 0x155417887eb0a76 0xd8c3f0817d154a) (w 0x145c00480050006 0xca426880e903ca 0xb2c00681210896 0x13845b1400f8036))) (q (q (w 0x14fc21387f10a62 0x794011801f05ba 0x484268844b01d2 0x4600d82cb001a) (w 0x3c008838300ed 0x794074844b09a2 0x4fa007c2cb001a 0x1384000878d0622)) (q (w 0x6c32b86af0686 0x1ddc010877d0f12 0x3c165800d03ca 0x23ec4c0400185ae) (w 0x2574418400d896a 0x6c0028001002a 0x3c2278394801f 0x1d8a008c0030002)))) (q (q (q (w 0xb740ad80110026 0xe5c16b8af90efe 0x20b400a8831079e 0x4001800f072a) (w 0x1aca000c01b000a 0x199c39083e905aa 0x16642c780030cea 0xa144d885410cae)) (q (w 0x22e42ee815709d6 0x3e00480010036 0x764008c2cb06c5 0xa144d8800f02a6) (w 0x167c2d184590006 0xd8a007c0090002 0xb5c3c2812112ba 0x167c2d1801b08b2))) (q (q (w 0x4e0008009001e 0x4c0a984970021 0x11642c7800f142e 0x24000859f0b46) (w 0x4635480ba801f 0xf3c1b1895d0035 0x26c40cc815308b2 0xc0078397050a)) (q (w 0x2400085a30b3e 0x444ae81528027 0x1fd421b805706ca 0xd8c00987f9142e) (w 0x6c0078397079e 0x168c2c7800308b2 0x3e00480010b3e 0x3c00a83790039))))) (q (q (q (q (w 0x4cc0b940118006 0x240423e84490582 0x31c2ee858306ae 0x22e42a08667054a) (w 0x20ac33684eb02ae 0x16642c783791062 0x5441d80090002 0x4e0088003001e)) (q (w 0x52c23d83570f81 0xabc4858c23184e 0xea416a80d30652 0x4c22184bb0c3e) (w 0x16642cf85a30022 0x5441d80090002 0x35a008c003001e 0x441cb83cf0596))) (q (q (w 0xe5a008c003001e 0x20d442780070092 0x5400888291096 0xc000859f001e) (w 0xe1f080018012 0x2a003c00100bd 0x2c0c440098002 0x2c3f2400f8002)) (q (w 0x4148400b8002 0x4e00080da8023 0x14e200dc00101d5 0x413c401d8002) (w 0x8600085b8803f 0x17f2011c0010be1 0x423c40258002 0xa60008568804f)))) (q (q (q (w 0xeaa015c0010071 0x41a8402d8002 0xce000821c8063 0x39a01ac0010661) (w 0x430140378002 0xee00086ba8073 0x189201ec0010309 0x404b403f8002)) (q (w 0x10e000818a8083 0xdf2022c001045d 0x40ef40498002 0x6000829a8097) (w 0x222415f82cf0409 0x5441e404d9352 0x9c13a8486809f 0xb744da8669003e))) (q (q (w 0x19a400e8001008a 0xdc168811c804f 0x11dc013801d0052 0x744ae8006803b) (w 0xac0b188548053 0x54001819b0082 0x7400380030052 0x1e0138006803b)) (q (w 0x243f585990729 0x104015800308ee 0x740074027803a 0x1e0138007004e) (w 0x3e0238003104d 0x3e00780030fc5 0x414009801b0031 0x7ea00dc04900f6)))))) (q (q (q (q (q (w 0x8c00882b5007a 0x4602180190026 0xfc3ae83170059 0x12400840138cd2) (w 0x46334803f0002 0xcc030810b0031 0x401b815904ce 0x1e0a00ec669007e)) (q (w 0x92c3b3801d05a2 0x416e80110606 0x1a2c02382290cd2 0x1f9c3ee8122803b) (w 0x1f92007c00f003a 0x3e004800f002e 0x148a00bc01f0041 0x1bc006872d02aa))) (q (q (w 0x177c65980c705ca 0x26a424a82e10b7e 0x19b427585910a7a 0x8b400b8828801b) (w 0xde400687850452 0x3600384eb182a 0x7342758ac51055 0xc275865b0452)) (q (w 0xc1ca400d801a 0x1c3f484770b22 0x5c0e687ea802f 0x3c275865b001a) (w 0x196c16781ce801b 0x13ac33680c702ae 0xde4007817b0452 0x1fa42cf8394802f)))) (q (q (q (w 0x11dc0018017000e 0x36004800d001e 0x36006808d001d 0xb7400d89b50025) (w 0xea007c6690002 0x26a43c284e1006e 0x19a400082dd05a2 0x1c41a804b000e)) (q (w 0x1c4ae804a802f 0x262c00c4017802e 0x121c018803a8033 0xb9c4d484e10cd2) (w 0x1340a288a08037 0x26a452a83f909f2 0xafc17388f71112 0x5c3368653059e))) (q (q (w 0xde400d82291072 0x7601b8bee8037 0x1ddc017800f033d 0x2400187e3003a) (w 0x6c0058017001a 0x35a007c95d0017 0x11dc00680090006 0x13a005c00b001e)) (q (w 0x3600580030022 0x66c00a857f0009 0x1c2b5800d0006 0xc00a400d8016) (w 0x202a007c00b10aa 0x2c00f800f0366 0x2c0cd400d801a 0x2f4291400f8006))))) (q (q (w 0xc114801309c2 0xd2008c00d0016 0x1fc40c780111406 0x213c2cf8005009e) (w 0x340058003001e 0x9400c4011800e 0x2ea43b781670072 0x19a4000802d05ba)) (q (w 0x1402787f10452 0x2c008884f0b3e 0x1c0078003001a 0x48003002a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4086,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u30 (R u21 Z1078 21) 30),(R u101 Z1986 101),(R u120 Z2899 120)⟩,⟨Z284,(R u121 (R u91 Z1277 91) 121),(R (R Z2194 u44 44) u171 171),(R u62 Z3166 62)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u30 Z1620 30),(R u15 Z2402 15),Z3525⟩,⟨Z904,Z1817,Z2630,Z3951⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4109,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),Z2042,(R u57 Z2926 57)⟩,⟨Z370,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u101 Z2307 101),Z3260⟩,⟨(R u30 Z687 30),(R u101 (R u65 Z1692 65) 101),(R (R Z2457 u44 44) u176 176),Z3645⟩,⟨Z936,Z1867,Z2663,Z4001⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,Z2064,(R u121 Z2942 121)⟩,⟨(R u1 Z420 1),(R u30 Z1506 30),(R u62 Z2345 62),Z3327⟩,⟨Z777,Z1750,(R u121 Z2516 121),Z3817⟩,⟨Z992,(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z4029⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1223 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z492,Z1557,Z2382,Z3475⟩,⟨Z818,Z1775,Z2589,Z3906⟩,⟨(R Z1040 u92 92),(R u101 Z1939 101),Z2824,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u120 Z2906 120)⟩,⟨Z289,(R u30 Z1294 30),(R (R Z2219 u75 75) u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1642,Z2414,Z3560⟩,⟨Z922,Z1822,Z2644,Z3955⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1145 21),Z2046,(R u121 Z2930 121)⟩,⟨Z398,(R u30 (R u21 Z1449 21) 30),(R u101 Z2316 101),(R u120 Z3298 120)⟩,⟨(R Z718 u94 94),Z1712,Z2471,Z3665⟩,⟨(R Z957 u27 27),(R u37 Z1873 37),Z2677,Z4015⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R u57 Z2076 57),(R u121 Z2980 121)⟩,⟨Z459,(R u30 Z1512 30),Z2356,Z3353⟩,⟨(R u15 Z785 15),Z1754,Z2548,Z3824⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101),Z4037⟩⟩,⟨⟨(R u76 Z176 76),(R u120 Z1227 120),Z2160,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u76 Z498 76),(R u15 Z1569 15),Z2387,Z3493⟩,⟨(R u76 Z822 76),Z1791,Z2593,Z3911⟩,⟨(R u21 Z1049 21),Z1958,(R u120 Z2837 120),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4101,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),Z2011,(R u120 Z2910 120)⟩,⟨(R u15 Z308 15),(R (R Z1335 u92 92) u94 94),Z2276,(R (R Z3233 u64 64) u191 191)⟩,⟨Z650,(R Z1656 u94 94),(R Z2430 u79 79),Z3610⟩,⟨Z926,(R (R Z1843 u44 44) u164 164),(R u60 Z2649 60),Z3983⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),Z2050,(R u121 Z2934 121)⟩,⟨Z403,(R u21 Z1458 21),(R u62 Z2332 62),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u15 Z729 15),Z1727,(R Z2483 u108 108),Z3690⟩,⟨(R u91 Z970 91),(R u101 Z1889 101),(R u120 Z2685 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R u121 Z2100 121),Z2999⟩,⟨Z478,(R u62 (R u30 Z1516 30) 62),Z2368,Z3412⟩,⟨Z792,Z1760,(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z1019,(R u37 Z1912 37),(R u62 Z2771 62),Z4041⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1242 57),(R Z2167 u108 108),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z502,Z1583,(R u15 Z2391 15),Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),Z1799,Z2610,Z3941⟩,⟨(R u85 Z1060 85),(R u37 Z1962 37),(R u120 Z2841 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4105,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1130 21),Z2026,(R u57 Z2922 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1339 u94 94),(R u37 Z2290 37),Z3247⟩,⟨(R u30 Z677 30),(R u37 (R u1 Z1666 1) 37),Z2437,Z3637⟩,⟨(R Z930 u81 81),Z1854,(R u60 Z2656 60),Z3993⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4127,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2055,(R u121 Z2938 121)⟩,⟨(R u1 Z408 1),(R Z1496 u94 94),Z2340,Z3321⟩,⟨(R u15 Z736 15),Z1734,(R Z2487 u108 108),Z3773⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),(R Z2697 u124 124),Z4025⟩⟩,⟨⟨⟨Z151,Z4161,Z151,Z151⟩,(R u120 Z1218 120),Z2117,(R u57 Z3010 57)⟩,⟨(R u76 Z486 76),(R u62 (R u30 Z1520 30) 62),(R Z2378 u126 126),Z3420⟩,⟨(R u76 Z814 76),Z1770,(R (R Z2567 u58 58) u178 178),Z3901⟩,⟨Z1031,(R u101 Z1934 101),(R u120 Z2795 120),Z4045⟩⟩,⟨⟨Z186,(R u121 (R u91 Z1265 91) 121),Z2188,(R u121 Z3143 121)⟩,⟨(R u15 Z525 15),(R u91 Z1592 91),(R u15 Z2398 15),Z3519⟩,⟨Z896,Z1809,(R Z2618 u179 179),Z3947⟩,⟨(R u85 Z1073 85),(R u37 Z1972 37),(R u120 Z2888 120),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4087,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u30 (R u21 Z1081 21) 30),(R u101 Z1987 101),(R u120 Z2900 120)⟩,⟨Z286,(R u121 Z1280 121),(R (R Z2195 u44 44) u171 171),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3545⟩,⟨Z908,Z1818,Z2641,Z3952⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1141 21),(R u120 Z2043 120),(R u57 Z2927 57)⟩,⟨Z373,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u101 Z2310 101),Z3261⟩,⟨Z689,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z942,(R Z1868 u108 108),(R u60 Z2667 60),Z4003⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1190,(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),(R u62 (R u30 Z1507 30) 62),(R u62 Z2346 62),Z3328⟩,⟨(R u15 Z779 15),Z1751,(R Z2537 u81 81),Z3818⟩,⟨Z1001,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z4033⟩⟩,⟨⟨Z173,(R u120 Z1224 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z495,(R u15 Z1561 15),Z2383,Z3488⟩,⟨Z819,Z1782,Z2590,Z3907⟩,⟨(R Z1041 u92 92),(R u101 Z1940 101),(R Z2827 u56 56),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R u120 Z2907 120)⟩,⟨Z291,Z1296,(R (R Z2220 u75 75) u108 108),Z3211⟩,⟨(R u15 Z621 15),(R (R Z1653 u92 92) u94 94),Z2416,Z3561⟩,⟨Z923,Z1831,Z2645,Z3956⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4117,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R u120 Z2047 120),(R u121 Z2931 121)⟩,⟨Z400,(R u30 (R u21 Z1452 21) 30),(R u101 Z2317 101),(R u120 Z3299 120)⟩,⟨(R Z720 u94 94),Z1723,Z2475,Z3668⟩,⟨(R Z962 u27 27),(R u37 Z1875 37),(R u120 Z2679 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R u57 Z2080 57),(R u121 Z2981 121)⟩,⟨Z466,(R u62 (R u30 Z1513 30) 62),Z2359,Z3359⟩,⟨(R u15 Z786 15),Z1755,Z2551,Z3825⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101),Z4038⟩⟩,⟨⟨Z177,(R u120 Z1228 120),(R Z2164 u108 108),Z3105⟩,⟨(R u76 Z499 76),(R u15 Z1573 15),Z2388,Z3495⟩,⟨(R Z827 u79 79),Z1796,Z2594,Z3912⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),(R u120 Z2838 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z2016,(R u120 Z2911 120)⟩,⟨(R u15 Z317 15),(R (R Z1336 u92 92) u94 94),(R u37 Z2278 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1657 u92 92),(R Z2432 u79 79),Z3613⟩,⟨Z927,(R (R Z1844 u44 44) u164 164),Z2650,Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨Z404,(R u21 Z1464 21),(R u62 Z2335 62),Z3317⟩,⟨(R u15 Z730 15),Z1728,(R Z2484 u108 108),Z3694⟩,⟨(R u91 Z971 91),(R u101 Z1890 101),(R u120 Z2686 120),Z4022⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4149,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z479,(R u30 Z1517 30),Z2370,Z3415⟩,⟨Z793,Z1761,(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨Z1021,(R u37 Z1913 37),(R Z2776 u56 56),Z4042⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1245 57),Z2168,(R u57 Z3117 57)⟩,⟨Z504,(R u91 Z1584 91),(R u15 Z2392 15),Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),Z1800,Z2613,Z3943⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),Z2849,Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R u21 Z1131 21),Z2029,(R u57 Z2923 57)⟩,⟨Z353,(R (R Z1340 u92 92) u94 94),(R u37 Z2296 37),Z3257⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),Z2439,Z3639⟩,⟨(R Z932 u81 81),Z1857,Z2657,Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u120 Z2056 120),(R u121 Z2939 121)⟩,⟨(R u1 Z411 1),(R u30 Z1501 30),(R u62 Z2341 62),Z3322⟩,⟨(R (R u15 Z745 15) u143 143),Z1735,Z2488,Z3774⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),Z2700,Z4026⟩⟩,⟨⟨Z157,Z1219,Z2122,(R u57 Z3011 57)⟩,⟨(R u76 Z488 76),(R u30 Z1521 30),(R Z2379 u126 126),Z3445⟩,⟨(R u76 Z815 76),Z1771,Z2583,Z3903⟩,⟨(R Z1036 u92 92),(R u101 Z1936 101),(R Z2804 u126 126),Z4049⟩⟩,⟨⟨(R u76 Z187 76),(R u121 Z1268 121),(R (R Z2191 u44 44) u171 171),(R u121 Z3144 121)⟩,⟨(R u15 Z530 15),(R u91 Z1597 91),Z2399,Z3521⟩,⟨Z897,Z1811,(R Z2619 u179 179),Z3948⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1974 37),(R u120 Z2891 120),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u120 Z2903 120)⟩,⟨Z287,Z1288,(R Z2217 u108 108),(R u62 (R u30 Z3168 30) 62)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z1640,Z2411,Z3547⟩,⟨Z920,Z1819,Z2642,Z3953⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z2044,(R u57 Z2928 57)⟩,⟨(R Z376 u136 136),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u101 Z2311 101),Z3262⟩,⟨Z708,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨Z943,(R Z1869 u108 108),(R u120 Z2674 120),Z4005⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1193,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),(R u62 (R u30 Z1510 30) 62),Z2347,Z3351⟩,⟨(R u15 Z780 15),Z1752,Z2541,Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R u101 (R u85 Z2736 85) 101),Z4035⟩⟩,⟨⟨Z174,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u76 Z496 76),Z1562,Z2385,Z3489⟩,⟨(R u76 Z820 76),Z1785,Z2591,Z3908⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R Z2829 u56 56),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u120 Z2908 120)⟩,⟨(R Z296 u69 69),(R u30 Z1305 30),(R (R Z2221 u75 75) u108 108),Z3231⟩,⟨(R u15 Z622 15),(R (R Z1654 u92 92) u94 94),Z2420,Z3598⟩,⟨Z924,(R (R Z1839 u44 44) u164 164),Z2646,Z3960⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2048,(R u121 Z2932 121)⟩,⟨Z401,(R u30 (R u21 Z1455 21) 30),Z2329,Z3300⟩,⟨(R Z723 u94 94),Z1724,Z2476,Z3670⟩,⟨(R u91 Z967 91),(R u37 Z1879 37),(R u120 Z2680 120),Z4019⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1206 u56 56),(R u121 Z2093 121),(R u121 Z2982 121)⟩,⟨Z469,(R u30 Z1514 30),Z2362,Z3375⟩,⟨(R u15 Z787 15),Z1757,Z2553,Z3854⟩,⟨Z1016,(R u37 Z1910 37),Z2753,Z4039⟩⟩,⟨⟨(R u76 Z178 76),Z1229,(R Z2165 u108 108),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u76 Z500 76),(R Z1575 u27 27),(R u15 Z2389 15),Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,Z2600,Z3913⟩,⟨(R u21 Z1057 21),(R u37 Z1960 37),(R u120 Z2839 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1128 u94 94),Z2020,(R u57 Z2919 57)⟩,⟨(R Z323 u5 5),(R (R Z1337 u92 92) u94 94),(R u37 Z2284 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1658 u92 92) u94 94),(R Z2434 u79 79),Z3632⟩,⟨Z928,Z1848,Z2651,Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),Z2052,(R u121 Z2936 121)⟩,⟨Z405,(R u85 Z1487 85),Z2336,Z3318⟩,⟨(R u15 Z731 15),Z1729,Z2485,Z3756⟩,⟨Z972,(R u101 Z1891 101),Z2689,Z4023⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1216,(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z480 u12 12),(R u62 (R u30 Z1518 30) 62),Z2373,Z3417⟩,⟨Z797,Z1763,(R (R Z2565 u58 58) u178 178),Z3898⟩,⟨Z1022,(R u101 Z1932 101),(R u120 Z2791 120),Z4043⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1254 57),(R Z2169 u108 108),(R u57 Z3118 57)⟩,⟨Z505,(R u91 Z1586 91),Z2394,Z3506⟩,⟨Z883,Z1801,(R Z2615 u179 179),Z3944⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),Z2850,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4107,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1132 21),(R Z2034 u56 56),(R u57 Z2924 57)⟩,⟨Z359,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R Z2299 u173 173),Z3258⟩,⟨(R u30 Z683 30),(R u37 (R u1 Z1677 1) 37),Z2444,Z3641⟩,⟨(R Z933 u81 81),(R Z1865 u108 108),(R u60 Z2661 60),Z3997⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1182,(R u120 Z2057 120),(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),(R u30 Z1503 30),Z2342,Z3323⟩,⟨(R (R u15 Z748 15) u143 143),Z1737,(R u57 Z2490 57),Z3810⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z4027⟩⟩,⟨⟨Z160,(R u120 Z1221 120),Z2126,(R u57 Z3013 57)⟩,⟨(R u76 Z489 76),Z1553,(R Z2380 u126 126),Z3447⟩,⟨(R u76 Z816 76),Z1773,Z2586,Z3904⟩,⟨(R Z1037 u92 92),(R u101 Z1937 101),Z2806,Z4065⟩⟩,⟨⟨Z190,(R u121 Z1271 121),(R (R Z2192 u44 44) u171 171),(R u121 Z3150 121)⟩,⟨(R u76 Z602 76),(R Z1603 u79 79),(R u15 Z2400 15),Z3522⟩,⟨Z898,Z1813,(R Z2620 u179 179),Z3949⟩,⟨Z1076,(R Z1983 u167 167),(R u120 Z2892 120),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4089,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u30 (R u21 Z1085 21) 30),(R u101 Z1995 101),(R u120 Z2904 120)⟩,⟨Z288,(R u30 Z1293 30),(R (R Z2218 u75 75) u108 108),(R u62 (R u30 Z3178 30) 62)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z1641,Z2413,Z3559⟩,⟨Z921,Z1821,Z2643,Z3954⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u120 Z2045 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z377 u136 136),(R u91 (R Z1393 u75 75) 91),(R u101 Z2313 101),Z3263⟩,⟨Z715,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z946,(R Z1870 u108 108),Z2676,Z4006⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,(R u57 Z2074 57),(R u121 Z2945 121)⟩,⟨(R Z455 u75 75),(R u30 Z1511 30),(R u62 Z2348 62),Z3352⟩,⟨(R u15 Z781 15),Z1753,Z2547,Z3823⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101),Z4036⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1226 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u76 Z497 76),(R u15 Z1563 15),(R u15 Z2386 15),Z3491⟩,⟨(R u76 Z821 76),Z1788,Z2592,Z3909⟩,⟨(R u21 Z1046 21),Z1957,(R Z2830 u56 56),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u120 Z2909 120)⟩,⟨(R Z298 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2222 u75 75),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z643 u5 5),(R (R Z1655 u92 92) u94 94),Z2425,Z3604⟩,⟨Z925,(R (R Z1842 u44 44) u164 164),Z2647,Z3981⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u120 Z2049 120),(R u121 Z2933 121)⟩,⟨Z402,(R u30 (R u21 Z1456 21) 30),Z2330,(R u120 Z3310 120)⟩,⟨(R u15 Z727 15),Z1726,(R Z2482 u108 108),Z3689⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2683,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R u121 Z2096 121),(R (R Z2998 u124 124) u126 126)⟩,⟨Z477,(R u62 (R u30 Z1515 30) 62),Z2366,Z3390⟩,⟨Z791,Z1758,Z2560,Z3866⟩,⟨Z1018,(R u37 Z1911 37),(R u62 Z2770 62),Z4040⟩⟩,⟨⟨Z180,Z1235,(R Z2166 u108 108),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u76 Z501 76),(R u91 Z1580 91),Z2390,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),Z1798,Z2606,Z3917⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u120 Z2840 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2022,(R u57 Z2921 57)⟩,⟨(R (R Z350 u69 69) u79 79),(R Z1338 u92 92),(R u37 Z2287 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u30 Z674 30),Z1659,Z2435,Z3635⟩,⟨Z929,Z1851,(R u60 Z2655 60),Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R u120 Z2054 120),(R u121 Z2937 121)⟩,⟨Z406,(R u85 Z1488 85),(R u62 Z2339 62),Z3319⟩,⟨(R u15 Z733 15),Z1732,(R Z2486 u108 108),Z3765⟩,⟨(R u91 Z979 91),(R u101 Z1892 101),(R u120 Z2692 120),Z4024⟩⟩,⟨⟨⟨Z147,Z4160,Z147,Z147⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z481 u12 12),(R u62 (R u30 Z1519 30) 62),(R Z2376 u126 126),Z3418⟩,⟨(R Z803 u12 12),Z1765,(R (R Z2566 u58 58) u178 178),Z3900⟩,⟨Z1028,(R u101 Z1933 101),(R u120 Z2792 120),Z4044⟩⟩,⟨⟨(R u76 Z185 76),(R Z1256 u27 27),Z2170,(R u57 Z3124 57)⟩,⟨Z510,Z1588,(R u15 Z2395 15),Z3517⟩,⟨Z894,Z1808,(R Z2616 u179 179),Z3946⟩,⟨(R u85 Z1068 85),(R u37 Z1971 37),Z2858,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨Z363,(R (R u91 Z1389 91) u92 92),(R u101 Z2304 101),Z3259⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z934 u81 81),(R Z1866 u108 108),(R u60 Z2662 60),Z3999⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1187,Z2059,(R u121 Z2941 121)⟩,⟨(R u1 Z415 1),(R u62 (R u30 Z1504 30) 62),(R u62 Z2343 62),Z3325⟩,⟨(R (R u15 Z749 15) u143 143),Z1749,Z2511,Z3816⟩,⟨Z989,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z4028⟩⟩,⟨⟨(R Z163 u12 12),Z1222,Z2135,(R u121 Z3036 121)⟩,⟨Z491,(R u15 Z1556 15),(R Z2381 u126 126),Z3471⟩,⟨Z817,Z1774,Z2588,Z3905⟩,⟨(R Z1039 u92 92),(R u101 Z1938 101),Z2823,Z4066⟩⟩,⟨⟨(R Z272 u5 5),(R u121 (R u91 Z1274 91) 121),(R (R Z2193 u44 44) u171 171),(R Z3155 u126 126)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1606,(R u15 Z2401 15),Z3524⟩,⟨Z899,Z1814,Z2627,Z3950⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u120 Z2893 120),Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
