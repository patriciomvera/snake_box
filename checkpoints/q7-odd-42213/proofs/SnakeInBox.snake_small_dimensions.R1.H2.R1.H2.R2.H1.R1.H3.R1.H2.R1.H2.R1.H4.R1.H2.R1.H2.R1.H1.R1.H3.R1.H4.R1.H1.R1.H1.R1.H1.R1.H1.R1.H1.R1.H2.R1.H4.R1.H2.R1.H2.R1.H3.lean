import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2700077 : Store4 := (node (node (node (node (node (lf 155653) (lf 16845889723) (lf 17114783927) (lf 155653)) (node (lf 801725406134829203) (lf 141300197744817) (lf 3277119) (lf 801725406134829203)) (node (lf 55528894275589) (lf 14027448465) (lf 1925204) (lf 55528894275589)) (node (lf 3154436111) (lf 9076843046387410583718) (lf 3154436111) (lf 3154436111))) (node (node (lf 4630814725) (lf 139100906021045) (lf 9335178535360133824700) (lf 4630814725)) (node (lf 1237139) (lf 15369609413) (lf 3342703) (lf 1237139)) (node (lf 56628540137479) (lf 14832853147) (lf 138553901154406) (lf 56628540137479)) (node (lf 35737416572945) (lf 909419) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1122313) (lf 35738356211759) (lf 17249050817) (lf 1122313)) (node (lf 14966595735) (lf 1053962173398220994) (lf 1278059) (lf 14966595735)) (node (lf 468396903785332744) (lf 69825498701915) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 12550840499) (lf 1957999) (lf 12550840499) (lf 12550840499))) (node (node (lf 112710479126669) (lf 17114341567) (lf 3326231) (lf 112710479126669)) (node (lf 12953329809) (lf 7449747535) (lf 12214501430) (lf 12953329809)) (node (lf 4094042157) (lf 59380608049220) (lf 4094042157) (lf 4094042157)) (node (lf 1499191) (lf 1153051262549885104) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1335429) (lf 68723839311931) (lf 16980598971) (lf 1335429)) (node (lf 1243022085866012676) (lf 1153027620231151776) (lf 3260747) (lf 1243022085866012676)) (node (lf 99517145063557) (lf 14027432081) (lf 786518) (lf 99517145063557)) (node (lf 4058562945784431820814) (lf 66527500755045) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 13221798021) (lf 139101174472885) (lf 8523726910) (lf 13221798021)) (node (lf 12282159239) (lf 1630279) (lf 10470162448) (lf 12282159239)) (node (lf 127005338443943) (lf 68725987057755) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953460911) (lf 68726792429645) (lf 12953460911) (lf 12953460911))) (node (node (lf 9731907719) (lf 69823216672815) (lf 3227907) (lf 9731907719)) (node (lf 855771900466610318) (lf 7315529805) (lf 12215148598) (lf 855771900466610318)) (node (lf 1044931881915957412) (lf 12913153249393756520526) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1482805) (lf 13503584176538449985582) (lf 1482805) (lf 1482805))) (node (node (lf 11745239183) (lf 12819292335) (lf 3309861) (lf 11745239183)) (node (lf 319523) (lf 14027448519) (lf 12885590080) (lf 319523)) (node (lf 7315365933) (lf 9003074085041039229092) (lf 7315365933) (lf 7315365933)) (node (lf 3691298838) (lf 2007219) (lf 3691298838) (lf 3691298838)))) (node (node (node (lf 1335443) (lf 68723839311917) (lf 8389492828) (lf 1335443)) (node (lf 99516339626131) (lf 1614019) (lf 3277149) (lf 99516339626131)) (node (lf 125906229436549) (lf 696339) (lf 1925206) (lf 125906229436549)) (node (lf 12819226791) (lf 15638257893) (lf 12819226791) (lf 12819226791))) (node (node (lf 4764917767) (lf 103915996946589) (lf 9445881521099734106302) (lf 4764917767)) (node (lf 14698127515) (lf 15503843527) (lf 9664380944) (lf 14698127515)) (node (lf 127005875298439) (lf 68725987057741) (lf 127005875298439) (lf 127005875298439)) (node (lf 11879686313) (lf 16980484325) (lf 11879686313) (lf 11879686313))) (node (node (lf 9731907717) (lf 106115691405495) (lf 3318163) (lf 9731907717)) (node (lf 1318945) (lf 14832771277) (lf 1335382) (lf 1318945)) (node (lf 1044931881915941000) (lf 53332690051105) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 3557064724) (lf 17114718415) (lf 3557064724) (lf 3557064724))) (node (node (lf 6493974569610265067656) (lf 1581121) (lf 3195179) (lf 6493974569610265067656)) (node (lf 1859747) (lf 13893165199) (lf 1597524) (lf 1859747)) (node (lf 11611185293) (lf 1892455) (lf 11611185293) (lf 11611185293)) (node (lf 1107989974220161174) (lf 2056419) (lf 1107989974220161174) (lf 1107989974220161174)))) (node (node (node (lf 1409359877) (lf 106115557187765) (lf 9445872513900345131228) (lf 1409359877)) (node (lf 1237015) (lf 55531042086981) (lf 3309933) (lf 1237015)) (node (lf 30239724216359) (lf 51682885550102) (lf 15435874400) (lf 30239724216359)) (node (lf 8781505959783715618958) (lf 1908965) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 11208351879) (lf 9298023808194401697964) (lf 9408965512754617893054) (lf 11208351879)) (node (lf 6936696433977169445004) (lf 1486246157188972620) (lf 1278036) (lf 6936696433977169445004)) (node (lf 1384489) (lf 139103053652125) (lf 1384489) (lf 1384489)) (node (lf 12953460905) (lf 16980484269) (lf 12953460905) (lf 12953460905))) (node (node (lf 1384585) (lf 12953575607) (lf 3293461) (lf 1384585)) (node (lf 10805813393) (lf 8707854109071898083468) (lf 11274993704) (lf 10805813393)) (node (lf 1532067) (lf 53332488618016) (lf 1532067) (lf 1532067)) (node (lf 1098981675319574676) (lf 1153052362330144944) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 7674638256168252833928) (lf 35738289143856) (lf 3326251) (lf 7674638256168252833928)) (node (lf 29139809902597) (lf 1712209) (lf 786516) (lf 29139809902597)) (node (lf 3288719399) (lf 131407277777063) (lf 3288719399) (lf 3288719399)) (node (lf 12819341499) (lf 16980549861) (lf 12819341499) (lf 12819341499))))) (node (node (node (node (lf 155655) (lf 9224227824150620029082) (lf 16577781943) (lf 155655)) (node (lf 1220629) (lf 141300197728433) (lf 3293509) (lf 1220629)) (node (lf 88255274378863047984037892) (lf 14027448465) (lf 983124) (lf 88255274378863047984037892)) (node (lf 7449468967) (lf 9076870068535266164902) (lf 7449468967) (lf 7449468967))) (node (node (lf 11074084997) (lf 139100906021021) (lf 9445872510601273245884) (lf 11074084997)) (node (lf 12282159251) (lf 13758931077) (lf 3252619) (lf 12282159251)) (node (lf 88859811084653856798556166) (lf 14967070875) (lf 139653412798566) (lf 88859811084653856798556166)) (node (lf 97318524493969) (lf 1958123) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 22541129293831) (lf 69823350956087) (lf 3162371) (lf 22541129293831)) (node (lf 12819062927) (lf 1679437) (lf 16912711804) (lf 12819062927)) (node (lf 468400752277372936) (lf 53332690001999) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12148170899) (lf 69826438291535) (lf 12148170899) (lf 12148170899))) (node (node (lf 112710479093893) (lf 12819325111) (lf 3211553) (lf 112710479093893)) (node (lf 10805813393) (lf 6375989319) (lf 12214517814) (lf 10805813393)) (node (lf 7315267629) (lf 59380608049188) (lf 7315267629) (lf 7315267629)) (node (lf 34638307581975) (lf 2023669) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 1597573) (lf 68723570860085) (lf 17114816731) (lf 1597573)) (node (lf 1243039678052057092) (lf 9445602264933595480224) (lf 3293515) (lf 1243039678052057092)) (node (lf 125906229469349) (lf 1712273) (lf 15301640278) (lf 125906229469349)) (node (lf 11879702695) (lf 57731273498665) (lf 11879702695) (lf 11879702695))) (node (node (lf 1105927) (lf 106115557073053) (lf 8523595838) (lf 1105927)) (node (lf 87970997764232) (lf 56630687948871) (lf 10939924496) (lf 87970997764232)) (node (lf 100616656707719) (lf 68725718605909) (lf 100616656707719) (lf 100616656707719)) (node (lf 11879702673) (lf 68726792429613) (lf 11879702673) (lf 11879702673))) (node (node (lf 11342520455) (lf 11732417495893935570990) (lf 3252619) (lf 11342520455)) (node (lf 999903581619568790) (lf 6241755205) (lf 688163) (lf 999903581619568790)) (node (lf 8560081976655523119240) (lf 17114587355) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 33538661720085) (lf 17114718439) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 13892722831) (lf 140200551833775) (lf 3211559) (lf 13892722831)) (node (lf 1351843) (lf 14966989007) (lf 12885606464) (lf 1351843)) (node (lf 11879686309) (lf 8707908163813707907236) (lf 11879686309) (lf 11879686309)) (node (lf 34088551759894) (lf 2056439) (lf 34088551759894) (lf 34088551759894)))) (node (node (node (lf 1597587) (lf 68723570810925) (lf 8389492796) (lf 1597587)) (node (lf 10537312389) (lf 1630403) (lf 3211615) (lf 10537312389)) (node (lf 6641602578041397330052) (lf 745559) (lf 983126) (lf 6641602578041397330052)) (node (lf 11745419407) (lf 15638257893) (lf 11745419407) (lf 11745419407))) (node (node (lf 4765048839) (lf 139100905971885) (lf 9445881521099733975230) (lf 4765048839)) (node (lf 14698373275) (lf 15503777927) (lf 126453501706256) (lf 14698373275)) (node (lf 6715398561535624495238) (lf 68725718556749) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106114751766673) (lf 15906676941) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11342520453) (lf 12953575611) (lf 3326211) (lf 11342520453)) (node (lf 53330676293649) (lf 15906513101) (lf 1335392) (lf 53330676293649)) (node (lf 10994736881380318609442) (lf 53332622934096) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 32988905898004) (lf 17114718383) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 7674566190327676371080) (lf 35738356260913) (lf 3244331) (lf 7674566190327676371080)) (node (lf 1351717) (lf 16040845519) (lf 1597526) (lf 1351717)) (node (lf 15906218149) (lf 60480119693382) (lf 15906218149) (lf 15906218149)) (node (lf 1107986125593821334) (lf 2056371) (lf 1107986125593821334) (lf 1107986125593821334)))) (node (node (node (lf 2483101701) (lf 106115557187741) (lf 9445872513900345131196) (lf 2483101701)) (node (lf 47832446984211) (lf 55531042021381) (lf 3342701) (lf 47832446984211)) (node (lf 30239321546759) (lf 6376104027) (lf 876640) (lf 30239321546759)) (node (lf 1450033) (lf 15638241449) (lf 1450033) (lf 1450033))) (node (node (lf 11208417415) (lf 1564735) (lf 17249067261) (lf 11208417415)) (node (lf 8117288054694580748428) (lf 1925325) (lf 1278038) (lf 8117288054694580748428)) (node (lf 26940786663461) (lf 138553297944780) (lf 26940786663461) (lf 26940786663461)) (node (lf 11879653521) (lf 15906480301) (lf 11879653521) (lf 11879653521))) (node (node (lf 86321394720901) (lf 140200686117047) (lf 3211543) (lf 86321394720901)) (node (lf 12953329821) (lf 1695823) (lf 12080283700) (lf 12953329821)) (node (lf 1053944579064430754) (lf 15504023779) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1098977826827436180) (lf 1071986469257216176) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 1543675923) (lf 35738289143840) (lf 3178813) (lf 1543675923)) (node (lf 55528894308389) (lf 53331750412305) (lf 15301640276) (lf 55528894308389)) (node (lf 4228259887) (lf 9076870068535266394310) (lf 4228259887) (lf 4228259887)) (node (lf 12685107379) (lf 16980549813) (lf 12685107379) (lf 12685107379))))) (node (node (node (node (lf 1161947396767268868) (lf 1548349) (lf 17114833147) (lf 1161947396767268868)) (node (lf 46732801122323) (lf 869299194305052832) (lf 3293511) (lf 46732801122323)) (node (lf 88255274414894044026257412) (lf 1712333) (lf 16912449620) (lf 88255274414894044026257412)) (node (lf 4228243471) (lf 9076870067985174806694) (lf 4228243471) (lf 4228243471))) (node (node (lf 11074117765) (lf 106115557138605) (lf 2089087) (lf 11074117765)) (node (lf 1237127) (lf 15369543813) (lf 3187075) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1810525) (lf 16912449643) (lf 88859811120685952352403462)) (node (lf 11879702697) (lf 2056427) (lf 11879702697) (lf 11879702697))) (node (node (lf 22541129293829) (lf 69823350956079) (lf 3187075) (lf 22541129293829)) (node (lf 14966546575) (lf 5436448837) (lf 17046929534) (lf 14966546575)) (node (lf 468400752277356552) (lf 69825498701911) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 12550856883) (lf 69826438291503) (lf 12550856883) (lf 12550856883))) (node (node (lf 112711552966797) (lf 140200551866551) (lf 3178789) (lf 112711552966797)) (node (lf 12953329821) (lf 7449731143) (lf 125356540198966) (lf 12953329821)) (node (lf 4094009381) (lf 57181383196708) (lf 4094009381) (lf 4094009381)) (node (lf 4161200166) (lf 2056437) (lf 4161200166) (lf 4161200166)))) (node (node (node (lf 1335431) (lf 35738221977645) (lf 17114816699) (lf 1335431)) (node (lf 10537312403) (lf 1153027620231053472) (lf 3342667) (lf 10537312403)) (node (lf 99517413499013) (lf 712789) (lf 15435874390) (lf 99517413499013)) (node (lf 12819243183) (lf 66527500754985) (lf 12819243183) (lf 12819243183))) (node (node (lf 1543577607) (lf 139101174472877) (lf 69826371108926) (lf 1543577607)) (node (lf 10537361555) (lf 56630687883271) (lf 13087408144) (lf 10537361555)) (node (lf 127005875314855) (lf 53332555767885) (lf 127005875314855) (lf 127005875314855)) (node (lf 106114751766697) (lf 13429720636300764741676) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1122439) (lf 11732696719620923932718) (lf 3260675) (lf 1122439)) (node (lf 999903581619568782) (lf 7315497029) (lf 1335380) (lf 999903581619568782)) (node (lf 1044928033423917192) (lf 17114587343) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4026966052) (lf 16040911055) (lf 4026966052) (lf 4026966052))) (node (node (lf 927837190414786694) (lf 17114325175) (lf 3227943) (lf 927837190414786694)) (node (lf 1368227) (lf 16040730831) (lf 126456722931776) (lf 1368227)) (node (lf 12685025453) (lf 9003056068993060733092) (lf 12685025453) (lf 12685025453)) (node (lf 855784546461073558) (lf 2023651) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 873787397950718084) (lf 11658630518499585720364) (lf 8389361724) (lf 873787397950718084)) (node (lf 12147990677) (lf 1859779) (lf 3318163) (lf 12147990677)) (node (lf 8412490009117514285188) (lf 712723) (lf 16912449622) (lf 8412490009117514285188)) (node (lf 16040583343) (lf 1908967) (lf 16040583343) (lf 16040583343))) (node (node (lf 10134560903) (lf 139100905971869) (lf 9445881521099197104318) (lf 10134560903)) (node (lf 121506572230797) (lf 1035941177349128326) (lf 1335452) (lf 121506572230797)) (node (lf 8486285992611741450374) (lf 12839492372788973043788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953460909) (lf 15906676909) (lf 12953460909) (lf 12953460909))) (node (node (lf 1122437) (lf 140200686117051) (lf 3350935) (lf 1122437)) (node (lf 158333969637392) (lf 14832738501) (lf 17046986878) (lf 158333969637392)) (node (lf 1532077) (lf 53332622934048) (lf 1532077) (lf 1532077)) (node (lf 846776247694688404) (lf 140203773452463) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 7674638256168252850316) (lf 35738356260897) (lf 3260715) (lf 7674638256168252850316)) (node (lf 29140078370853) (lf 14966972559) (lf 1597536) (lf 29140078370853)) (node (lf 15906349229) (lf 60480119693350) (lf 15906349229) (lf 15906349229)) (node (lf 1107989974220062870) (lf 1859763) (lf 1107989974220062870) (lf 1107989974220062870)))) (node (node (node (lf 2483200005) (lf 139101174472891) (lf 9445872513900345000124) (lf 2483200005)) (node (lf 47832446984199) (lf 1459212463857246212) (lf 3211631) (lf 47832446984199)) (node (lf 56628540153895) (lf 14967087323) (lf 126459138850916) (lf 56628540153895)) (node (lf 35737416622121) (lf 1908905) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13355901063) (lf 35738356244535) (lf 141304359002305) (lf 13355901063)) (node (lf 8117414157133615939732) (lf 1925327) (lf 1278048) (lf 8117414157133615939732)) (node (lf 216195324652584968) (lf 121510666272924) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 12953460881) (lf 139104127590605) (lf 12953460881) (lf 12953460881))) (node (node (lf 95117487743109) (lf 12953575599) (lf 3277079) (lf 95117487743109)) (node (lf 1319057) (lf 5436465223) (lf 12080300084) (lf 1319057)) (node (lf 1417261) (lf 1876069) (lf 1417261) (lf 1417261)) (node (lf 9002857884217955877012) (lf 1153052362329948336) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 172051) (lf 35738289045536) (lf 3277117) (lf 172051)) (node (lf 55528088969221) (lf 53331750395921) (lf 15435874388) (lf 55528088969221)) (node (lf 7449485359) (lf 9076870068535266394278) (lf 7449485359) (lf 7449485359)) (node (lf 12685107355) (lf 16443547829) (lf 12685107355) (lf 12685107355))))) (node (node (node (node (lf 1106053) (lf 35738222026805) (lf 16980599003) (lf 1106053)) (node (lf 46732801122309) (lf 1153027620231151792) (lf 3195211) (lf 46732801122309)) (node (lf 99517413531813) (lf 14027432081) (lf 17046683732) (lf 99517413531813)) (node (lf 7449600047) (lf 1908841) (lf 7449600047) (lf 7449600047))) (node (node (lf 11074183301) (lf 106115557138589) (lf 8523726942) (lf 11074183301)) (node (lf 1499287) (lf 1026932878448541828) (lf 3219847) (lf 1499287)) (node (lf 96218610196615) (lf 53332555817045) (lf 96218610196615) (lf 96218610196615)) (node (lf 106114751783057) (lf 1941613) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 9731907719) (lf 69823216705591) (lf 3195139) (lf 9731907719)) (node (lf 12819030159) (lf 6241787981) (lf 12080930868) (lf 12819030159)) (node (lf 792726454291169416) (lf 69825498701903) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12282388627) (lf 13503516619794991923246) (lf 12282388627) (lf 12282388627))) (node (node (lf 9731956871) (lf 17114325179) (lf 3227941) (lf 9731956871)) (node (lf 303139) (lf 7449862223) (lf 126456051843126) (lf 303139)) (node (lf 7315234853) (lf 9003074085041039229124) (lf 7315234853) (lf 7315234853)) (node (lf 4161200150) (lf 2007267) (lf 4161200150) (lf 4161200150)))) (node (node (node (lf 1597575) (lf 68723839311925) (lf 2072701) (lf 1597575)) (node (lf 12147925139) (lf 1153027620096835744) (lf 3293521) (lf 12147925139)) (node (lf 125906229502117) (lf 745557) (lf 876630) (lf 125906229502117)) (node (lf 16040468655) (lf 66527500738601) (lf 16040468655) (lf 16040468655))) (node (node (lf 2617434119) (lf 139101174472861) (lf 9445881521099734106334) (lf 2617434119)) (node (lf 12550643867) (lf 1468220762757849094) (lf 9664364560) (lf 12550643867)) (node (lf 127005875364007) (lf 68725987057749) (lf 127005875364007) (lf 127005875364007)) (node (lf 97318390276241) (lf 13429788191944845393964) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 9731907717) (lf 11732696719070832541742) (lf 3293443) (lf 9731907717)) (node (lf 999903581619536014) (lf 7315628109) (lf 704547) (lf 999903581619536014)) (node (lf 1044931881915957384) (lf 139652943790286) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4026966036) (lf 16040911023) (lf 4026966036) (lf 4026966036))) (node (node (lf 1187857) (lf 17114325167) (lf 3162411) (lf 1187857)) (node (lf 1466531) (lf 14027448463) (lf 139650862661696) (lf 1466531)) (node (lf 12684992677) (lf 9003074085041038983332) (lf 12684992677) (lf 12684992677)) (node (lf 1107989974220161190) (lf 2023603) (lf 1107989974220161190) (lf 1107989974220161190)))) (node (node (node (lf 1089541) (lf 11658900736126696767532) (lf 68726725247036) (lf 1089541)) (node (lf 12147925125) (lf 1613893) (lf 3178861) (lf 12147925125)) (node (lf 1368103) (lf 50583239688212) (lf 17046683734) (lf 1368103)) (node (lf 16040452239) (lf 15638257833) (lf 16040452239) (lf 16040452239))) (node (node (lf 11208302727) (lf 139100905906333) (lf 9445881518900173848766) (lf 11208302727)) (node (lf 121508719763613) (lf 1044949476048404616) (lf 12215091254) (lf 121508719763613)) (node (lf 8486322024707295297670) (lf 139103053766813) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11879686289) (lf 16980484301) (lf 11879686289) (lf 11879686289))) (node (node (lf 1187977) (lf 106115691372719) (lf 3178773) (lf 1187977)) (node (lf 1319069) (lf 15906611405) (lf 11274977320) (lf 1319069)) (node (lf 1925293) (lf 53332622835744) (lf 1925293) (lf 1925293)) (node (lf 1098981675319574692) (lf 1153052362330144976) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 7674638256168252850312) (lf 35738221944865) (lf 3309867) (lf 7674638256168252850312)) (node (lf 55528357437477) (lf 16040714383) (lf 704596) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 57181517430822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4228358203) (lf 1126035163149254834) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 4630683653) (lf 103916399665309) (lf 9445872513899808129212) (lf 4630683653)) (node (lf 1252047976952643590) (lf 1459221259950268420) (lf 3285391) (lf 1252047976952643590)) (node (lf 56628540203047) (lf 16846135515) (lf 15435915366) (lf 56628540203047)) (node (lf 35737416605737) (lf 893035) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13356032135) (lf 69823350956091) (lf 17249067201) (lf 13356032135)) (node (lf 8117414157133615890572) (lf 1925339) (lf 15436316774) (lf 8117414157133615890572)) (node (lf 468400752277372964) (lf 1826911) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12282405043) (lf 139104127393965) (lf 12282405043) (lf 12282405043))) (node (node (lf 95118293082253) (lf 140200686117039) (lf 3293463) (lf 95118293082253)) (node (lf 1581217) (lf 6376005711) (lf 13087719478) (lf 1581217)) (node (lf 3288703013) (lf 59930162274341) (lf 3288703013) (lf 3288703013)) (node (lf 1098981675319459988) (lf 1153052362061512880) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 10134659219) (lf 35738154827808) (lf 3211583) (lf 10134659219)) (node (lf 55528894341157) (lf 1513254010252525584) (lf 876628) (lf 55528894341157)) (node (lf 4228243495) (lf 8781695141208057757862) (lf 4228243495) (lf 4228243495)) (node (lf 16845873339) (lf 17114783975) (lf 16845873339) (lf 16845873339))))))
set_option maxRecDepth 65536 in
private def p2700077 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b60f683ef03e9 0x7560ea83e903bd 0x56a0efc1bf03e1 0x107a0fac25504be) (w 0x76212ac42307ca 0xf9c1b7441f844e 0x65c036436b86d6 0xfbc1fa837c832f)) (q (w 0x2b404880b886df 0x28405280148847 0x14a61f181d88a4f 0x14ae28283b109f5) (w 0x94e129825d02b5 0x121a12ec3d30331 0x9b40f84487894e 0xec41b3452d8802))) (q (q (w 0x14c6202841a8a5f 0x322299c2430855 0x116c04f453581ae 0x6140c081e48a6f) (w 0x616228845e8303 0xae423b84950915 0x70c0ec445182a6 0x14e60dc828688bf)) (q (w 0x14ee06f82610519 0x11e60a9845508f1 0x14f611a83fb0839 0x14fe25c809509b5) (w 0x11822a0c1bf03b1 0x5ac0ad446188aa 0xce41db82548a87 0x151e11a81d88a8b)))) (q (q (q (w 0x7ca132c26502b5 0x11dc0a945498802 0x6b4083815088ef 0x152e0dc828c835b) (w 0x153626884f30a4d 0x149e27884cd0a4d 0x151e0df83fb0a8d 0x9fa18fc31f07ed)) (q (w 0x90c0f2454f81a2 0xc8e191834e8aa3 0xd3e15c84870939 0x10142174553878e) (w 0x11cc2518448885f 0x8cc0ad4555800a 0xef41b345578442 0x88c11b815a8ab3))) (q (q (w 0x156e07d83648447 0x117a229c45508a5 0x8ec21544558122 0x157607d813e88bf) (w 0x10522afc1c502b5 0x83c20a4561865e 0x159612882888ac7 0xf6417483bb0581)) (q (w 0x56a174c29307be 0xbe41ac4567881a 0x158e19785628ad3 0x112622584490009) (w 0x1042225c0af0195 0x157c0f8456b859a 0x75a2afc0ed025e 0x15540a9456d837e))))) (q (q (q (q (w 0x11ce23981528aab 0x56a10cc21902b5 0xda2118c231043e 0x5bc0ec456f8762) (w 0x111422180048ae3 0xe961d285668887 0x1116205834b0871 0x10c22b3c1c50405)) (q (w 0xd141aa4573880a 0x20605680808aeb 0x3222bbc2670871 0x68413f4579815a) (w 0xae424384928af7 0x7f60fe8238890f 0x1b211cc40d0aed 0x89410c406d8326))) (q (q (w 0xf7c16983d88433 0xa240d3821885a7 0x6a414643df851a 0x15de03480768927) (w 0x56a2bec05f017d 0x8ac0ad457f87aa 0x6d4147421b8436 0x70408a81d68b03)) (q (w 0xfc0f9415582aa 0xf14228403d807a 0x95c10d45838786 0x15922c2c28d051e) (w 0x6d40d4815b0436 0x8942c045658b0a 0xa3c0da82528b03 0x2a409a45858512)))) (q (q (q (w 0x7bc0f880ed0316 0x10c41bc81ee8b0f 0x62c146437984b6 0x1626112821904a6) (w 0xa2414781b304a5 0x69c03481988367 0x89410c858904a6 0x2bc10141998366)) (q (w 0x100412d81ee834f 0x162e1d8841a8b13 0x15da2a1c18d0a85 0x7d424942838506) (w 0x114e22980048927 0x33a2c6c13103e5 0x9ac132458f80d2 0xff408881da84cb))) (q (q (w 0x77c0c881f28b23 0x100c0ef4593837e 0x15c62b881da8b2b 0x77a2cbc18b03d9) (w 0x10c22ccc25b0802 0x8740ad459b874a 0xfcc218459d845a 0x95c2cb828c8b3f)) (q (w 0x168612c81ec8b2f 0x10dc21983d30749 0x6fc053852c8b47 0x10d41f584368b4b) (w 0x940b88114886b 0x5c617b8196804b 0x92036c03900d9 0xa4c15a402581d6)))))) (q (q (q (q (q (w 0xa9e14882a6832f 0x4da099c0ed0265 0x3b409a413781da 0x4560758114826b) (w 0x150a089c0eb0225 0x25420f42b581d6 0xebe1cf83ae883f 0x14a21d6c39f0759)) (q (w 0x3a4092443787de 0x3a60748122824b 0xf1a091c3a10791 0x39c08143c78742) (w 0x39e07381048207 0xba2082c4030abd 0x5640aa415782ae 0x56607081b282ab))) (q (q (w 0x160a0d9c40106f1 0x3840cc42e98742 0xde622780048333 0x121e4c4470009) (w 0x11bc0a94005889a 0x11362388152888f 0xae20a9c47502a5 0x122c15c444f8912)) (q (w 0xae624682b888df 0xf22223c4a5088d 0x129c22643c9894e 0x119e2518466889b) (w 0x12236c4a308d9 0x127c0a94005893e 0x113e24f844e82a7 0x120a22cc49508b1)))) (q (q (q (w 0x12542424471892a 0x120e24a848e88eb 0x11ba1bcc49506f1 0xa4400a446f892a) (w 0xa4e14980148523 0x5214ac2950029 0x13cc00a448589e2 0x122e26f80148913)) (q (w 0x52246c4f50029 0x4c1604015895a 0x2e00582c08027 0xa52007c00f0581) (w 0x1334242429581e2 0x121626884888583 0x1232244c4c90915 0x12ac00a448b89a6))) (q (q (w 0x41608281ec802b 0x75a246c0fb0399 0x9e0aa81c1004e 0x960ea8025017d) (w 0x20c0ea80f306c9 0x10142194155862e 0x3cc08b813e891f 0x70401381d8892b)) (q (w 0x127e11d8284804f 0xdd2251c3410855 0x7040d344a5823a 0xc9c1a08354894f) (w 0x12ae03380ce864f 0x7a208ac16b0229 0x31403a44ad8236 0x16c02880788993))))) (q (q (q (q (w 0x1c602f807080a3 0x149226fc2590509 0x852278c39f0826 0x54c240421588f6) (w 0x10a223dc1f7049a 0x123a279c17b02fa 0x168a27ac43b04da 0x10fc12d8287044a)) (q (w 0x150e1cf84108a53 0xd822afc161082d 0x105214cc3a90532 0xc41bb43a98412) (w 0x5f40bc83748063 0xb8c173837282f3 0xc601780308b07 0x109a2d3c23f0855))) (q (q (w 0x16a61a3835705c2 0xa422d5c23f04f5 0x740a040298052 0x157e0b1855e8523) (w 0x16b6202843b0839 0xd82014c0eb0051 0x10aa162c2c50592 0xee42984361868e)) (q (w 0x1d2119c3fb0466 0x10422d7c06b0606 0x12841e342c98592 0x17c1dc81768b63) (w 0xe541e5837c82ef 0x16ae10485aa8b67 0x16d60ce819f08ed 0xdf22dbc24504f9)))) (q (q (q (w 0x8ca2dcc3cf025e 0x6d42d145bb8876 0x10fc200825b0a52 0x2c00784848a53) (w 0xa1a288c5110026 0x120412745a384b2 0x12061028414849f 0x10ec11982650865)) (q (w 0x169c2284233880a 0x16fe20484208b7b 0x6d40d481f50b35 0xb941bb459b887e) (w 0x170608e838b094a 0x166c1ca83cb05a5 0x106a2e1c43f0796 0xee420d45c58812))) (q (q (w 0xa22e3c15b0aae 0xd0423745c9801e 0x65410c45cb868e 0x3840ac819907be) (w 0x56617e835881c3 0x6a40ad4195865a 0x3ac0eb4199836a 0x12040aa42fd81de)) (q (w 0x12d411382fc82ab 0x12d612181e687bf 0x10c22e6c061017d 0x1a403a45cf87a6) (w 0x9bc21845d18356 0x84413f45d387a6 0x5e60bc827c8bab 0xaba2c1c58306ad))))))) (q (q (q (q (q (q (w 0x11c424c42af8066 0x79214fc3ad053e 0x7a224cc241023e 0xb741b945d78242) (w 0xb862c182dd85c2 0x15ca2c1c20f0825 0xec420c45d98802 0x167414445db87f2)) (q (w 0x165e05382590b2e 0x166a2c6c4030b19 0xf822cdc3ff0796 0x10f42b945dd8766) (w 0x165e2208596887b 0x177e2c081f50511 0x4d22f0c2f9056d 0x1e20c9c1930806))) (q (q (w 0x43c1b445e380be 0xd6c1b443b5876a 0xf542cf85888bcb 0xec09a459f825e) (w 0x17a60c581348bcf 0x17ae108855f04fd 0x10d22f6c11d03d1 0xac41bd45ef87a6)) (q (w 0x162e1fc858a8be3 0x10d22f9c1b90a75 0x174a1e8c3d1069a 0x90c13c45d3880a) (w 0x17de06f82888beb 0x15422fcc1a104f9 0xd1429945fb823a 0x17fe12982848bfb)))) (q (q (q (w 0x7322e2c3b10b89 0x18403c4601841e 0x8d42c546038612 0xbb41ec4605880a) (w 0x10ec2e942ed87c2 0xec421d84188ba7 0x48a303c3f9080a 0x100427a46098306)) (q (w 0x6fc1fe81da89eb 0x42c04781da8c17 0x11b4092460d87fa 0x2c00982c0824b) (w 0x129a236c501001e 0xe9411884a784ce 0x183e0db81ab02b6 0x184604780970581))) (q (q (w 0x184e04680930581 0xdea30ac40303dd 0xffc1c1461787fe 0x92422846198796) (w 0x88c2df461b848e 0x9942ec45bf82b6 0x187605381ec8bb3 0x2aa30fc2130829)) (q (w 0x12b4081462180ae 0x11cc1bc8467013a 0x25c2c8462388ee 0x18961db85308b23) (w 0x189e1e583ff0ae5 0x132a314c345084d 0x37c2ff44cb861a 0x160424982188bff))))) (q (q (q (q (w 0x132c26744938bbe 0x133e02c80aa8997 0x15122c0c3d30b39 0x10ec31345df845e) (w 0x177e22085de8c4f 0xc2315c38906ed 0xfe42e2462d8712 0x181621d86048b8b)) (q (w 0x8ca317c38906c5 0xffc2e142338802 0x124e21f84928b87 0x171a2cfc4030b3d) (w 0xe2c25245c787f6 0xdfc1f68382894b 0xe0e0e1860c86ff 0x167a2e1c2bb0b85))) (q (q (w 0xccc164426b84d6 0xe341c7851c8b3f 0x183607d81d08a3b 0x156a2e4c0130b91) (w 0xc42aa46318712 0x7340bd81f700f6 0x7940f4813f03a2 0x7322aac4cb023a)) (q (w 0x4742aa813f02c2 0x155400c81d08aab 0x3ec08e838b0282 0x18ce25283a10aab) (w 0x14f2080c10103a1 0x10da29ec407066e 0x5f41ba4437812a 0x18de04d81e88c6b)))) (q (q (q (w 0x132c22184570111 0x39e23280e68113 0x10521d1c3a30afd 0xbc04f457f8422) (w 0xd5231cc1e703ca 0xba2163c357058e 0x132c22142e98996 0x1626580048887)) (q (w 0x114a1e4c4cb0791 0x132c22444538996 0xde626583788893 0x11e223bc4cb08ed) (w 0x132c23944798996 0x111e265844688e7 0x54a226c4cb0899 0x132c2de41538996))) (q (q (w 0x114626584508b7b 0x11ea2dac4cb0b69 0x132c30d447b8996 0x132e26586228c37) (w 0x11da227c44f0921 0xb341d7449186f2 0x5cc0b583da875f 0xedc18283d682e7)) (q (w 0x114e22982b887af 0x10f2311c3b107c1 0x54c127443d8b02 0x160607f81cc849f) (w 0xf1a044c07b0111 0xfd410143c782fa 0xd14215463b87e2 0x18fe1c8837c8c7b)))))) (q (q (q (q (q (w 0xaf415d830d0a21 0x79215dc501057e 0x4740a142bd823a 0x140615485e0857f) (w 0x6fc0ef85e703dd 0x179e1ff84308bc3 0x2aa2d8c4790b61 0x29c0ef40938126)) (q (w 0x45c0f246418806 0xd8a322c23b0c87 0x11e20b2c16502d2 0x14da323c207041a) (w 0xab41bb45378792 0x1926195841086ef 0x109a174c32905d1 0xde2325c3470786))) (q (q (w 0x111c24b462d8c5a 0x3f414d8364892f 0xa6e0c1847881fb 0x46e239811b0891) (w 0x1936074844d08d5 0x916122823f08ed 0x11ca0acc33102b1 0x4841bb464f847a)) (q (w 0x5fc0c3837486ef 0x79409d81cc8ca3 0x1422e413b84f2 0x71c04040058c72) (w 0x117606985f88103 0x11222fcc3f906d1 0xb942134653810e 0xbc4033819685cb)))) (q (q (q (w 0x189a0cbc2b700ee 0xb141ac42b784da 0xbc61d58412858b 0x11f2126c47f0499) (w 0x5840a9c21702a6 0xf54137857282c3 0x2542a3421787fe 0x496092847287ab)) (q (w 0xe0223ec25b03e1 0x6414841318262 0x6400e81448523 0x151e1ca86188033) (w 0xe441e5835b0c2d 0x11f6200847c8c2f 0x74230cc20b0399 0x10e232ac08701f2))) (q (q (w 0x7ba17bc0cf05ee 0x50a0f7c0ef01da 0xf2c31f40418082 0x64a21cc3ff06b6) (w 0x26c0f340398072 0x18dc08b84388327 0x7d615d81f48c7f 0x94a0adc2bb02b5)) (q (w 0xaec08242538576 0x88e15d8222820b 0x862118c2bb0461 0xaec10d42198576) (w 0x161615d85848437 0x99215ac2bb0569 0xaec2ce42658576 0x155e15d85568b3b))))) (q (q (q (q (w 0x3a005c2bb0015 0xaec009400f8576 0x8ce15d82328027 0x3822e3c2bb0b8d) (w 0xaec0cc40e18576 0x124e15d84928333 0x165a2cdc2bb0b35 0xaec2b245978576)) (q (w 0x176615d85d88acb 0x16fa307c2bb0c1d 0xaec2ff45bf8576 0x172615d85c88bff) (w 0x149215dc2bb0879 0x66c09f443d8a86 0xe4067452581e6 0x29c12c81ed03e2))) (q (q (w 0xff420f4039837e 0x195e12084768a87 0x19660c1817f0851 0x146a10ac4470429) (w 0x8ac0fa451b868a 0x10ca115c28d051e 0x29c136852d07e6 0x9bc2f7452d8802)) (q (w 0x196e137815a8bdf 0x1976103820d08ed 0x18261b986090c55 0x197e06b80dd0951) (w 0x2f402f80af02b5 0x40a330c223017e 0x42c2b6466388ca 0x98c0ad456d87fa)))) (q (q (q (w 0xfa40d3466584d2 0xf840c785568ccf 0xedc18283d70836 0x1914313418f87f6) (w 0xa9c0cb441b8a8e 0x8342c0405180a2 0x946128815a832f 0x942074c17f01d1)) (q (w 0x37c2cb425184ae 0x10a41e3827884af 0x1994225815a854f 0x98e13182b4878f) (w 0x109a2a3c1990515 0x85228dc3a10a36 0x15d210ac18702d2 0xf3c1be4575865e))) (q (q (w 0x56c1d284a68b03 0x19161cd8150894f 0x552050c0a10911 0x8c40ea4155865e) (w 0xa841b54489812a 0xf041bf46698766 0x28605280a08cd7 0xa4a336c0d305fd)) (q (w 0x62c09b403d807a 0xa4e08b81e8826f 0xeb224fc205093d 0x99c2254497892e) (w 0xab415584528897 0xab609084908557 0xdba229c2a90cd5 0xdbe30a81c50746)))))))) (q (q (q (q (q (q (q (w 0x68e0d781a302b5 0x6be11e82410921 0x56a1d1c23d0cad 0x66c02044918b02) (w 0xbcc24740418156 0xdfa179c4050862 0xee40fa437f879a 0x189c1dc82648863)) (q (w 0xa2c0d381988773 0x15602a8092891f 0xf62049c04d0155 0x166c1e586270862) (w 0xa94088836c8863 0x1606116825286db 0x66415082ed0b91 0xbb61b48367080e))) (q (q (w 0xa3a1b3c3f90add 0xfc4176428f81be 0xec41fc858b0b8a 0x2bc204856685db) (w 0xbb61cc82ec8813 0xf3e1ec83cf0b39 0xdfa2b3c5c50331 0xa842ac437f8562)) (q (w 0x107619b841c8ab3 0x15da2b7c26702b5 0xf342f845778356 0xd8e1c58362879b) (w 0x88c11b83d30bb1 0x101c19b84208b8b 0x114e08b84528b93 0x17922ecc2670cb5)))) (q (q (q (w 0xc0403945e58722 0x41633281048603 0x10622f8c2fb06ad 0x95220cc3bd0672) (w 0x956111815b077e 0xce4183806105b1 0x732183c3bd0542 0x6fc2c843bd81ea)) (q (w 0x28605380a0877f 0xdfa2c8c3990cd1 0xe2c2ad437f872a 0xdb61fe836c8ab7) (w 0xf322dcc4030b71 0xfe420c43cd872a 0xafe1c682be8833 0x10c2253c231094d))) (q (q (w 0x10ec2e24431887e 0x18d608f86348b8b 0x11561fd823508a9 0x10da01cc0df0071) (w 0x99c2e34437846a 0x14be1cc852e8caf 0xf1e332858f078d 0x101410b86570c4d)) (q (w 0x2c4065458f8876 0x196e1e084a48caf 0xcf40c6831d0869 0xec41cc818f07b2) (w 0x155c1e986050bb6 0x63e21d84050b16 0x7c2180c06b0601 0xf820f8c3ed07ea))))) (q (q (q (q (w 0xcf613f819b0ad2 0x3c009800b0529 0x3bc07681f28017 0x4e0ce85b6801f) (w 0x3e201800f0209 0x1da077c06b019d 0x41603580cf05d6 0x73a0c6c18d02b5)) (q (w 0xfd430a42958cba 0xaa41e0823b070a 0x100c18c84270856 0xbae22984268553) (w 0xc6210ec21d0331 0xce04e81e90066 0x3d607d80f50995 0x9fc13d823f0b69))) (q (q (w 0xf4e2e28544870b 0xfd622184570115 0xfd221ac0d90cc1 0x4640f24443862a) (w 0x19c03944538492 0x27604e84ac80e7 0x972256c3f90bc9 0xc8c067425d80d2)) (q (w 0x41603481050192 0x7d611681f50575 0xf42116c34d0bdd 0x8b42b742bb84c2) (w 0x58400c422d87a2 0x1704091416187ea 0x56a191c49d094a 0x29c2d0449d8356)))) (q (q (q (w 0xbf617e84c6894b 0x2aa19ac44f0669 0x6ac082444f808e 0xc94102833c820b) (w 0x8f422641ab8b16 0xec40d58606867b 0x1ec1fa41ab880a 0x12a606984a88997)) (q (w 0xcea2b4c2470855 0x2fc05c82d10642 0x55c0ad42d180f2 0x102c20685b906f6) (w 0xf2c2cd85e707e2 0x15ea0abc25b087e 0x46408d432181a6 0xfc61f286668237))) (q (q (w 0xdf41bd803f0265 0xfac1f781a686f7 0x136c18684dc834f 0x103618682c087d7) (w 0x36004800d09a2 0xe3c28544db8022 0x11b226ec4d90a26 0x1752236c511061a)) (q (w 0x6dc03c456f833e 0xfc21c457b8616 0x84c1de403f8c2e 0x168618684e0877b) (w 0xc3427545b589c6 0x81429f81d88b6f 0x7ec0d945c18392 0xa240b6815b074a)))))) (q (q (q (q (q (w 0x6ce12d826b051a 0x13e20fdc1c50331 0x58c09f426b861a 0x12b207bc0f706c6) (w 0x121c1a443a58762 0x101421d858a8693 0x2140438004890f 0x12b60428652800b)) (q (w 0xbf22eac1bd0509 0xbf6263822907f6 0xabe1ba82af06e5 0x9f21bac05f0171) (w 0xec2c444c78746 0x12122edc1bf0b32 0x12122f2c08f012e 0x121230ac0a30152))) (q (q (w 0x1212329c04f008e 0x5e2330c04b00a6 0x12403941798ca2 0x5a40b1827e8093) (w 0x58e105811a80e7 0xd641aa82df05fd 0x2ec0fe80be85ff 0x7f60138198817f)) (q (w 0x167e197859f06b1 0x10b6216835104f9 0x1772115c0e50455 0x16742b345dd860a) (w 0xbec1a945678352 0xc601885d685f7 0xb622b3c4410acd 0x109a031c2a300c6)))) (q (q (q (w 0x10540fb8411042a 0x19c03a41f78856 0xa8e121845c842b 0x28e05480a30581) (w 0x2a60fc816d0319 0x5b61f383e30b65 0x4c620182b30261 0x8042a0807f0b29)) (q (w 0xd6c20183f703fe 0x56a0c6c3fd037e 0xff41ad812f076a 0x7ca097c18d0022) (w 0x100c09781bf00fe 0xda40ba81dc80ff 0x1fc24883fd021e 0x100c008818d025e))) (q (q (w 0x121203fc1bf06b6 0x1632087c2c1061a 0xf408783810076 0x6fc1ad840306da) (w 0x361c8807f001a 0xee26b830d09b1 0xf6281830d0a25 0x5f4173831b0aa5)) (q (w 0x13c413c842b0852 0x10542c182cf081e 0x71415a407f841e 0xa9c167834e825f) (w 0x105418d84150826 0x5f6214842b05ce 0x17e20c6c0a5089d 0x3c407583b10732))))) (q (q (q (q (w 0x79c07481e881e3 0x10ac0c3842681d3 0x7e621f82ba830f 0x17720ffc3f90ab1) (w 0xce412a42018732 0xa9e22082ec84ab 0x16c20abc40102ad 0x3641e342b38742)) (q (w 0x3de1c580f6856b 0xaee10283a70825 0x732160c4db04c9 0xbb6109841302ce) (w 0xc6e285830d09f5 0xb6603283bb05b1 0x13f21a7c09703a9 0xb8c172436d861a))) (q (q (w 0xb9606b865685c7 0x17c2bd43818696 0xed607285648717 0xeee205834b0865) (w 0x6321e3c19b0c89 0xc3428a418d81ba 0x118431c43e78a0a 0xc3c18882b90c36)) (q (w 0xeac0b2841287ef 0x61e1a2818682cb 0x127214dc29b0941 0xeb432443ab836e) (w 0xd4a15cc49b0572 0x151a164c3310592 0x90422343ad8882 0x113e1d983da8867)))) (q (q (q (w 0x1212230c43f0a95 0x19c02e8621011e 0x94c03b8079018e 0x17626880e10502) (w 0x1742ea82830431 0x37c02b84d101c2 0x159c0fe405d8616 0x31e0dc822907f6)) (q (w 0x13441148441051e 0x6b424085fe81c3 0x6e42688059073a 0x3841f384f7065e) (w 0x124c1f541ad8a12 0x1644292820083fb 0xd6c1c8837a8403 0x161a10cc3ff0796))) (q (q (w 0x12ea0fdc28d03f6 0x189c2864281845e 0xa3e11483ea8507 0x193a165c2cb0ad5) (w 0x116404581930482 0x74081846908ce 0xce01984428327 0xdee1f483e5091d)) (q (w 0xbb421582c90c35 0x47c279818887cb 0x47e1248181078a 0xa7a0c0c20b0829) (w 0x104418b802106be 0x5fc156418983a2 0xbfa0bfc1e703d2 0xbd406442498b3e))))))) (q (q (q (q (q (q (w 0xd40f640c98196 0x6d41424035806e 0x3e12c80a7001e 0xfaa0abc1b302ad) (w 0x11fc12541b38b8e 0x104c0b381d2836b 0x3042cc41d38426 0x137a060c4930a52)) (q (w 0x1782125c22701b6 0x92c0d48199034e 0x7da125c259044e 0xff41ef824b0982) (w 0x7de1f58271001a 0x92086c10d069d 0x3942a18227099e 0xc94197853f0972))) (q (q (w 0x127c20a402587d6 0x7dc013424b8856 0x92c10281b90332 0x3b40ef83e3082a) (w 0x37c1f5825903da 0x961f581bf004a 0xcfc1a281ad0071 0x12e2012c3eb004a)) (q (w 0x29c0124039865e 0x9ac284402587ce 0x17a2012c02503bf 0x7de14385390b36) (w 0x89c26280ed0181 0x1354128861c8183 0x6fc11280c10b12 0x141c18685168183)))) (q (q (q (w 0x16240f781f681db 0x100412d843f0bb6 0x6fc01280c101da 0x31c2d1402587d6) (w 0x9417e84410452 0xb1c19a402587d6 0x31e1b6850c8183 0xba20f7c4db04ad)) (q (w 0x11340da41f78662 0x4c32e8384836b 0x92e18684ba8453 0x83c0e742518972) (w 0x16017800484af 0x90c25a855103a2 0x79c00281e484d7 0x58e1098162800b))) (q (q (w 0x21c0b14287839a 0x3740244163810a 0x4ec04e81ae8093 0x1a413780cc8277) (w 0x129c1188374819b 0x24604880ad019a 0x33405c805f094d 0xa7e1738348835f)) (q (w 0x7a2156c5b709d1 0x8f42194287850e 0x89e11383ea85d3 0xbda17ac59b0a75) (w 0xd3407742f7869a 0xa3410e828885fb 0x25604a83ea843b 0xd520e1c1c307d5))))) (q (q (q (q (w 0x9b41dd42ff8652 0x1ce03985828663 0xfaa083c10707d5 0x75c1f54335883e) (w 0x76e0ed83ea83af 0xfaa0ecc1d907d5 0x7741f54225844a 0x7560ea83ea83bb)) (q (w 0xfaa1a4c42307d5 0x25c1f5408f811e 0xd7e1fd83ea812f 0xfaa1bac3fd07d5) (w 0x6fc1f541098212 0x7060e083ea837f 0xfaa10fc21f07d5 0x42c1f542218442))) (q (q (w 0x44608883ea8217 0xfaa089c1c90225 0x8c41f54235846a 0xe162d283ea8463) (w 0xfaa1ddc57107d5 0x164c1f543c58aae 0x9e01383ea87bf 0xfaa119c23307d5)) (q (w 0x18441f543fb8b76 0x107e30283ea87fb 0xfaa211c60b07d5 0x183c1f543838706) (w 0x116629e83ea8867 0xfaa1dfc3bf07d5 0x129c1f543d587aa 0x11a62b683ea88cf)))) (q (q (q (w 0xfaa23fc48907d5 0x11541f54437886e 0x12262c783ea88ab 0xfaa0c7c18f07d5) (w 0x19041f5448f8b82 0x2fe0e480be8923 0xfaa006c00d07d5 0x3841f541c9869e)) (q (w 0xd3e2f283ea81c3 0xfaa0d6c1ad07d5 0x4341f5405d80ba 0x5560aa83ea821b) (w 0xfaa048c09107d5 0x86428641af835e 0x10a414f842a8433 0x7440b18140853f))) (q (q (w 0x106020828c8283 0x2a1f5c087039d 0x119a005c37d05a6 0x772169c2310afa) (w 0x8c20eec1c1043e 0xc62066c1af019a 0x13ea0d7c1e905d6 0xfbc0ed421f86ca)) (q (w 0xb2c0c442eb87c6 0xb2e1978189862e 0xc440f480310a6d 0xc5c16683f68063) (w 0xdf62d4845086cb 0x16121f7c32f0a11 0x876220821d0b02 0x140e682e90cc5)))))) (q (q (q (q (q (w 0xefc30a4087810e 0x127606b84ba8927 0x129e2b980a907b1 0x6dc1b582d5017d) (w 0x2fe30183b300c2 0x13640df85ed09c5 0xe3410c84dc836f 0x984230421989b2)) (q (w 0x26402042d58a2e 0x73c08e808303d2 0x166c10282190a1a 0x10fc14682890352) (w 0x136413081e109a2 0x7f416a85170a26 0x142a020c51709a2 0x70c0ec41a9890e))) (q (q (w 0xa2604a84ba8433 0x1214026849d0155 0x76408881c30a9a 0x8141ba828903aa) (w 0xa36088854c83b3 0x42c1c18661078d 0x68c149814685ab 0x9fc0698508828f)) (q (w 0x134404c81470962 0x138c1c1866103b2 0xa240ed81c10846 0x51e16a810b06ea) (w 0xb540a3854f0155 0xe0c33081d90512 0x1e003854c828f 0x90c08b84390a2d)))) (q (q (q (w 0x6dc0f381e90a1a 0x1c1a781db0132 0xa341ba814709c6 0x19c1a740078926) (w 0xc2c02b80770156 0x66c0d084b101ba 0x51c26c81d904fe 0xa240c641a3800e)) (q (w 0x1c0688620831b 0x1c0c6834e800f 0xc8428440078346 0x13640ec80070962) (w 0x15340554007828e 0x444242804d028f 0xcd411381c303aa 0x1c2758375012a))) (q (q (w 0x1c27580df0976 0x37c2128040800f 0x10040ab81fa8083 0x984230804109c6) (w 0x13ac21f84d101be 0x1361a585108083 0x16ba0abc43f0b9d 0xdf202dc43300b6)) (q (w 0xd0417f418d8b56 0x6de10381ce8347 0xae20ecc15f0399 0xbc0f341fb85be) (w 0x37c10e402f83ca 0x48e09182ae843b 0x79c23582410679 0xe001807b01d2))))) (q (q (q (q (w 0x5ca03dc4690075 0x1fa074c3950616 0xe4261407f8486 0x324036853482e7) (w 0xc34258406d81ae 0x3740774289895e 0xa36020851681df 0x6b600381ad09b9)) (q (w 0x12c41fb834705f5 0x940b4805d09c6 0xfbc28784150822 0x1c28581ad0532) (w 0x96138828d09ee 0x142401280e10a29 0x1760a8803a804b 0xea070c1b90075))) (q (q (w 0x70c0ed410b8216 0x8940864151811e 0x44608881c8821b 0x119a047c08f0431) (w 0x6b62bb84330bc6 0x1034049c0a50125 0x17fa052c02501be 0x75407581070372)) (q (w 0x13e431e85068373 0x454142823b061a 0x37c052808f06ea 0x23e0dc81d5004a) (w 0x6641f8830d0971 0x9c0cc40a5804a 0x44412985ff014a 0x3ac0dc808f021a)))) (q (q (q (w 0x3ac0fe402783aa 0x9e01380df03aa 0x1202012c30d0049 0xa3c1f382270072) (w 0x9c11384bd004e 0xe6025803a804f 0x9601380250a7d 0xea013c5f30075)) (q (w 0x134c17a404b829a 0xb9c159408f887e 0xc7416b8510814b 0xbc00e84ca81d7) (w 0xccc14f410d83ce 0xf8c1dd41118656 0xd401b866503e6 0x12a425e4115837e))) (q (q (w 0x8c17583df08fe 0x34404b80ab009e 0x122a011c0a709b6 0x25405581150102) (w 0x29c06884bd09b6 0x92c29f414d8046 0x15c25441b9812a 0x5340dc80d10156)) (q (w 0x20400a41c3814e 0x2ac0e18621022a 0x3440a680d30372 0x5601180a709b6) (w 0x8cc29882f301d5 0x100416085ad0876 0x8e1fd84db06be 0x16f2040c3f90a5d))))))))) (q (q (q (q (q (q (q (q (w 0xea075c5a90346 0xc3427f4115873a 0x68e2008330829b 0x55a078c0f1054d) (w 0x8dc0bb415784be 0x3e06f800e82ef 0x123a0dcc39f092d 0x4404841c3841e)) (q (w 0x2461c486088023 0x33206dc0db06f5 0x2402d40cd81b2 0x16e06c82d28013) (w 0x3d20e4c43b094d 0x6c401d40f581f2 0x41e083803a8363 0xea0edc39b0075))) (q (q (w 0x6ec01d41fd872e 0x6960d2803a8377 0xea02cc0590075 0x42401d405380a6) (w 0x49e093803a8213 0xea094c1290075 0x4ac01d412d825a 0x5260a4803a8257)) (q (w 0xea0a7c14f0075 0x4e4099403b8296 0x4d609c81348267 0x2aa089c1390225) (w 0x96c2fb40a18142 0x1f603e83f48273 0x6d20a5c1910265 0x16402541d383a6)))) (q (q (q (w 0x896095810e8433 0x89e203822f0839 0x56a117c1b100b9 0x40a119c1b1034a) (w 0x111c04f84650002 0x1974103820d030a 0x79c09081cf03a2 0xf4a000c1e5000a)) (q (w 0x117c0f6409f8876 0x40e09682a90132 0x9a01cc039021d 0x196c08a4027887e) (w 0x752090c3e107ba 0x12a04bc0970212 0x53a09bc05d026e 0x4be0f681f3025e))) (q (q (w 0x7420c2c38f0ab9 0x93200fc021003e 0x82c07a4021889a 0x73a0eac1d1039e) (w 0xe8c0f241f38416 0xb3c0dc424b833e 0x4be097804a849b 0x172040c35b0101)) (q (w 0x49c01b815b020e 0xec41e780f0806f 0x242078c5670722 0x24631583730536) (w 0x43a01bc0370291 0x41c23f405380a6 0x97e301846c84a7 0x6ae21d81db0355))))) (q (q (q (q (w 0x11b201cc0390155 0x181c11d833707a2 0x143c21d850b0002 0xdc029805c8003) (w 0x25423f81dd034a 0x42c1ba815103b6 0x14e316817e806f 0x119a035c06b08d9)) (q (w 0x187c0c4417f84a6 0xe8c02980868313 0x14e002823d010a 0x7b402a808d0449) (w 0x16413680a70156 0x21e18684bb01ae 0x10ec28584190001 0x14c1f38197080a))) (q (q (w 0x16d40e785630932 0x12ec28783eb010e 0x12840914087861a 0xb8432e864708ea) (w 0x6ec028412382f2 0x34406982890616 0x10ec24385450246 0x21c102820f07ce)) (q (w 0x143408a842500b2 0xc3428484bb0a1e 0xf9c2e2848680a3 0x142c25d84e30ac6) (w 0x143c029408789b6 0x21c0e781cd02be 0x14e1f5827f061a 0x180c1f384990001)))) (q (q (q (w 0x21c25885630376 0x344069830d0976 0x6a41f3400180a6 0x14e102820f061a) (w 0xe2402980590001 0xab402881df018e 0xe0417e846c8003 0x15dc111405181ba)) (q (w 0x34c25784b90616 0x10ec2c581ab01a2 0x101402c84db09f6 0x4ac30940878a0a) (w 0x9b406b80ab03da 0x74221415f814e 0xde20bcc1cf039a 0x12e2080c101062a))) (q (q (w 0xebc31741a982be 0x126c08081cb043e 0x13fc0bc865d0c8e 0x65c1bb849906ba) (w 0x13f404381a909c2 0x187a043c05909f2 0x1f2080c07306a2 0x180412b8377003a)) (q (w 0x21c25c815f09c2 0x13a427b84fd00b2 0x88c25c407d8002 0x3cc1b383ed0ba6) (w 0x136c2438205039a 0x138402c815e810f 0x64c080803282bf 0x40612b8601003a)))))) (q (q (q (q (q (w 0x21c28284b902be 0x13a427b84ff09f2 0x1f41c3838909f6 0x8ba000c00109fa) (w 0x10dc2e9407d820e 0xc3426884bb02fe 0x57e18581ac820f 0x34406984b10976)) (q (w 0x1404048417989a2 0xea41ac85eb052e 0x41c1f3832f02aa 0x1c285817905c2) (w 0x1434000842500b2 0x45415685090a1e 0x49c09b4091861a 0x41e02c847f0096))) (q (q (w 0xda093c3890a15 0x49c286403789b6 0x401b8137861a 0x63c09340378122) (w 0x49e26d830d018e 0x8cc0e0848103ad 0x1640ef805d02e6 0xdd408583e709b6)) (q (w 0xdc0938137070e 0x2aa01bc0910002 0x41c06b81090a4e 0x12e402c84cd012a) (w 0xe1401b8001022a 0x11b2000c0270002 0xb041b740278696 0x16410c814f02d6)))) (q (q (q (w 0x14c201bc12d03fa 0xffc21d83b90392 0x7f4096816d0796 0x106c158804c8123) (w 0x10bc1eb809109c6 0x136c18683e70876 0x40fe83cb07fe 0x1342b181de809b)) (q (w 0xcbc2084091855a 0xf6421883a707ce 0x10fc1e581fd011e 0x24400084db01c2) (w 0x694094814e811f 0xcfc11c409183fa 0xf2c1ff817906aa 0x1f4048815b065e))) (q (q (w 0x23c26d830d00b2 0xab4026800103fa 0x136047802503be 0x22c08682e908ad) (w 0x3fc001807d803a 0x136c01b40038202 0x45c00540378002 0xd341a581e50362)) (q (w 0x189c217823b0bb2 0x7f41e583ff0876 0x180400182568017 0xdc426d800b0a0a) (w 0x13dc27c84ff0002 0xe026803709c2 0x38421f822b0971 0x13426d800309d2))))) (q (q (q (q (w 0x2e07986008007 0x12e402c809102fd 0x13426d80010006 0xde07185cc8007) (w 0x11ca026c20b0ac1 0x22e18884490302 0x23e1ad839303fd 0x56c09f80f303b9)) (q (w 0xaaa07fc1170322 0xc6400b83150592 0x13fc04c80a30626 0xd2c05880cc8147) (w 0x149c255810e8203 0x49e14183e6820f 0x35c17b81a308d9 0x101421d809f014e))) (q (q (w 0x138c1f384bb0802 0xc3411d812989b6 0x16d209bc1df0ac6 0xed209bc137070a) (w 0x55627684bf087e 0x4dc0b5c30d0081 0x5b61868508826f 0x17b401683110a6d)) (q (w 0x46a0b9c655057e 0x18342ae8197010a 0xba407340858caa 0xd540fd835881cf) (w 0x11e42b082750b3e 0xcbc21e8241047a 0xc3c2284179881e 0x9d41aa835905be)))) (q (q (q (w 0x10f4120823d0ac2 0x5fe14c840f065e 0x8f4226832301cd 0x107c25d40e78482) (w 0x39c07b850b0303 0x47409f801b02e6 0xf9c287838d057e 0x8ec212830d024e)) (q (w 0x5e200dc1370006 0x45c12e40e782fe 0x12ec219813f08ce 0xc8420b84b102ce) (w 0xc34073815d0422 0x158c197823b09b6 0x39e00181370036 0x39c1c7857f02f1))) (q (q (w 0x4dc001801b065e 0x43a00dc1df02d6 0x13c30140e7809e 0x134188811a81ef) (w 0x103c197843d03ca 0x4fe01284ec826f 0x52e21c803f0295 0x9b400a820f0251)) (q (w 0x10413e827909c6 0x21610380848253 0xfec22c822d08d9 0x121c2a2850b010a) (w 0x81428784db0876 0x10400d800304f2 0xd243294085861a 0x16a0b3c60300c2))))))) (q (q (q (q (q (q (w 0x59c19d805104de 0x2540f381010132 0x2141f3820f0866 0x81425884bb0252) (w 0x9f413c845d01a2 0xc26d80410a12 0x104202dc30d0036 0x9f2042c41502d2)) (q (w 0xc342864129802a 0x14c13c4167871a 0xc02d838f0036 0x5a409485b482d3) (w 0x55427341298036 0x556001838d09b6 0x57a094c12902d5 0x12cc25f805300ae))) (q (q (w 0xc1c7838d09b6 0x57e321843880a7 0x57c001838f0635 0x9e422e80d100a6) (w 0x16c0ef801b04fa 0x6e0b581290006 0x120c2b082770491 0x14e19783a908ee)) (q (w 0x8c24682770245 0x12ec2e284870636 0x6c26d842507ce 0x14c001830d0082) (w 0x14240d0819d033e 0x143c02085b50a1a 0x8e00d8003061a 0x148202dc43b0c45)))) (q (q (q (w 0x12cc185805b00a6 0x147c0d0819d033e 0xe3428e81550a32 0x66c0018023070e) (w 0x2dc31040238036 0x73c25d80990106 0x604102830d0bda 0x68425884870c0e)) (q (w 0x16e186801b0006 0x16c28580fd0061 0x8c28683e7023a 0xc34020830d0006) (w 0x5ec2b180208063 0x10f432a804d026e 0x86197855f081e 0x10f40d0819d00a5))) (q (q (w 0x14e197855f081e 0x158202dc0030036 0x47431a81e508f6 0xcbc2af840f087a) (w 0x1094010805b027e 0xc428480030036 0xc0b38023061a 0x94407481768043)) (q (w 0x49c1f384b104ca 0xc26d81a10b6a 0xf2c1b8801b0336 0x8e0b5830d0042) (w 0x123430682730009 0xf9c0a5831b0912 0xdc400d84db024e 0x8c0f0830d0042))))) (q (q (q (q (w 0x102010c16b0006 0xc00d802100a6 0x12ba00dc16d061a 0x39c03c40218642) (w 0xc241d58067015a 0x33c15a80cb00ca 0x36405380510896 0x83c19084af0047)) (q (w 0x13d425c850509b6 0x9b400d800309f2 0xc600d84e1070a 0x9a020c0a700a1) (w 0x136c17984b9013e 0x6c282843b0802 0xeac07b402784da 0x15240e381c5021e))) (q (q (w 0x17440518049026a 0x11b406c830900c2 0xc841a5834d095e 0xcfc27e84db041e) (w 0x138401880270972 0x6c00184f909ee 0x9e00d84e1070a 0x155427d8399010d)) (q (w 0xc600d84ff0006 0x80c31280b308d9 0xf142ec822d0382 0xc41fd835f0366) (w 0x136c202843b0bde 0x12600d802709fa 0x18041de807d04ad 0x68402282be80b7)))) (q (q (q (w 0x32c0568107095e 0x5e00b80d70a4e 0x178a032c24b098d 0x12bc0cd80570616) (w 0x176422e827d01ae 0x1941bc80170476 0x18dc27f84db0ade 0x6c0018377023a)) (q (w 0x24027825e802f 0x30c02380708013 0x24083810f0bb2 0x4404a80cd0202) (w 0x34406984af0866 0x141425c805b002e 0x18dc27f84db0092 0x13e401384fd023a))) (q (q (w 0x5e00d84f70006 0x81411083ab0041 0xd7c27d86250242 0x10ec1db8031031e) (w 0x6c27c800309b6 0xb742374021860a 0xd541ab80650652 0x6b2018c11d0ade)) (q (w 0xc406984af00ae 0x141425c80d700b6 0x11b416183050042 0x5c19f834b069a) (w 0x13dc013811d0c6e 0xc27f84db09fa 0x8a00bc01b09f2 0x83c19084af04da)))))) (q (q (q (q (q (w 0xadc25c850509b6 0x6c00184f9002e 0x132405d4021870a 0x1040f980610106) (w 0x66c0ce80e3049e 0x9fc19282f90476 0x1cc1aa835704f6 0xcfc27084ff084a)) (q (w 0xc1078321095e 0x12542c840238036 0x9e24684fb0872 0x9c0cd80570c05) (w 0x8c068826d0082 0x14141078321095e 0x13e400b82b70972 0x6c27080210006))) (q (q (w 0x8413684908043 0x8600d84e1002e 0xd3423682550971 0x10bc10b82670696) (w 0xffc26d843b0c4e 0x18fc09d40238796 0xef407d80f909f6 0x8c2828601041e)) (q (w 0x5c00d84ff09ee 0x13da011c0030042 0xd0c2f840278036 0x5641d1831308de) (w 0xb42018c56f08ba 0x1764023823100be 0x24083810f04de 0x136c08084330022)))) (q (q (q (w 0xc2004c0d7012a 0x1224004401181a6 0x31405c400989b6 0x85403a823107fa) (w 0x11b418480610ba2 0x10cc004834b069a 0x12e400884af01b2 0x8c01384890a0a)) (q (w 0x13e400184ff09b6 0x2601080170036 0x29c028800b017d 0x184c02b80e304da) (w 0x9c425c803f070e 0x14141078321095e 0xe3c27d800d056e 0xc004838d09fa))) (q (q (w 0xc14227400b8036 0x4cc0c5844508da 0xffc1c3800b0296 0xac401f84390796) (w 0x13f41c784fb0c2e 0x6c0018009071a 0x44a004c01b09f2 0xe641b4400b80c6)) (q (w 0x55c0ad80f302ea 0xfcc1f481c5039a 0x123423e81f109f6 0x9412d80030146) (w 0x13a40fa8505040a 0x6c20084db0012 0x3419f852c801b 0x24274843f0272))))) (q (q (q (q (w 0x6c27b84fd09f2 0x11b41c084b8801b 0x13ec04c820103f2 0xaf42aa85ed0476) (w 0x13a421f84ff004a 0x4741c6801b0012 0x13f400684e10006 0x170c23640038036)) (q (w 0x179c20584db03f2 0x24274843f04c2 0xe00d80030796 0x1da004c0e30c05) (w 0x2606c800900d6 0x11b2006c4db0439 0x7c1e440118606 0x18e4002845b062e))) (q (q (w 0x1b200bc311005e 0x37c24f401b815e 0xa12010c0e1003f 0x6e2011c23b01c2) (w 0x74a013c3bd091a 0xb64005403183e6 0x13f2005c2a10b22 0x56a01fc521065e)) (q (w 0x136c111404189b6 0x12626d821a808f 0x16fa027c4db0331 0x136c332405189b6) (w 0x17e26d847e80b7 0x10d2030c4db0b2d 0x136c2b3406389b6 0x19e26d80a880cb)))) (q (q (q (w 0x36a035c4db0759 0x136c078407189b6 0x1d626d80fe80e7 0xe4400785b90091) (w 0xb34228400f86b6 0x15a407a81cc8093 0x6c02740778136 0x29c0f68285037a)) (q (w 0x140a00dc0e504b2 0x9a4082404f861a 0x1a6034857880f3 0xd4a03ec0c106a9) (w 0x1932043c3550cda 0x294214402f805e 0xbc204dc1b50856 0x7642fa409f8426))) (q (q (w 0x43430c40a3841a 0x19640c240a9848e 0x932059c03d09e6 0xbc2a840b7847e) (w 0x172c2f8402f8486 0xe9205cc65d08a2 0x53428740bb81e6 0x30600180ec817f)) (q (w 0x122061c0030a0d 0x192c2ad83630946 0x27c30c809b036a 0xca024c0fb0166) (w 0x840e781cd003a 0x13ba00ec3450856 0xf400185070ac6 0x8403f82ac8043)))))))) (q (q (q (q (q (q (q (w 0x66c0c1842c8043 0x3cc0db803b005e 0x13dc1358005002e 0x28c2a8863d022e) (w 0x2fc15680ed0486 0xdc40ef805903fa 0x72017c03d0006 0x7c0f2401d861a)) (q (w 0x53c0798117039a 0x1640fe80e100ba 0x29c097401f805e 0x7f42da812d0806) (w 0x141a00fc01f00b2 0x7c000802f861a 0x17f40ef4033807a 0xee01985b5055a))) (q (q (w 0xcc01d801d0b69 0x98c0a7401d83be 0x2aa019c1ed0096 0x4ac25c80d70c26) (w 0x29c02c81150066 0x105200ec30d003a 0x90c10785630222 0x7c00085170a1e)) (q (w 0xee00e84f7007a 0x15841028023002d 0x13ac0ef83ef01ca 0x7427b84bb0076) (w 0x83c2b085088047 0x6a01dc01d09ee 0xfbc20a84bb040a 0x138c01d84eb0037)))) (q (q (q (w 0x8e00e84f70046 0xa5419685cb0855 0x143c27b8005002e 0x145c121850d023e) (w 0xf400f8001003a 0x454019400183be 0x2ac046810f0256 0x29c06b805900aa)) (q (w 0x600085b504a2 0x8c1f3800d0559 0x83405c40018002 0x31c319831a801b) (w 0x5840e8401d8002 0x15a418a80f5039a 0x114c05f809d068a 0x8fc013401f8002))) (q (q (w 0x18f41a284130592 0x8e1078001030e 0xf92019c0a903e5 0x78c189831905c6) (w 0x11cc0ea84490522 0xd1428d8033062a 0x2741de84530c7a 0x2ec06340338002)) (q (w 0x3b400085fb04d6 0xee27b803d0006 0xaf411d82810515 0x11040328073018e) (w 0x401d82ad01be 0x18ec1e6403b87ce 0x89c05781a70a22 0x177c220807100d6))))) (q (q (q (q (w 0x944156823b01ca 0x18341358205000a 0x7418d80fb091a 0x16d400084f70076) (w 0xf9c01e800301da 0xc342fe801e800b 0x16d400180ed000a 0xb2a002c03d03be)) (q (w 0x7a401681410396 0x1054188811b0116 0xcbc026865508a6 0xc28784f70a2e) (w 0x16d40ef8005077a 0x141a00ec03d0002 0x1400e830d0066 0xf42da800303be))) (q (q (w 0x12c43298078800b 0x410280470642 0x7606b80a703be 0x3200fc0e500c1) (w 0xc9c0098207032a 0x77c00080d30642 0x32405a8300801b 0xe2c236805b00a2)) (q (w 0x15c03c80470b92 0xfe401e8003060e 0xce06b80a70762 0x11c00e805b00d1) (w 0x7606b80a7046e 0x143c00680330511 0x1022023c03d0182 0x1e41c5804100b6)))) (q (q (q (w 0x74020c0a700ae 0xab400682890cbe 0x3042878005003e 0x13dc128803d0006) (w 0x158c27b400d8a2a 0x6c27b401d801a 0x34002801d09d6 0xc4c03e400d83be)) (q (w 0xcc14480d30b52 0x77c1a2800504a2 0x141427f80030a0e 0x6e01e800d061a) (w 0x494238829d0c61 0x8a416380450086 0x34c0a2855d0026 0x83402082890342))) (q (q (w 0x169c00281e1040a 0x77c12880d7068a 0x3ec27f80030a0e 0xf4006830d0002) (w 0x6c27d8001091a 0x6e006830d0a0a 0xc283802303bd 0x6c01e800d061a)) (q (w 0x140f782ac8037 0x34186801b0a0a 0xa1415d83da803b 0x6c15681bd0616) (w 0x24c087401f803a 0x1b40418055015a 0x7c01880a7094a 0x12e411d83c101ca)))))) (q (q (q (q (q (w 0x77c0c3863d0c52 0xc28381e10732 0x1400d82ad09fe 0xf4006830d003a) (w 0x77c02484fa803f 0x141c00081e1003e 0x3418684ff0006 0x74002803d0036)) (q (w 0x1dc0ae8152800b 0x6bc12182a50226 0x18f404083a50ad2 0xe1c229803b068a) (w 0x141c680c7017e 0xf41f380c10002 0x22a006c5b503be 0xbb432a8187013a))) (q (q (w 0x1434291851f007e 0x141c684e709fa 0xf40018001081e 0x5c417783da8037) (w 0x33c037819b08da 0xcfc06a813d05ca 0xb242cf8099005a 0xa1c01584630586)) (q (w 0x58c0e583a70372 0xc44045844d0476 0x37c00b81890822 0xbb422980210976) (w 0x158432a832f009a 0x13dc28b84e30ac6 0xe341c783870a1e 0xf40018001000a)))) (q (q (q (w 0xecc182800a802f 0xc9405e80b108da 0x12b410284110972 0x1dc0dc82db0106) (w 0xb2415981d508e6 0x37c18a8569035e 0xd143148021013a 0x146c2d082ed08a6)) (q (w 0x141c6838f070e 0x5c00d803d0002 0xc00b802f001a 0xc6c0ef800d007a) (w 0xf40008005071e 0x13dc02384ba8017 0x3600581ef055a 0x71c203831f0841))) (q (q (w 0x44c014846d02de 0x2041d283cd054a 0xfe41c7830d0a56 0x4c420183e7011e) (w 0xe34063800b06b6 0x141c3803d0002 0x12ea006c3e7001a 0x13dc2b184eb001e)) (q (w 0x2c002838d0a1a 0x5e01e8001001a 0x83c2c185a7004d 0x12e4164800f09d2) (w 0x141c27e8345030e 0x340058005071a 0x5c01e80030002 0xc6c0ef8017061a))))) (q (q (q (q (w 0xf40008005071e 0xd2002c0070003 0x4ac0a4804b00ce 0x442bb400783b6) (w 0x25406e8063006e 0x12da005c001046a 0x17f42da400d8bfa 0x3e0028003005e)) (q (w 0x3e007804f0009 0x4012830d09d1 0xd7a007c00f000a 0x41ba40118002) (w 0x6e00081be802f 0xefa00ec0010469 0x4044401f8002 0x8e00083d48043))) (q (q (w 0x1152013c00100bd 0x404a40298002 0xbe000810a8057 0x422012c0010049) (w 0x400a40318002 0xce0008150802b 0x25a01ac00100f5 0x403a40378002)) (q (w 0x3e00781de8003 0x10a410482110149 0x140a01dc17d0856 0xc28b403d8186) (w 0xcc08740038a26 0x3c0178017003e 0x3c01a802f000e 0x7e186803c800f)))) (q (q (q (w 0xbe00780230971 0x10540ce819f016d 0x70c13f841304f6 0xd7401e802f07ce) (w 0x54003801b002e 0x16002830d001e 0x1600280250559 0x7ac0a1802d0041)) (q (w 0xd841b281190032 0x15fc20880530076 0x17ec121850f065e 0x2e19c800a800f) (w 0xe2007c32d0589 0x7401480370a9a 0xdc0a340178056 0xf9c2b0820500b2))) (q (q (w 0x12ec01580d7002e 0x13aa00cc509002f 0x2c236401b8a66 0x11b2005c2e501de) (w 0x18c1bf8339066e 0xc2c1c585770002 0xe3c15e850d0022 0x6002850b0a26)) (q (w 0x15dc004833700c5 0x12d2004c19b0616 0x400540118132 0xac06e80570012) (w 0xf9c00d833f0022 0x6415184b10486 0x627b850909d6 0x12ea003c38f000d))))))) (q (q (q (w 0x142c00c80070002 0x142428984f709d6 0x2140c64001800a 0x12ea003c327065e) (w 0x3c00383e70046 0x142c00b838f0026 0x1428480150a1e 0x13ac289800109c6)) (q (w 0xab2000c02509ee 0x1e00083450a66 0xf9c2da802304a1 0x120c0434009800e) (w 0x594164824503ee 0x109c11f83a10786 0x2e1a283890856 0x139400a857509f5))) (q (q (w 0x282002c0050016 0x24401380d70062 0x2e01584e700b2 0x3e1a2810306d9) (w 0x14007800b0019 0x4004804f055a 0x15bc0754005800e 0x146c1a282c9030e)) (w 0x542da40078002 0xab400085fd000e 0x77c01280050012 0x400f80030003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2700077 : (runProg 5 (evenMask 217) (s2700077,get4 s2700077 0) p2700077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2700077 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1488 85),(R u121 Z3038 121),(R u1 Z5 1)⟩,⟨(R Z455 u105 105),Z1641,Z3610,(R Z455 u105 105)⟩,⟨Z903,(R u100 Z2044 100),(R Z4119 u106 106),Z903⟩,⟨(R u21 Z1141 21),Z2644,(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1533,Z3209,(R u1 Z45 1)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u100 Z1750 100),Z3825,(R u79 (R u76 Z539 76) 79)⟩,⟨Z956,(R u101 Z2311 101),Z4152,Z956⟩,⟨Z1199,(R u37 (R u21 Z2716 21) 37),Z1199,Z1199⟩⟩,⟨⟨Z141,Z1558,(R u120 Z3305 120),Z141⟩,⟨(R u79 Z757 79),(R u101 (R Z1904 u69 69) 101),(R Z3955 u14 14),(R u79 Z757 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2385,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1268 121),Z2806,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z288,(R u79 Z1589 79),Z3430,Z288⟩,⟨(R u79 Z811 79),(R u37 Z1961 37),(R Z4054 u106 106),(R u79 Z811 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2562 u49 49) u58 58) u178 178),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1341,(R u120 Z2911 120),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1504,(R u121 Z3138 121),(R u65 Z22 65)⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1655 u92 92),Z3666,(R (R Z480 u12 12) u14 14)⟩,⟨Z923,(R u120 Z2053 120),(R (R Z4124 u107 107) u112 112),Z923⟩,⟨(R Z1154 u151 151),Z2649,(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z71 65),Z1539,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z71 65)⟩,⟨(R u76 Z546 76),Z1765,(R Z3896 u14 14),(R u76 Z546 76)⟩,⟨Z969,Z2332,Z969,Z969⟩,⟨(R u120 Z1217 120),Z2770,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u100 Z174 100),Z1571,Z3321,(R u100 Z174 100)⟩,⟨(R u79 Z771 79),(R u37 Z1908 37),Z3986,(R u79 Z771 79)⟩,⟨(R Z1037 u92 92),(R Z2404 u15 15),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1288,(R Z2830 u56 56),Z1288,Z1288⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1596 79),Z3495,(R u79 Z334 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),(R Z4068 u106 106),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),Z2589,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u121 Z2934 121),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1515,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z31 65)⟩,⟨Z491,(R u101 (R u65 Z1692 65) 101),Z3746,Z491⟩,⟨Z929,(R u57 (R u41 Z2074 41) 57),(R Z4128 u107 107),Z929⟩,⟨(R u85 Z1166 85),(R u120 Z2674 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1543,Z3259,(R u1 Z103 1)⟩,⟨(R u79 Z648 79),(R u100 Z1797 100),(R Z3908 u107 107),(R u79 Z648 79)⟩,⟨Z982,Z2343,Z982,Z982⟩,⟨(R u120 Z1221 120),(R u120 Z2790 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u100 Z180 100),Z1580,Z3326,(R u100 Z180 100)⟩,⟨Z777,(R u101 Z1933 101),(R Z3998 u107 107),Z777⟩,⟨(R Z1041 u92 92),Z2439,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u120 Z2840 120),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,Z1606,Z3519,Z400⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),(R Z4082 u106 106),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1108 85),Z2594,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1390 u92 92),(R u121 Z2939 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1527,Z3205,(R u1 Z37 1)⟩,⟨Z512,Z1729,Z3816,Z512⟩,⟨Z941,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4134 u112 112),Z941⟩,⟨Z1180,(R u120 (R u100 Z2685 100) 120),Z1180,Z1180⟩⟩,⟨⟨(R u65 Z126 65),Z1548,Z3263,(R u65 Z126 65)⟩,⟨Z718,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z3950 u14 14) u106 106),Z718⟩,⟨Z989,Z2375,Z989,Z989⟩,⟨(R u120 Z1226 120),(R u120 Z2794 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u79 Z1585 79),Z3418,(R u100 (R u76 Z187 76) 100)⟩,⟨(R u79 Z805 79),Z1957,(R Z4024 u107 107),(R u79 Z805 79)⟩,⟨(R u85 Z1069 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1337 u92 92),(R u120 Z2907 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z405,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3525,Z405⟩,⟨Z897,Z2011,(R (R Z4115 u106 106) u112 112),Z897⟩,⟨(R u21 Z1130 21),Z2627,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u85 Z1475 85),(R u121 Z2977 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1496,(R u121 Z3040 121),(R u1 Z9 1)⟩,⟨Z459,Z1647,Z3639,Z459⟩,⟨Z906,(R u120 Z2047 120),(R (R Z4121 u106 106) u124 124),Z906⟩,⟨(R u21 Z1142 21),Z2645,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1536,Z3210,(R u65 Z64 65)⟩,⟨(R u76 Z541 76),(R u100 Z1751 100),Z3854,(R u76 Z541 76)⟩,⟨Z959,(R u101 Z2317 101),Z4153,Z959⟩,⟨Z1214,(R u101 (R u85 Z2742 85) 101),Z1214,Z1214⟩⟩,⟨⟨Z147,Z1560,Z3317,Z147⟩,⟨(R u79 Z764 79),Z1905,(R Z3959 u14 14),(R u79 Z764 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2387,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),Z2823,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z291,(R u79 Z1591 79),Z3470,Z291⟩,⟨(R u76 Z814 76),(R u37 Z1969 37),(R Z4055 u107 107),(R u76 Z814 76)⟩,⟨(R u21 Z1080 21),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1358,(R u121 Z2930 121),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1507,(R u121 Z3143 121),(R u65 Z23 65)⟩,⟨(R (R Z481 u12 12) u14 14),Z1656,Z3668,(R (R Z481 u12 12) u14 14)⟩,⟨Z924,(R u120 (R u100 Z2056 100) 120),(R Z4125 u107 107),Z924⟩,⟨(R u85 Z1156 85),Z2651,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z88,Z1540,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z88⟩,⟨(R (R u76 Z612 76) u92 92),Z1782,Z3899,(R (R u76 Z612 76) u92 92)⟩,⟨Z970,Z2335,Z970,Z970⟩,⟨(R u120 Z1218 120),Z2771,(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1574 u15 15),Z3322,(R u76 Z175 76)⟩,⟨(R u79 Z773 79),(R u37 Z1910 37),(R Z3995 u106 106),(R u79 Z773 79)⟩,⟨Z1038,(R u79 Z2424 79),Z1038,Z1038⟩,⟨Z1305,(R u120 Z2837 120),Z1305,Z1305⟩⟩,⟨⟨(R u79 Z335 79),Z1597,Z3500,(R u79 Z335 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),(R Z4069 u107 107),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1103 85),Z2590,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2935 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1518,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z32 65)⟩,⟨(R u76 Z496 76),(R u101 (R u65 Z1698 65) 101),Z3752,(R u76 Z496 76)⟩,⟨Z930,(R u57 (R u41 Z2076 41) 57),(R (R Z4130 u107 107) u124 124),Z930⟩,⟨(R u85 Z1167 85),(R u100 Z2676 100),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1544,Z3260,(R u1 Z104 1)⟩,⟨(R u79 Z660 79),(R u100 Z1801 100),Z3911,(R u79 Z660 79)⟩,⟨Z983,Z2346,Z983,Z983⟩,⟨Z1222,(R u120 Z2791 120),Z1222,Z1222⟩⟩,⟨⟨(R u76 Z181 76),(R u79 Z1582 79),Z3327,(R u76 Z181 76)⟩,⟨Z797,(R u101 Z1934 101),(R Z4000 u112 112),Z797⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2841 120),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,Z1608,Z3521,Z401⟩,⟨Z883,(R u101 Z1998 101),(R Z4084 u107 107),Z883⟩,⟨(R u85 Z1109 85),(R (R (R Z2615 u49 49) u59 59) u179 179),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1391 u92 92),(R u121 Z2941 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1529,Z3206,(R u1 Z38 1)⟩,⟨Z528,Z1732,Z3817,Z528⟩,⟨Z944,(R u37 Z2278 37),(R Z4135 u112 112),Z944⟩,⟨Z1182,(R u120 Z2686 120),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R u120 Z3292 120),(R u65 Z128 65)⟩,⟨Z719,(R u101 Z1892 101),(R (R Z3951 u14 14) u107 107),Z719⟩,⟨Z990,(R (R Z2376 u106 106) u112 112),Z990,Z990⟩,⟨(R u120 Z1227 120),(R u120 Z2795 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z284,Z1586,Z3424,Z284⟩,⟨(R u79 Z806 79),Z1958,(R Z4039 u106 106),(R u79 Z806 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2516 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1338 u92 92),(R u120 Z2908 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3598,(R u1 Z408 1)⟩,⟨Z898,Z2020,(R Z4116 u106 106),Z898⟩,⟨(R u21 Z1131 21),Z2641,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1478 85),(R u121 Z2979 121),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1500,(R u121 Z3132 121),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z469,(R Z1653 u92 92),Z3649,Z469⟩,⟨Z908,(R u120 (R u100 Z2049 100) 120),(R Z4122 u106 106),Z908⟩,⟨(R u21 Z1143 21),Z2646,(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1537,Z3211,(R u65 Z67 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u100 Z1754 100),Z3866,(R u79 (R u76 Z543 76) 79)⟩,⟨Z962,Z2329,Z4158,Z962⟩,⟨(R u120 Z1215 120),(R u101 (R u85 Z2746 85) 101),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z153,Z1562,Z3318,Z153⟩,⟨(R u79 Z765 79),(R u37 Z1906 37),(R Z3960 u14 14),(R u79 Z765 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2388,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 Z1274 121),Z2824,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z293,Z1592,Z3488,Z293⟩,⟨(R u76 Z815 76),(R u37 Z1970 37),Z4057,(R u76 Z815 76)⟩,⟨(R u21 Z1081 21),(R (R (R Z2565 u49 49) u58 58) u178 178),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u121 Z2931 121),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1511,(R u121 Z3144 121),(R u65 Z26 65)⟩,⟨(R u76 Z486 76),(R Z1657 u92 92),Z3670,(R u76 Z486 76)⟩,⟨Z926,(R u57 (R u41 Z2067 41) 57),(R Z4126 u107 107),Z926⟩,⟨(R u85 Z1157 85),Z2656,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1541,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z90 1)⟩,⟨(R u79 Z645 79),Z1785,Z3905,(R u79 Z645 79)⟩,⟨Z971,Z2340,Z971,Z971⟩,⟨Z1219,(R Z2776 u56 56),Z1219,Z1219⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1577 u15 15),Z3323,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u79 Z774 79),(R u37 Z1911 37),(R Z3996 u106 106),(R u79 Z774 79)⟩,⟨(R Z1039 u92 92),(R u79 Z2428 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u120 Z2838 120),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1598 79),Z3501,(R Z349 u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),Z4072,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1104 85),Z2591,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1388 u92 92),(R u121 Z2936 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1521 u14 14),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z497 76),(R u101 (R u65 Z1704 65) 101),Z3756,(R u76 Z497 76)⟩,⟨Z932,(R u57 (R u41 Z2080 41) 57),(R Z4131 u107 107),Z932⟩,⟨(R u85 Z1170 85),(R u120 (R u100 Z2679 100) 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1545,Z3261,(R u65 Z116 65)⟩,⟨Z706,(R Z1817 u107 107),(R Z3942 u14 14),Z706⟩,⟨Z985,(R Z2354 u14 14),Z985,Z985⟩,⟨(R u120 Z1223 120),(R u120 Z2792 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1583,Z3328,(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u101 Z1936 101),Z4016,(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R u85 Z1062 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1335 u92 92),Z2850,(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨Z403,Z1609,Z3522,Z403⟩,⟨Z894,(R u101 Z1999 101),(R Z4086 u112 112),Z894⟩,⟨(R u85 Z1111 85),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1392 u92 92),(R u121 Z2943 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1530,Z3207,(R u1 Z43 1)⟩,⟨Z532,(R (R Z1734 u33 33) u36 36),Z3820,Z532⟩,⟨Z945,(R u101 Z2304 101),Z4141,Z945⟩,⟨Z1187,(R u120 (R u100 Z2692 100) 120),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z129 65),Z1554,Z3294,(R u65 Z129 65)⟩,⟨Z720,(R u101 Z1896 101),(R (R Z3952 u14 14) u112 112),Z720⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z2377 u106 106) u112 112),(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2796,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z285,(R u79 Z1587 79),Z3427,Z285⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1959 37),(R Z4040 u107 107),(R u79 (R u76 Z808 76) 79)⟩,⟨Z1076,Z2541,Z1076,Z1076⟩,⟨Z1339,(R u120 Z2909 120),Z1339,Z1339⟩⟩,⟨⟨(R u41 (R u1 Z415 1) 41),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3602,(R u41 (R u1 Z415 1) 41)⟩,⟨Z899,Z2026,(R Z4117 u106 106),Z899⟩,⟨(R u21 Z1133 21),Z2642,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1481 85),(R u121 Z2981 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1501,(R u121 Z3137 121),(R u65 Z19 65)⟩,⟨Z479,(R Z1654 u92 92),Z3663,Z479⟩,⟨Z920,(R u100 Z2050 100),(R Z4123 u106 106),Z920⟩,⟨(R u21 Z1144 21),Z2647,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1538,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z69 65)⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1763 u106 106),Z3868,(R u79 (R u76 Z544 76) 79)⟩,⟨Z968,Z2330,Z968,Z968⟩,⟨Z1216,Z2753,Z1216,Z1216⟩⟩,⟨⟨(R u76 Z172 76),Z1566,Z3319,(R u76 Z172 76)⟩,⟨(R u79 Z767 79),(R u37 Z1907 37),Z3984,(R u79 Z767 79)⟩,⟨(R Z1036 u92 92),Z2390,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u121 Z1277 121),(R Z2829 u56 56),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1595 79),Z3491,(R u79 Z331 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1972 37),Z4058,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1083 21),Z2588,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u121 Z2932 121),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1513,Z3158,(R u65 Z27 65)⟩,⟨(R u76 Z488 76),(R Z1658 u92 92),Z3694,(R u76 Z488 76)⟩,⟨Z927,(R u57 (R u41 Z2070 41) 57),(R Z4127 u107 107),Z927⟩,⟨(R u85 Z1159 85),Z2662,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1542,Z3258,(R u1 Z102 1)⟩,⟨(R u79 Z647 79),(R (R Z1787 u33 33) u36 36),(R Z3907 u106 106),(R u79 Z647 79)⟩,⟨Z980,Z2341,Z980,Z980⟩,⟨Z1220,(R Z2777 u56 56),Z1220,Z1220⟩⟩,⟨⟨(R u76 Z178 76),(R Z1579 u15 15),Z3325,(R u76 Z178 76)⟩,⟨(R u79 Z775 79),(R u37 Z1913 37),(R Z3997 u107 107),(R u79 Z775 79)⟩,⟨(R Z1040 u92 92),(R (R Z2429 u107 107) u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u120 Z2839 120),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z353,(R u79 Z1599 79),Z3517,Z353⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1988 101),Z4078,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1107 85),Z2593,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1389 u92 92),(R u121 Z2938 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R Z1524 u14 14),(R (R (R Z3184 u58 58) u64 64) u190 190),Z35⟩,⟨(R u76 Z499 76),Z1712,Z3810,(R u76 Z499 76)⟩,⟨Z936,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z4132 u107 107),Z936⟩,⟨(R u85 Z1171 85),(R u120 Z2680 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1546,Z3262,(R u65 Z117 65)⟩,⟨Z713,(R u100 Z1867 100),(R Z3945 u14 14),Z713⟩,⟨Z988,Z2365,Z988,Z988⟩,⟨(R u120 Z1224 120),(R u120 Z2793 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1584,Z3412,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1939 101),(R Z4023 u106 106),(R u79 (R u76 Z804 76) 79)⟩,⟨(R u85 Z1064 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1336 u92 92),(R u120 Z2906 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨Z404,Z1620,Z3524,Z404⟩,⟨Z896,(R u101 Z2000 101),(R (R Z4114 u106 106) u107 107),Z896⟩,⟨Z1128,(R (R (R Z2618 u49 49) u59 59) u179 179),Z1128,Z1128⟩,⟨(R u21 Z1449 21),(R u121 (R Z2945 u105 105) 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1532,Z3208,(R u1 Z44 1)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1735 u33 33) u36 36),Z3823,(R (R Z534 u12 12) u15 15)⟩,⟨Z954,(R u101 Z2310 101),Z4148,Z954⟩,⟨Z1193,(R u37 (R u21 Z2710 21) 37),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z130 65),Z1557,(R u120 Z3299 120),(R u65 Z130 65)⟩,⟨Z723,(R u101 Z1901 101),(R Z3954 u14 14),Z723⟩,⟨(R (R Z1011 u28 28) u148 148),Z2382,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1265 121),Z2799,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z287,Z1588,Z3428,Z287⟩,⟨(R u79 (R u76 Z809 76) 79),(R u37 Z1960 37),Z4052,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u21 Z1077 21),Z2560,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1340 u92 92),(R u120 Z2910 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3608,(R u65 Z434 65)⟩,⟨Z901,(R (R Z2034 u36 36) u56 56),(R Z4118 u106 106),Z901⟩,⟨(R u21 Z1140 21),Z2643,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u85 Z1482 85),(R u121 Z3036 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2700077 ok2700077)
