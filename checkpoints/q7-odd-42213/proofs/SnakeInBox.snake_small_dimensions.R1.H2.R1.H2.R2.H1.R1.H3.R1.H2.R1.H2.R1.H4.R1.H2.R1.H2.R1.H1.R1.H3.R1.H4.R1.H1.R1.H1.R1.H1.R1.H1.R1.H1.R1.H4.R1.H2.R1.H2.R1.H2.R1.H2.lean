import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s1877090 : Store4 := (node (node (node (node (node (lf 57349) (lf 53332622835744) (lf 57349) (lf 57349)) (node (lf 1324114368627269638) (lf 811091) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 139101174472861) (lf 3326247) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101206735) (lf 105565196386356) (lf 15101206735) (lf 15101206735))) (node (node (lf 2751602697) (lf 134155989721284) (lf 2751602697) (lf 2751602697)) (node (lf 7315365933) (lf 16443547829) (lf 7315365933) (lf 7315365933)) (node (lf 5704818693) (lf 3211601) (lf 5704818693) (lf 5704818693)) (node (lf 9003002017000365523092) (lf 138553498501216) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 12147990677) (lf 66527500738601) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 68727731888189) (lf 3959857203) (lf 3959857203)) (node (lf 57179302821896) (lf 3309947) (lf 57179302821896) (lf 57179302821896)) (lf 68725718605909)) (node (node (lf 6510092321) (lf 16980484301) (lf 6510092321) (lf 6510092321)) (node (lf 8254890043) (lf 3195139) (lf 8254890043) (lf 8254890043)) (node (lf 15906480325) (lf 1474612) (lf 15906480325) (lf 15906480325)) (lf 139103053717709))) (node (node (node (lf 1409359877) (lf 1013431976714698912) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 2056437) (lf 26940786647049) (lf 26940786647049)) (node (lf 2080960) (lf 3309873) (lf 2080960) (lf 2080960)) (node (lf 6107603027) (lf 126455917625396) (lf 6107603027) (lf 6107603027))) (node (node (lf 44533509529617) (lf 495453140528414790) (lf 44533509529617) (lf 44533509529617)) (node (lf 3154436111) (lf 16712106200) (lf 3154436111) (lf 3154436111)) (node (lf 15302492357) (lf 3318163) (lf 15302492357) (lf 15302492357)) (node (lf 671814) (lf 138553766936676) (lf 671814) (lf 671814))) (node (node (lf 1946378259) (lf 16712016103) (lf 1946378259) (lf 1946378259)) (node (lf 1482805) (lf 563017030879117372) (lf 1482805) (lf 1482805)) (node (lf 745551) (lf 139647641436176) (lf 745551) (lf 745551)) (lf 68725718556749)) (node (node (lf 15100813469) (lf 1648386740300070990) (lf 15100813469) (lf 15100813469)) (node (lf 35738222026781) (lf 3326211) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449747535) (lf 1867876) (lf 7449747535) (lf 7449747535)) (lf 1826911))) (node (node (node (lf 4630683653) (lf 194620404039779) (lf 4630683653) (lf 4630683653)) (node (lf 468400752277356552) (lf 16980582645) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4362567712) (lf 3350935) (lf 4362567712) (lf 4362567712)) (node (lf 14631469267) (lf 116561118134336) (lf 14631469267) (lf 14631469267))) (node (node (lf 1220629) (lf 15973810407) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 8389615675) (lf 35737416622121) (lf 35737416622121)) (node (lf 6912860231) (lf 3309933) (lf 6912860231) (lf 6912860231)) (node (lf 16711950553) (lf 139654620758136) (lf 16711950553) (lf 16711950553))) (node (node (lf 2213753419977885646860) (lf 16712016041) (lf 2213753419977885646860) (lf 2213753419977885646860)) (node (lf 32988906012708) (lf 1139548161054572732) (lf 32988906012708) (lf 32988906012708)) (node (lf 5436448837) (lf 105563585773596) (lf 5436448837) (lf 5436448837)) (lf 105181121531399715726917660)) (node (node (lf 55528357437477) (lf 16040960233) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 3227925) (lf 68723839311925) (lf 68723839311925)) (node (lf 14966989007) (lf 2080894) (lf 14966989007) (lf 14966989007)) (lf 794719))) (node (node (node (lf 4764852231) (lf 486445941139456036) (lf 4764852231) (lf 4764852231)) (node (lf 483373) (lf 16980549861) (lf 483373) (lf 483373)) (node (lf 1613893) (lf 3260747) (lf 1613893) (lf 1613893)) (node (lf 50583239802900) (lf 139650862661696) (lf 50583239802900) (lf 50583239802900))) (node (node (lf 46731190509573) (lf 1908841) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416572945) (lf 17114833147) (lf 35737416572945) (lf 35737416572945)) (node (lf 6912794631) (lf 3309935) (lf 6912794631) (lf 6912794631)) (lf 14967070931)) (node (node (lf 1318945) (lf 68726792429613) (lf 1318945) (lf 1318945)) (node (lf 16376103093) (lf 8523726942) (lf 16376103093) (lf 16376103093)) (node (lf 7315497029) (lf 136349911810076) (lf 7315497029) (lf 7315497029)) (lf 123709890928845)) (node (node (lf 10773348927599370608644) (lf 130857723101360) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 68723570810909) (lf 3309861) (lf 68723570810909) (lf 68723570810909)) (node (lf 1712209) (lf 125355600674856) (lf 1712209) (lf 1712209)) (lf 140202833862863)))) (node (node (node (node (lf 155653) (lf 1013431976714764496) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 811059) (lf 1384489) (lf 1384489)) (node (lf 139100905971869) (lf 3195179) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101206733) (lf 116560312827956) (lf 15101206733) (lf 15101206733))) (node (node (lf 112710479126669) (lf 134156258156740) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 16443416757) (lf 3288719399) (lf 3288719399)) (node (lf 55531042086981) (lf 3178845) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003002018649834291348) (lf 139653010145376) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 14295474325) (lf 7047258153) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 68726792364093) (lf 3557187603) (lf 3557187603)) (node (lf 57179973926920) (lf 1179664) (lf 57179973926920) (lf 57179973926920)) (lf 51133398294557)) (node (node (lf 35736342732817) (lf 1957999) (lf 35736342732817) (lf 35736342732817)) (node (lf 3959840795) (lf 3227907) (lf 3959840795) (lf 3959840795)) (node (lf 1695823) (lf 1572928) (lf 1695823) (lf 1695823)) (lf 121510330736797))) (node (node (node (lf 4630585349) (lf 1013431976446263456) (lf 4630585349) (lf 4630585349)) (node (lf 468400752277372964) (lf 2007251) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 1581121) (lf 3326257) (lf 1581121) (lf 1581121)) (node (lf 745555) (lf 136351522422836) (lf 745555) (lf 745555))) (node (node (lf 1812111379) (lf 495453140528414758) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 2056315) (lf 7449468967) (lf 7449468967)) (node (lf 15302557893) (lf 3228003) (lf 15302557893) (lf 15302557893)) (node (lf 770118) (lf 139653278580836) (lf 770118) (lf 770118))) (node (node (lf 3959660571) (lf 15638257833) (lf 3959660571) (lf 3959660571)) (node (lf 33538661834773) (lf 68726725247036) (lf 33538661834773) (lf 33538661834773)) (node (lf 181425459019852) (lf 1277980) (lf 181425459019852) (lf 181425459019852)) (lf 51132995575837)) (node (node (lf 15100813457) (lf 1648386740299874350) (lf 15100813457) (lf 15100813457)) (node (lf 68723839311931) (lf 3350935) (lf 68723839311931) (lf 68723839311931)) (node (lf 6375989319) (lf 1884262) (lf 6375989319) (lf 6375989319)) (lf 69825498701915))) (node (node (node (lf 4630814725) (lf 1876069) (lf 4630814725) (lf 4630814725)) (node (lf 15570698409) (lf 16712114405) (lf 15570698409) (lf 15570698409)) (node (lf 4362469408) (lf 3162443) (lf 4362469408) (lf 4362469408)) (node (lf 1744981) (lf 125357211287616) (lf 1744981) (lf 1744981))) (node (node (lf 46731190509587) (lf 15571148998) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189333009) (lf 8523833435) (lf 26941189333009) (lf 26941189333009)) (node (lf 843847) (lf 3342701) (lf 843847) (lf 843847)) (node (lf 6376104027) (lf 139654889193596) (lf 6376104027) (lf 6376104027))) (node (node (lf 8117414157133615890572) (lf 1117020816129425576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 32988906012692) (lf 1139548160517701820) (lf 32988906012692) (lf 32988906012692)) (node (lf 6241787981) (lf 116558702215196) (lf 6241787981) (lf 6241787981)) (lf 123709890978005)) (node (node (lf 29139809902597) (lf 16040960209) (lf 29139809902597) (lf 29139809902597)) (node (lf 68723839311917) (lf 3326235) (lf 68723839311917) (lf 68723839311917)) (node (lf 14966972615) (lf 98967321215016) (lf 14966972615) (lf 14966972615)) (lf 778331))) (node (node (node (lf 4765048839) (lf 468429893160960036) (lf 4765048839) (lf 4765048839)) (node (lf 483375) (lf 16980549845) (lf 483375) (lf 483375)) (node (lf 5704884293) (lf 3293515) (lf 5704884293) (lf 5704884293)) (node (lf 46734747664404) (lf 125359358771296) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 46732801187861) (lf 7047274597) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 16980599003) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1687751) (lf 3252619) (lf 1687751) (lf 1687751)) (lf 1810525)) (node (node (lf 4362346525) (lf 1639370194458083372) (lf 4362346525) (lf 4362346525)) (node (lf 134153036538004) (lf 140204511707358) (lf 134153036538004) (lf 134153036538004)) (node (lf 7315628109) (lf 138548935098396) (lf 7315628109) (lf 7315628109)) (lf 139103322218709)) (node (node (lf 25841275035655) (lf 1007715) (lf 25841275035655) (lf 25841275035655)) (node (lf 95507501207548606221221916) (lf 3211559) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510223439) (lf 126455112319016) (lf 6510223439) (lf 6510223439)) (lf 1843297)))) (node (node (node (node (lf 155655) (lf 8302034753247350751392) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 679987) (lf 22542605918217) (lf 22542605918217)) (node (lf 105565801316508) (lf 3244331) (lf 105565801316508) (lf 105565801316508)) (node (lf 15101206673) (lf 123157382692916) (lf 15101206673) (lf 15101206673))) (node (node (lf 9961593105863934074886) (lf 1892455) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719375) (lf 2039929) (lf 3288719375) (lf 3288719375)) (node (lf 55531042021381) (lf 3277149) (lf 55531042021381) (lf 55531042021381)) (node (lf 6308905030) (lf 126459138850916) (lf 6308905030) (lf 6308905030))) (node (node (lf 14295670933) (lf 8121032745) (lf 14295670933) (lf 14295670933)) (node (lf 3959840787) (lf 68727664902204) (lf 3959840787) (lf 3959840787)) (node (lf 57179973910536) (lf 125353990062096) (lf 57179973910536) (lf 57179973910536)) (lf 53332555767885)) (node (node (lf 10625756967207516209168) (lf 69826438291535) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 549472143847866394) (lf 3252619) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 5436465223) (lf 1736788) (lf 5436465223) (lf 5436465223)) (lf 139103053717661))) (node (node (node (lf 4630618117) (lf 1013430876934635680) (lf 4630618117) (lf 4630618117)) (node (lf 468396903785332744) (lf 2056403) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 35738154827808) (lf 3309875) (lf 35738154827808) (lf 35738154827808)) (node (lf 679955) (lf 138550545711156) (lf 679955) (lf 679955))) (node (node (lf 3422724115) (lf 468430992672604198) (lf 3422724115) (lf 3422724115)) (node (lf 495422350444249102) (lf 8523849851) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 1630279) (lf 3309923) (lf 1630279) (lf 1630279)) (node (lf 15101272277) (lf 136354877866086) (lf 15101272277) (lf 15101272277))) (node (node (lf 6107144219) (lf 16712016101) (lf 6107144219) (lf 6107144219)) (node (lf 29140480991253) (lf 1139548161054703836) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794253) (lf 92369446043676) (lf 1794253) (lf 1794253)) (lf 68725718556701)) (node (node (lf 15101075617) (lf 17114718439) (lf 15101075617) (lf 15101075617)) (node (lf 35738221977645) (lf 3326223) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449862223) (lf 2031736) (lf 7449862223) (lf 7449862223)) (lf 6510338127))) (node (node (node (lf 2617319431) (lf 59930162520101) (lf 2617319431) (lf 2617319431)) (node (lf 127555161366664) (lf 16712114389) (lf 127555161366664) (lf 127555161366664)) (node (lf 35738154827808) (lf 3195211) (lf 35738154827808) (lf 35738154827808)) (node (lf 51132995510293) (lf 126456722931776) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 46732801122323) (lf 130857454854342) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622097) (lf 8523833403) (lf 35737416622097) (lf 35737416622097)) (node (lf 581639) (lf 3211631) (lf 581639) (lf 581639)) (lf 6376087635)) (node (node (lf 6375612431) (lf 1941613) (lf 6375612431) (lf 6375612431)) (node (lf 29140413874196) (lf 1139544861982818492) (lf 29140413874196) (lf 29140413874196)) (node (lf 7315529805) (lf 123155772080156) (lf 7315529805) (lf 7315529805)) (lf 139103053766869)) (node (node (lf 55528894308389) (lf 15906709681) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311901) (lf 3326241) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040714439) (lf 105564391079976) (lf 16040714439) (lf 16040714439)) (lf 778319))) (node (node (node (lf 1122313) (lf 486445941139210276) (lf 1122313) (lf 1122313)) (node (lf 163831125229612) (lf 16980549813) (lf 163831125229612) (lf 163831125229612)) (node (lf 6778626117) (lf 3342667) (lf 6778626117) (lf 6778626117)) (node (lf 9003002018649834406084) (lf 126458870415456) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 46732801122309) (lf 8121032807) (lf 46732801122309) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 2072701) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 4765294601) (lf 3187075) (lf 4765294601) (lf 4765294601)) (lf 53332555817045)) (node (node (lf 6509830173) (lf 1639378441399271468) (lf 6509830173) (lf 6509830173)) (node (lf 16376045716) (lf 3162371) (lf 16376045716) (lf 16376045716)) (node (lf 14027432133) (lf 139648446742556) (lf 14027432133) (lf 14027432133)) (lf 123709890928797)) (node (node (lf 56628003282983) (lf 1007699) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138589) (lf 3227943) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510223377) (lf 136350717116456) (lf 6510223377) (lf 6510223377)) (lf 53332690051153)))) (node (node (node (node (lf 141838207991812) (lf 1013431976714764448) (lf 141838207991812) (lf 141838207991812)) (node (lf 26940786663433) (lf 67076786634802) (lf 26940786663433) (lf 26940786663433)) (node (lf 2089153) (lf 3309867) (lf 2089153) (lf 2089153)) (node (lf 696403) (lf 125356405981236) (lf 696403) (lf 696403))) (node (node (lf 44533509398543) (lf 56631493189671) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449485359) (lf 16712106216) (lf 7449485359) (lf 7449485359)) (node (lf 14228750533) (lf 3293533) (lf 14228750533) (lf 14228750533)) (node (lf 770130) (lf 136354743648356) (lf 770130) (lf 770130))) (node (node (lf 1777813) (lf 15638257893) (lf 1777813) (lf 1777813)) (node (lf 1378133375302656018) (lf 68727664771132) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 647245) (lf 138548129792016) (lf 647245) (lf 647245)) (lf 68725987057749)) (node (node (lf 12953329821) (lf 69826438291503) (lf 12953329821) (lf 12953329821)) (node (lf 1548349) (lf 3293443) (lf 1548349) (lf 1548349)) (node (lf 6376005711) (lf 1835104) (lf 6376005711) (lf 6376005711)) (lf 8265136760400524181660))) (node (node (node (lf 2483200005) (lf 6913040483) (lf 2483200005) (lf 2483200005)) (node (lf 468400752277372936) (lf 16779215058) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 4362567728) (lf 3326269) (lf 4362567728) (lf 4362567728)) (node (lf 14698586323) (lf 139650057355316) (lf 14698586323) (lf 14698586323))) (node (node (lf 369322658980069395) (lf 130857454854342) (lf 369322658980069395) (lf 369322658980069395)) (node (lf 1450033) (lf 8389615707) (lf 1450033) (lf 1450033)) (node (lf 647239) (lf 3178861) (lf 647239) (lf 647239)) (node (lf 16711885013) (lf 139653412798566) (lf 16711885013) (lf 16711885013))) (node (node (lf 10404369013426366930962) (lf 15638241449) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33538661720085) (lf 1139548161054703804) (lf 33538661720085) (lf 33538661720085)) (node (lf 14631420108) (lf 98966515908636) (lf 14631420108) (lf 14631420108)) (lf 105180088500219139439820828)) (node (node (lf 29140078370853) (lf 140203773452495) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977629) (lf 3178773) (lf 35738221977629) (lf 35738221977629)) (node (lf 14027448519) (lf 2064508) (lf 14027448519) (lf 14027448519)) (lf 8523620447))) (node (node (node (lf 4764803079) (lf 486445941139456068) (lf 4764803079) (lf 4764803079)) (node (lf 385069) (lf 16712114357) (lf 385069) (lf 385069)) (node (lf 106115489988768) (lf 3244363) (lf 106115489988768) (lf 106115489988768)) (node (lf 50583239802948) (lf 138551351017536) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 29139004465157) (lf 15973802182) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605737) (lf 13946306041455445753914) (lf 35737416605737) (lf 35737416605737)) (node (lf 6912860231) (lf 3285391) (lf 6912860231) (lf 6912860231)) (lf 14967087323)) (node (node (lf 2147696654) (lf 68726792429645) (lf 2147696654) (lf 2147696654)) (node (lf 32988905898004) (lf 8523825246) (lf 32988905898004) (lf 32988905898004)) (node (lf 6241755205) (lf 125354795368476) (lf 6241755205) (lf 6241755205)) (lf 139103053766813)) (node (node (lf 55528088969221) (lf 1071986469257216176) (lf 55528088969221) (lf 55528088969221)) (node (lf 68723570810925) (lf 3227941) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040845519) (lf 123156577386536) (lf 16040845519) (lf 16040845519)) (lf 1040479))) (node (node (node (lf 2751537159) (lf 134156258181349) (lf 2751537159) (lf 2751537159)) (node (lf 3288703013) (lf 16443547861) (lf 3288703013) (lf 3288703013)) (node (lf 6778691653) (lf 3178833) (lf 6778691653) (lf 6778691653)) (node (lf 8117540287063797563540) (lf 136354475212896) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10182836931262867980292) (lf 8121032805) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460905) (lf 68727732019293) (lf 12953460905) (lf 12953460905)) (node (lf 57179973926980) (lf 3219847) (lf 57179973926980) (lf 57179973926980)) (lf 53332555816989)) (node (node (lf 4362346513) (lf 16980484325) (lf 4362346513) (lf 4362346513)) (node (lf 4094124083) (lf 3187075) (lf 4094124083) (lf 4094124083)) (node (lf 14832738501) (lf 1376296) (lf 14832738501) (lf 14832738501)) (lf 139103322218653)) (node (node (lf 1324083581899038726) (lf 1007667) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 139101174472885) (lf 3309863) (lf 139101174472885) (lf 139101174472885)) (node (lf 12396644407632502292496) (lf 139649252048936) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 53332622934048)))))
set_option maxRecDepth 65536 in
private def p1877090 : Prog := (q (q (q (q (q (q (q (q (w 0xb5a1dac1330349 0x61c0d343b7855a 0xeee13e82d68773 0xa2616a828905a5) (w 0xb340ce825f0251 0x6760c7829b0576 0x67e0d1828b033d 0xa6c0d1c2b90599)) (q (w 0xaee0c381988517 0x68a169c2ad058d 0xe2c1c6838f0522 0xb5615c82d08347) (w 0xaa21dec33f0629 0xae416743bf8522 0xd3c0228352859f 0xd4e12f8288869f))) (q (q (w 0x52c18383290635 0x39c16843c1813a 0xf16141821a8787 0xd3c02080430705) (w 0xe0e12a8288869f 0x272159c2b305ad 0x57c0a74307860e 0x82c1068173036e)) (q (w 0x19c080811682e7 0xf1e03081fe822f 0xef60a583bd0669 0xb6a1e4c0610225) (w 0x7bc0d243cb8572 0xf3e08f8196879b 0x86a1e6c1870799 0xbac17443d180ea)))) (q (q (q (w 0x65c140821685d3 0xf4e01d819885d7 0xa9a1eac297054d 0x47c1c943d78522) (w 0xb94171800687b3 0xb9608f838685c7 0x85a182c3050139 0xc5c0a543db84f6)) (q (w 0xf7613e82c6862f 0x1a1efc25f043d 0xb1a16ec2df05ba 0xec06942df84fe) (w 0xf1e0f883c687c3 0x67a1f1c1f103fd 0x7dc16b43e58232 0xfa6141821887cf))) (q (q (w 0x73415d43eb81aa 0xfbe12682a687db 0xf021f8c1cd0331 0xf02025c04b009a) (w 0x66a026c26504ce 0x65a1f9c18705ca 0x6aa1fac11f039a 0x98c11743f78266)) (q (w 0xfee09981a887f3 0xb6a1fec1f70771 0xba400343ff84da 0x1006010814485d3) (w 0x8b2115c20f0455 0xf9a201c133041e 0x4b41fc4405855a 0xfc601d83f087f3))))) (q (q (q (q (w 0x372203c11f0751 0x8ec2014297852e 0x102614c82228807 0x1a173c2e7000d) (w 0xc0c04e400785c2 0x31e18680c6813b 0x52a170c3130295 0xc640a54303862a)) (q (w 0xc4e18d814a861b 0x8420a5c31d0295 0xcb410843158656 0xade1a082b68423) (w 0x1a170c33d05c1 0xcfc04e4007867e 0xc0e19f8302813b 0xbda178c33b05e1))) (q (q (w 0xcec17e42f78676 0xc5619d831485fb 0xc9a186c3370619 0xca417343198652) (w 0xc4e194831285cf 0xbca176c31105d9 0xc4418042f38622 0xc3e188830e8603)) (q (w 0xc2a17ac31105e9 0x5340ce430b8622 0x67603a83ea829b 0x342188c0750439) (w 0x45218dc075078a 0x3bc088411581de 0x63409a82e2863b 0xc4a0d5c1a70356)))) (q (q (q (w 0xeaa171c1f503e6 0x6041014327847e 0x9b4118418183f2 0xca608c81a08407) (w 0x7fa159c1eb0565 0x20404541eb83d6 0xcb60dd83828657 0x9720dfc1bf03d5)) (q (w 0x8720f5c2e1065e 0xb8418f43378022 0x95c09182ea863f 0x85610a82868677) (w 0x29e05380a30455 0xc5a115c077066d 0x56c10e433782f6 0xad416b433d82ae))) (q (q (w 0xcfe0ad8216856b 0xb32074c0e900a1 0xafc10a434184aa 0xf161ed82c4842b) (w 0x4421edc20f050d 0x29402b43eb81d6 0x5440aa82ea814b 0x2c405b830682a3)) (q (w 0x102e15a83c085d7 0x3620c4c189032d 0x14a07ec34b01fa 0x78414540238046) (w 0x2d4089405384c2 0x47412b8216816b 0x5a40b28228823b 0x5a619a826a82cb)))))) (q (q (q (q (q (w 0xb320f0c24b0405 0x644147425784be 0x6c60d883be8517 0xdea19ac29904ad) (w 0xa8c06d440d847a 0xb6e13882da81b7 0x103e03081f10401 0x6621f7c29307dd)) (q (w 0x8220dac1b3036a 0x4041684185830a 0x104e08183528823 0x95a20ac0610221) (w 0xaa212bc2990572 0xa5614a81af835e 0xaa610b81bb0681 0xa8e02282a301b9))) (q (q (w 0x37218ec05b0639 0x95413c43418542 0x56c0d9814a84f3 0xd401e82e8882f) (w 0x10660f783b8807b 0x44220dc1330799 0x984167441d81ce 0x49e0b0812684c3)) (q (w 0xb120b0c1c70575 0xef4135425b84b6 0x8c40ba813a84d7 0x39c1c141758466) (w 0xaee01883e48467 0x80a0b8c1710419 0x39c19642038492 0x1160228364865b)))) (q (q (q (w 0x2d20a6c1d50299 0xa7406c405f80be 0x7560e4833a816b 0x52a0a8c15302a1) (w 0xf420dec1bd038a 0x77c20941c5841e 0xe0e122840c8677 0xc6c1e7832d0621)) (q (w 0xef60c383ce865b 0x2d21e8c25107ad 0x6ec1de40b58206 0x40e12683930722) (w 0xae41cc82650451 0x9540f582cd0262 0xaf410d821700e2 0xef40e181cb041e))) (q (q (w 0xa441c883d90206 0xdd411c80b506a2 0xe4c124839504a2 0x5e40a140b5849a) (w 0xa440d780b48207 0xf40de40b587aa 0x8a2098c3cf0336 0x94610781bd8266)) (q (w 0xfa03fc01500fd 0x1e216ec2dd05de 0x5c4103409f813e 0x8040a981fe82e3) (w 0xd460bd83c0840f 0x4fa1bac2e90295 0x73a0bdc17b025e 0xf820e7c2e10646))))) (q (q (q (q (w 0x91c118439181de 0xe5614f821e8727 0x3420e2c11f0389 0x47c0cd40d180ea) (w 0xede0f783b68733 0x62608f81c10311 0x86a18fc31f02fd 0xd4203bc077024a)) (q (w 0xacc05b80b1040e 0xace1e48061081e 0x4521a8c11f0635 0x840a140b98172) (w 0x48c19f8196822b 0xc3419281d0867f 0x5260a481d08793 0x2020c4c1890295))) (q (q (w 0xf5604680910146 0x7421ecc01b0119 0x26406343e18646 0xcec1d1409980f2) (w 0xac412d433b8756 0x70417083c1065e 0xcbe15882c484b7 0x1e404780970101)) (q (w 0xf8204bc3d5013e 0xa1a04fc2e104b6 0xcec1ae42b7856e 0x28412e433b8766) (w 0x8a41ea40a181ae 0xf0404e816d05f6 0x27604680910146 0xe341c78257070d)))) (q (q (q (w 0xf04075809e8453 0x4bc1ba409f8382 0x1f41e041218242 0x3841434137826e) (w 0x70c0e58374870f 0x3c04840398072 0xc7c0a241c38012 0x3b406b4375825e)) (q (w 0x2840ce40ed80de 0xbf41ea40a180ea 0xc160468305026e 0x744191812f05c1) (w 0xc4c108432382ae 0xa1c1d1c12f0266 0xc8e0ab83230582 0x4bc1d18313056d))) (q (q (w 0xade0838362825f 0x7060e481c1062d 0x26c07083db0101 0x3860a381488103) (w 0x30c097838701a5 0x4be0c383a30242 0x30c17483330141 0x71c1e740a1824a)) (q (w 0xd1c0bc8114828f 0xbaa08ac1850412 0xe4402d810d0182 0xc3419281d101de) (w 0x4d4097410d8626 0x55c0da81a9025f 0x5260c3819b0332 0xd12199c25f0811))))))) (q (q (q (q (q (q (w 0x5140348021030a 0x54c12b839b06ae 0x6cc0f881f5021a 0xec0f481bb032a) (w 0x46c09a8120821b 0xd40c381f30352 0x61c08681970243 0xd1c0bc8400821b)) (q (w 0x65c0dd81850412 0x7a40c380690242 0xe820a2c03b06b6 0x434104c14503e2) (w 0x4361b883b90292 0xcc40f6831901c1 0xcf412e81eb01de 0x6740da80ed01ae))) (q (q (w 0x38603a81870332 0x3b60d4801707b1 0x7d40f9814b007a 0x1d40918149830e) (w 0x48e1048187065a 0xff408683b901c2 0x436199836881c3 0xe84036812f0229)) (q (w 0x7c408c810d072e 0x66c0da81bb02ae 0x4360f481870332 0xda208ac1450741) (w 0x6ec08a812f84ae 0xdc40c38121032e 0x4360fb810d03e2 0x66c06a833d0141)))) (q (q (q (w 0x3b409180750332 0xee4070810d00ea 0x7c0a140a1830e 0x105c06182e881c3) (w 0x66c0ce80d5024a 0x61c0fa80750332 0x4560b581a8821b 0xba4091c1f50295)) (q (w 0x21405641258186 0xc8c0d440858112 0xfc4092808981a6 0x6d40cc81c9038e) (w 0x5fa056c1870336 0x1ec0a1808f0166 0xf0409a801f0642 0x1bc06081150606))) (q (q (w 0xfc4056808901da 0x6d40cc81c9038e 0x27203dc1870336 0x30407b80a3060a) (w 0x35c04680910506 0x4039800b01aa 0x66c0da81c900f6 0x522039c1870332)) (q (w 0x9fc0ca82c902b2 0x52203dc0cd0196 0x1ec0cb80898392 0x1ee0398187019a) (w 0x1ca04ec26d0725 0x28e1dc80a10242 0x50201ec03d0245 0x96a00fc135003e))))) (q (q (q (q (w 0x2b608781c90162 0x19402b40cb83ea 0xac41e0804f0166 0x640478315050e) (w 0x6a400b801b0272 0x7040a582f505e6 0x7240d981c7030e 0x33c01e80cb03ea)) (q (w 0x6cc0e4808900de 0xd403d80a3032e 0x2841f883b900e6 0x5240864017830e) (w 0x5c03a81d501da 0x5e05083b9030e 0x25a00cc1f50381 0x6e0d483fb027a))) (q (q (w 0xd8c01ac10706e1 0x14402d803d83ee 0x7c4186832503a2 0x3406380e301be) (w 0xbe417f801b0006 0x66c0ab81b50626 0xe0fa81870332 0x382027c2f90131)) (q (w 0x13c189816b02ce 0xc002800101da 0x6640cd81b502ae 0xe00b83b9030e) (w 0x3a2017c049005d 0x1f405b82eb0096 0x341ea808d0122 0xbc17480130016)))) (q (q (q (w 0x52c1e482ff00b6 0xc0fa81570626 0x6640cd83b9036a 0x4d40d44003830e) (w 0x34001803c801b 0xee40f881870772 0xbe0dd82288007 0xf24019801f0071)) (q (w 0x4bc19d403d832a 0x1240e5803c8093 0xbc0fa81b30376 0xe341a083a8805f) (w 0xbe417f801a807b 0x44006c2e3001a 0x65c0c3801b8236 0x61c018803d005e))) (q (q (w 0xce0198038805f 0x5c1dc81f7005d 0xe1dc81f10006 0xdaa017c1f10771) (w 0xe61b48371013a 0xfc177811505c1 0x6a01ec0050002 0x6e0cb83b9002e)) (q (w 0x3f2024c187039a 0x12e1b483630542 0x12c1c08107071d 0xee400b804903ee) (w 0x12c1b0404f8006 0xc027801707da 0x6e0c3801a8097 0x13e05680b7021d)))))) (q (q (q (q (q (w 0xa1c04582270421 0x3cc16082eb00f2 0xc4c17b804f01d6 0xb40d4816b0382) (w 0x12c00b818705ba 0x13e0e483b90366 0x2c405b81f5013d 0xf402781c300a3)) (q (w 0x61c00d81b30392 0xbc02580170772 0x5c006401b8092 0x6640e483b90336) (w 0x242006c1870036 0x584009800b00a2 0x6640e4819b07da 0x61c1dc804b0036))) (q (q (w 0x22a001c003001a 0xa006c137014e 0x2a402b4013877a 0xcaa00dc0a50116) (w 0x84032801b017a 0xa1c10a820f07aa 0xfc002802d0056 0xbc417e82f50616)) (q (w 0xafc0d983170296 0xbfa00dc1f504b2 0x1dc10783d505c6 0x6c0008009001e) (w 0x7241dc8187078a 0x5c00181c7039a 0x15a00dc013032a 0x15a012c065004a)))) (q (q (q (w 0x8404780270052 0x26c04080250802 0xc0418782f501f6 0x6a40b5818905da) (w 0xee40c380050056 0x1c410b82830392 0x7340ca82c3043a 0xc00b8013038e)) (q (w 0xbbc0fa82e0800b 0xb0c1158005007e 0x7241dc81b30036 0x4c00b8003039a) (w 0x1dc10783d4800b 0xfc0008009001e 0x31400683068003 0x86415f8259050e))) (q (q (w 0x141cc4009841e 0x51a002c003030e 0xa006c003030e 0x85410b400f823e) (w 0xbaa004c20f0012 0xafc161810f01ca 0x6cc0b58313043a 0xdd413480848037)) (q (w 0xbac02f811300aa 0x8541e280eb0782 0xce4004801b00e2 0xac0d4816b0626) (w 0x2004c1b3005a 0x2400c82f105fa 0x5c0c3800f0336 0x4c006800303aa))))) (q (q (q (q (w 0xee40fb83b9000a 0x6001818707ea 0x1a42008185068d 0xcc1e4835b02a2) (w 0xc0f48195003e 0x41d081b30376 0x161dc81f5005e 0x61c00284070335)) (q (w 0x400980030426 0xe6401880dc800b 0xc0c38005053a 0x83c1368388800b) (w 0xcc1f94009867e 0x241e482e5003e 0xe341c781f50796 0x7a400b8187000a))) (q (q (w 0xbc00080030426 0x7dc1dc80130366 0x65a000c35f0772 0xdaa001c18705ca) (w 0x61c1fd800583c2 0xee40fb83710002 0x260a9813e8003 0x361b0829706d9)) (q (w 0xf9a007c1f70769 0x7c41da40138556 0x661e68384802f 0x6e12f824f043d) (w 0x65a012c127043d 0x9bc1e540278552 0x66c066821a8053 0x4b40d2402b850e)))) (q (q (q (w 0x77c1e98358805b 0x6c41ce402f8376 0xac15580268067 0x61c013c20f023e) (w 0xc4201ec2910057 0x126144803f84aa 0xa44153824906d5 0x13e0be84008097)) (q (w 0x146124824d0749 0xe6a02ac41b0095 0xddc15381c5049a 0xa4402580550362) (w 0xfbc1d5404b87a2 0xa9c12483af0056 0xfc167402b8522 0x4041a5403f823e))) (q (q (w 0x15e101837a80ab 0xa4402b803f00a1 0xfe14882a700aa 0xa2a028c275022d) (w 0xb5415c805583ae 0xd5a02bc2910696 0xf402b810107de 0xec0c9802b007e)) (q (w 0x6dc16d402b87a2 0xb3c13082d503ce 0xb3c02882b90522 0xf60d88291054e) (w 0xe6401fc3ef06d1 0xd8c025802b030e 0x6609980188057 0xe3c00c82490711)))))))) (q (q (q (q (q (q (q (w 0x12a028c0ff0097 0xa44153829101b2 0xa4415381b100a2 0x64c01e404b8056) (w 0xf407f8360807b 0xe0201ec02b0096 0xae015803d016a 0xf606b82330339)) (q (w 0xae015823907ad 0xa6412f8247043d 0xae015836c8097 0x1461bb82410735) (w 0x9041b4829907bd 0xde202bc23906be 0x24a02dc3830096 0x16c02fc239017e))) (q (q (w 0xac0008245047e 0x8fc000402b86c6 0x196122800080b7 0x1be0c3839906d1) (w 0x1c61d581c5075d 0xf2c14781b90321 0x1ce15c829104e2 0x6ec02a83bd06ad)) (q (w 0x1c415c8073059a 0x92411c806f0076 0x10640c98291054e 0x6ec03981a280ab) (w 0xe2400c8003071e 0x64c153824900aa 0xe0fd8291057a 0xf5c12480270065)))) (q (q (q (w 0x6614881870486 0x6600c81b10735 0xce073824306a1 0xe1200cc0030031) (w 0xfbc00180190362 0x924013837a8007 0xa440c382a70472 0xfbc1bc401986e6)) (q (w 0x4c2001c0030032 0x90c0c3817b003e 0xcc0244019823e 0xe7c0ef811f0486) (w 0xe6401d83590032 0x61c00b4019830e 0xe9c02583ad073e 0xc1c5837d0032))) (q (q (w 0x61c0178352802f 0xeb200fc019074e 0xec410f8247001e 0xa640c381df04ae) (w 0x5c00c83a704be 0x3e001838b06fa 0x7c015810b0209 0xdf400b800f0716)) (q (w 0x10c1b240038006 0x5e14c801a801f 0x3200cc23b04a1 0xc06483bf008e) (w 0xb62001c36d07a2 0xb4117401b87f2 0x15c000401f83d2 0x6c0d240278006))))) (q (q (q (q (w 0xc9c000401b83ee 0x9b400f83fe8057 0x8e40c3802b0572 0xa00fc0030002) (w 0x8f41d2402b80b6 0xc000802b8056 0x7bc0d3401f803e 0x8e40c3801a805b)) (q (w 0x4015801f0002 0x6ec1e340038006 0x9c00b80028037 0x5e03a803c8007) (w 0x7e0f783bb0059 0xcda013c2ab05ad 0xae1038201037e 0x5c40a68183029d))) (q (q (w 0x6b40ed802d841a 0x24c0578112805f 0xce125802f00b2 0xb4201dc31d0699) (w 0x16408880e70026 0xdfc05c8348807b 0x1ac034803d06ba 0xa6c019802f00b2)) (q (w 0x1b4016402f83b6 0x6b40ed802f06c6 0x1d41f480d0805b 0xcd4166839b04aa) (w 0xc6c0188328805f 0x35a019c29b002e 0xf603a831b0576 0xd941b0802d06cd)))) (q (q (q (w 0xa040d2402d8006 0x53c0c7828e808f 0xa6c0f284108093 0x15e101836a80ab) (w 0xa6c019828d005d 0x68408c8310805f 0xb44144828d04aa 0x5c018802f01ce)) (q (w 0x14c024402f8536 0x6041b840338572 0x832024c1db035a 0xa202dc1ad00da) (w 0x3b4173402983f2 0x304061801105d6 0x34418d80d7050a 0xb42008c24100ea))) (q (q (w 0x1840ff81bb083a 0xd9c15c829b03e2 0xdc0d54061856e 0x7fc01581bb002e) (w 0x1541a5401780ba 0xd8c1b88027002e 0xd9c0f8835f0482 0xf0a00bc36900c2)) (q (w 0xec0f28415004e 0xaca015c1ef0536 0xde0f782b503de 0x5c03083710056) (w 0x3bc008810e8057 0x14401781e506aa 0x4600b802b06ee 0xe6c1bc80370755)))))) (q (q (q (q (q (w 0x4603080170022 0x4400bc2a306c1 0xae12b83708023 0xbe01581bb07c5) (w 0x79415b805d06b9 0xcd2017c02f0056 0x9e01781ef004e 0x7fc0f2805d0695)) (q (w 0xbc0f780270376 0x4c19a40278022 0x44013801b0056 0xdc2008c1fb06ce) (w 0x7c00883f7000a 0xc0c0558168800b 0x4e00c84030023 0xed2002c1f10009))) (q (q (w 0x6e1f381f704fa 0xdc200fc00506cd 0x6c14d80490066 0x53a013c36b003e) (w 0x9c0148053029a 0x14016801f035a 0x812002c2a3004e 0x92c0ba401f80b2)) (q (w 0x6bc002836c804f 0x59c02340298536 0xc1b2402b82ca 0x40c102402d800a) (w 0xb1c08781bb010e 0xc0148364805f 0xd9411d80008053 0x15c0844033852a)))) (q (q (q (w 0xdb401f836d0066 0xde0ba836a8067 0x3d41b0834f01b5 0xee1b280e701e2) (w 0xb41b783dd0351 0xfe1b58237025a 0x11e0c581b30349 0xd7a004c1570011)) (q (w 0x12618982eb0496 0x2bc0248279065d 0x24000803b021e 0xdac11b812d008e) (w 0xfc016836f0472 0xec1b5823702de 0x8e4000802d06de 0xde1b1803702c6))) (q (q (w 0xdac01b813b046d 0x9b42028370806f 0xdac01b802d06de 0x18c01780ba806f) (w 0x73c0878059035a 0x7bc1f5830906ce 0x102c026831303d2 0x100c12c826704ca)) (q (w 0x9541ca83690032 0xb4c162804702b6 0xd9401d8133055a 0xb41b7823d0002) (w 0x21c04a835e805f 0x9dc0bc8143003a 0x4cc12a810f015e 0x100c13180010076))))) (q (q (q (q (w 0xb41b7823d0032 0xb1413e83fa803b 0x8f4000803b003a 0x8b200ec02d06de) (w 0x240b281bd0022 0xb2c09f827b055e 0x88412a8119058a 0x741b4829f072a)) (q (w 0xec1b28133005e 0xb41b7823d0002 0x2ac0b6826a8023 0x240de822d034a) (w 0x9ec13e82ad055e 0x8f409982c50596 0x43a004c02d06de 0x44127835f010e))) (q (q (w 0x95411181190282 0xda414f803b0012 0x8f4099800106ca 0xd8c016836f006e) (w 0x7f418f401d8066 0xb1c0d28021008e 0x93c13d828106be 0x554015801d045a)) (q (w 0x88c08c813f0282 0xda414f800904aa 0x41b2803b0266 0x44016836f047a) (w 0x261b18033006e 0x1340d6801f07d5 0x7f412c801306ce 0xb1c16281bb008e)))) (q (q (q (w 0x6400083650076 0xac0bc820f023a 0x4cc016836f047a 0xabc009401d83d2) (w 0x102c009401f855a 0xb1400e804704b2 0x4cc015801f058e 0x83c08e80010076)) (q (w 0x8f400c84030156 0x1a009c02d06de 0x1fc17d81a9031a 0x50c09f800b002a) (w 0x94c05580830026 0x2410980190806 0xd8c099823d0022 0xcc01b8225054a))) (q (q (w 0x41c00d8370800f 0x7740cf4009800e 0x7640e9814e8017 0x2e0d6800a8023) (w 0x2a009c2df01a1 0x12c1b7400b8086 0x411c8174802b 0x411e836a8033)) (q (w 0x6ec00940198032 0x5dc11a4013807a 0x7612481748037 0xe00183ed06dd) (w 0xd8200fc04106c1 0x78c0114021808a 0xae004836a8047 0x4016c01706c9))))))) (q (q (q (q (w 0x194016400180be 0x6006800106be 0xc400c800306b1 0x40108001003e) (w 0xe00e802a8003 0x91c01540018002 0x57402d8006801b 0x8c4015401d82be)) (q (w 0x74094839504e6 0x7e00e8129001a 0x82c0b9801b0021 0xac0d6806d041a) (w 0x74094801f001a 0xa4c0124011800e 0xd9400c836d049a 0x46008812b0022))) (q (q (w 0xd0a00dc0270055 0x39c094804f0046 0xd2c0338193001e 0x441b3831b01f2) (w 0xda400d835f0482 0x141b780170232 0x1c095800306da 0x3e00d835e800b)) (q (w 0xe200ac0150055 0x141098009076e 0x1400a801106ce 0x26014836e800b) (w 0x1414f800d0441 0x3c1228012801b 0x3e40d6800d06d2 0x24002800b0696)))) (q (w 0xd9c1db8034800b 0x160038009000a 0x60028001000d 0x6000801906c9) (w 0x800306d9 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1877090 : (runProg 5 (evenMask 217) (s1877090,get4 s1877090 0) p1877090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h76 h81 h91 h92 h100 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u11 := (R u75 Z512 75)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u43 := (R (R u81 Z3998 81) u107 107)
  have good : Claims4 f s1877090 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2926 57),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨Z1542,Z3506,Z1542,Z1542⟩,⟨(R u120 Z2045 120),Z4035,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z2591 u82 82) u113 113),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u21 Z1085 21),(R u121 Z2981 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u36 Z1727 36),Z3690,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2168,Z4139,Z2168,Z2168⟩⟩,⟨⟨(R u76 Z497 76),Z2662,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u57 Z1242 57),Z3168,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z3871,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,Z2335⟩,⟨⟨(R u15 Z787 15),(R u120 Z2793 120),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u21 Z1456 21),Z3319,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1937 101),(R u81 Z3984 81),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2372⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2485 u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,(R u121 Z2931 121),Z1001,Z1001⟩,⟨(R u95 (R (R (R Z1603 u79 79) u87 87) u93 93) 95),Z3550,(R u95 (R (R (R Z1603 u79 79) u87 87) u93 93) 95),(R u95 (R (R (R Z1603 u79 79) u87 87) u93 93) 95)⟩,⟨(R u57 Z2070 57),Z4043,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z373,(R (R Z2615 u59 59) u179 179),Z373,Z373⟩,⟨(R u21 Z1141 21),(R (R (R Z3101 u92 92) u123 123) u128 128),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3756,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R (R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59) u171 171),Z4146,(R (R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59) u171 171),(R (R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u15 Z619 15),(R u120 Z2678 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1288,(R (R Z3183 u58 58) u190 190),Z1288,Z1288⟩,⟨(R u37 Z1879 37),Z3917,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2346⟩,⟨⟨(R u76 Z816 76),(R (R Z2827 u53 53) u56 56),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1503,Z3327,Z1503,Z1503⟩,⟨(R u37 Z1961 37),(R u81 Z4002 81),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2382⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2973 121),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z3613,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2112 u73 73) u97 97) u107 107),Z4068,(R (R (R Z2112 u73 73) u97 97) u107 107),(R (R (R Z2112 u73 73) u97 97) u107 107)⟩⟩,⟨⟨Z459,(R (R (R Z2642 u83 83) u113 113) u123 123),Z459,Z459⟩,⟨Z1187,(R u57 Z3112 57),Z1187,Z1187⟩,⟨(R u36 Z1771 36),Z3816,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u76 Z2268 76),Z4166,(R u76 Z2268 76),(R u76 Z2268 76)⟩⟩,⟨⟨(R Z692 u142 142),(R u120 Z2691 120),(R Z692 u142 142),(R Z692 u142 142)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z3207 u128 128),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1906 37),Z3946,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2353⟩,⟨⟨Z896,(R u120 Z2886 120),Z896,Z896⟩,⟨Z1513,Z3415,Z1513,Z1513⟩,⟨(R u101 Z1986 101),(R u81 Z4016 81),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u43 (R u15 Z2389 15) 43)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2563 u58 58) u178 178),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1046 21),(R u121 Z2977 121),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1712,Z3666,Z1712,Z1712⟩,⟨(R (R (R Z2140 u44 44) u58 58) u170 170),Z4078,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z477,Z2647,Z477,Z477⟩,⟨Z1199,(R u121 Z3132 121),Z1199,Z1199⟩,⟨(R u43 Z1785 43),Z3824,(R u43 Z1785 43),(R u43 Z1785 43)⟩,(R u101 Z2313 101)⟩,⟨⟨Z777,Z2771,Z777,Z777⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R u37 Z1911 37),Z3958,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2366⟩,⟨⟨(R Z908 u17 17),(R (R u120 Z2909 120) u128 128),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1519,Z3495,Z1519,Z1519⟩,⟨Z2011,Z4026,Z2011,Z2011⟩,Z2416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z2482 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R u57 Z2927 57),Z989,Z989⟩,⟨Z1545,Z3519,Z1545,Z1545⟩,⟨(R u120 Z2051 120),Z4039,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z288,(R (R Z2592 u82 82) u113 113),Z288,Z288⟩,⟨(R u21 Z1130 21),(R u121 Z2982 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1729,Z3742,Z1729,Z1729⟩,⟨Z2169,Z4140,Z2169,Z2169⟩⟩,⟨⟨(R u76 Z498 76),(R u36 Z2663 36),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u57 Z1245 57),Z3178,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),(R u81 Z3899 81),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩,Z2336⟩,⟨⟨Z791,Z2806,Z791,Z791⟩,⟨(R u21 Z1464 21),Z3321,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z1958,(R u81 Z3988 81),Z1958,Z1958⟩,Z2373⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2486 u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2933 121),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1606,Z3551,Z1606,Z1606⟩,⟨(R u57 (R u43 Z2076 43) 57),Z4047,(R u57 (R u43 Z2076 43) 57),(R u57 (R u43 Z2076 43) 57)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2616 u59 59) u179 179),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1142 21),Z3105,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z3769,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59) u171 171),Z4147,(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59) u171 171),(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u15 Z621 15),(R u120 Z2680 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1294,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1294,Z1294⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u81 Z3942 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,Z2347⟩,⟨⟨(R u76 Z821 76),(R (R Z2830 u53 53) u56 56),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1504,Z3328,Z1504,Z1504⟩,⟨(R u37 Z1969 37),(R u81 Z4004 81),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2541,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u121 Z2974 121),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z3661,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨Z2117,Z4071,Z2117,Z2117⟩⟩,⟨⟨Z466,(R (R (R Z2644 u83 83) u113 113) u123 123),Z466,Z466⟩,⟨Z1188,(R u57 Z3117 57),Z1188,Z1188⟩,⟨(R u43 (R u36 Z1773 36) 43),Z3817,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R u37 Z2278 37),Z4167,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z723,(R Z2697 u100 100),Z723,Z723⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z3208 u128 128),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1907 37),Z3950,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2356⟩,⟨⟨Z897,(R u120 Z2888 120),Z897,Z897⟩,⟨Z1515,Z3449,Z1515,Z1515⟩,⟨(R u101 Z1995 101),Z4017,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u43 (R u15 Z2395 15) 43)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2565 u58 58) u178 178),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1050 21),(R u121 Z2978 121),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u36 Z1723 36),Z3668,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),Z4133,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z478,(R u36 Z2650 36),Z478,Z478⟩,⟨(R Z1205 u56 56),(R u121 Z3137 121),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107),Z3854,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107)⟩,Z2329⟩,⟨⟨(R u15 Z780 15),(R (R Z2776 u53 53) u56 56),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z3258 u123 123) u128 128),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u37 Z1913 37),Z3959,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2367⟩,⟨⟨Z942,(R u57 Z2923 57),Z942,Z942⟩,⟨Z1521,Z3500,Z1521,Z1521⟩,⟨(R u36 Z2016 36),Z4027,(R u36 Z2016 36),(R u36 Z2016 36)⟩,Z2435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2483,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R u57 Z2928 57),Z992,Z992⟩,⟨(R (R Z1547 u86 86) u93 93),Z3521,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u120 Z2057 120),Z4041,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R Z323 u5 5),Z2594,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1132 21),Z3052,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1732,Z3746,Z1732,Z1732⟩,⟨(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z4141,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u76 Z501 76),(R u36 Z2667 36),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u57 Z1254 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),Z3910,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩,Z2340⟩,⟨⟨(R Z803 u12 12),Z2823,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨(R (R Z1470 u31 31) u157 157),Z3322,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨(R u37 Z1959 37),(R u81 Z3996 81),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2374⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2487 u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 Z2940 121),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R Z1627 u28 28) u31 31) u160 160),Z3560,(R (R (R Z1627 u28 28) u31 31) u160 160),(R (R (R Z1627 u28 28) u31 31) u160 160)⟩,⟨(R u57 (R u43 Z2080 43) 57),Z4048,(R u57 (R u43 Z2080 43) 57),(R u57 (R u43 Z2080 43) 57)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2618 u59 59) u179 179),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u57 Z3106 57),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1765,Z3773,Z1765,Z1765⟩,⟨(R u76 Z2262 76),Z4151,(R u76 Z2262 76),(R u76 Z2262 76)⟩⟩,⟨⟨(R u15 Z622 15),(R u120 Z2684 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1296,(R Z3205 u128 128),Z1296,Z1296⟩,⟨(R u101 Z1891 101),Z3943,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2348⟩,⟨⟨(R u76 Z822 76),(R u120 Z2837 120),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1511,Z3390,Z1511,Z1511⟩,⟨(R u37 Z1972 37),(R u81 Z4012 81),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u43 Z2387 43)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2548,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u121 Z2975 121),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3663,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨Z2135,Z4072,Z2135,Z2135⟩⟩,⟨⟨Z469,(R (R Z2645 u83 83) u123 123),Z469,Z469⟩,⟨Z1190,(R u57 Z3118 57),Z1190,Z1190⟩,⟨(R u43 (R u36 Z1774 36) 43),Z3820,(R u43 (R u36 Z1774 36) 43),(R u43 (R u36 Z1774 36) 43)⟩,(R u37 Z2287 37)⟩,⟨⟨(R u15 Z733 15),Z2753,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z3210 u128 128),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1908 37),Z3952,(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2361⟩,⟨⟨Z898,(R u120 Z2898 120),Z898,Z898⟩,⟨Z1516,Z3475,Z1516,Z1516⟩,⟨(R u101 Z1996 101),Z4019,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u43 (R u15 Z2400 15) 43)⟩⟩,⟨⟨⟨Z141,(R (R Z2567 u58 58) u178 178),Z141,Z141⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2979 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u36 Z1724 36),Z3670,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2164,Z4134,Z2164,Z2164⟩⟩,⟨⟨Z479,(R u36 Z2655 36),Z479,Z479⟩,⟨(R Z1206 u56 56),Z3158,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u36 Z1822 36),Z3866,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2330⟩,⟨⟨(R u15 Z781 15),(R (R Z2777 u53 53) u56 56),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z3317,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u101 Z1932 101),Z3960,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2368⟩,⟨⟨Z943,(R u57 Z2924 57),Z943,Z943⟩,⟨Z1538,Z3501,Z1538,Z1538⟩,⟨(R u36 Z2029 36),Z4031,(R u36 Z2029 36),(R u36 Z2029 36)⟩,Z2437⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2484 u128 128),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z995,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z995,Z995⟩,⟨(R u95 (R u91 Z1586 91) 95),Z3524,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u57 (R u43 Z2067 43) 57),Z4042,(R u57 (R u43 Z2067 43) 57),(R u57 (R u43 Z2067 43) 57)⟩⟩,⟨⟨Z363,Z2610,Z363,Z363⟩,⟨(R u21 Z1133 21),(R (R (R Z3100 u92 92) u123 123) u128 128),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3747,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59) u171 171),Z4145,(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59) u171 171),(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u76 (R u75 Z595 75) 76),(R u120 Z2674 120),(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R u37 Z1873 37),Z3916,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2341⟩,⟨⟨(R u76 Z815 76),Z2824,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1500,Z3325,Z1500,Z1500⟩,⟨(R u37 Z1960 37),(R u81 Z4000 81),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2377⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z2490 57),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3604,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2096 121),Z4049,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R (R Z2641 u113 113) u123 123),(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,⟨Z1182,(R u57 Z3111 57),Z1182,Z1182⟩,⟨(R u43 (R u36 Z1770 36) 43),Z3810,(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨(R u76 Z2265 76),Z4153,(R u76 Z2265 76),(R u76 Z2265 76)⟩⟩,⟨⟨(R Z643 u5 5),(R u120 Z2686 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1305,(R Z3206 u128 128),Z1305,Z1305⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2351⟩,⟨⟨Z894,Z2849,Z894,Z894⟩,⟨Z1512,Z3412,Z1512,Z1512⟩,⟨(R u101 Z1985 101),(R u81 Z4014 81),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u43 Z2388 43)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2562 u58 58) u178 178),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1044 21),(R u121 Z2976 121),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3665,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z4077,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z476,(R (R (R Z2646 u83 83) u113 113) u123 123),Z476,Z476⟩,⟨Z1193,(R Z3129 u53 53),Z1193,Z1193⟩,⟨(R u43 Z1782 43),Z3823,(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u101 Z2304 101)⟩,⟨⟨(R (R (R u15 (R Z745 u11 11) 15) u31 31) u143 143),Z2770,(R (R (R u15 (R Z745 u11 11) 15) u31 31) u143 143),(R (R (R u15 (R Z745 u11 11) 15) u31 31) u143 143)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1910 37),Z3953,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2365⟩,⟨⟨Z899,(R u120 Z2908 120),Z899,Z899⟩,⟨Z1518,Z3491,Z1518,Z1518⟩,⟨(R u101 Z1998 101),Z4025,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u43 (R u15 Z2401 15) 43)⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z2589 u82 82) u113 113),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u21 Z1077 21),(R u121 Z2980 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u36 Z1726 36),Z3689,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2165,Z4138,Z2165,Z2165⟩⟩,⟨⟨(R Z480 u12 12),(R u36 Z2661 36),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u120 Z1226 120),Z3166,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3868,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,Z2333⟩,⟨⟨(R u15 Z785 15),(R u120 Z2790 120),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u21 Z1452 21),Z3318,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u101 Z1936 101),(R u81 Z3982 81),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2371⟩,⟨⟨(R (R Z957 u17 17) u27 27),(R u57 Z2925 57),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨Z1539,Z3505,Z1539,Z1539⟩,⟨(R Z2035 u56 56),Z4033,(R Z2035 u56 56),(R Z2035 u56 56)⟩,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1877090 ok1877090)
