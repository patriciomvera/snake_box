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
private def s2703923 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719399) (lf 4501428942933745877018) (lf 123154966773776)) (node (lf 44533509398543) (lf 3959840795) (lf 1013430876934635680) (lf 12080578612)) (node (lf 1286173) (lf 106115691421857) (lf 129757943038128) (lf 1925240)) (node (lf 125905424130181) (lf 7315496973) (lf 3326245) (lf 125905424130181))) (node (node (lf 4630618117) (lf 8781505959783715618958) (lf 51132995575837) (lf 10469818396)) (node (lf 10134659219) (lf 68723839311917) (lf 129757741613220) (lf 1597526)) (node (lf 6375612439) (lf 5704884293) (lf 68727732019293) (lf 6375612439)) (node (lf 26940786663461) (lf 4058707078566841466894) (lf 3178813) (lf 26940786663461))) (node (node (lf 4764803079) (lf 106114751766697) (lf 139103053717661) (lf 835619)) (node (lf 14295408787) (lf 139101174472885) (lf 66527500738601) (lf 14227914836)) (node (lf 53330676293649) (lf 56630687948871) (lf 69827176546366) (lf 53330676293649)) (node (lf 1044931881915941000) (lf 15101206733) (lf 3293521) (lf 1044931881915941000))) (node (node (lf 11342520455) (lf 33538661720085) (lf 6376054863) (lf 11275124776)) (node (lf 10805764245) (lf 8523358271) (lf 16980484325) (lf 15033262176)) (node (lf 1368227) (lf 1679555) (lf 3293455) (lf 1368227)) (node (lf 4094042157) (lf 120960776315028) (lf 3285391) (lf 4094042157)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 68725987057755) (lf 9664659472)) (node (lf 114908697043081) (lf 12685107355) (lf 59930162520101) (lf 116561118134336)) (node (lf 51131384602653) (lf 106115624304800) (lf 811091) (lf 1925246)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 3309863) (lf 8412490009117514285188))) (node (node (lf 2508919334607006007301) (lf 35737416622097) (lf 105181121531399715726917660) (lf 138548935098396)) (node (lf 29139004465171) (lf 68723570810909) (lf 495453140528414790) (lf 15302418532)) (node (lf 6375858199) (lf 6778560517) (lf 68727664902204) (lf 6375858199)) (node (lf 468400752277372964) (lf 16040714383) (lf 3350935) (lf 468400752277372964))) (node (node (lf 4765048839) (lf 106114751733905) (lf 69825498701915) (lf 983075)) (node (lf 12147990677) (lf 103915996946589) (lf 1925227) (lf 138552693194836)) (node (lf 15100813469) (lf 4765294601) (lf 3162371) (lf 15100813469)) (node (lf 876603) (lf 5839167571) (lf 3293533) (lf 876603))) (node (node (lf 756683911430455428) (lf 32988905898004) (lf 1843297) (lf 138549740404776)) (node (lf 87970997764232) (lf 12953575611) (lf 1957999) (lf 15033417824)) (node (lf 29139809902597) (lf 1794255) (lf 3277077) (lf 29139809902597)) (node (lf 7315365933) (lf 52232641470535) (lf 3187075) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 4058562945784431820814) (lf 68725718605853) (lf 92369446043676)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 468429893160960036) (lf 12885737536)) (node (lf 103914386186381) (lf 1597507) (lf 8523849851) (lf 103914386186381)) (node (lf 56628003282983) (lf 5436465223) (lf 3244331) (lf 56628003282983))) (node (node (lf 13221568645) (lf 35737416572945) (lf 139103053766869) (lf 12886237248)) (node (lf 46731190509573) (lf 106115557187765) (lf 1908841) (lf 1597560)) (node (lf 4362346525) (lf 125908377247941) (lf 139104127525053) (lf 4362346525)) (node (lf 97318121824421) (lf 6510223437) (lf 3162443) (lf 97318121824421))) (node (node (lf 11208351879) (lf 3959857203) (lf 6510338135) (lf 98967321215016)) (node (lf 14295670933) (lf 9298023808194401697964) (lf 1007723) (lf 835670)) (node (lf 15100813457) (lf 57179973926920) (lf 3252619) (lf 15100813457)) (node (lf 1925293) (lf 5839151123) (lf 3228003) (lf 1925293))) (node (node (lf 86321394720901) (lf 12148048020) (lf 53332622934048) (lf 13087703092)) (node (lf 118757994446984) (lf 35738356162593) (lf 13503516619794991923246) (lf 15301804132)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 3326235) (lf 55528894275589)) (node (lf 15906250925) (lf 51682885550102) (lf 85771570872336) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 68725987057741) (lf 116558702215196)) (node (lf 1812111379) (lf 35738221977645) (lf 129757943210180) (lf 138551351017536)) (node (lf 4228128795) (lf 811075) (lf 8523833403) (lf 4228128795)) (node (lf 11745435815) (lf 7449731143) (lf 3309873) (lf 11745435815))) (node (node (lf 13221666949) (lf 11879702697) (lf 123709890928797) (lf 704547)) (node (lf 10182981046450943836164) (lf 139100906021045) (lf 8121032807) (lf 1597566)) (node (lf 6510092321) (lf 5839118407) (lf 139104060407996) (lf 6510092321)) (node (lf 1044931881915957412) (lf 12396644407632502292496) (lf 3293515) (lf 1044931881915957412))) (node (node (lf 2751537157) (lf 1482805) (lf 69825364451415) (lf 116559507521576)) (node (lf 5838659603) (lf 4362592315) (lf 68726792429645) (lf 16912449622)) (node (lf 319523) (lf 745551) (lf 3350935) (lf 319523)) (node (lf 1925307) (lf 50583239802900) (lf 3309933) (lf 1925307))) (node (node (lf 9961593105863934074886) (lf 4094124083) (lf 8302034753247350751392) (lf 125356405981236)) (node (lf 6107144219) (lf 35738289143840) (lf 130857723298000) (lf 1925222)) (node (lf 95119098552453) (lf 7315529805) (lf 3195173) (lf 95119098552453)) (node (lf 15906349229) (lf 8255152219) (lf 105562780467216) (lf 15906349229))))) (node (node (node (node (lf 155653) (lf 4228259887) (lf 14832853147) (lf 125353990062096)) (node (lf 44532435656713) (lf 8254873627) (lf 6913040483) (lf 138550545711156)) (node (lf 33537319477275) (lf 106115557105825) (lf 1007715) (lf 16912449643)) (node (lf 125906229502117) (lf 3984911095072614285324) (lf 3162407) (lf 125906229502117))) (node (node (lf 2483200005) (lf 1450033) (lf 68725718556701) (lf 10469859356)) (node (lf 10403111059) (lf 68723839311901) (lf 61029942616135) (lf 15033172035)) (node (lf 6375612431) (lf 6778626117) (lf 68727731888189) (lf 6375612431)) (node (lf 22542605918217) (lf 14966989007) (lf 3244349) (lf 22542605918217))) (node (node (lf 4764852231) (lf 11879686313) (lf 9298167940976811278492) (lf 1335398)) (node (lf 99516339626131) (lf 106115557073053) (lf 8121032745) (lf 14227955796)) (node (lf 10625756967207516209168) (lf 56630687883271) (lf 69827176415294) (lf 10625756967207516209168)) (node (lf 385069) (lf 123709085556881) (lf 3178845) (lf 385069))) (node (node (lf 9731907717) (lf 32988906012708) (lf 8523604055) (lf 11275165736)) (node (lf 10805764233) (lf 8523341883) (lf 15906676941) (lf 15772418144)) (node (lf 1351717) (lf 1794253) (lf 3326223) (lf 1351717)) (node (lf 7315267629) (lf 118761551593620) (lf 3309935) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 3154436111) (lf 53332555816989) (lf 138548129792016)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 59930162274341) (lf 12885606464)) (node (lf 51131384569877) (lf 869299194305052832) (lf 811059) (lf 16912449656)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 3326247) (lf 8412526040113556504708))) (node (node (lf 9463472261) (lf 35737416605737) (lf 105181121517887267174711324) (lf 10470015004)) (node (lf 46731190509587) (lf 68723570745373) (lf 495453140528414758) (lf 1597542)) (node (lf 279240770828025870) (lf 55531042086981) (lf 68727664771132) (lf 279240770828025870)) (node (lf 468396903785332744) (lf 1712209) (lf 3227973) (lf 468396903785332744))) (node (node (lf 9597689991) (lf 12953460905) (lf 6510338139) (lf 1335416)) (node (lf 14295474325) (lf 139100905971885) (lf 893035) (lf 14228111444)) (node (lf 106113677893777) (lf 7047094343) (lf 3187075) (lf 106113677893777)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 3342685) (lf 10994736881380318609442))) (node (node (lf 1155085) (lf 103366241058964) (lf 53332690051153) (lf 11275321384)) (node (lf 972865490509791368) (lf 12953575599) (lf 69826438291535) (lf 15301656676)) (node (lf 55528894308389) (lf 1925327) (lf 3293461) (lf 55528894308389)) (node (lf 11879686309) (lf 51682885648454) (lf 3219847) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 53332555767885) (lf 98966515908636)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 486445941139210276) (lf 12885778496)) (node (lf 6936696433977169445004) (lf 565315) (lf 8389615707) (lf 6936696433977169445004)) (node (lf 56627600613383) (lf 6376005711) (lf 3309867) (lf 56627600613383))) (node (node (lf 11074117765) (lf 11215841098488869093392) (lf 121510733455517) (lf 1335363)) (node (lf 46732801187861) (lf 106115557187741) (lf 66527500755045) (lf 16912449603)) (node (lf 6509830173) (lf 125908377182341) (lf 16980476124) (lf 6509830173)) (node (lf 128104447402149) (lf 5436448785) (lf 3195211) (lf 128104447402149))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 69825498701903) (lf 105564391079976)) (node (lf 117110136348821) (lf 9298023808194401632412) (lf 1941739) (lf 876630)) (node (lf 15101075617) (lf 57179973910536) (lf 3260675) (lf 15101075617)) (node (lf 1532079) (lf 1744981) (lf 3309923) (lf 1532079))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 53332622835744) (lf 116560312827956)) (node (lf 118757994430600) (lf 35738221944865) (lf 13503584176538449985582) (lf 138553766936676)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 3244321) (lf 88255274378863047984037892)) (node (lf 12684992677) (lf 15101272277) (lf 10939924496) (lf 12684992677)))) (node (node (node (lf 1409359877) (lf 12819226767) (lf 53332555702301) (lf 10469687324)) (node (lf 3422724115) (lf 35738221977629) (lf 129757943210148) (lf 12885934144)) (node (lf 6375612443) (lf 1614019) (lf 8255135803) (lf 6375612443)) (node (lf 96218610196615) (lf 5302181903) (lf 3326257) (lf 96218610196615))) (node (node (lf 13221798021) (lf 106114751783057) (lf 139103322218653) (lf 1335382)) (node (lf 10182981059645553156114) (lf 139100906021021) (lf 66527500754985) (lf 14227783764)) (node (lf 35736342732817) (lf 6912925767) (lf 139104060407996) (lf 35736342732817)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 3342667) (lf 8560081976655523119240))) (node (node (lf 2751602697) (lf 33538661834789) (lf 6376087639) (lf 11274993704)) (node (lf 5838659591) (lf 69823350956091) (lf 68726792429613) (lf 1032278)) (node (lf 417827) (lf 876635) (lf 3211529) (lf 417827)) (node (lf 1053944579064430754) (lf 46734747664404) (lf 3342701) (lf 1053944579064430754))) (node (node (lf 113811198713999) (lf 4094124059) (lf 1013431976714764448) (lf 12080431156)) (node (lf 10404369013426366930962) (lf 35738289045536) (lf 130857723297968) (lf 983142)) (node (lf 125905692598437) (lf 6241755205) (lf 3227941) (lf 125905692598437)) (node (lf 15906218125) (lf 6241869851) (lf 13087408144) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 3288719375) (lf 1810525) (lf 9664512016)) (node (lf 44533509529617) (lf 4501284810151336230938) (lf 106993846205060452603936802) (lf 12080627764)) (node (lf 33537051025429) (lf 869299194305052832) (lf 1007699) (lf 16913358972)) (node (lf 125906229436549) (lf 14832771277) (lf 3211559) (lf 125906229436549))) (node (node (lf 4630683653) (lf 35737416622121) (lf 68725718491165) (lf 15771861020)) (node (lf 84672462880915) (lf 33538661785629) (lf 56631493189671) (lf 15033983072)) (node (lf 6375858209) (lf 6778691653) (lf 68726792364093) (lf 6375858209)) (node (lf 26940786663433) (lf 16040730831) (lf 3326269) (lf 26940786663433))) (node (node (lf 2617434119) (lf 106114751766673) (lf 1826911) (lf 1335403)) (node (lf 117110136283283) (lf 139101174472877) (lf 15638241449) (lf 15772319828)) (node (lf 10805813393) (lf 13826056386) (lf 69826371108926) (lf 10805813393)) (node (lf 483373) (lf 15101206673) (lf 3195229) (lf 483373))) (node (node (lf 11342520453) (lf 32988906012692) (lf 8523604047) (lf 15771959336)) (node (lf 14563942551) (lf 8523341871) (lf 15906676909) (lf 15033368672)) (node (lf 29140078370853) (lf 1925325) (lf 3178773) (lf 29140078370853)) (node (lf 4094009381) (lf 120960574849172) (lf 3342703) (lf 4094009381)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 68725718605909) (lf 9664708624)) (node (lf 7674566190327676371080) (lf 1548349) (lf 486445941139456068) (lf 123158187999296)) (node (lf 2213753419977885646860) (lf 106115624206496) (lf 679987) (lf 1032312)) (node (lf 1368103) (lf 15906480269) (lf 3162411) (lf 1368103))) (node (node (lf 10000343173) (lf 26941055115281) (lf 123709890978005) (lf 11275624488)) (node (lf 46732801122323) (lf 95507501207548606221221916) (lf 468430992672604198) (lf 1925187)) (node (lf 423372451980984334) (lf 55531042021381) (lf 563017030879117372) (lf 423372451980984334)) (node (lf 468400752277372936) (lf 6510223439) (lf 3293509) (lf 468400752277372936))) (node (node (lf 10134560903) (lf 11879653521) (lf 53332690001999) (lf 16912769148)) (node (lf 12147925125) (lf 139100905971869) (lf 909419) (lf 15033172054)) (node (lf 123708011454621) (lf 57179973926980) (lf 3195139) (lf 123708011454621)) (node (lf 1433773) (lf 5704933395) (lf 3318163) (lf 1433773))) (node (node (lf 42333143965709) (lf 12617949348) (lf 53332622934096) (lf 105565196386356)) (node (lf 118757994446996) (lf 1581121) (lf 69826438291503) (lf 15301697636)) (node (lf 55528088969221) (lf 1794243) (lf 3326229) (lf 55528088969221)) (node (lf 12685025453) (lf 51682885648406) (lf 3309947) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 68725987057749) (lf 105563585773596)) (node (lf 1204243) (lf 68723570860085) (lf 128108474179749) (lf 15772155968)) (node (lf 8117288054694580748428) (lf 581699) (lf 8389615675) (lf 8117288054694580748428)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 3326251) (lf 10846892702916925472774))) (node (node (lf 13221601413) (lf 11215908654132681342992) (lf 123709890928845) (lf 1597603)) (node (lf 46732801122309) (lf 139101174472891) (lf 7047274597) (lf 16913031292)) (node (lf 4362346513) (lf 954875284410613892) (lf 16980476092) (lf 4362346513)) (node (lf 97318121808009) (lf 53331750395921) (lf 3244363) (lf 97318121808009))) (node (node (lf 1122313) (lf 3959840787) (lf 6510338127) (lf 11274838056)) (node (lf 117110136283269) (lf 9298010295745849426076) (lf 1958123) (lf 1925206)) (node (lf 123708011454609) (lf 647245) (lf 3293443) (lf 123708011454609)) (node (lf 1925295) (lf 51132995510293) (lf 3342691) (lf 1925295))) (node (node (lf 918828891648401540) (lf 12752044182) (lf 53332488618016) (lf 12080300084)) (node (lf 1946378259) (lf 292768064666468384) (lf 16040714415) (lf 15301853284)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 3326241) (lf 88255274414894044026257412)) (node (lf 11611185293) (lf 15034163412) (lf 92368640737296) (lf 11611185293)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 68725987057693) (lf 123155772080156)) (node (lf 3422740499) (lf 68723839311925) (lf 1062977070777794724) (lf 14228676692)) (node (lf 2214780943) (lf 1630403) (lf 114248139091603012690067514) (lf 2214780943)) (node (lf 11342766215) (lf 7449862223) (lf 3277107) (lf 11342766215))) (node (node (lf 1543577607) (lf 12953460911) (lf 139103053717709) (lf 15033720928)) (node (lf 10537312403) (lf 106115557138605) (lf 7047274537) (lf 123159530176596)) (node (lf 53328528777233) (lf 5839052807) (lf 69826438225983) (lf 53328528777233)) (node (lf 1044928033423917192) (lf 123709085573265) (lf 3178833) (lf 1044928033423917192))) (node (node (lf 9740061023700435124228) (lf 33538661834773) (lf 8523604059) (lf 123156577386536)) (node (lf 1237139) (lf 4362592303) (lf 13429720636300764741676) (lf 125359358771296)) (node (lf 811043) (lf 12175328519692063703106) (lf 3244301) (lf 811043)) (node (lf 1417261) (lf 50583239688212) (lf 3211631) (lf 1417261))) (node (node (lf 113261375774854) (lf 8254890043) (lf 1013431976714698912) (lf 12080472116)) (node (lf 119859250954395) (lf 35738154827808) (lf 1071986469257216176) (lf 16912449638)) (node (lf 99517145063557) (lf 7315497029) (lf 3260709) (lf 99517145063557)) (node (lf 8707709976289488437388) (lf 6376087635) (lf 116557896908816) (lf 8707709976289488437388))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 53332555817045) (lf 15771762704)) (node (lf 2951695233922430500872) (lf 12819341499) (lf 1876069) (lf 13087801408)) (node (lf 51129505521685) (lf 106115624304816) (lf 1007667) (lf 1032299)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 3227943) (lf 6641602578041397330052))) (node (node (lf 4630814725) (lf 26941189333009) (lf 105180088500219139439820828) (lf 10469965852)) (node (lf 1220629) (lf 68723570810925) (lf 61029808136231) (lf 15301640259)) (node (lf 4228079639) (lf 5704818693) (lf 68727664902236) (lf 4228079639)) (node (lf 26940786647049) (lf 14027448463) (lf 3244351) (lf 26940786647049))) (node (node (lf 4764917767) (lf 12953460909) (lf 53332690034775) (lf 1925283)) (node (lf 10537312389) (lf 139101174472861) (lf 15638233256) (lf 14228062292)) (node (lf 12953329821) (lf 5436399685) (lf 572024230268092478) (lf 12953329821)) (node (lf 483375) (lf 1008921229322190992) (lf 3277149) (lf 483375))) (node (node (lf 11342585993) (lf 29140413874196) (lf 14967062734) (lf 11275272232)) (node (lf 14563860617) (lf 11732696719620923932718) (lf 16980484269) (lf 138553498501216)) (node (lf 55528357437477) (lf 1695939) (lf 3227925) (lf 55528357437477)) (node (lf 7315234853) (lf 990910679573102740) (lf 3252619) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 51133398294557) (lf 10940022812)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 486445941139456036) (lf 125357211287616)) (node (lf 3394471143134332092428) (lf 106115489988768) (lf 67076786634802) (lf 16912466044)) (node (lf 25841275035655) (lf 1695823) (lf 3195179) (lf 25841275035655))) (node (node (lf 11074084997) (lf 35737416605713) (lf 139103322218715) (lf 12080930868)) (node (lf 29139004465157) (lf 95509714830349899919622172) (lf 495453140528185382) (lf 1597547)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 68726725247036) (lf 1318945)) (node (lf 468400752277356552) (lf 53331750412305) (lf 3342661) (lf 468400752277356552))) (node (node (lf 11208302727) (lf 12953460881) (lf 69825498701911) (lf 1335422)) (node (lf 14295408773) (lf 139100905906333) (lf 876643) (lf 15301640278)) (node (lf 12953329809) (lf 57179302821896) (lf 3227907) (lf 12953329809)) (node (lf 1532077) (lf 6107619411) (lf 3162467) (lf 1532077))) (node (node (lf 9887797121271134789636) (lf 12617949332) (lf 436900847076114464) (lf 12080144436)) (node (lf 118757323341960) (lf 35738356260913) (lf 13503584176538450182222) (lf 15772450916)) (node (lf 55528894341157) (lf 1925339) (lf 3244315) (lf 55528894341157)) (node (lf 11879686285) (lf 47834259308566) (lf 3342715) (lf 11879686285)))) (node (node (node (lf 873787397950718084) (lf 11879702671) (lf 53332555767837) (lf 13087506460)) (node (lf 1543675923) (lf 68723570860061) (lf 130307497435301) (lf 12885884992)) (node (lf 8117414157133615890572) (lf 680003) (lf 8523833435) (lf 8117414157133615890572)) (node (lf 10847144907794593103878) (lf 6375989319) (lf 3178801) (lf 10847144907794593103878))) (node (node (lf 11074183301) (lf 106114751783081) (lf 139103322218709) (lf 14228414548)) (node (lf 10182836931262867980292) (lf 103916399665309) (lf 57731273498665) (lf 1032259)) (node (lf 6509830161) (lf 1026932878448541828) (lf 16980345020) (lf 6509830161)) (node (lf 792726454291169416) (lf 6510223377) (lf 3260747) (lf 792726454291169416))) (node (node (lf 2751537159) (lf 11289668610479358230546) (lf 8523620447) (lf 13087604776)) (node (lf 1237015) (lf 1564735) (lf 1941613) (lf 983126)) (node (lf 303139) (lf 876621) (lf 3326211) (lf 303139)) (node (lf 1532067) (lf 50583239802948) (lf 3178861) (lf 1532067))) (node (node (lf 918828892453707908) (lf 4228358203) (lf 1013431976714764496) (lf 123157382692916)) (node (lf 3959660571) (lf 35738289143856) (lf 15638077617) (lf 876646)) (node (lf 99517413531813) (lf 6241787981) (lf 3178789) (lf 99517413531813)) (node (lf 12684992653) (lf 6376104027) (lf 98965710602256) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 68725718556749) (lf 125354795368476)) (node (lf 3025491222364862709779) (lf 35738221912093) (lf 127558718357668) (lf 704579)) (node (lf 4228128791) (lf 1613893) (lf 2072701) (lf 4228128791)) (node (lf 1384489) (lf 7449731087) (lf 3309875) (lf 1384489))) (node (node (lf 2617319431) (lf 11879702673) (lf 121510330736797) (lf 15302156388)) (node (lf 12147925139) (lf 106115557138589) (lf 8121032805) (lf 125358553464916)) (node (lf 53330676293661) (lf 6912794631) (lf 69827176546398) (lf 53330676293661)) (node (lf 1044931881915957384) (lf 14027448465) (lf 3211601) (lf 1044931881915957384))) (node (node (lf 9731907719) (lf 29140480991253) (lf 69825364418639) (lf 125355600674856)) (node (lf 1237127) (lf 69823350956079) (lf 13429788191944845393964) (lf 15033221216)) (node (lf 1351843) (lf 1695949) (lf 3244303) (lf 1351843)) (node (lf 3288703013) (lf 120960776315076) (lf 3244399) (lf 3288703013))) (node (node (lf 1187857) (lf 8254906427) (lf 1013431976446263456) (lf 15772057652)) (node (lf 119859250946194) (lf 106115691421873) (lf 130857723101360) (lf 1032294)) (node (lf 125906229469349) (lf 7315628109) (lf 3309861) (lf 125906229469349)) (node (lf 1433647) (lf 8255135771) (lf 9664380944) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa28ec4d10a39 0x14442a147118676 0x1c561e483ec8e27 0x1c5e293850507ad) (w 0x9ba38cc5050a85 0x12f41a7471b857e 0xe419b44bd8676 0x14cc1ef83e109c2)) (q (w 0x45c14480fe8e3b 0x14341f6471f822a 0x1c8e1e483d88e43 0x12a2392c5110a55) (w 0x3441f047278906 0x1cae2f585b28e53 0x1cb61f585050a7d 0x1862397c4b30db9))) (q (q (w 0x76a398c61301a2 0x92c18742418482 0x1cd628184908e67 0x1b2a39bc4e10a75) (w 0x16e239cc68501a2 0x72c1ae85930b9a 0x1cf6062826e8e77 0xe6e1cd839f0e59)) (q (w 0x14da1cfc24b060d 0x15642ca472d8582 0x67413a45958396 0x1d0628584908e7f) (w 0x1cc406480cb0ce5 0x192c35880168e63 0x1d0e166826e8d63 0x66413a474581a6)))) (q (q (q (w 0x19dc0a9866c8e8f 0x5240a3868c8e93 0x57c0b081bc8e97 0x1d3e26b853a8e9b) (w 0xf6a3a8c5170a85 0x164c0e547538a1a 0x1d56125830c8b27 0x5a3abc71907d9)) (q (w 0x1d6635c80df01ba 0x1d6e0a382c7061d 0x1d7620e82a90a55 0xfaa063c0c701e5) (w 0x4e4238475f88a2 0xd7439585dc8ec3 0xbea3b1c4f10e57 0x1d9e09c876585c2))) (q (q (w 0x16443b4c5e70a9d 0xb2c0ed476b800e 0x1dbe20283e48edb 0x16d23b6c2b90ed9) (w 0x1da61ae80070ed2 0xf5a3b8c44f07d5 0xa341374773864a 0xaec16781da8eeb)) (q (w 0xb3e0b584908577 0x12322abc5590aad 0x9ba2acc3d70a12 0x2cc1ec40c38186) (w 0xba41844777882e 0x1dee14e82fc8ef3 0x1a3bec22305f9 0x17922a7c5510a9e))))) (q (q (q (q (w 0xdf429345518b2a 0x1dae3b581ca8eff 0x72a3c0c18304d9 0x140c24645918b22) (w 0x16d62da835c8f07 0x76a3c2c2b103b5 0x14aa15bc2c9056e 0x1e1e1eb82c98a0a)) (q (w 0x9ba3c4c03704dd 0xc7c1ed478b83e6 0x1e3e28385428f1b 0x15262a58549000d) (w 0x15422a5c41708e1 0x150c10784f105b6 0x10141f045518a7e 0x113c2384791814e))) (q (q (w 0x1e56283852a8f27 0x14443ae479784ca 0x1e6e22b87128f33 0x1e7632d844f0cd5) (w 0x9923cfc12f08e5 0xa7413147a18166 0x1e9609984708f47 0x3a23d3c12f08e1)) (q (w 0x11443b047a980aa 0xb4614482d08ec3 0x18523d5c23105f9 0xaf43c247ad8552) (w 0x1e160f982d2857b 0xf9a3d7c45108e1 0xb842a147b1863e 0x108c29547b388c6)))) (q (q (q (w 0x99c285848e8f6b 0x1ee621187228f6f 0x4bc04947bb8166 0xcec23183f08f7b) (w 0x7c60f885348f7f 0xf623e0c23d0619 0x3e439d47c38846 0x53416a40f781ee)) (q (w 0x1e2413640f9861a 0xb0438282bc8f13 0xacc16181da8f8b 0xb0e12381da8567) (w 0x9b23dac5110f69 0x1cea0e7c1cf0312 0x12b23e3c4eb09da 0xbc13847c98a12))) (q (q (w 0xaca3e5c0cd01e6 0x1f36186830f05d6 0x8f40ed82b30ef1 0xaf23bcc7cd048e) (w 0xb5c38947cf847a 0x3c401680ec8fa3 0x9bc1438784805b 0x324135478584e2)) (q (w 0xf5c20285368fa7 0xba417582c28fab 0xf5a161c309061e 0xfc23ebc3250846) (w 0xba40ed47d98676 0x1f7627085348fb7 0xfba3efc4630e25 0xe3403b47e18676)))))) (q (q (q (q (q (w 0x155e2ab8006871b 0x8f4186821d09fd 0x1f9602d83528fc7 0xc3c18682eb0579) (w 0x74e0e982d28fcf 0x12aa3f4c18504e1 0x1e2c13847eb8906 0x1fb616b82748f17)) (q (w 0x84c13a47ef831a 0x1fc624184ac8427 0x14443d947f38676 0x76c17587c08feb) (w 0x76a3fbc2c5056a 0x1f0a3fcc2c5056a 0x84c18647c38166 0xc41f1421385d6))) (q (q (w 0x1fee06780f30063 0x1ca23fec5110a81 0xb0a3ffc3f3086e 0x9ba3e7c7e70f9e) (w 0xc9437947e78582 0xcc0fa81889003 0xc741a2480382be 0xcd618d8334863b)) (q (w 0x62219bc31b066d 0x57c0c3418982be 0x62e0af818a830f 0x137a1a2c0c90e35) (w 0x132c26e44df8996 0x6560ac819489bb 0x95a0cbc159032d 0xc4c197415b82b6)))) (q (q (q (w 0xcbe26684f284af 0x13c2277c4cd09dd 0x133c24244f1899a 0x5ce0ab8172890b) (w 0x1d620abc15702e9 0x12d43f941758c9e 0x7c616581f089e7 0x1c720e7c1d7039d)) (q (w 0x117c1cd41d786da 0xe6e20e87a48597 0x1a38ec4cd0f8d 0x153400345558aaa) (w 0x1e2a980068a9b 0x72a2a9c58d0395 0x16740ad41cb8b1e 0x56e2cf815a8b1b))) (q (q (w 0xd722c7c5b106b9 0x16dc1ae459d8b66 0x16c62dc835c8b3f 0x12121aec5bb06b9) (w 0x175424245b38ba2 0x16e62e984848b6f 0x1472242c5cf0909 0x17b428e45bb8bde)) (q (w 0x160e2f485828a3b 0x163a2a9c5e90aa5 0x17a4242458f8bd2 0x15e62f58578890b) (w 0x15322e2c5eb0b89 0x17ac0e5454d8bd6 0x16762f5859c8397 0x15ea2b3c5e70acd))))) (q (q (q (q (w 0x179c2c3457b8bce 0x16ae2f385aa8b0f 0x15f22d9c5e70b65 0x1784003457d8bc2) (w 0x167e2f0859e800f 0x15aa2b0c5cd0ac1 0x17342d6456b8b9a 0x17062e685c08b5b)) (q (w 0x15522e4c5cd0b91 0x17342d845558b9a 0x158e2d485628b63 0x15c22c0c5a90b01) (w 0x16a42c545718b52 0x15b62d4856c8b17 0x15d22d2c5a90b49 0x16a42cd45758b52))) (q (q (w 0xd9e1b380168b37 0x5a18dc31b002d 0xc4400b45a98d5e 0xd861b080168623) (w 0x5a1b6c36d002d 0x1aa400b45cd8cae 0x174634e80168b9f 0x5a2e9c687002d)) (q (w 0x1ae400b45d58d6a 0x179e35080168bc3 0x5a2f4c6ab002d 0x19c400b45eb8d4a) (w 0x17be2fd80168bdb 0xdc200bc617002d 0x18d41b84015802a 0x3600683708bf7)))) (q (q (q (w 0x17ea008c01106e1 0x19142d443718c8e 0xc4631983108b53 0x16e22dbc15d0b6d) (w 0x57424245b982ba 0x16ce0ae85b2890b 0x173a2e6c62d0b99 0x18dc2e845cf8c7e)) (q (w 0x174e31885d28ba3 0x17822eac64d0ba9 0x18ec2f345e18c9e 0x17a632185e88bcf) (w 0x17b22f5c63d0bd5 0x17cc2f745ed8c5e 0x5e30780168bdf 0x1eda0ebc36303ad))) (q (q (w 0x5ac24945f382d6 0x5ac3a082628bf7 0xa6c14e86288c2f 0x94c128876a8c6b) (w 0x9a413281690c8f 0x1e2c01781888caf 0x54358467184e2 0x1a1e380800d0022)) (q (w 0x1a7606f80dd0635 0xbe2350c17f04e1 0xa6c17e46a585c2 0x1aae14d86a48d53) (w 0x153a357c33b0cf5 0xfb41f883d1067a 0x1b41d983828d6b 0xece26c84250646))))))) (q (q (q (q (q (q (w 0x1ae6230845b0b61 0x1bd23acc17d04e1 0x12fc35f47b7897e 0x8ec12287da8f8f) (w 0xc32122c30f0612 0xc7c1f247db85d6 0x73c01b826c8fe7 0x7c410a81db039f)) (q (w 0x7c63f3830f0612 0x20161358803022d 0xf361e683cb0ed1 0x142413581630921) (w 0xf761ee83d7014e 0x1daa3a9c75304c9 0x7c23b4c1910326 0x73c13741f18582))) (q (q (w 0x1dae02a8092839f 0x1d42403c2d70609 0x112c23847518892 0x202e20383d69013) (w 0x6a2406c44908e1 0x10143a7480f832e 0x2036205880c9023 0x174a409c38b00ed)) (q (w 0x20560068011002a 0x1c2400680110bc1 0x20661718542902f 0x132c26885290e05) (w 0x20762d082ac9037 0x149a40fc0a707c1 0x1454295482189a2 0x1502412c2971047)))) (q (q (q (w 0xf5a413c203040e 0x1512414c3170626 0x137a415c203040e 0x20b6265858f0bae) (w 0x20be11a85530b2d 0x16f2418c0250925 0x78c26f48338b1e 0x20de267848e906b)) (q (w 0x14ba410c4cb1041 0xcac2ac483983c2 0xa4c411483b89b2 0xdd43c18526907b) (w 0x1224287483f89b2 0x210602384ac8913 0x1fae10382010fd5 0x18a2421c483091d))) (q (q (w 0x2102422c2c1057e 0x120c2464841808a 0x20c60b68830908f 0x9b2424c3ad0b69) (w 0xdfc249484b8582 0x16542ed484d86f6 0x14fa427c4cb106a 0x150a428c4d1099a)) (q (w 0x432429c2db0a32 0x160c0cb48558522 0xe5429f45838bae 0x20da42bc45308e6) (w 0xb6c17c48378996 0x1226290848890b3 0xc6a3c1c7830a51 0x120c287485b8076))))) (q (q (q (q (w 0xa4c16c82f890bb 0x80c102812a90bf 0x20e60f1883890c3 0xbea431c3ad08e5) (w 0x19343e2486585ba 0xb5c2a147c58582 0x216e0af885a90cf 0x156240ac6951029)) (q (w 0x18322acc37506f2 0x176426e4869849e 0x21b60f4886b8b62 0x11c2437c5e509e1) (w 0x144c2954871882a 0x2166149885890e7 0x21d6112822b0b25 0x5400680110bcd))) (q (q (w 0x214c39d48778daa 0x416082840090f3 0x151243dc3cb07ad 0xe1c19b487d85c2) (w 0x2406283e107c6 0x21fe0c781ac8013 0x205a405c3cb1015 0x11c240bc709002a)) (q (w 0x8f40ed4881883a 0x57c1364883848e 0xf741468786910b 0x221e127830e8f0f) (w 0xf8a11fc23f011d 0x144429f4889818a 0x34c15b826e9117 0x2196114886481a7)))) (q (q (q (w 0x1232446c2a105f9 0xcda447c32309b2 0x115423943898712 0xcac38b4455875a) (w 0x77c119471789b2 0xe541c884a89123 0x22562ee832e9127 0x1e1a44bc16304e1)) (q (w 0x14a23c3c4bf064a 0x175c26e4899853a 0x24401580769137 0x4fc2a5402b811e) (w 0x227e03b8092913b 0x10bc450c4e10a65 0x10dc1f3442f81fa 0x1fde3fb82c29147))) (q (q (w 0xe6a452c4050e49 0x18c07948a788ae 0x22ae03185cc9153 0x3ca456c4b90cc1) (w 0x622457c0ed009a 0x114423648b18f16 0x1f263e487109167 0xb5c06b8275031a)) (q (w 0xcec25c87130fb2 0xd4c05387a8916b 0x114423947a987b6 0xeac27f48b78272) (w 0xb2e16583a09173 0xe861fb83fd07b1 0xf821fec2c10fa9 0x31a01cc3df0072)))))) (q (q (q (q (q (w 0x113c44e40c780ca 0x1e9622887a4913b 0x11f245dc3f30e51 0xc543b848bd878a) (w 0xa2c07f48bf862e 0xa2e0a980ec81ff 0xe1e1f0838707c5 0x1202460c23105f5)) (q (w 0x29c1f148c38782 0x10143d348c584ca 0x231e12585008f4f 0xc3a399c2c10e65) (w 0x54c23f48c98492 0x233616687369197 0x1ada467c13905f1 0x1a7c18a83eb08c6))) (q (q (w 0x219c13a48d1862e 0x234e0c684ac90cf 0xf7a46ac25f0a1d 0x34413848d7886e) (w 0x236e09886aa91b3 0xbd246ec0d10fcd 0x2fc13842f58462 0x52407448df82fe)) (q (w 0x238e0fa818691c3 0x23961dc85c10b11 0x4400680150ba1 0x5fc13648e78d8a) (w 0x90611b824091d3 0x23ae1bf83f706b9 0x652476c03b030d 0x23be25484ad041a)))) (q (q (q (w 0x23c605680b50aad 0x992479c0c50149 0xa9c29546478c8e 0xedc09b847291eb) (w 0x23e61fa80ec91ef 0xa9c13181e70a5d 0x1fa606687e891f7 0xbe247ec33b0959)) (q (w 0x56447e48ff85ae 0x22941f2415982ba 0x576068826f051a 0xbe2480c0d50eb1) (w 0x241615189038262 0x1a92483c13f1101 0x242e09f8909851a 0xd32486c4d7091d))) (q (q (w 0x113c29f490f86fa 0x105439149118a22 0x245626e85289227 0x11b248bc2b111d1) (w 0x1cac1974919868e 0x190425c81589237 0xa343a741598c92 0x192605387b08c83)) (q (w 0x14da1d1c3a30901 0x145c28747b1851a 0x247e1bb842a923b 0x215c1c885050ee1) (w 0x248e03280f29243 0x1d6a408c28d1021 0x56431c49258446 0x16e618c85b882b3))))) (q (q (q (q (w 0x16da2d9c3190b65 0xc6424245b78632 0x121625987f08633 0x75a31cc4cb11d5) (w 0x12cc42141d78862 0x1c5e20f87168fe3 0x20ea421c13510c9 0xddc2ac483b883e)) (q (w 0x20fe1bb883e8ab3 0xd72432c1771095 0xb3a475c4070826 0x10ec46642cf8906) (w 0x22b626188ac919b 0xf6a493c4b3059d 0x20b41e6851711aa 0xde40f3801d007e))) (q (q (w 0x1244242834d069e 0x5642598483091a 0x1dcc40885fa803b 0x5c413343cd8c2e) (w 0x23561e487729023 0xcda494c3ab06a1 0xe1e1c3803b092a 0x120c24ac33b0951)) (q (w 0x24b63f9834c9257 0xf5a497c03f0329 0x2da498c41f0efe 0x24ce0ac85490aca) (w 0xee249ac1df02ad 0x3344544937845a 0x34445888d89153 0xfcc0a980f29163)))) (q (q (q (w 0xedc09e84749273 0x110c1f2493b883a 0xd841b6831b0887 0x24fe19b83e4927b) (w 0x250622b84510db5 0xb0406f80dd1279 0x2404138815f057e 0x344350494381a2)) (q (w 0xdbc19b8442928b 0xafc16080d106ca 0x24f40cd82748887 0x110c15e82bf0582) (w 0x251446c815f1202 0x3444a180e90602 0xd8c201893e8603 0xc0407ec8f301fa))) (q (q (w 0xafc158890101a2 0x24f2180c9451286 0x18407e815f01a2 0x250c4a288d90602) (w 0x34416082b1057e 0x250423840fd9202 0x34407e826e8563 0xc06068826e81fb)) (q (w 0x6641b1c0e504e9 0x4dc2f8440385d6 0x542f744438266 0x24063038011001a) (w 0x14e21d1c3a308f5 0x1a8400445398876 0x116429f4009818a 0xddc23840c58a2e)))))))) (q (q (q (q (q (q (q (w 0x5642a8493d88e6 0x3de0ac80f68aa3 0x195a38ec1590e39 0x5643b4465782b2) (w 0x15260ac85488ed3 0x1532003c159000d 0x5642ab454d82b2 0x153e0ac854e8aaf)) (q (w 0x164a2aac1590aa9 0x5642ca459382b2 0x16460ac85908b2b 0x72a2a9c1590aa5) (w 0x56435a41cb82b2 0x21e60ac88788d6b 0x21d239dc1590e75 0x564417487582b2))) (q (q (w 0x213e0ac884e905f 0x23c2323c1590c8d 0xeb439d415982b2 0x24fe3c7826491e3) (w 0x247c4a1c59f0b8d 0x251e17088ce928b 0x6524a4c5550b25 0x25c42085550b12)) (q (w 0x252e03c812c832b 0x182a4a6c0db07d9 0x15542bf494f876e 0x442f5495182e6) (w 0x254e3718015001a 0xe444aac55706b9 0x163c2e1842692af 0x9940118950884f)))) (q (q (q (w 0x994342495184c6 0x256629585070a22 0x256e22f833907d5 0xcec19e81590b6d) (w 0x257e04b893292bb 0x1e5a4b0c20709e1 0x1e823cbc4230166 0xc844aa47a18536)) (q (w 0x35606a83e492c7 0x14d24b2c24b0cc9 0x1e6c384496789a6 0x1ee4312496985ae) (w 0x29c06880c90d8a 0x25b64b3870492d7 0x1c2436a84630e26 0x3ca17fc2ff05ae))) (q (q (w 0x2592050c0f10142 0xcec43b49658976 0x58c250831f069e 0xdbc1b58365035e) (w 0x1994111805b09a6 0xdbc1b5824f1202 0x1bbc380896506ca 0xdac1b788769203)) (q (w 0x25ac382436586ca 0x1b121b5c84b04e2 0xa343e287b502ba 0xdac0c4803b0f12) (w 0x7540e883450c4a 0xd943848901090e 0x9d406b87be86d7 0x88c0d4818d06df))))) (q (q (q (q (w 0xd9438484b705fe 0x19fc332890102d6 0x33c49c42ff86d6 0xdae06780f286cb) (w 0x149a17fc24b05fd 0x165443747898a22 0x7543e289668f7f 0xbfc37c41d58e0a)) (q (w 0x126c476849885ff 0x212e17082f68f8b 0x21be146829d12d9 0x14ea476c4d30a65) (w 0x3642ab4901880a 0x25ae06b87e092cb 0x25b60f281e9091d 0x1da24b7c7190e21))) (q (q (w 0x1c424b8c25104a6 0xcec3e449738792 0x35c3f687188f93 0x1b14084872292eb) (w 0x29c06480d10c4a 0xbec17b828d04de 0x1b5417f86950446 0x1c2417f869505c2)) (q (w 0x88c437884a8213 0xbfc34a81090cfe 0x4d417e41098e12 0x212e288852885ff) (w 0xf7a437c29d128d 0x3e418343df866e 0x3e608481d903a2 0xf6a0e8c16b04c5)))) (q (q (q (w 0x113c45a41d9864a 0x25de1288262916b 0x21ee192840d10f5 0xcec1e7845907d5) (w 0x25ee2a985d692f3 0xee24bec7690959 0xcb424848339066 0xd0c242449182da)) (q (w 0xb3429c41938326 0xfdc29342cd89a6 0xa5429444858a26 0x10dc47645398a2a) (w 0xb7c16d859291db 0x181c09d82f892ff 0x13fc4b383c5051a 0x189408484d309aa))) (q (q (w 0x1c1434a82e1059a 0x1fd434a41d583aa 0x259e36a81d5059b 0xc324c0c3c91261) (w 0x1f7a4c1c1530212 0x1b544c1898585ae 0x1be20eac1d512ce 0x181c02d83510676)) (q (w 0x135427f83ab078a 0x724b3c10909a6 0xc9424a84f3094e 0xf2437c848312b6) (w 0x199426286c50dde 0x13544b384fb11da 0x42435684d30992 0x1c1438081d50cfe)))))) (q (q (q (q (q (w 0x1b5416686d50dc6 0xb361cc835c803b 0xdec20785470aae 0xf641f58507004e) (w 0x36c06c826504d2 0x118c1e487150ea6 0x1b5405986ad0992 0xc3c16b8625051a)) (q (w 0x19fc084830d0eb6 0x23b4362815303aa 0x1c144c280f88993 0x7436a81d50992) (w 0xf1427f401d8dc6 0x75609a82f881f3 0x1c0200ec01d0e11 0x7637c801d0972))) (q (q (w 0x8ac112893d11e1 0x1d9c09c88b70ea2 0xeac45b44c985c2 0x19fe170896e8ccb) (w 0x1be400e86ad889e 0xc9430b46c58e12 0x1bbe28184aa8dc7 0xd4237cc3950e75)) (q (w 0x53c186470180b6 0x42447b86070ea7 0x1a54384801d089e 0x4cc23946078d8a) (w 0x13fc3ad83ab0c4a 0x135430389690e0a 0x1c24227810909a6 0x763628695003a)))) (q (q (q (w 0x4262c885670171 0x12ae104820f0955 0x1cea269c1330a95 0x7436a44d5875e) (w 0xbf414f897e803b 0x181e023895e8a97 0x23441e4871507d6 0x6c0b681ae8c4b)) (q (w 0x7242c6850e82db 0xe64445458d89a2 0x167c2e384288d2b 0x1b561ac84288d8b) (w 0x21ca2c6c4cf0b19 0x21ec1ae4705881a 0x14a23b3c5570e13 0x8040cb487389b6))) (q (q (w 0x76243dc1ab035e 0x1240d548ed8792 0x25a62e1842892cf 0x25be0ab81c502b5) (w 0x233637a88cd0dd1 0x1cec2eb85151229 0x14a248ac40d0b1e 0x70c0cb49838a2a)) (q (w 0x21ec49a8157035a 0xd742c5887a930f 0x262626684a70732 0x25a62c7891512d1) (w 0xb6417c827b0255 0x9ee112887500f2 0x261a28ec51d0a1d 0x15342aa85850afe))))) (q (q (q (q (w 0x2636190835c9317 0x233638788cd0c55 0x24d60d589350359 0x1a4a4c7c20d0359) (w 0x264626584d11132 0x214c43a854b05f5 0x264e25385448a97 0x9a44cac1e909bd)) (q (w 0xd6e1ad8428932f 0x1cea4ccc4a710f5 0xc5444588510732 0x26762aa815a9337) (w 0xe742c284a910f5 0x6bc100873b0396 0x5bc134499f8356 0xfe416649a18532))) (q (q (w 0x15544bf85430a8a 0x1c4c107899a859b 0xa84439499b9116 0x25964b2835c90e7) (w 0x201606482bf1009 0x16d42bb8587130d 0x129c0cb49a38b1e 0x162c4c349a58352)) (q (w 0x1d0e0648742934f 0x15dc4d349a98c2a 0x268a18cc3190b6e 0x27418c850f07f2) (w 0xa4c4b443199316 0x25522bbc40d0e76 0xc624b4c3270672 0xdec1e483270672)))) (q (q (q (w 0xfac4b98349008e 0x1c3a18cc7150792 0xc3a4d1c6850e5a 0x234418c49a78582) (w 0x1a141a2862a8633 0xf6418c83da9357 0x1dd218cc8ed0792 0x214438348ed8192)) (q (w 0xb3218cc319135b 0x26a434c42cd8aae 0xd040c8873a9353 0x26c63a1862a935f) (w 0x19b24d9c27d0a1d 0x51c40249b59352 0x103c2108954900b 0x8c0d749b78162))) (q (q (w 0xd0434849b98036 0x1a4c46889a9136e 0x11c18c80970a3e 0x26a638a83c907d6) (w 0x16c40d585891331 0x18941cc801b0046 0x108c20f840d1116 0x234434989a90d32)) (q (w 0xf241f580470632 0xb844c949998e2a 0x8ac2c8858710f6 0x8c4dc81ab044a) (w 0x1a924c9c0470036 0x264c4af81070216 0x23444cc885110a6 0xf241f580470632))))))) (q (q (q (q (q (q (w 0x12442bb410b8e2a 0x1bfc1a084a50e0e 0x20cc1a94999883e 0x266438749a98672) (w 0x6ac112822b1362 0x189400d80231372 0x26661e483eb11a2 0x16344ddc339136d)) (q (w 0x23444cc80b1000e 0xf241f58047012e 0x133c28749998e2a 0x266434d49bd89a2) (w 0x1c3a085c3190216 0x211413749bf9362 0x10344c4888a908b 0x29c4688845083e))) (q (q (w 0x6c01181ab008e 0xfac12c83190c4a 0x96408587150792 0xf241ea83fc908b) (w 0xff438189ba87fb 0xfac02388450846 0xf2438a810b012e 0x42e12c831911a2)) (q (w 0x1a421fec1310a95 0x9642c683fd0676 0xfac02380070aaa 0xd241eb454b91a2) (w 0x152a422c3c907d6 0xf5c012895f012e 0xfac02388d10216 0x96418c87150792)))) (q (q (q (w 0x262610785908a97 0x222c38988250556 0x89c2c849bb8f6a 0x269e0a989a69383) (w 0x96418c80a70fcd 0xcec43d49c38a96 0x20020d0c1a1138b 0x24d4243848b0f12)) (q (w 0x3a402a81a10356 0x11c1eb80d702a6 0x68638a83c907d6 0x1c4c41288391311) (w 0x6860d086e71116 0x3a402a8897035d 0x1b9a41cc0d702a6 0x16340d088391376))) (q (q (w 0x15342c2800704b2 0x11c2a785550afe 0x234438a83c907d6 0x132c3c487028343) (w 0x152c4e181a09073 0xfac012804712be 0xf2438a809707ae 0x96418c80a711a2)) (q (w 0xa64134410b8216 0xbbc3c741a182ca 0x9c1338269035e 0x8342c8454b803e) (w 0x151413082990352 0x155443a82e105ee 0x234405a80ad0a9e 0xdec2a582cc912f))))) (q (q (q (q (w 0xff2166c3db0342 0x23444c9895f0aaa 0x19b44298097008e 0xfac08583190cfa) (w 0x9a21fec7150792 0x20622a5c16503c2 0x20ac2c848198a32 0x145c1ae49898a96)) (q (w 0x264e2a285430732 0x16440b28349035d 0x20644c4899305ca 0x26ee0f181ae9313) (w 0xf641ed837b1311 0xfac02385570a9e 0x262646887150792 0x1cdc34749c390a2))) (q (q (w 0xbbc2ca8992938f 0xe6436249c9844a 0x272e2a185450a2e 0xd2419d81970359) (w 0x272c16f85910b0e 0x272642987a11392 0x5ac0b2828d138e 0x270c129826704ca)) (q (w 0x1c541f5804711a2 0xdec20288510a3e 0x270e1e483d907b6 0x1a3c4e3c28d0e6d) (w 0x5a419682cd04d2 0xf6c20289c30006 0xfac02388d107b2 0x270e42887150792)))) (q (q (q (w 0x16440ff82bb0e6d 0x18c40b581650d1e 0xaba15dc01d0876 0x18c6249861703d2) (w 0x164413182e50f1d 0x13fa4e6c5a3055e 0x8b42fc83c509c2 0x70c27489a50446)) (q (w 0x141c4e382628387 0x1a3c4e681c30a7e 0xf5440c82bb0c62 0x1c541e483eb008e) (w 0x10ec2d188510a3e 0x27120e1c0b30c2a 0x70c42288190576 0xf241f580470c2a))) (q (q (w 0x70e05988510e2a 0x70c15dc853112d 0x15342c2854f10a2 0xf241f58047015a) (w 0x23444e180b50e2a 0x25a44ae891c8387 0x2b41e483250642 0x70c15d868c908b)) (q (w 0x11c1fe88511386 0x70e38a83c907d6 0xaee01283251315 0x189430989251371) (w 0xcec15d83d7136e 0x234407480550672 0xf241f5804701ae 0x1c5404b80a70cfa)))))) (q (q (q (q (q (w 0xbb408583190e92 0x265c2f9491d8386 0x81c4c7492582d6 0x9442c882e50a8e) (w 0x16dc1fc81650a1e 0xd2419d896910f6 0xf641ed837b124a 0x16142ab85db0a9e)) (q (w 0xf241f580470a9a 0x19143fb45478e2a 0x23442a345b7803a 0x7431f82c28a8f) (w 0x263e14681530e6e 0x94c133826502d6 0xf64202851f0a8e 0x265e0a985b70792))) (q (q (w 0x5a4196898f04d1 0xf6420283db132e 0x54c074498f8792 0x6bc41a87f0932f) (w 0xcac4cb805510f6 0xf240b583cd0bb6 0x18fc3fb49978a3e 0x54c45089a5803a)) (q (w 0x21144e1c3d7080a 0x54c2db899704be 0x2b405a854d0b0a 0xfac02380a702b2) (w 0x16de38a80d70792 0x16144e3c3491389 0x2b405a89cd8a9a 0x1c541e483eb008e)))) (q (q (q (w 0x35c4cb85b71386 0x15342c28159014e 0xf241f58047016a 0x23444c780ad0e2a) (w 0x151a2dbc91d0386 0x1b8438a816901b2 0x1fbc3c745478a3e 0x151c13383490356)) (q (w 0xf6c38a83eb01ae 0x18f43fb45478792 0x151c059861d0e96 0x24742db801d05da) (w 0x1d9c4c541c38386 0x6340d5833b0046 0x19f4074827500aa 0xb5c1cc8153014e))) (q (q (w 0x1444389888b1262 0x19dc341809707fa 0x35c08588d10632 0x1c541e483eb008e) (w 0x272434c410b8386 0xdec38a83eb008e 0x21441e483d907b6 0xa544cd43fd84ca)) (q (w 0x94c13283fd081a 0x23440b481651312 0xf641ed837b07d6 0x266a1fec8510792) (w 0xb3434c840d054e 0x99c134825304a2 0x11c468885107fa 0xf6c1bd871507d6))))) (q (q (q (q (w 0x1c521fec3c907b2 0x222c381454781b2 0x103c15745b7899a 0x21ec25389af1116) (w 0x16442a985870b42 0x6bc12882010a96 0x7c13382690356 0x1c541f5804702d2)) (q (w 0xf241ec83db06f6 0x129c2a38988894f 0x16dc46883fd05da 0x16d4206840087fb) (w 0x222c49881270732 0x1a642a3c5110e26 0x153c2db8819112e 0x234402380b5015a))) (q (q (w 0xddc28b85b48ecf 0x25741eb83530a1e 0x3a402a8339108a 0x29c1e486e702a6) (w 0x234405a80ad0a9e 0x2064498899a8fdf 0x9843f785110e0a 0x35c0b5816504be)) (q (w 0xff43b380470b6e 0x1fbe1e4871507d6 0x54c07480551389 0x1d9c3f785470dce) (w 0x2b42a7854d0b0a 0x23441fe80a7016a 0xf241f5804701ae 0x70c08585b70e2a)))) (q (q (q (w 0x26bc2c3887a8217 0x11ca0e1c1ab0b22 0xff64c98391023e 0x21ec2c2858b0b3a) (w 0xf5c40584130e22 0x189400d80250046 0x11c42888d109a6 0xc6438a83c907d6)) (q (w 0x9dc2a145478216 0x8342a245198a32 0x20ac15781ad12fe 0x16c439d85a50692) (w 0x104c203885111d6 0x99419c8519082a 0x5a40b2898904a6 0xf6c3bb83eb11a2))) (q (q (w 0x16de42883c907b2 0x94c16684a71311 0x23441ec85b704ce 0xf241f5804710a2) (w 0xff447542cd8e2a 0x264a1fec8510826 0x11b41bac11f06ea 0x5641fe83d708e2)) (q (w 0x11c42888d1059a 0x151c38a83c907d6 0x228437a410b8216 0x21d416e82f6859b) (w 0x143c128825b0b22 0xcec4b485b907f2 0x5a40b5854f0aaa 0x11c1bd88d10792))))))))) (q (q (q (q (q (q (q (q (w 0x11c46889cc894f 0xd641fd894a8a8f 0xbbc17981c30ac2 0x6bc10088750462) (w 0x9442a3801f0356 0x684253826704d2 0xbbe023837b11a2 0x1034166c2cd0e1d)) (q (w 0x1014468816b12d2 0x27341ed435986f6 0x1c541e483eb008e 0x103c20682ae894f) (w 0x8042a981c30b42 0x7c0d581af0a96 0x99c1348251094e 0xdec46882ef06b2))) (q (q (w 0xfac02383d907b6 0x163a157c7150792 0xdec21485c30672 0xcec2d885b885df) (w 0x129e28783598672 0x151e1bd82ef0a46 0xce41ac85b10a39 0x1c5406c82ae8a3b)) (q (w 0xabe08583190e0e 0xf241fc895d0a1d 0x152e12f816b11a2 0x143c14783f90b75) (w 0x265430b456184c6 0xd5e1ab835a8b43 0xd6e20f840d0b69 0x252a116c22d1381)))) (q (q (q (w 0xa544bb45b78286 0x9f442e81968b87 0xb742c8427d838e 0xd2415d476785b2) (w 0x268c4da42bb8676 0xddc0d383528fdf 0x152c3b3842905ee 0x172c059816504c2)) (q (w 0x152e1ea88d102b2 0x6a417b82dd032d 0x202e128825d10ea 0x5641e4854b0ac2) (w 0xd5c4ae833b11a2 0x2cc46881590b96 0x152e1aa86d486af 0x16142aa854f06ad))) (q (q (w 0x25c02380b50a9a 0x260c43a435791a2 0x206c3b384dd05ee 0x202c13145618a3e) (w 0xd741a0856102ca 0xa74382841f1036 0x15542a783570a3e 0x15342c281590bb6)) (q (w 0x234404b8047016a 0xa7414c84de86af 0x5ac2fd8617109a 0x5642ed83d506ae) (w 0xbda1abc8d1008e 0x25a43b3851b10ea 0x97c13089bd0a1e 0x257419089c702ca))))) (q (q (q (q (w 0x16142aa854f0792 0x234404b80b50a9a 0xd5c1eb8773008e 0x16c2db43578792) (w 0x71c13f837706a6 0xfe42dd82830852 0x82c096427f8b96 0x80c09642838412)) (q (w 0x158614181a9040a 0xb9e2b082e71295 0x50c17383fb01f5 0x94412f887b00b6) (w 0x25741ad827f0a1e 0xf241f583390676 0x15bc2af85a702b2 0x15342c2854f0ae6))) (q (q (w 0x2cc38388d1016a 0x50c096427f87aa 0x4b611682050406 0xa0c0a1811d010d) (w 0x11c04b827e810f 0x1c541e483eb06ae 0x4b404381ac823b 0x143c1ff851b0b22)) (q (w 0x25a40b2825f00de 0xd1c4ae8321138e 0x157405983c90692 0x15342c2854f0ae6) (w 0x234404b8047016a 0xd5c383811d07ae 0x1be38a83c907d6 0xfec0e382770b6d)))) (q (q (q (w 0x2134214863100b6 0x1dcc371835b10f6 0xf2419c833b064a 0x168c2b9855f11a2) (w 0xd5c383806f02d6 0x153c2a685cb0b0a 0x234405980b502b2 0x11c15780970216)) (q (w 0x1be38a83c907d6 0x21ec118837711c9 0x6c01189b906a6 0x266433e89b70c4a) (w 0xce419d82bb07ae 0xbf2043c8d10792 0x21a08ec22b053e 0x11c15780970216))) (q (q (w 0x1bc38a83c907d6 0xaec4db83d6810f 0x1c2c683c90672 0x11c04b88d10c4a) (w 0x1e38a83c907d6 0xcec1ae858b032d 0x107c206812d8672 0xf5c10084050fde)) (q (w 0x8c4dc87070356 0x1c058801b004a 0x11c157810b11a2 0x1bc38a83c907d6) (w 0x26341eb4007810e 0x21e1be852e80df 0xf2438285130209 0x24641eb41058846)))))) (q (q (q (q (q (w 0x14744d98264832f 0xf241ac896904a6 0x23ac0ac83db040b 0xce41e484070826) (w 0x11c4688707032e 0x8b61e4871507d6 0xfac1168415032d 0x269434741978792)) (q (w 0x1c0858196845b 0x42c4df8684832f 0x65c0038417082a 0x25c46882ba8217) (w 0x1c541eb83eb008e 0x42c0cb83190792 0xfac01286068217 0x23441e4871507ae))) (q (q (w 0x155c2ed8924832f 0x105413fc32d04a6 0xf641ed82670826 0x17ea141c16b11a2) (w 0x176c20983d50b42 0x11c14188d102b2 0xa0e1e483eb0e2a 0x193c31581470ef1)) (q (w 0xa0c3b942af803a 0xa0e08583c9000e 0xa0c15dc4150ee5 0xa0e08580070792) (w 0x80402385831069 0x124441881ab0906 0x189400d802302da 0x42c0038413082e)))) (q (q (q (w 0xfac38a82830632 0xf2408587730792 0xcb4082895682db 0x20841eb819708da) (w 0x11c0b684150e2e 0xf2438a809707d6 0xc64085800711a2 0xeac38040078506)) (q (w 0x41645e847d0c16 0xb32085c33d0409 0x5b61e483d9080a 0x65e190833d12d1) (w 0xd741f780db02b1 0x2b41e48321032e 0x1f92102c46108b6 0x22f423e860b0756))) (q (q (w 0x52410283d7080a 0x18a438184450792 0x114437342838166 0x10ec29942838506) (w 0xb344a086e8859b 0x1c3c37a862b09c2 0x5b6003816d0166 0x176422685c90a95)) (q (w 0x213426f882d0536 0x17cc1d081a104d2 0xb9e0b583c907b2 0x36c1f7804112cd) (w 0x116c1ae81590633 0xcac1abc3c908c2 0xf241e6816b11a2 0xa0e141816b106e))))) (q (q (q (q (w 0x5b4468800705ce 0x5b4231800682db 0x1b740a9868e82db 0x412116c8a1045a) (w 0x1a6437381530216 0x1144468822d0e06 0xf6c1d0840506f6 0x41622283c907b2)) (q (w 0x1a6a085c8d10409 0x118c08280b3055e 0x99c426827e820b 0xa0c0b583d907b6) (w 0x5b4082816b0632 0x4161e488d1000e 0xfba0b6c03311c5 0x15c1a8422d81b6))) (q (q (w 0x594152826884ff 0xa9612985568507 0x17cc133832d0c72 0x11840b583d907b6) (w 0x226a157c8d10792 0x9a40b481a10a92 0x21fa173c26504a6 0x16c439d805710ea)) (q (w 0x175c11285528657 0xf402284dd035a 0xb9c195839707de 0x206c28382510a52) (w 0x147c14e81a104ca 0xb9e23187068343 0xb9c195c46106b9 0xcb646882530aae)))) (q (q (q (w 0x68e0d381a30421 0x151c1f7846112c9 0x1f0c19689bd04ca 0xe841ec841f082a) (w 0x69e1e488d107b6 0xd440d682270771 0xcf402b85bf031e 0x206a0c7c59d0e76)) (q (w 0xf41a842118a3e 0xe5c01ec39307de 0x96c108818f065b 0xc640b288d104a2) (w 0x151c01e818e8423 0x8444de8265052a 0x1f0c0d3831902ca 0xe841ec841f082a))) (q (q (w 0xf61e488d107b6 0x1c1c0a988070ff9 0x63e26686e10d26 0x8040c781c3133d) (w 0x94414682a70446 0x9a40d581af0a16 0x40b4801f04ce 0x105420f81a1007a)) (q (w 0x23441ec83db0742 0xdf41ab403d8792 0x141c1ea852d0996 0x63e468825f04ba) (w 0x68620f88d106ad 0x9740c783d71036 0xf41e4851f04be 0xf244de810a831f))))))) (q (q (q (q (q (q (w 0x1c082803d031e 0x23440ac832a8217 0xcf402b834e834f 0x107c11289148387) (w 0xbdc09282fc8423 0x1184108c21104b7 0x9761e489bd11a2 0x89c10181430255)) (q (w 0x143c28a873b01f6 0xd0c02181ad0b66 0x36c1f780410092 0x23441ae85750ae2) (w 0x26f4468835b137a 0x107c1fb84150792 0x9840d3825d08c2 0xfdc20f81a102ca))) (q (q (w 0x63c4de810b07ae 0x1f0c003803d015a 0xaba01ec3c9020a 0x20ec41b831906ae) (w 0x23441e4803d02d6 0xd6a01ec105000e 0xd244c3404388c2 0x274024c3ef0fc2)) (q (w 0x268c34d40fb8aae 0x434098810588c6 0x167c2e384050852 0xa0413c845111a2) (w 0x3ec001802102b6 0x16c41ae857f0b12 0xf6c1bd83a111a2 0xe23083c907b2)))) (q (q (q (w 0x9fa085c57f12dd 0x42c2d883970726 0xc00280010632 0xf641ed83a106f6) (w 0xf400388d10792 0xc17380068007 0x3d406c809e8007 0x21d407b8854813f)) (q (w 0x6ac0d781910456 0x9c00f802110f6 0x1624098809f0aae 0xdec2d8835d0d8a) (w 0xbf2010c8d108c2 0x26f401040f58276 0xf6c00383a10006 0x8b2010c3c907b2))) (q (q (w 0x1141f740f7867a 0xcf4022c057126a 0x419685b10afe 0x8420281048217) (w 0xe841ec837b0216 0xf400189bd07b6 0x11441e488d1000e 0x70c4db4003800e)) (q (w 0xb9c1ea86c50156 0xfdc46888cd0842 0x1752010c68508c2 0x43606e810581be) (w 0x116c230810b12a9 0x15fc2c4804882b7 0x56c35c810b012e 0xc84024c45b004a))))) (q (q (q (q (w 0x23441e48707031f 0x861e4802107ae 0x68613881630631 0x7244de809b133a) (w 0x26da0e4c0a711a2 0x118c01042278156 0x1144001803d000e 0x6c1a94003800e)) (q (w 0x76e00e81da8043 0xaf2116c01d056d 0x74159425d803a 0x98600e87cc84bf) (w 0xb0a13cc01d0f9d 0x743fc427f803a 0xabe00e876c8503 0x7c2006c01d0019))) (q (q (w 0x7412241f1803a 0x4600e8010848b 0x34a00ac01d0029 0x7444140d3803a) (w 0xade00e87f68567 0x90215ec01d0ef1 0xddc010401d803a 0x90628f80028043)) (q (w 0x19f2161c451000d 0xe5c02241c98392 0x15942b4858f0afa 0x1400080b70392) (w 0x1dd4296404591a2 0xb9e26584d10cfa 0xcae21183450c45 0x15b43f08097016d)))) (q (q (q (w 0xcb601288d106ba 0x1c468803d031d 0xf24211818f87ae 0xd5e38d862a8693) (w 0xd660a381530c39 0x118c34283570d35 0x29c003803d0692 0x1a4c19582e68693)) (q (w 0x29c01e83490cfa 0x118c34d42e78006 0x1ee44d5432b800e 0xc173832b007a) (w 0x122173c00708c6 0x7241eb852f06fa 0xf2405884230546 0xb9c468803d000e))) (q (q (w 0x234406d895e8093 0x63e1e4818e8393 0x846108822b04b5 0x143c0d484a50b71) (w 0xa84291887502ae 0x16c42bd82110526 0x26c1f7839706b6 0xf41e4893312be)) (q (w 0x1c1fb82e711a2 0x11842bb4157883e 0x26e412dc2250456 0xfdc20f804502ae) (w 0xf400383c9031e 0x12416182e711a2 0x19f43ba881a808b 0x29c120803d008a)))))) (q (q (q (q (q (w 0x3ec2a383ee808b 0xd742bf858901b2 0x42c23086b902b6 0x1184108404991a2) (w 0xf6c468803d0092 0x1ee448980070742 0xf2402283d9083e 0x96c0d7404985ce)) (q (w 0x1ee44898027003e 0x1141ec841f07b6 0xf24468800705ce 0x23b431140278092) (w 0xf4013867d1036 0xc02287b90482 0x26bc3f581a88007 0x11646a8002804f))) (q (q (w 0x6a410582090255 0x8d4407404990c2 0x21ec02d81430092 0x26428784890906) (w 0x166c05b80050136 0x7242b385870aea 0xfdc46885b506ba 0x12623084db0a42)) (q (w 0x120c43d86b90b11 0x400d80230922 0x23441e487830092 0x1054211841f000e) (w 0x1141ea803d0006 0x50c03c812a8093 0x204042812a80f3 0x1e43f2805b035a)))) (q (q (q (w 0xab40e3827704fa 0x158c2c585a50aea 0x2641f783970e12 0x23441e48005012e) (w 0x1234285841f000e 0xf54292849302ce 0xf402284150846 0x11842c740798006)) (q (w 0x20c403c80b70aca 0xfdc46880490a4a 0xc211841f000e 0x1ff2024c045007a) (w 0x21ea03cc20d0412 0x6c01184910906 0x164a040c0b70002 0x136c2878255004e))) (q (q (w 0x9e241848f0a42 0x762042c5531039 0x12600183c90092 0xafc1358163106d) (w 0x20e438340b78192 0x1a4c05b86230846 0xc01e80490cfa 0xf2415d40498a3e)) (q (w 0xc9400140b78006 0x9c244848c81f7 0x82409640278906 0xa12085c1a905ee) (w 0x42c13d8875024a 0x21ec290852500b6 0x16d42c385b10926 0xfdc1cb835d0ac6))))) (q (q (q (q (w 0x26a427781a28217 0xb7442182fb0246 0x1e0c149873b10ea 0x9c08581670912) (w 0xfbc1cb85b10bc6 0x1404b809b0132 0x161c040400587ee 0xf6c00280430ace)) (q (w 0x234401e83c901f6 0x11405b80031076 0x1c23180070092 0x1600183c90fae) (w 0x108c14687d30c45 0x20dc410881b02c6 0xc01e80050cfa 0x141c29440058a3e))) (q (q (w 0xb0444281f0804f 0x12611383da8087 0x182a040c2d910e9 0x15640a487e5117a) (w 0x70c11386c50c52 0xc22288d107aa 0x1437383f7080a 0x26600384610586)) (q (w 0xf2404c880107b5 0x140228003090e 0xe7439386fe800b 0x6841134099872e) (w 0x76446883c9014e 0xf2400280991362 0x1a1400380450006 0x1c1c0038463007a)))) (q (q (q (w 0x972001c00708c6 0xc33540058332 0xf60af8270800f 0x72022c06d0705) (w 0x1b6187830905d2 0xad4140801d0fb5 0x2104477409980da 0x2de28382628137)) (q (w 0x3ee14782990b25 0x1c35088d50de9 0x14aa003c723014e 0xcb433d410b816e) (w 0x16d407b854f0156 0x116c19080250792 0xf5c003882908c2 0x20a410287230792))) (q (q (w 0x1e1e4872307ae 0x48e26284e10939 0x1cfa095c29305f1 0x90c0ed414381be) (w 0xb7439d41578472 0xbf417c825103be 0xa6c05987a104d2 0x52430a415b8262)) (q (w 0x120c477418f82a6 0x1bd407b86ff0676 0xd6c2c380c90d42 0x19ac1e4868508c2) (w 0x108c31586b70006 0x1f8437f41a1800e 0xc9c2a780d90347 0x70e1e480f70d6e)))))))) (q (q (q (q (q (q (q (w 0x70c07b81a707b5 0xfdc1e4846106b6 0x684003841f0d6e 0x534163806c8343) (w 0x1ba40a98098834f 0x71e327869b08a2 0x1adc1e480f7044d 0xf240e183da81ef)) (q (w 0xfdc23085b501ee 0x68438789b10842 0x56a07bc6b7000e 0x18ac230815b8842) (w 0x1ba435b83f70292 0x71c07b86851282 0xc33581a10e1e 0x35c0d141c3800e))) (q (q (w 0xdec3d441a38792 0x56c35b86c506ee 0x1adc1fb83c90346 0x71c07b86851282) (w 0xc33581a10e1e 0x1e23081c3000e 0x11c407bc12f11f1 0x11a41e98723014e)) (q (w 0x10020adc71501ae 0x237c2f741a18a26 0x18403380650c06 0xce40cb80488347) (w 0x65a024c40f0792 0xf2413283db04a6 0xd6c1eb41c38e0a 0x71e1e48339032e)))) (q (q (q (w 0xbf417c822f0ecd 0x153c0e341c9826a 0x1c140e180ad016a 0x70e02388d1053a) (w 0x3ee42180fb0391 0x56a0e3c2e903b5 0xcec37f41c9882a 0x1e00383c907d6)) (q (w 0x7c603682130501 0x1982102c463000d 0xf2410283eb0676 0x58c486420b8006) (w 0x84e3f386e68423 0x65a11ac7e70c51 0xfac189823981b2 0x1c5420683db0792))) (q (q (w 0x1ba120c3c90e46 0x2c405582270aae 0x72420b823480df 0x1ed2055c14702b6) (w 0x2ac1ac82130eea 0x23dc2f840ab82a6 0x53c0ad84170163 0xbac0e341c9828e)) (q (w 0x1b9c4328143038f 0x9040e4863d0bd6 0x2ac05380bf019a 0x814105800702a6) (w 0x9ac0da83048157 0x103419d8762836b 0x83c0da828d0e4a 0x3a41f5888b0732))))) (q (q (q (q (w 0x1c5416b80d71302 0x1c1e485110e26 0x82c10280ab11a2 0xb043268278836b) (w 0x6d605581b504de 0xf241f5833b0df9 0x1840db41c98e66 0x9040e4419b8336)) (q (w 0x82c05581b5014e 0x105c0ad40ab840a 0xf243888690836b 0x184a055c0ab040a) (w 0x19b43a48147036a 0x726317806c836b 0x2604107840d0ec5 0x1444389888b0e4a))) (q (q (w 0xcec003895b11a2 0x84e10283c907d6 0xa3410981f10d05 0x18bc38a80d70392) (w 0x82c10281b50cda 0xc9c4b140ab8156 0x72609786a4836b 0xd4a0f8c7f5000d)) (q (w 0x844e5421386ee 0x6d403783d712be 0xc543d982e10a2e 0x25c0f883eb008e) (w 0x1c1e4895b0e2a 0x68a010c0ab040a 0x11cc1db87b30e6a 0xf54077812f0046)))) (q (q (q (w 0x56c1fa88f912be 0xf4c0108469113a 0xfac023831501ae 0xf2410582050e2a) (w 0x129a010c0070156 0xc541e48511081a 0x36402489ca80df 0x11c18a87f505c2)) (q (w 0x11a407b847281df 0xf6c1bd834701de 0xfac1e980210e46 0x81438a80d70792) (w 0xfaa010c0070156 0xf6c1bd871501de 0x1c05387230792 0x29c1ed8347116e))) (q (q (w 0xf2410283eb0042 0xf241f586af0156 0x79c1314021840a 0x15044b082f68157) (w 0x3de41382f681df 0xc4c0cb825300dd 0x153c1ad406f864a 0xf6c1eb80ad016a)) (q (w 0x2604206806e82b7 0xe64037c15b0a22 0x23441f580471116 0x2d44a4415b8792) (w 0xf6447a8519015a 0x11c107815b0e4a 0x234438a83eb1116 0x1c1e485110e26)))))) (q (q (q (q (q (w 0x84a0adc2050042 0x3ec02ec99300ba 0x1bf20d1c8d105c2 0x5843108691034e) (w 0xb5c13a833b034f 0x7c4109899283e3 0x68c0c780e900aa 0x15542a785570ab6)) (q (w 0x2cc05a80470a9a 0xf6c1f580a7015a 0xc1e4871501ae 0x56c1028021000e) (w 0x3ec30041a391a2 0xff430e874b028a 0x23e42aa854f0aae 0x2b405980b5008e))) (q (q (w 0x35c1ed83eb014e 0x1c1e483d30e2a 0x68c46882050042 0x11c2ab83fc8347) (w 0xf6c1f580ad016a 0x1c1e488d10e2a 0x272a0f8c2050042 0xdec18988db05c2)) (q (w 0xf241f584690417 0x69c28b88668427 0x69e234831305de 0xcec0d380d90091) (w 0x84c02380d70626 0x1c1e4871507d6 0x68c0ad82050042 0xfac10580068093)))) (q (q (q (w 0x22dc01082050792 0x8141e483eb068e 0x1b7c203823882b7 0x1240d183130676) (w 0x81438a83c907d6 0x68e28b87b28093 0x10020d3c5870b69 0x6d44c98507024e)) (q (w 0xf5c190895b108a 0xfac0238159015a 0x1c54093c3c907b2 0x1244688205000e) (w 0x156c02e40498042 0x15542a682e101f6 0x2b405a81590a9e 0x1c0e1815b07b6))) (q (q (w 0xfac02386550042 0xc02487150792 0x256c037405d840a 0xadc334406f8792) (w 0x174329815300de 0x18b432a8021000e 0x1c541e483eb008e 0x49c10280030092)) (q (w 0x1c5432a8021000e 0x17610280030092 0x99c13281e502e5 0x65c47582530b02) (w 0xf244ad8327064a 0x1c0f883d5080e 0x197410283eb0caa 0x12401083c900ba))))) (q (q (q (q (w 0x5641ba406f8006 0xf5c1ec847108da 0x1c02e865d00de 0xfac02386550042) (w 0xc02487150792 0xddc1a64003840a 0x133424a86f6800f 0xaf2001c003099e)) (q (w 0x8dc12f4021829a 0x1260a3806d04c2 0x1bea02ec7f50e15 0x1be1e4806d8e22) (w 0x83c042c1e90109 0x3ee20b87a4816b 0x1e12093c4150f25 0xd3a0a6c26f055e))) (q (q (w 0xf14240415b80aa 0x6d627a84fe832f 0x70e27084c50935 0x70a0f2c0610bc1) (w 0x1fd438641f182fe 0x3de16f80f6840b 0x1372105c28d100d 0x1f0c313421392f6)) (q (w 0x51c3bb8626844f 0xd0c1a08954846b 0x8e61fa80f0846f 0xc1a120c2c70a6d) (w 0x90e12584e7038e 0x195a0e1c15f0385 0x19042f942558506 0xc37d425b84d2)))) (q (q (q (w 0x197426086dc84d7 0x9f60a982b684f7 0xa3e3a6801d037d 0x53c1c283a5078d) (w 0xc3c28084fb02a6 0x1bac12584e10e6e 0xab625f88ad0962 0xa3c18680e304e9)) (q (w 0x138427d8219043a 0x190c375824b0502 0x12fc45682ad056a 0x86637d826b0962) (w 0x1b9210ec0a70f19 0x8d61e48153046a 0x2352135c64b038d 0x1bc2147c537080a))) (q (q (w 0x1f02147c28f0fba 0xa04340823504d6 0x192c14782c50582 0x8d425c8002846b) (w 0x12e434842198432 0x86434b8003046b 0x9ae25f80028433 0x251a147c4c30005)) (q (w 0x9444be42ad851a 0x1c7215dc50b04a6 0xb0e2a1853f05b6 0xb6e202874f0919) (w 0x98a173c43b1141 0xd440942e982ca 0xb3e25b82ce85df 0x27a183c1e3109d))))))) (q (q (q (q (q (q (w 0xc5411b409f87a2 0xf601e814c846f 0x1542096c33d0259 0x12d4495414d90a2) (w 0xc4e15487968613 0x1f22096c3150259 0x118c0374321831a 0x1882193c70d00df)) (q (w 0xf62195c67b0166 0x1b7a196c3c91202 0x1bfa1a1c65d0976 0x21f21a4c66b0976) (w 0xf2422787710946 0xc9c456800286b3 0xdd639786de86b7 0x1baa135c26b064d))) (q (q (w 0xc13583778972 0x12e437f426b864e 0xe1619380030707 0x22da1d0c4050ec1) (w 0xc1e487710696 0x48a1e6c3270432 0xa3418f826902c6 0xd6c1e4832d07b6)) (q (w 0x128c1f5412389c2 0xb842318545065b 0xc1e483cd0dbe 0x8661c283270432) (w 0x48c25c82e70655 0x86413583270006 0x86625c867a8247 0x48e19380030246)))) (q (q (q (w 0x48c1ad81f104d5 0x9ae15785368247 0x96a173c4bf06ed 0x5c4323425b82d6) (w 0xf9a195c9a104d2 0xf3c3b8435b806e 0xf360b4887a86ef 0x164a10ac21503b5)) (q (w 0x1002148c291053e 0xa7e22c83cf0a2e 0x5c440883290e81 0xf5e128826482e3) (w 0xdc400880150635 0xfaa198c3330662 0x11ca18ac315062e 0xf3c1f643179282))) (q (q (w 0x15242b280b88667 0x36c35a43d991a2 0x203442443db8a9e 0x17aa1fdc93d08e6) (w 0x18421fec0c1019e 0xc6c46b43ff91b6 0x44006801506e2 0x12041d181d70782)) (q (w 0x1fca1b8c3f3086e 0xe8e12d8617014e 0x5ac30b864904d1 0xcde19b88d68803) (w 0xa0429883030369 0x14c445c846e836b 0x5ac3f84303880a 0x6dc42d83e2880f))))) (q (q (q (q (w 0x1d1c06e80e301c2 0x2640e381990286 0x92c32782c50502 0x10141db846e81c3) (w 0x53c30682430a76 0x25043278133061e 0x110412040e38496 0x38607080e30c56)) (q (w 0x10f418184f5102d 0x207c13242418862 0x207c12a43038e42 0x4cc120830301b6) (w 0xa0431582b303fe 0x193c14682c7056a 0x38433586b70e0e 0x14241f540e19282))) (q (q (w 0x6640e383628483 0x38c16282810132 0x92c327875b0c56 0xd8e201809884ab) (w 0x197436e84070dbd 0xdc2201c6770dca 0x1ec41d1440782a6 0x1ec421b83a2881f)) (q (w 0xcec38043a3886e 0x13fc1d583bf0c02 0x10c421e895309ea 0xacc36f83431142) (w 0x197431e82b50502 0xad637287dd09c2 0xd8a1dfc4371141 0xdd442343638c7a)))) (q (q (q (w 0xf9c26b831f0dbe 0xd8e36e83630a66 0x66a209c2810a6d 0xd8c1fe80cf0316) (w 0x18f420981cd0496 0x6d20cdc0fd0dca 0x71c1cf8221074e 0x73412580990332)) (q (w 0x10f4218895309ea 0x90c29a40998c7a 0x18f404c82810c7a 0x10c421e89528133) (w 0x119c1e08476836b 0xfcc0eb88170443 0x88440a4243886e 0x75e21b83f303ae))) (q (q (w 0x83419785870bbd 0xcec18484f311de 0xc0c06d86ff0906 0x1edc34284450536) (w 0x11dc31586f50d36 0x67c1f983710292 0x1ffc1dd838f086e 0x10dc01c833681b7)) (q (w 0x1a42110c35f07e6 0x25b44164303880e 0xb3c0e887f10646 0xcde24184bf02d6) (w 0x9443a83190aa9 0x9a4286825104a6 0x5ac41b81d10c2e 0x53c15b43638982)))))) (q (q (q (q (w 0x194c47b85f5073f 0x18321d3c9410c5a 0x1a6c47b82b7029e 0x13ac19b43c19282) (w 0x1c44184850d079e 0x104e18a851f07fb 0xe9c209864f0781 0x2bc1ed44139282)) (q (w 0xfec202825b0152 0x17c212dc13308e2 0x96c15b839f028e 0x1a441e0894111ee) (w 0x5ac41b8941062a 0x104c1d386430982 0xd74152833684b7 0xff41be832908b2))) (q (q (w 0x1b7c20189270326 0x103c0da86e9071e 0x1a8c370865d04f6 0x64e12c851f04b6) (w 0x1f64388818d12e9 0x96e22781b58f92 0x113c1cf88f70c05 0x1b7431f868f0dea)) (q (w 0x199427c41938326 0xc243f884e909ae 0x131c356866b02d6 0x132219bc6ff054b) (w 0x113c429844f10a2 0xcdc33088bf074f 0xbda152c193054a 0xc2414d853d06c6)))) (q (w 0x110436f861d07fa 0x197413d840f0dd2 0x64c28f82a50d46 0x197c1d386f484f7) (w 0x64c13d86dd0d4e 0x1a6c46e86848327 0x1cb43d3804284f7 0x87)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,7121294492298605027490),(3,468425493705179204),(4,972894629648474259),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,869296994543542434),(16,123708011462813),(19,68726724984883),(21,515044718053547161499015979150),(22,118757994446981),(24,972894627433619589),(28,120960776315013),(30,7084410011350776119444),(33,76472970675217152015605854),(34,32644391690834856225513489),(36,106114214805661),(46,1134976933139505217),(54,65977006612562),(55,69827042140245),(60,69827377356839),(64,14905446628856175140905),(66,269902967459890680502558244892),(67,563000536124137532),(76,76472823227382945769922656),(77,88859885128367218314510359),(79,391840657318248467),(80,118757994422408),(85,490925348289396781),(88,702640713217327132),(90,2251617368972795316747496375877660),(91,67623992074276),(97,103366241001619),(98,69826371084375),(99,972870438983278725),(105,959366238110498973),(106,990909029164687493),(109,42041460313224997677571991524216873047),(112,5131984484203265090478471752900661),(113,76471679380607394321801245),(119,906210496653136089734894305340),(122,292766964349378577),(123,572024227247915055),(124,1071986468787191953),(125,53332153114653),(126,1008923427472842921),(127,119859586490514),(130,1134990129024237692),(132,2150143409444798691865274177699844),(133,563000534983155748),(134,138548599619708),(142,292758717542432797),(145,16979255381),(147,4686035998007800537120),(149,562985691710447648),(150,32039855025575894637199399),(161,12752068743),(166,38387896237737305700835372),(171,102266461036706),(172,15089819494550180372486),(173,75323526398020),(174,959374484917182589),(182,98967322140813),(184,468429890140667909),(185,10773348923201055662084),(186,10134519934),(195,810742502202318980),(196,1026915284316102788),(197,1026919682631049348),(199,123705863176220),(201,626466576915221157071521767477),(202,17282053276049279143041953820531924996),(203,1013430876934242449),(205,626466576915252707012757495904),(208,4612109407376003186714),(209,69825095983169),(211,10884056434532395089986),(218,572014334193680471),(225,139103590228131),(227,106115691282594),(228,88519209394236),(229,1769972931565568044),(231,1026924081684324520),(232,454896551270432809),(233,9298023808193663434908),(234,35738289143825),(235,9335065928325005836352),(236,55531042127892),(237,102266259734690),(242,761188610569437310),(248,139103590326441),(258,68727530512449),(261,869291495843684413),(264,1067443828376248418),(265,32947139744644019507281964),(266,860289795288826018),(268,98964167532596),(270,108311895253074),(272,1139536065151541455),(275,5755947166927204007989),(278,851279847053607069),(282,105561237299264),(283,262474421489161483201370275844),(284,1008922875502182536),(287,7674633752568625479820),(288,54432134520902),(289,1139534415078735998),(290,869298093048463505),(298,9335029888530387026017),(299,11953940565911115702276),(301,572014334193705047),(302,869298644079460514),(303,869298643609600157),(304,869291495978696861),(309,1139531664151920802),(316,106115020112032),(317,1139527812169334836),(318,139103321989282),(319,106115489874080),(320,1139516821281816738),(321,238715522013962260),(325,1013428676367401108),(327,66526292647977),(328,14905446628856040898589),(335,572007736318550042),(342,103912372445249),(343,1139514621721690274),(344,6510313504),(345,106115355779234),(346,626466879146676074475864981591),(347,139101174251680),(349,17614380569785721819540063253036343300),(350,106113745027229),(353,2576168108166656024956687278940204),(356,68725651431484),(357,38387453479846891496267846),(358,139104060448925),(359,463926291520200745),(360,9298023808193998979227),(365,76471494534826903252738116),(371,15301812329),(372,270245118056177705),(375,108313439338637),(378,2398355985747239239697),(383,35738154827793),(384,14295728309),(385,1139534415077883968),(387,4575283464424686755886),(388,60480052568151),(392,80273342496835),(393,68725181423645),(394,6308945987),(395,6510215200),(396,3837314625581896466439),(397,887298196832829572),(398,1687751),(400,752158319288500311),(403,8053776469),(405,2150185501824687082370019671310342),(406,4095650118955552137298),(407,1648386740299874350),(408,1031444175731146949),(409,51683154124822),(410,116561924366468),(417,1008898683628757088),(418,12953493661),(420,92367433441385),(427,869294243817963548),(428,38387269052944049075036225),(429,8117540287062857785477),(430,15053020595190753755202),(432,923326993851793540),(434,1013427027099844741),(435,932334193106534532),(437,972894628238917765),(438,986377388634980484),(439,855775197189169239),(440,139103322153120),(442,1026943868463816800),(443,572010485097619526),(449,8456708201),(450,8456429653),(451,8597155632979373236372),(452,130307430326404),(454,1067447680156934276),(461,68725987065885),(463,139101174251665),(464,121502545141825),(465,76472860084782366611382313),(467,4685909891719266574377),(473,563005483926134801),(479,139103590686933),(486,727940178934488086356751859717),(491,32989308690452),(492,3099179116718851145732),(493,14647138180723541950468),(494,56826191711672146827321412),(495,8412706208291128705156),(509,980486898419940586668159139869),(511,6198808640131630014504),(512,544758907138607916221928480809),(515,139103322153153),(531,2150173130585465956269840052797468),(535,9335083949319242612891),(545,85771571437601),(554,6510207008),(578,68726725271643),(586,495453140528414807),(597,468430992672546863),(606,463918594938707976),(617,53332622876701),(618,17614238560735380151424580822902341649),(622,1639370194458083372),(632,1648378493358686254),(633,56631627538470),(652,69825297096763),(668,68726724976693),(678,1769950938648330244),(681,1751958533056086060),(682,1823994134176776196),(683,1842008532686258180),(693,3318037),(700,3219749),(701,3252517),(707,3252519),(709,3350823),(711,14352044320389790793794),(712,1783483730447679532),(713,1819512527466643500),(714,1842030525603495980),(717,3350833),(718,14499618272979467206722),(724,80273342496875),(725,3252549),(726,3318085),(728,14942340130748496445506),(730,14610298737421724516418),(736,3318097),(737,68723436593188),(738,3219805),(742,756685010740740136),(743,1026900988382969956),(744,954843394345042004),(745,864771401797632064),(746,1134987379439861884),(752,80273342496894),(755,80273342496854),(756,80273342496870),(757,1008886589873487968),(758,810728206269186100),(759,657604719426961424),(779,3837377668281373466665),(794,1134992872366907445),(824,1026920232118288521),(831,572013783833829441),(835,119860593524856),(842,572025878461669447),(846,108312768209028),(848,125906229469332),(850,69823350931488),(852,292763116058705949),(853,571992890360987677),(855,98961885552692),(856,80273342496888),(858,14647138180723541983236),(860,14942340133497879494722),(887,554003234286264358),(892,2251609936497483573855380341899308),(904,56631157776466),(905,69827377741886),(908,69825297276990),(910,314470321470415540720478142508),(911,66498963579883003948712076),(912,51682885394454),(913,50583374045204),(914,69827377725500),(915,495453140528439366),(916,120960776315061),(917,13540387581146570522690),(920,81919253839900),(921,1139516820744904864),(924,81922072674356),(925,262470492037476332793191841836),(926,117110606307475),(929,16980025501),(930,139102516584605),(932,810736450055700532),(936,69825498669118),(937,106115624206481),(938,106115624149152),(939,572008835561537558),(940,99517144924293),(941,139101174366365),(942,563017030140600349),(943,53332153090118),(944,53332488675393),(945,274854729019115366590001463342),(946,69823350833184),(947,1783483730917580844),(948,2150190453584585897409895756611588),(949,7674638256168252833801),(951,117111142907997),(952,572010484829143110),(957,562985691106377760),(958,97311141625888),(959,563017029805252677),(960,125906699329709),(962,9298023809293577584788),(963,6678284371163511226453),(964,69827377856604),(965,12148121748),(967,69825297104947),(968,118761550749717),(970,68725651243059),(972,572025878662783005),(973,69827377766462),(974,92365487071272),(975,88517196365904),(976,382841706011574301),(977,562985691106394148),(978,53332488675357),(981,292766963879641105),(982,7084252354570109820981),(983,53332488675360),(984,16980344893),(985,69827176357953),(987,125352782274665),(988,562997787881611284),(989,562997787881807901),(990,7674638247921580048417),(991,33551602663459632861003820),(994,8707908163810620702888),(995,1026937271394050132),(997,118759403815045),(1000,105011884302430),(1002,1139514065522671684),(1004,56631157776406),(1006,16980418748),(1007,69827377684542),(1008,56630687973398),(1009,1062963874222170272),(1012,15369412741),(1014,11141300287),(1018,69827377684545),(1021,118761551298693),(1022,69827377872958),(1023,139103322153141),(1025,125355601207437),(1026,8412706195644597207197),(1028,53332488708128),(1030,572010485097168925),(1035,119860593524862),(1036,8523595835),(1037,16912310332),(1041,68725651243067),(1042,68725651234845),(1043,69827176046639),(1045,69825296998447),(1047,32038895664264827462058000),(1049,262472305868950137102397882384),(1051,58830852235300),(1054,68725651284027),(1055,563007134804615245),(1056,468430992672219143),(1057,4362461201),(1059,486445941273698372),(1061,69827377856572),(1064,8523702366),(1065,69825297129531),(1067,572024229395554336),(1068,572025876515348512),(1071,68723839295520),(1073,53332622827552),(1076,106114751381520),(1077,269902968788186869195566759980),(1078,269902968788186869195566759997),(1079,572025878662881333),(1080,563003286044188704),(1081,563017030409134125),(1082,14905446628855839596585),(1083,119860593524822),(1084,21103644601263457654040081686669410348),(1086,69826371108929),(1088,563003286043754525),(1091,106115489857681),(1092,972894630655205523),(1093,69827377872990),(1094,562985690770808864),(1095,563007134804754509),(1096,11215841098488600633360),(1097,468430992672694351),(1098,1765480330611507246),(1100,563017030878896181),(1103,4219246330294658346999938901147780),(1104,16980418780),(1105,9335065929974743072916),(1106,121504558719036),(1107,69827377766429),(1108,972877036052947077),(1109,6198763614035793461288),(1110,11275280489),(1111,118757994430599),(1112,1026937825176912004),(1113,53332488675408),(1114,4686036011203013910615),(1115,53332153073729),(1117,123709823819957),(1119,69825498636355),(1120,292768063391268881),(1121,1013430876934611104),(1122,7969952814319322701874),(1123,1062977069368484009),(1124,869298093518225553),(1125,1013431976446263489),(1127,53330676531260),(1128,67),(1129,752158319288533062),(1132,14295670948),(1133,69823350874141),(1134,139102516682933),(1135,125906229469331),(1136,1013396237888684168),(1139,981901280825409620),(1140,125906699329705),(1144,2150175605558518084890695901233196),(1145,959366236768223379),(1146,563017029805056045),(1147,6510329873),(1148,1008922875502182548),(1149,563000534513369133),(1150,468430992672743462),(1151,105007723020320),(1153,35738289143837),(1154,68723839320093),(1155,563003286044024861),(1156,103912372183072),(1157,851250155071479837),(1159,490949539357368390),(1160,572025879535558743),(1161,563003285574426644),(1163,1031430430090764457),(1165,311994441502525245713119985710),(1167,105181121517887267174752284),(1168,4685909891720273322016),(1169,972870438983204997),(1172,114905944997896),(1174,8117526740523673059398),(1175,1324083581899038729),(1179,831924723608170158329017245737),(1180,1013427027099943048),(1181,68725986533393),(1182,53332622811168),(1183,4685896367176086364180),(1184,794719),(1185,12876304794493026664514),(1186,20605184100368234344513846969725632540),(1190,51682885648391),(1191,1134986279256858705),(1192,2028404386586195586886435954900998),(1196,810716658577932308),(1197,69824827506767),(1205,83020040822866),(1208,2150190453584401461496005454520324),(1209,56631157776469),(1212,69825901322327),(1215,14905541226988472623148),(1217,68726724984891),(1218,105011884302423),(1224,105561505751093),(1235,1139534413736353968),(1238,876638),(1240,139100368650268),(1242,864759302471450652),(1245,4021858607171692167176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703923,get4 s2703923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9647b839f0bed 0x27a19bc62f0cda 0xf6c35a8097013a 0x4cc45883fb0032) (w 0x113c28f8043136a 0x113c4288337117e 0x1a32021c19304f6 0x64c021867711ba)) (q (w 0xec420d84748087 0x19bc1d38684813b 0x14243b8409f8ca2 0x77c249848f068e) (w 0x1cec14882fd060e 0x10142d8826b03fe 0x2742398471075a 0x1844429813f101a))) (q (q (w 0x18b4331866b0f3a 0x9ee25f851f0caa 0xa4417c808105f9 0x102c2d8826b03fe) (w 0x11cc23883ad080a 0x274327870711a2 0x9ec3158941027e 0x9ec46883a70e8a)) (q (w 0x64c021809f0e8a 0x1a9414683008103 0x1ba43a2861d0262 0x64c02180810cee) (w 0x20646e86788087 0x21d40ff829105f9 0xeb420285b104d6 0x24f42398471101a)))) (q (q (q (w 0x204347813f10a6 0x1bd43a2844f0c3e 0x18fc353865f0cf2 0x64c02186dd0dda) (w 0x2060d189448087 0x27e45084050f5d 0x228422081330c55 0x1f8c140409f813e)) (q (w 0x4cc3074193825e 0x13843ee84410326 0x64c09986148327 0x11c423683ab0882) (w 0x27c22788a1080a 0xe84450409f8086 0x10a04fc043013e 0x10a0c9c09f056a))) (q (q (w 0x4c448441a39142 0x68c220861d0d1a 0x1f7404f86e90326 0x1ec01540438086) (w 0x71c11d87528057 0xa0416282c70886 0x27e06883e480f7 0xf6a0c9c4690085)) (q (w 0x10aa06cc6b501b2 0x248423941a39286 0xfc213dc44f04d7 0x1c4419d85090136) (w 0x111c2058470856b 0x38c12a80e0858b 0x64c125875b0c56 0x38e057817081c3))))) (q (q (q (q (w 0x161c15a86eb01b2 0x2144468819f07f6 0x183c1cf85f082e3 0x92c3ad83b702e2) (w 0x4cc1ec417188e6 0xfac04b8023008e 0x1c643ab826504c6 0xc3414682d70f1e)) (q (w 0x3840b8812f061e 0x11e0c9824b0246 0x3f4023862f0549 0x110a023c19308d2) (w 0x1ee097807b1192 0x16d204bc0470d35 0x1bd44d680e301b2 0x11cc1d6893d058a))) (q (q (w 0x16142e2891e81c3 0x5c638882b5079e 0x48c28f80e10dfe 0x11cc4688193033e) (w 0xad437f40e188e2 0x25c09c80e084ab 0x16d42c3825481c3 0x956468819f135a)) (q (w 0x95420589b10d09 0x22dc3b0893d075a 0x64c04b80e10272 0x3860da8690812f) (w 0x1a943b2882b0521 0x234440685b110a2 0x20449e826b10a2 0x9ac2398471127a)))) (q (q (q (w 0x38409c885111a2 0x11c091851f012e 0x9a41018890808f 0xa6c35480af05f2) (w 0xad4348867b01b2 0xd742da858b0b36 0xedc20588c7135a 0x11c449e83ab075a)) (q (w 0x1314468819f08e6 0x64c09981f109c2 0x38434d4081808e 0xa643be84fc812f) (w 0x1bfc062814d09d2 0x26b40d183f9012e 0xeb40b888c70cf6 0x11cc238893d0756))) (q (q (w 0x23440cf81230a3e 0x3160f884e1098a 0x25c125875b00f5 0x11c04080c50386) (w 0x64c06281390326 0x1bda023c081008e 0x225203dc4cd0612 0x13cc040c59d041a)) (q (w 0x95a03dc07b0612 0x25e1a8834d003e 0x12a2023c451008d 0x1a3a062c50907d2) (w 0xb9c02340e1897e 0x228421e83c6829b 0x231c1cf84fb074a 0x5c60e184e10496)))))) (q (q (q (q (q (w 0x64c234814d046a 0x19ea0d1c0470962 0x6d61c184b911b6 0x24f41a583771289) (w 0x113c13d847108e6 0x147c25c86f70272 0x23440d180470246 0x11c0d18383036a)) (q (w 0x55c0cc81b88347 0x5fc47482b9055e 0x64c0a681c30346 0x1a3a023c0470962) (w 0x101c3a486530746 0x1414388414d86e2 0x5320abc7b308c6 0x10c02384371142))) (q (q (w 0x53602187ff115a 0x52432883ff0cd5 0xe8c301419386e2 0x1ec417e41a38bee) (w 0x10dc0c981a30462 0x22841b88151025e 0x10c456814d086e 0x1f62021c0430ffe)) (q (w 0xbf417b811f024a 0x1a3404c819a824b 0x75a04cc043008e 0x26604c84070442) (w 0x53602381570dd1 0x2620c9c29b1205 0x36c121414d829a 0xbb4021815701b7)))) (q (q (q (w 0x79204cc14d0132 0x53601680f10182 0x26402383bf0dd1 0x5c626281708337) (w 0x1a320d1c5030929 0x264021804702e2 0x66a04cc099077e 0x1b7a04cc09902ae)) (q (w 0x5c604c80470606 0x11c36f80db0085 0x10e0b882ed0132 0x188446d87ff0cf5) (w 0x11c36f83710292 0x10e02181710132 0x10c02383bf0dbd 0xb7c17b40438132))) (q (q (w 0x2660978478808f 0x36e376816b106d 0x9020a0c1410f55 0x1b6a0b8c8930726) (w 0x10c345419b8d4a 0x9f434441b58d12 0x48c33a41c38c6e 0x48c2e841d78ce6)) (q (w 0xc9442341e58086 0x18ec091863683e3 0x21dc09188e68443 0x101c110827c8483) (w 0x90e115888c8443 0xb4a12ac2a705d1 0x10241ae426b8512 0x694494847884f7))))) (q (q (q (q (w 0x9f629582f7080a 0x6d4148c0030d15 0xa961908274836b 0xabe09180430d79) (w 0x75e33a804303ad 0x2c00981e50bcd 0x1cc413942b9801e 0xa3414e82a30c5e)) (q (w 0x48417c427382be 0xf3c1fb83ea858f 0x1e1bd800685bf 0xba61f384050a5d) (w 0x126a181c15f11b1 0x9f4119430782be 0xbdc09783f30276 0x4ac2cc863d084e))) (q (q (w 0x16c4222844f0a7a 0x13b427588790e3a 0x173c18484f309b6 0xb7c1bf84d7060e) (w 0x18cc28887250a52 0x1744139833b0c8a 0x79432684b90006 0x9f60058013001e)) (q (w 0x1540d281bb0c59 0x88c27e83ab06a2 0x135c092816102be 0x13a400182730676) (w 0x193425c830909e6 0x2c009800f03ca 0x16240b3809a8377 0xfac1ce85b10e76)))) (q (q (q (w 0x123c28285130fc2 0x8340dd85291306 0x120c18484f3111e 0x9cc19d86450c66) (w 0x79432684b90006 0x26e0058013001e 0x224c24a80810959 0xd342818513000e)) (q (w 0x135c18f85290a5e 0x26c31f8307093e 0x1914319815f04fa 0x12e400182730676) (w 0x4c00781e50c9a 0xe7448d40818016 0x125425683eb041a 0x14142888513000e))) (q (q (w 0x18cc294852f0a06 0x193425c833b0c8a 0x2c009800f03ca 0x17340d281248137) (w 0xc7c1a78081098a 0x9cc04d84d70942 0xcec001863f02be 0x79432686430972)) (q (w 0x3c005864b0ba6 0x11ac41941258026 0x14ac1f5805b05be 0x131428185090b9a) (w 0xde40b88125095a 0x128418f834d069e 0x57c31f809b09ae 0x9cc19d86450c66))))))) (q (q (q (q (q (q (w 0x79432684b90006 0x174c32586430102 0x26e007800b0026 0x25fc1f980990255) (w 0x16c403d863d0e3a 0x101416f846b09b6 0x1914319852b0a52 0xc2400185d104e6)) (q (w 0x5c41d58483111e 0x3c0f2864d0972 0x111419d800b0026 0x1444289807a8133) (w 0x136c43c807a824b 0x14ac294809905be 0x19143198171024a 0x223c00182730676))) (q (q (w 0xc24279820d0906 0x3c0f2864d0972 0x153204cc00b0026 0x6542c283ef07a2) (w 0xc0c2f6832b125e 0xd441a6801f007e 0x131c106819f0132 0x121c241830909e6)) (q (w 0x174413980810136 0x193419d84b90006 0x174c322863303ca 0x190c007800b0026) (w 0x122c174401f8c96 0x7c2f3403f863e 0x7e00780130016 0xc12040c3970e75)))) (q (q (q (w 0x26141b74099849e 0x18ec35881e50c9a 0x3c00580130c9e 0xa34452400b82c2) (w 0x4e14682c8801f 0xb6a04dc43907cd 0x12141f541258a12 0xfcc04d412b879e)) (q (w 0x2fc06685e68137 0x37406f85e6819b 0x59e06488e082c3 0x656031805f0bcd) (w 0x69603080650bcd 0xbfa0ddc79503a1 0xf0c40b41e58462 0x21043f0420d877a))) (q (q (w 0x1adc24389510706 0x23f2139c6ff033e 0x19ac37f83490ed2 0x14ac28186b70e0e) (w 0x1d7a13ec52f03ce 0x9cc37a84d9046e 0x140c28387070dfe 0x79c29585130a0a)) (q (w 0x2bc054827d0a5e 0x2094085825912b2 0x11d2054c41d0552 0xf8a057c3b10832) (w 0xec1ad4273870e 0xb6e11d825e84fb 0x58c13e84050215 0x1e4413442e987e6))))) (q (q (q (q (w 0x230a17fc29d0216 0x78c17e4307886a 0x534076430983d2 0xcae15886e8829b) (w 0xfaa135c26b11e5 0x164c39d86b90682 0x1bfc0f1837f0822 0x141c28685290a56)) (q (w 0x178219bc6b70e0e 0x5f4180817504d6 0xcdc3d1868502ee 0xbb40b1814310be) (w 0xbe410182d70202 0x10c38782a305fa 0x5de38686db0d96 0x58c05382690e71))) (q (q (w 0x20f41c9873a84d7 0x11d404e82c5120e 0xe4c1f5409d883a 0xb161bc83b90722) (w 0x121c1a888030ed5 0x176c39d84dd0672 0x15444f43378b2a 0x1bd41a981850306)) (q (w 0xcdc1b9888f06fa 0x1a1443a85c1058a 0x20f429785030a26 0x1c1c295810b0592) (w 0x88c26181630d6e 0x8c4306822b044a 0x7d417741838cd6 0x6ac096834e858b)))) (q (q (q (w 0xc7c162809300aa 0x1014212841107ce 0xfcc0a883c50306 0x1834135809d0dd2) (w 0x88c11882250456 0x5dc33584c305fa 0x1adc38381010546 0x1b6c021870f02c6)) (q (w 0xcaa04ec70d0d96 0xbe20bbc4050872 0x45414680a30fda 0x5140658177022e) (w 0x634017805f0bc2 0x1540b184c30356 0x292051c0670cd6 0x30e07380c30222))) (q (q (w 0x9cc24b80890a01 0x200c0b680c31112 0x130c0d782230146 0x19c02f866b0bc2) (w 0xbc02a80cb02c6 0x8c426181ae8113 0x1a12051c0550cd6 0xc5a004c00905fe)) (q (w 0xfcc37480c3876e 0x28c03085e10012 0x58c01780890c1a 0x2636d80430e1e) (w 0x524044c17501d5 0x32c06186e907e6 0x42413440c38012 0x944129822f0452)))))) (q (q (q (q (q (w 0x1a1414e87a305fa 0x1c1c061801902fa 0x1b6c021870f02c6 0x274315870d0d96) (w 0xf644a0894c8187 0x1e8c286825304d2 0x1a1414e82e90dd2 0x1c3c0b1801902fa)) (q (w 0x1b2c38686db0086 0x5d407440eb813a 0x18340a280eb0213 0x18ac00480cb0186) (w 0x30e365870d013a 0x22606583f30111 0x1352075c0cb0211 0x24f442182a10812))) (q (q (w 0x79442f8761116e 0x51437489410c1a 0x1b6c35b87070292 0xec3b7876082ef) (w 0xfcc21c827c8307 0x5dc07581830dd2 0x32c00480c30cd6 0x10c387809d0c56)) (q (w 0x2638686cb0db6 0xfcc04ec1390dd1 0x272075c27d0187 0x3ae07581778872) (w 0x3ac09780890139 0xdf41c080288113 0x15ac2d885550176 0x21d42898319071e)))) (q (q (q (w 0x14bc29582c9102e 0x10fc219883d0216 0x40435b8707080a 0x10c38781af05e6) (w 0x58c38686cb0db6 0x30c1f040298012 0x178426180950052 0x154051860d00be)) (q (w 0x58c06580eb0112 0x19ac004870d0d96 0x226098862a8053 0x422014c0090052) (w 0x25604480cb025e 0x5e408a82d1022d 0x10c04a803302fa 0x224065812f05da))) (q (q (w 0x1832044c08902ee 0xa40448067026a 0x1b6c38686cb0012 0x4bc03380928013) (w 0x23dc23883ab0c1a 0x62c0f581f508da 0x1bfc1c183208053 0xa40bd81c704ea)) (q (w 0xa6228864f02ea 0x21a41d587bd0c19 0xcc23688f708e2 0xa62288029005e) (w 0xa420e80490c55 0x10c38780fd0c9e 0xdc49140298dd2 0xcc0ba814c8067))))) (q (q (q (q (w 0x1a6c36583f302a6 0xa436d40338012 0x1c3436580330d36 0x4dc41740298012) (w 0x8040858471052a 0x45c0d781ab080a 0x18ac0ee81f30692 0x964054816d030e)) (q (w 0x1c3c33581630e0e 0xe6c31540338086 0x1a6c0198685068a 0xce02a80430e1e) (w 0x3a201bc05907b1 0xa400489410066 0x1ba436d870d0d96 0xcc01780e88067))) (q (q (w 0x32c054862a8067 0x1b6c021870f0e72 0xf62044c70d0d96 0xfb4133833d07a2) (w 0x644a0872107e2 0x35c0b180a902ea 0x1b2c36d80430e1e 0x4c1f640958e1a)) (q (w 0xd5c4a0826f083a 0x73c15940138db6 0x10c009870e813b 0x1a1406b86db0dd2) (w 0x1b2c004869b012a 0x1ba404480330e1a 0x18ac4a088808027 0x1ba4009812f028e)))) (q (q (q (w 0x1b2c36d80430e1e 0x4e004869b0e1a 0x205c106823b0055 0x1ca421a842d00d2) (w 0x7cc12e82bf005e 0x1ce41808939115e 0xfcc014864f0d0a 0x1a6c00981530d96)) (q (w 0x5d407640298012 0xba2015c15307e6 0x9f421c862b0552 0x1b6c021870f0056) (w 0xaa4135402b87e6 0xa401580cb0c56 0x1c3c004869b0026 0x1b2c38686db0086))) (q (q (w 0x4e15181e48013 0xf82014c0cb0135 0x4d4460402b8872 0xce10f807c805f) (w 0x1c4a034c151032d 0x97c18540898242 0x98416d8244812b 0x8f414087dc8137)) (q (w 0xce1d480328147 0xd32054c45710f9 0x114c1d6853f0732 0x149c05a888a8177) (w 0x1444389872504ee 0x30e22b88f6816b 0x3ae13a87d10d09 0xc207cc24f01f1)))))))) (q (q (q (q (q (q (q (w 0x112c39d4031819e 0xd41c58334819f 0x4261c88170806b 0x42e06f80dd0ba1) (w 0x45614381ed0429 0x45e16e82d90aa5 0x4860e3825d0f01 0x1b5a0a6c3310931)) (q (w 0x6820b6c6c70246 0x2120b8c3cb081a 0xdfc395408584ee 0x1444392852901de) (w 0xe74288852b07ee 0x23c2077c7fd0e26 0x24f423884730812 0xbdc0f1852882eb))) (q (q (w 0xde448741778542 0x222a0bcc0070f12 0x4820c1c713041e 0x132c042412185d6) (w 0x61e26687be810b 0x3620c5c3150d69 0x85c03e40d9862a 0x1bf203ec093011a)) (q (w 0x87424e41978972 0x212a0d0c17f0d42 0x23a40d0828d09ae 0x73e196888a8343) (w 0x19a20eec4b90c41 0x1fd434841eb8986 0xc4c31086430042 0xb9c45681a10432)))) (q (q (q (w 0x48c0cb83c90962 0x68600184b90706 0x1afa0e6c1cd03a5 0x68434541d38246) (w 0x61a0f6c6970d12 0x11b438e820f072a 0x8fa0f9c7131116 0x10c36041f5878a)) (q (w 0xe5c34a420d8246 0xe541c9888a842b 0x75614e81d4842f 0x87633480430cb1) (w 0x826104820f095d 0xfcc36481a10db1 0x245c00e81b8843f 0x684385401d82fe))) (q (q (w 0x8a41ac86e68453 0x1c3c37e870b0006 0x1242698628845f 0x8bc34c81eb0c9a) (w 0x1c2c387844f0006 0x432024c2290dce 0x7340ed42298eb2 0x29439e878b0512)) (q (w 0x1e140a185d4839b 0x8a432681cd0eb2 0xa2a0a1c0490d92 0x50c07e81cd843e) (w 0x124364870b0452 0x53c4a7879e8287 0x8a60e686e708a2 0x48422782a50df9))))) (q (q (q (q (w 0x19c40f5864d0e1e 0x734373822901d2 0x11ba090c70b0286 0x11444a78729080a) (w 0x54c072814f0dce 0x48402486c9025e 0xc7c25e86fc81cb 0x19a43e585d51112)) (q (w 0x12436488af0286 0x39607280f300aa 0x4cc387818b07f5 0x35c359870308a2) (w 0x1b9c09086290032 0x48408680e5043e 0xc408640e58e16 0x1b9a086c0ed01e6))) (q (q (w 0x34408641219176 0xba086c6e707e6 0x54434c860b05c2 0x19a4387810d02a6) (w 0x50c36c402f8dce 0x1b9c0908439005e 0xab4180402f81a2 0xbe387802f0d32)) (q (w 0x394017410d868a 0xbe06886d9021a 0x39636480490db1 0x12cc423402f805e) (w 0x48609782b0821b 0x50e206841f1065 0x11c439281030169 0x2d62278409053e)))) (q (q (q (w 0x1a0a081c44f0305 0x3ae06b81d701d6 0x14443c480850a55 0x62e3e88274810b) (w 0x12ba0e6c10906b9 0x82417d8201040e 0x11b41bc852683af 0x86434041eb8832)) (q (w 0x142446980ea8413 0x1abc23187110fb2 0x824340867b0d0a 0x7ec1c640eb8cea) (w 0x8264a084d283f7 0x86636684d30c35 0x1ccc04ec0a30139 0x28e0a982c1134e))) (q (q (w 0x27612582c10139 0x28c3668121061d 0x101431d82c1013a 0x1be2051c2c10a6e) (w 0x206449e847303c2 0x1a94054882b0ea2 0x2a6170813905f6 0x1dfa090c2c101d5)) (q (w 0xeec43b41e186f6 0xc1c23d847f085a 0x74e02181d2843f 0x1c4a114c0e70061) (w 0x274187422f889e 0xa54411409d8582 0x16002801c8477 0x1b2a00ec2a91095)))))) (q (q (q (q (q (w 0x186211ec6db0342 0x3aa11fc61b0342 0x13413a424584f2 0x584076404d809e) (w 0x1b440d086c0809f 0x1fec3e283de84bb 0x7cc08c817084c3 0x1c4c28c847103d6)) (q (w 0x1e240f4851108ae 0x79c1344267882a 0x9ae153884b03cf 0x7ca002c00511d1) (w 0xaac14b80b503d6 0x2d620e85110e4a 0x7ce389820b0e49 0x82e20a841d0c31))) (q (q (w 0x1b32106c20d0da1 0x74c3674273855e 0x9de283889883a7 0x165213cc29d04c6) (w 0x9dc132427d8542 0x1864091861a84ef 0x100420281ba8503 0x8ac11281748517)) (q (w 0x114409c885f05fa 0x48c48980488457 0xa7e2238332852f 0x186a152c3dd01d5) (w 0x1da151c68b0546 0x1de048808d03de 0x7be34481230d15 0x2ae15380ab0a51)))) (q (q (q (w 0xaae09187b90091 0x3aa156c2bf01d5 0x99c39242af8602 0x5c439d4267882a) (w 0x7a41728119042e 0x14ac238846d03d6 0x105428887890e26 0x2a208cc4571032)) (q (w 0x113443140a988ae 0x32606480ea82e3 0x2aa0f4c40908e1 0x10c36140ab8a1a) (w 0x77c05b42b18e06 0xa6418482fd1132 0x77e13880ea816f 0x3aa137c26f01d5))) (q (q (w 0x2fc07540d181a2 0x5f60be80ea817f 0x3aa138c25905a9 0x614075417f82fe) (w 0x9b613680ea830b 0x3aa116c22d01d5 0x19c407542998f16 0x34e06980ea8567)) (q (w 0x3aa15fc8bb01d5 0x2364075415d82ba 0xb1647980ea8583 0x3aa168c6a101d5) (w 0x3f407542d591be 0xb6e45480ea81fb 0x3aa174c78701d5 0x1fa407540d581aa))))) (q (q (q (q (w 0xbbe3a180ea85d7 0x3aa179c80501d5 0xf407542ff868a 0xc0647480ea807b) (w 0x3aa181c30301d5 0x27c075416782ce 0xbe01780ea813f 0x3aa002c00501d5)) (q (w 0x28c075409d813a 0x33606680ea8147 0x8fa075c25904c1 0x54c12283130042) (w 0x18ec35d822101ca 0x98631d802084b3 0x91c075c4f701d5 0x1c4c16b830d0eaa))) (q (q (w 0x54c1f9821f088a 0x212c26b8259085a 0xeec43b86db0552 0x1b6a10fc2210db2) (w 0x120420283098e4a 0x87c12c815307e6 0x88436c861b0552 0x54c1f98306843f)) (q (w 0x87e12c8261043e 0x18ec10f81530489 0x1b4210fc6d70d9a 0xaa130c6c70246) (w 0xa4c13e402b87e6 0x6a40f1884a84fb 0x1220f1c165054e 0x8fc31340498246)))) (q (q (q (w 0x37403388aa847f 0xc2e47c80f3115e 0x4dc2f780c70be9 0x22bc18580dd08e2) (w 0x774228814701da 0xa5c05380fb07ea 0xf4c0d08049082a 0x68436f80030986)) (q (w 0x1b2063c0030972 0x82036c3c908a2 0x89c03686e50c96 0x192c12280490792) (w 0x31c03686e502a6 0x31e47b860880db 0x26ea036c06d0dad 0xdfc26e40fb82ca))) (q (q (w 0xa742958899026f 0x107415f86cc82cb 0x186c1468309080a 0xabc09086d9055a) (w 0xbac0b042278d16 0xc260b181de852f 0x88c118808b0bfd 0xc2e06882d08117)) (q (w 0xc4e46782e10db5 0xc4c36683f3009d 0xb02027c22701a2 0x9ba027c04f030a) (w 0x3440278185851a 0x5440f285fe809f 0x13c11383130d9a 0x9bc146830b0cb6))))))) (q (q (q (q (q (q (w 0x1f7436c404f81a2 0xbb413780c90546 0x2a436641e5851a 0x3a4064861a844f) (w 0x66c151c12f0262 0x69616a81a503ca 0x69406f80cd03bd 0xc240d541a582fe)) (q (w 0x186a16ac0e900aa 0x1540d643098262 0x9d430d818d02ce 0xbf436682d70276) (w 0x4ee118814105ee 0x63413a821b03e9 0x654052822d0222 0x3a447c826f05aa))) (q (q (w 0x17fc31d80c9028a 0xa5c36884bb0276 0x13c0f281a50cb6 0x10bc16941118dae) (w 0x9bc14c80a50512 0x17c0ca80cd11f2 0x12ec09d85ff05da 0x69432d82970da2)) (q (w 0x44436b804f03ca 0x9d415188fe814b 0xef403b405180a2 0x58c250407786be) (w 0x88c01a81fb0352 0x6341e28091011a 0x12ec03b831d00a6 0x22a01ac6d70da2)))) (q (q (q (w 0x105c17e810f00d6 0x14401a86cd027e 0x29407480a7019a 0x4ec2ff86bb05d6) (w 0x196c14b86d10976 0x1b5c02781e5034a 0x1b3201ac1110c36 0x186c01a81510412)) (q (w 0x12ec09d85ff0222 0x69432d82970da2 0x1b5c02786bb03ca 0x33402f8238806b) (w 0x1b5c027825911f2 0xa5c01a868b029e 0x1e24436852a80a3 0xed405186d90a22))) (q (q (w 0x4f4229844908ea 0x1b4c30d8219082e 0xbfc36d86cd0d3e 0x1a2c12c86bb090e) (w 0x17fc36b804f006a 0x5ac09b403580a2 0x13e0e285c30a72 0x1c32028c43704e5)) (q (w 0xa7413b40538f32 0x1ae22780b480bf 0x120203bc0490439 0x14ac26b840501d6) (w 0xc3415482471096 0xfcc0a98307048a 0xb5c28886110c5a 0x1dc329866b0e26))))) (q (q (q (q (w 0x19743cc80b48117 0x1954331866b0116 0x1da045c0770c22 0x84045866b0fea) (w 0x196c316866b08c6 0x22c3d986528117 0x19ac32d80770a22 0x10602085568117)) (q (w 0x165c39d83af0465 0x7a442f81170406 0x2dc3bd82f9127a 0x22d4330408d916e) (w 0x22c32e80770cd6 0x22e22481e880ef 0x1de33380770cb5 0x1dc32c89730cb5))) (q (q (w 0x11941ae40778cc2 0x804377409188ba 0x118c33540a5904e 0x12203bc0770cb6) (w 0x141c47d40cd8f76 0xa9409287d481d7 0x16ac04b410f864a 0xb2a088c5b51066)) (q (w 0x49610b84eb08be 0x1da08cc8d10231 0x115406741378602 0x12d40f840cf82ea) (w 0xd3400d80408277 0x1fd436b401b86a6 0x17f409185fe8083 0x4f621d83088247)))) (q (q (q (w 0x1b6c11086a50d15 0x4f4450413f851a 0x1f74110868b027e 0x1e8428681d8827b) (w 0xdc435d80b30d9e 0x1aac30d40b3827a 0xafc09781490db6 0x1b5c234805106e2)) (q (w 0x1a94146810e80a3 0x4bc0a4861b0d56 0x66a09fc6d7097e 0x1aec25f810f051a) (w 0x1b5c09e86cf00a2 0x43e177861b0262 0xb3426b813b0419 0x4fc08780b30c36))) (q (q (w 0x1b3c02886bb0db6 0x99a028c6d7027a 0x61439240b391a2 0x1b6c05986bb01a2) (w 0x1074179861a821f 0x1aec07e8035080a 0x43c23486db0166 0x43c05186d8821f)) (q (w 0x70403b40a3843e 0x4ee1258076821f 0x18aa09ec17f00ed 0x190a09fc60d1276) (w 0x2fc0ef41418016 0x59e16d8608817f 0x24b20bfc3030c6d 0x141ba4185842e)))))) (q (q (q (q (q (w 0x18f400184b10686 0x1605186bd0dca 0xab431387a50145 0xbc002820b04de) (w 0x65613782ad0242 0xc0cdc7250d95 0xa3405182d105ce 0x6961378121005e)) (q (w 0xbc105828d0335 0xa3c13782ad0242 0x82c0ca81a500ee 0xbc15680a3000a) (w 0x22002c26f0242 0x22b449641958e4a 0x1ba20cdc00501fa 0x14090802f02ba))) (q (q (w 0x16c1a7831f04de 0x10440c2819b1066 0x1ba43928179080a 0x1b8430e86df0676) (w 0x1dc156828d11a2 0x3f44568121005e 0x576051826f000a 0x1074310825b0011)) (q (w 0x28c456815d032a 0x48401782ad051a 0x1416080fd07a6 0x1074313400584de) (w 0xbc288870c81fb 0xa34295826f0242 0x484017800501fa 0x14372826f055a)))) (q (q (q (w 0x54c3258244800b 0x5fc12240fd800a 0x140a980fd0342 0x2c12240058146) (w 0x23dc2fe40fd82a6 0x2d4017809d029e 0x234417686cb089e 0x1af436187310016)) (q (w 0x28c07e800501a2 0x12410587228017 0x274155861c813b 0x1406880c9014e) (w 0x28c07e800b013b 0x28c0d0809c8017 0x1860308076813b 0x29c04e82ab0c4d))) (q (q (w 0x1b0405180050192 0x16005800501a2 0x14ba005c0cb0055 0x1da015c2a9083a) (w 0x91c0fe409d837a 0x2d61ce81868147 0x42a07ec1670d61 0x37c00b869d0052)) (q (w 0x4c411f412181ba 0x17c20b3c3f302bb 0x4c409a801700c6 0x3b445780f301ba) (w 0x3440ae417f825e 0x17f20aec16702fe 0x59e2ff86090342 0xd410287df0479))))) (q (q (q (q (w 0x59a0bfc3f30566 0xfcc033819b826a 0x4bc0ae80c901da 0x81445681ae834b) (w 0xacc0bf803505e2 0x77c0b181a500ee 0xbc064812f01da 0x5fe02a815d05de)) (q (w 0xd9c1b681a10d0d 0xbac14b812106c2 0x37406f82ed003e 0x4bc09a80fc834b) (w 0x5840d0812081fb 0x18c114819a8243 0x37407380fd0242 0xbb400f817f01be))) (q (q (w 0x1f2031c15d0202 0x1c438f83c506d2 0x4d41748167080a 0x8f43fa86cf0d76) (w 0xbc176801f0242 0x69406e80df05de 0x3cc1f9810101d2 0x574064812f00c6)) (q (w 0x7c020870c803f 0x7e0ae82ef005e 0x10600f81390dc9 0x118c1708713005d) (w 0x4e437486cd04e6 0x43200fc01f0082 0x612020c4d903c2 0x50418d40638672)))) (q (q (q (w 0x215c045887880e3 0x175415c86b080fb 0x179c02186868117 0x22c1b0836d06ce) (w 0x17541b682410baa 0x22e045836706c2 0x982064c0490561 0x49c02440e7841a)) (q (w 0x3f6438804881e7 0x84a04dc14b0135 0x13343b141018996 0x486265886a821b) (w 0x50a052c2070149 0x144407b4127882a 0x4961a0812481ef 0x1da0a1c24900ed))) (q (q (w 0x93403b414b898a 0x5860d8807682bb 0x1da033c06700ed 0x5f403b406580ca) (w 0x5f60cc807682cf 0x1da0bdc17b00ed 0x6cc03b417f8302 0x6160ce80768303)) (q (w 0x1da0ccc1b900ed 0x6fc03b419b836e 0x6260cf818880ef 0x3ee15380fb1095) (w 0x127a0cec4091011 0x52c24f419f827a 0x51c0e38094834b 0x173c27985e6812b))))))))) (q (q (q (q (q (q (q (q (w 0x5ec2f481a9831a 0xaa442580088363 0x9e42e98095002e 0x6a40a6819f09ae) (w 0x22c0d8817d0bd2 0xf4c1b3836d02c6 0x1c40af818102c2 0x174c3b085e6812b)) (q (w 0x12ec12d85e6829b 0xa1c13841618bc2 0xa40a9830f061a 0x67e297808a8303) (w 0xa3418280ff0225 0x51c1f28405033e 0x17ac01580170196 0x1dc03380750302))) (q (q (w 0xdb413c85d30276 0x2540bd84d709c6 0x69424c815f02c6 0x22c28f80710296) (w 0x178445a85e68057 0x17ba03ac08b0bd2 0x4ec0ae85d301ea 0xa400b82a90446)) (q (w 0x22c03880750bd6 0x20fc212804480ef 0x1ae411984d90646 0x16442a980d90b2e) (w 0xb6417e80b70b26 0x179c482813105ba 0x12fc2d4831101c6 0x5c154802b0b9e)))) (q (q (q (w 0x1d42f5808b0052 0x1f7c2f0402b80e2 0xc342f382d70116 0x1dc01585d302a6) (w 0x17a2015c0750bd6 0xaea022c02b02c2 0x9a4132828302d2 0x5c1f182a9014e)) (q (w 0x1142f5802907e6 0x16a418885e90676 0xac261808b00e2 0x10140a640178bce) (w 0xf8c1f9809f0bd6 0x1c400b80d1000a 0xc25c85e8802f 0x1ac400b85d10bce))) (q (q (w 0x164a015c185002f 0x12c04740458d72 0x212c36d404b8126 0x30407640718db2) (w 0x1de032836480eb 0x28407880df002d 0x1d606e80748117 0x24e045804d002d)) (q (w 0x2560458061002d 0x36400080590799 0x8c0b940018b0e 0x9442e1802384ca) (w 0x27e2bc81cb052a 0x28606f80dd002d 0x22a07ac1670581 0x1fd4373408b86d6))))) (q (q (q (q (w 0xad207fc6e504e6 0x5e41ae858b08c6 0x1a8c19d811392f2 0x9cc37381250dc2) (w 0x118c06c414d8dca 0xcec0bc89790b6a 0x1b9413986e7024a 0x1cea0aec6e10d46)) (q (w 0xd440d78191126e 0x5a402c85c30356 0x1a8c370858f0b7a 0xcec4bc817902ba) (w 0x53413986e7024a 0x3fc34680050dca 0x5a02cc6e50972 0x16436f40ff82fe))) (q (q (w 0x53603380e880b3 0xf5a02cc0590dd1 0x4a4163415d852a 0x202094c7e10e22) (w 0x1504393888b0956 0x20628884830e3a 0x57e26d816f091d 0x340088015002d)) (q (w 0x461f98068801b 0x3200ac3f31195 0xc1c23d83bb085a 0x361f98153002a) (w 0x5603a87fb0125 0x54c03a80770129 0x19400b406987e6 0xa44344406180c2)))) (q (q (q (w 0x1de02c86cc80cb 0x6e05683d50035 0x17a04ac9910e05 0x1aa202fc15d0202) (w 0x2bc06740ad8262 0xf440f58236819f 0xfb41f880190a0a 0x1b0c06b810b053e)) (q (w 0xb601680928033 0x33a049c0050d1d 0xb6417e80b70406 0x25a067c139119e) (w 0x48429c410b8b5a 0xb7413e415d838a 0x16c443a82fd05f6 0x67442f845506ba))) (q (q (w 0xa743d640af815e 0x59e0a3830482c3 0x1b4c0b7c8d10151 0x9540e8810082e7) (w 0x16b412b80ba82f7 0x7442ec81690242 0x14e414a804f0b86 0x106428881c504a2)) (q (w 0x32c31040bb8812 0x26e0a0809a82d3 0x76a010c1410041 0x50412f417f8282) (w 0x6760a0827e8303 0xada069c14101a5 0x50415e419f8282 0x6a60a081c6834b)))))) (q (q (q (q (q (w 0x4520d5c141073d 0xcc07c41158282 0x7dc0fc804b011e 0x554443830d0352) (w 0x13940514033878a 0x23e06080608097 0x182036c06d0d8d 0x28e07880ed017a)) (q (w 0x6b205ec147033d 0xca052c191014a 0x6ac0634033849e 0x1c2c38686d7089e) (w 0x51c0d240c18d2e 0x1a5c06080530c4e 0x1cc0d4830480a7 0x55c37d4073849e))) (q (q (w 0x1b5c38680530183 0x18606e806080a7 0x28e0a480a30116 0x14c372806900d9) (w 0x1b5c060870c80db 0x1b5a036c06d0d2e 0x33436340c1864e 0x14c37286d707e6)) (q (w 0xa6c17082f4818f 0x54c0a886970c12 0x14c372806d025e 0x11143e8801481f3) (w 0xdc438580c7001a 0x3e436b80cd0d8e 0x1c3402986e50c4e 0x540098696802b)))) (q (q (q (w 0x33436383710e16 0x3e436b80530dca 0x182403686270e1a 0x561b8805c8027) (w 0x3e436b80cd0d8e 0xcc34b86270e1a 0x4e02986e50026 0x5b2019c0c10d8d)) (q (w 0x5436b405d886e 0x4c01086970292 0x1c3401980530dca 0x544033808a8027) (w 0x111c226807a802b 0xce10686fc8043 0x14e31480430c35 0xa12036c2210d15))) (q (q (w 0x94440c82e30236 0x1b2203dc511052a 0x1b436c40c18386 0x8f4021870e80db) (w 0x9e0138264818f 0x212a044c11f0111 0x6b2066c2a709b6 0x1e6288882700f2)) (q (w 0x3e626689110dc1 0x9e15381e7004d 0x44a08dc48302bd 0x21c1a64113824a) (w 0x1dc2043c3b10832 0x154a055c5110156 0x2e402b856500f2 0x185c129802507b2))))) (q (q (q (q (w 0x5ac2e1826304d2 0x8ea012c0130986 0x1e600984c30176 0x61c10a808907e1) (w 0x113c488807902ea 0x130c00188d10206 0x1e42c940898026 0x4c26180030206)) (q (w 0x16c052873a8173 0x130c0bc811102ba 0x170c04040a58026 0x16c405c80a502d6) (w 0xc4bc812502f2 0x20619d80130986 0x40404b812b0399 0x16bc19d80130006))) (q (q (w 0x106445940978b2a 0x130c46880970762 0x42408540a58026 0xb7c02781210bb2) (w 0xc11d8539000e 0x13e19d80130986 0x3ec055805b0221 0x4940bc80810236)) (q (w 0x4c261800312f2 0xcbc0d140818676 0xd5400385e50a56 0x130c02780970b2a) (w 0x1e040833b0026 0x13cc0e8832912e1 0x1b32003c007059e 0x30435e404f80da)))) (q (q (q (w 0x2e606486d280db 0x23d205dc41904f5 0x96434540c181d6 0x9e013805e8193) (w 0xc02fc3c9039d 0x1b64028804e81d7 0x23c078405180ee 0x11406c408f81da)) (q (w 0x11646880e30766 0x1d9c02280a30c41 0x754421885f016e 0x1bdc00a8605026a) (w 0xcc02c825d07e6 0x4c37586d105ce 0x141c01187a2808b 0x45c2bd85d702ca))) (q (q (w 0x4d40ea80b70ece 0xfcc37b80150c0a 0x1142438033053a 0x4c368805904ba) (w 0x540348690802b 0x4c368805904ba 0x4e4228808c802b 0x19c0a1810e8047)) (q (w 0x53c22880b0808b 0x184047408d828e 0x56c0cd40618116 0x98c0538163007e) (w 0x33c00a403f84ca 0x23e14e88d10dee 0x10c46880950045 0x8e34d829d0026))))))) (q (q (q (q (q (q (w 0xfc13a850d12d5 0x1dec17c822305ae 0x13cc0c68061025e 0xfe19d83f3053a) (w 0xb2405b8425012d 0x4a4098885f0406 0xa7446880ad0326 0x118419780c4812f)) (q (w 0x177415a829d0252 0x2dc0eb809f0b0a 0xcec01f8061025e 0x4c021809507e6) (w 0x23c01180770972 0x10c38780130d36 0x53430640238026 0x25043ec88f701ae))) (q (q (w 0x8c03480770196 0x8437a403f8dfe 0x21c164814b0e22 0x4fc20e82a9008a) (w 0x1bfc19d88d10c56 0x840a3803e8043 0x1a403b83d30012 0x1c3c00983830046)) (q (w 0x8636d80130086 0x4a011c08f0d21 0x69c15a403f916a 0x5e43928411024a) (w 0x1a4c0c7833b08c6 0x1840a4816111a2 0x8d2022c7f507e6 0xfc03b80450fea)))) (q (q (q (w 0x8e01080130046 0x101420480630219 0x5a409d81f3007f 0x83c3cc81eb011a) (w 0x1444468822f1116 0x5f40c04045889e 0x1812031c16704ea 0x19e227806711ee)) (q (w 0x43c06e80df01fd 0x5a40a3806701d2 0xb9c09d88a703ba 0x22d400980450962) (w 0x8c03480770026 0x55c01040238042 0x1a6400980230066 0x11600980430046))) (q (q (w 0x114034825b00ed 0x10c0118033032e 0x82011c0210026 0x182022c02302e6) (w 0x11436683f30392 0x1860118021053a 0x250447b809b0bfd 0x87c01087990c36)) (q (w 0x8601180610d16 0x8c010804500a1 0x23dc0d585fe808b 0x1a2c02780619282) (w 0x8401186d9008a 0x841c286ca8043 0x11608c86c08047 0x17c03240678dee))))) (q (q (q (q (w 0x21bc22780130d12 0x17e011802100ce 0x17c03b87f503d9 0x96a02fc0230042) (w 0x55c01140678972 0x17c07281ef0066 0x5202fc0130042 0x8c01086f7008a)) (q (w 0x640318618802b 0x8411782d70f32 0x54011844f0276 0x4c22780eb00be) (w 0x44a00cc0150046 0x8c46884b90676 0x1dc0d086c3002a 0x5601080130032))) (q (q (w 0xcc024806700d9 0x8c02f82ed002a 0x165200ac0130042 0x1a94048807b02ee) (w 0xa7428888d105c2 0x14ac20f86d30033 0x144435d829d01ee 0x8e00a80210db6)) (q (w 0xcfc0938083069d 0xd740ac83d50036 0xb0c27580b704d6 0x103425c80231116) (w 0x1b4c468852b083e 0x144435d829d0da2 0x5400980210db6 0x1dc05986da8037)))) (q (q (q (w 0x4c00d80c90047 0x6e00a80210d76 0x14400a81730db5 0x48a022c0150036) (w 0x25040f781ab11ee 0x54022804f01ca 0x1c4a00ac01b0042 0x1c941bf82e10032)) (q (w 0x66288829d1132 0x6e00a8225008d 0x6c46d80190c51 0x1024096401b8c6a) (w 0x22405581e311ea 0x144400a88d10102 0x14344ad40218206 0x177c2c884f104aa))) (q (q (w 0x60c46880810002 0x5438982e31116 0x5cc030868a808b 0x11e36d80770db2) (w 0x11c027c46900a1 0x5446880ae808f 0x14602381390da6 0xda02fc0c30db5)) (q (w 0x9ac07d825300ae 0xa34038810102f6 0x7ac16b82e5060a 0x51c28f84570f36) (w 0x1b6c03c85110c36 0x93c4688015008e 0x144345805f0bfe 0x17fa01bc3d3090e)))))) (q (q (q (q (q (w 0xa3447b82d70132 0x33401284570f36 0x1b4c1e980370d9e 0x1a2c0a386db008e) (w 0x9600a80510c36 0x11c01280230d75 0x2c30d402380ee 0x3dc00c40258046)) (q (w 0x1a2c3698047053a 0x8c11e8469043e 0x236c00cc013004a 0x1e6436d40238db6) (w 0x1a2c10f8019008e 0x5bc38740198046 0x10c03b82ed012a 0xca011c0130032))) (q (q (w 0x182c02d834f0676 0x4c00c8043002a 0x10e40088029063e 0x4600980530046) (w 0x4414e88d10455 0x10c176809500ee 0x2c00980150032 0x4400d862a8023)) (q (w 0x6402182ed012a 0x2340d240118026 0x4402186990037 0x17e2011c0130032) (w 0x6422888f70036 0x113c0f580208037 0x6a010c0190a22 0x9603b801b8022)))) (q (q (q (w 0xc14039804b0351 0x1c4428682548053 0x5400c88d1000e 0xa340c081ff0dfe) (w 0x1a6c00488690052 0x1fc00980190006 0x1a4a003c021028a 0x11440a28007034a)) (q (w 0x4400c8023004a 0x8434d400780ee 0x6406d80430d32 0x1dc00380150026) (w 0x26c00d40078022 0x18aa003c077000e 0x4c02986230042 0x2c003c00700ee))) (q (q (w 0x1114022862a8017 0x4c0298019001a 0x4400386150c46 0x64425640078016) (w 0x62005c33b014a 0xfea008c07708a2 0x5446881330002 0x1c3c03380018032)) (q (w 0x1dc00380430022 0x4600980b90032 0x2e00a800b0031 0x140c00587990dfd) (w 0x6ec060823b0eba 0x1c154881b083a 0x4c00c8043002a 0x31a005c0770022))))) (q (q (q (q (w 0x2164080401191b6 0x10940138107023a 0x5400e872501ee 0x44003401b8552) (w 0x4600980190016 0xb405382d7127d 0xc4082401d81da 0x10c00e870e8043)) (q (w 0x54c03a80130032 0xa34010800b07e6 0x22c03a819d088a 0x4434c8153001a) (w 0x4c00583f30086 0x25c37f40118032 0x206c00583f30516 0x10c00a80070552))) (q (q (w 0xa2c00d80130032 0x54154800b07e6 0x11200dc0070022 0x206c00ec01908c6) (w 0x10c00380110552 0x2312010c0130032 0x1c441a7850d063e 0x6400583f30676)) (q (w 0x111437f80070552 0x54c045800d00aa 0x2c1f980210d36 0x1da003c01b0022) (w 0x1b0c36588d10152 0x4c00c8003000e 0x1b2c0ab825c8017 0x4c00c8003000e)))) (q (q (q (w 0x4140400b8016 0x19436180bd04b6 0x2c036844f0d92 0x4c00180070d96) (w 0x7436540018032 0xc00380010d86 0x5426180130032 0x10c01a40018026)) (q (w 0x189a003c001005e 0x417782af1216 0x10dc15f400b8e1a 0x1a5c000800b00ee) (w 0x4002802f000e 0x2e0008034800f 0x162c08684b90569 0x40c07c80bb0812))) (q (q (w 0x24440f5847102e2 0x362888469089e 0x46000813d0581 0x19c39281eb007d) (w 0x14444888103089e 0xabc14680d10986 0xf4c16080090002 0x234403b8001000e)) (q (w 0x652008c00b0022 0xabc14682bf080a 0x4400083d30582 0x4540264011800e) (w 0x52c0c28199013a 0x1c343fa80068027 0x4436b80050d2e 0x1434540078002)))))))) (q (q (q (q (q (w 0x413640118002 0x660008298802b 0xb1200dc00101a5 0x406a401d8002) (w 0x8e00082ea8043 0xba012c0010079 0x404240278002 0xb600082c08053)) (q (w 0x342017c00100d5 0x409e40318002 0x160008004806b 0xafa00fc001003d) (w 0x405f40378002 0xfe0008136807b 0x3d2022c001055d 0x404940478002))) (q (q (w 0xa4c15080b48003 0x12e07787130ffa 0xd4011803d002d 0x4e01f80350026) (w 0x12436180a90d95 0x1dc00588d1000e 0x8e3fa800a802f 0x5c01180fd0d95)) (q (w 0x1dc228801f000e 0x55c36540178016 0x1c072804901ce 0x1fd436540358016) (w 0x1c3201ec00b000e 0xd401e81a10046 0x192005c0170016 0x5e34886970976)))) (q (q (q (w 0x2c0098007000a 0x1a7c3698226800f 0xca005c0050d16 0x19fc37d401380ce) (w 0x2c22780130d2e 0x234400f800c8027 0x3445a8690801b 0x113c0be818a801b)) (q (w 0x9d400e802a8047 0x5fc00d80250512 0x11400c80a10046 0x1b1a00dc031008e) (w 0x1a5c00f801b01e6 0x360058013001a 0x7ac081824300f9 0x3e400f844f0a22))) (q (q (w 0x8200dc8d10016 0xb400c81890076 0x222c1078029080a 0x1a4c0188713005e) (w 0x3422788d10036 0x6600380130016 0x4c00c801b002d 0x1bca006c005001a)) (q (w 0x4e00386f103a6 0x2e005800d00b1 0x4a006c0070d9d 0x1c00680010fea) (w 0x36027800a8003 0x117402580410e75 0x1ff43898827073a 0x21cc42c82e10eca))))) (q (q (q (w 0x234400f80010a22 0x4436b86d3001a 0x1140078026801b 0x2c021800f806e) (w 0x14d410880148023 0x1a940728503051a 0x7c00887f50f66 0x7b2000c00d0002)) (q (w 0x2c00281b5001e 0x1fd401340018002 0x6843e38043001f 0x1407080070016) (w 0x6003800d0002 0x228c29980390711 0x1c01883f300ba 0x1434b800b001e))) (q (q (w 0x1b1c037800c800b 0x6000800d000a 0x2401640058db6 0xa004c00107a6) (w 0x1400486cb0f6e 0x43868001000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h76 h91 h92 h100 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2703923 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1130 21),(R Z2299 u173 173),Z3909⟩,⟨Z363,(R u21 Z1464 21),(R Z2487 u128 128),(R Z4047 u124 124)⟩,⟨Z671,Z1635,(R (R u120 Z2911 120) u128 128),(R Z4157 u124 124)⟩,⟨Z925,(R u37 Z1915 37),Z3496,Z925⟩⟩,⟨⟨(R u1 Z42 1),Z1180,Z2347,(R Z3954 u115 115)⟩,⟨(R u65 Z434 65),Z1515,(R (R Z2592 u113 113) u122 122),(R Z4084 u107 107)⟩,⟨(R u15 Z731 15),(R u36 Z1723 36),Z3166,(R u15 Z731 15)⟩,⟨Z990,(R Z1983 u167 167),Z3598,Z990⟩⟩,⟨⟨(R u1 Z92 1),Z1219,Z2374,(R Z4003 u115 115)⟩,⟨(R u76 Z489 76),Z1539,Z2662,(R Z4117 u115 115)⟩,⟨Z797,Z1782,(R (R (R Z3233 u59 59) u64 64) u191 191),Z797⟩,⟨(R Z1041 u92 92),(R u120 Z2051 120),Z3694,(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),Z1305,(R u15 Z2400 15),(R Z4027 u115 115)⟩,⟨(R u76 Z592 76),(R u15 Z1563 15),(R u120 Z2790 120),Z4135⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z3388,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1078 21),(R (R Z2166 u105 105) u122 122),Z3823,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),Z2332,(R Z3915 u124 124)⟩,⟨Z392,(R u85 Z1481 85),Z2548,Z4068⟩,⟨Z687,(R (R Z1655 u92 92) u128 128),(R u57 Z2926 57),(R Z4161 u127 127)⟩,⟨Z932,(R u101 Z1937 101),Z3505,Z932⟩⟩,⟨⟨(R Z61 u130 130),Z1190,Z2353,Z3959⟩,⟨Z465,Z1519,(R (R Z2615 u59 59) u179 179),Z4088⟩,⟨(R u15 Z743 15),(R u36 Z1728 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u15 Z743 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2000 101),Z3613,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),Z1225,Z2385,(R Z4011 u124 124)⟩,⟨(R u76 Z497 76),Z1543,Z2700,Z4122⟩,⟨(R u76 Z816 76),(R u36 Z1822 36),Z3317,(R u76 Z816 76)⟩,⟨(R u21 Z1057 21),(R u57 Z2067 57),Z3747,(R u21 Z1057 21)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,Z4032⟩,⟨(R (R u76 Z612 76) u92 92),(R u91 Z1580 91),Z2806,(R Z4140 u127 127)⟩,⟨Z897,(R u101 Z1895 101),Z3417,Z897⟩,⟨(R u21 Z1085 21),Z2181,Z3866,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1154 u151 151),Z2339,Z3943⟩,⟨Z404,Z1503,(R (R Z2565 u58 58) u178 178),(R Z4072 u115 115)⟩,⟨Z705,Z1659,(R u57 Z3106 57),Z705⟩,⟨Z943,(R u37 Z1959 37),Z3521,Z943⟩⟩,⟨⟨(R u65 Z65 65),Z1199,Z2361,Z3988⟩,⟨Z477,Z1527,Z2647,(R Z4098 u124 124)⟩,⟨(R u15 Z780 15),Z1755,Z3204,(R u15 Z780 15)⟩,⟨Z1016,(R u36 Z2022 36),Z3661,Z1016⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),(R u15 Z2389 15),Z4017⟩,⟨(R u76 Z501 76),Z1548,(R u37 (R u21 Z2720 21) 37),(R (R Z4126 u107 107) u115 115)⟩,⟨(R u76 Z821 76),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3322,(R u76 Z821 76)⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3769,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4037⟩,⟨(R (R u76 Z616 76) u92 92),Z1614,(R Z2829 u56 56),(R Z4145 u124 124)⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z3449,Z903⟩,⟨(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3896,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),Z2343,Z3950⟩,⟨(R u1 Z411 1),Z1511,(R (R Z2588 u113 113) u122 122),Z4077⟩,⟨(R u15 Z727 15),(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),(R u15 Z727 15)⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),Z3550,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1215 120),Z2368,(R Z3997 u107 107)⟩,⟨(R Z481 u12 12),Z1533,(R u36 Z2655 36),(R Z4102 u127 127)⟩,⟨(R u15 Z787 15),(R u36 Z1770 36),(R (R Z3209 u122 122) u125 125),(R u15 Z787 15)⟩,⟨(R Z1037 u92 92),(R Z2035 u56 56),Z3668,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z157 36),Z1288,Z2394,Z4023⟩,⟨(R u15 Z525 15),(R u15 Z1556 15),Z2770,(R Z4131 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),Z3328,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1073 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3816,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1452 21),Z2483,Z4042⟩,⟨(R u15 Z622 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u120 Z2906 120) u128 128),(R Z4149 u115 115)⟩,⟨Z921,(R u37 Z1908 37),Z3489,Z921⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3903,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1131 21),(R u101 Z2311 101),Z3910⟩,⟨Z371,(R u21 Z1467 21),(R u57 Z2490 57),Z4048⟩,⟨Z674,Z1646,(R u57 Z2923 57),Z4158⟩,⟨Z927,(R Z1931 u166 166),Z3498,Z927⟩⟩,⟨⟨(R u1 Z43 1),Z1182,Z2348,Z3955⟩,⟨(R u65 Z443 65),Z1516,Z2600,Z4085⟩,⟨(R u15 Z733 15),(R u36 Z1724 36),Z3168,(R u15 Z733 15)⟩,⟨Z992,(R u101 Z1986 101),Z3601,Z992⟩⟩,⟨⟨(R u1 Z101 1),(R u120 Z1221 120),Z2379,(R Z4004 u115 115)⟩,⟨Z491,Z1540,(R u36 Z2667 36),Z4118⟩,⟨(R Z803 u12 12),Z1785,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z803 u12 12)⟩,⟨(R u21 Z1044 21),Z2052,Z3742,(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2401 15),Z4028⟩,⟨(R u76 Z596 76),(R u15 Z1569 15),(R u120 Z2791 120),Z4136⟩,⟨Z883,(R u101 Z1891 101),Z3390,Z883⟩,⟨(R u21 Z1080 21),(R (R Z2167 u105 105) u122 122),Z3824,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1141 21),Z2333,Z3916⟩,⟨Z400,(R u85 Z1487 85),Z2560,(R Z4069 u107 107)⟩,⟨Z690,(R Z1656 u128 128),(R u57 Z2927 57),(R Z4165 u124 124)⟩,⟨Z934,(R u101 Z1938 101),Z3506,Z934⟩⟩,⟨⟨(R u65 Z62 65),Z1193,Z2354,(R Z3960 u127 127)⟩,⟨Z466,Z1520,(R (R Z2616 u59 59) u179 179),(R Z4090 u115 115)⟩,⟨(R (R u15 Z745 15) u143 143),Z1729,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u15 Z745 15) u143 143)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,Z3635,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1226 120),(R u15 Z2386 15),(R Z4012 u124 124)⟩,⟨(R u76 Z498 76),Z1544,(R u37 (R u21 Z2710 21) 37),(R Z4123 u127 127)⟩,⟨Z817,(R u36 Z1824 36),Z3318,Z817⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),Z3749,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z247,(R (R Z1335 u89 89) u92 92),Z2437,(R Z4033 u127 127)⟩,⟨(R u76 Z613 76),(R u91 Z1584 91),Z2823,(R Z4141 u115 115)⟩,⟨Z898,(R u101 Z1896 101),Z3418,Z898⟩,⟨(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3868,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),Z2340,Z3944⟩,⟨Z405,Z1504,(R (R Z2567 u58 58) u178 178),Z4073⟩,⟨Z718,(R u37 (R u1 Z1666 1) 37),(R u57 Z3111 57),Z718⟩,⟨Z946,(R u37 Z1960 37),Z3524,Z946⟩⟩,⟨⟨(R u65 Z67 65),(R Z1205 u56 56),Z2362,Z3991⟩,⟨Z478,Z1529,Z2649,Z4099⟩,⟨(R u15 Z781 15),Z1758,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u15 Z781 15)⟩,⟨Z1019,(R u36 Z2024 36),Z3663,Z1019⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2390,Z4019⟩,⟨Z504,Z1550,(R u101 (R u85 Z2736 85) 101),(R Z4127 u107 107)⟩,⟨(R u76 Z822 76),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3323,(R u76 Z822 76)⟩,⟨(R u85 Z1066 85),Z2117,Z3773,(R u85 Z1066 85)⟩⟩,⟨⟨Z287,(R (R Z1339 u89 89) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4039⟩,⟨(R (R u76 Z617 76) u92 92),Z1620,(R Z2830 u56 56),Z4146⟩,⟨Z906,Z1905,Z3471,Z906⟩,⟨(R u85 Z1107 85),(R u76 Z2262 76),Z3899,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1169 85),Z2344,(R Z3951 u107 107)⟩,⟨(R u1 Z414 1),Z1512,(R (R Z2589 u113 113) u122 122),(R Z4078 u127 127)⟩,⟨(R u15 Z728 15),(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),(R u15 Z728 15)⟩,⟨Z968,(R u37 Z1971 37),Z3551,Z968⟩⟩,⟨⟨(R u65 Z71 65),Z1216,Z2371,(R Z3998 u107 107)⟩,⟨(R Z482 u12 12),Z1536,Z2656,(R Z4114 u107 107)⟩,⟨Z791,(R u36 Z1773 36),(R (R Z3210 u122 122) u128 128),Z791⟩,⟨Z1038,(R u120 Z2045 120),Z3670,Z1038⟩⟩,⟨⟨(R u36 Z160 36),Z1293,(R u15 Z2395 15),(R Z4024 u107 107)⟩,⟨(R u15 Z530 15),Z1557,Z2771,(R (R Z4132 u107 107) u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1885 37),Z3352,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3817,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z336,(R u21 Z1455 21),(R Z2484 u128 128),(R Z4043 u115 115)⟩,⟨(R Z643 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u120 Z2907 120) u128 128),(R (R Z4151 u115 115) u124 124)⟩,⟨Z922,(R u37 Z1910 37),Z3491,Z922⟩,⟨(R u85 Z1112 85),(R u37 Z2285 37),Z3905,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1132 21),Z2329,(R Z3911 u115 115)⟩,⟨Z373,(R Z1470 u157 157),Z2511,(R Z4049 u127 127)⟩,⟨Z677,(R Z1653 u92 92),(R u57 Z2924 57),Z4159⟩,⟨Z929,(R u101 Z1933 101),Z3500,Z929⟩⟩,⟨⟨(R u1 Z44 1),Z1187,Z2349,Z3956⟩,⟨(R (R Z455 u89 89) u105 105),Z1517,Z2610,Z4086⟩,⟨(R u15 Z734 15),(R u36 Z1726 36),Z3178,(R u15 Z734 15)⟩,⟨Z995,(R u101 Z1987 101),Z3604,Z995⟩⟩,⟨⟨(R u1 Z102 1),Z1222,Z2382,Z4007⟩,⟨Z495,Z1541,(R u120 Z2686 120),Z4119⟩,⟨(R u76 Z814 76),(R (R (R Z1812 u100 100) u107 107) u115 115),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u76 Z814 76)⟩,⟨(R u21 Z1046 21),(R u120 Z2057 120),Z3743,(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2402 15),Z4029⟩,⟨(R u76 Z598 76),(R u15 Z1573 15),(R u120 Z2792 120),(R Z4138 u124 124)⟩,⟨Z894,(R u101 Z1892 101),Z3412,Z894⟩,⟨(R u21 Z1081 21),(R (R Z2168 u105 105) u122 122),Z3825,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),Z2335,(R Z3917 u127 127)⟩,⟨Z401,Z1500,(R (R Z2562 u58 58) u178 178),Z4070⟩,⟨(R Z692 u142 142),(R (R Z1657 u92 92) u128 128),(R u57 Z2928 57),(R (R Z4166 u124 124) u127 127)⟩,⟨Z936,(R u101 Z1941 101),Z3517,Z936⟩⟩,⟨⟨(R u65 Z63 65),Z1194,Z2356,Z3982⟩,⟨Z469,Z1521,(R (R Z2618 u59 59) u179 179),Z4092⟩,⟨(R (R u15 Z748 15) u143 143),Z1732,(R (R Z3183 u58 58) u190 190),(R (R u15 Z748 15) u143 143)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2016 36),Z3639,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1227 120),Z2387,Z4014⟩,⟨(R u76 Z499 76),Z1545,(R u37 (R u21 Z2716 21) 37),(R Z4124 u107 107)⟩,⟨Z819,(R (R (R u36 Z1839 36) u44 44) u164 164),Z3319,Z819⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),Z3756,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4035⟩,⟨(R (R u76 Z614 76) u92 92),Z1606,Z2824,Z4142⟩,⟨Z899,(R u101 Z1898 101),Z3420,Z899⟩,⟨(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3871,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1157 85),Z2341,Z3946⟩,⟨Z406,Z1507,Z2583,Z4074⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),Z719⟩,⟨(R Z957 u27 27),(R u37 Z1961 37),Z3525,(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1206 u56 56),Z2366,Z3992⟩,⟨Z479,Z1530,(R u36 Z2650 36),Z4100⟩,⟨(R u15 Z785 15),(R Z1760 u100 100),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u15 Z785 15)⟩,⟨Z1027,Z2026,Z3665,Z1027⟩⟩,⟨⟨Z141,(R u57 Z1254 57),(R u15 Z2391 15),Z4020⟩,⟨Z505,Z1551,(R u101 (R u85 Z2742 85) 101),(R Z4128 u107 107)⟩,⟨Z823,(R u37 Z1873 37),Z3325,Z823⟩,⟨(R u85 Z1068 85),Z2135,Z3774,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4040 u107 107)⟩,⟨(R u15 Z619 15),(R (R Z1627 u28 28) u160 160),(R u120 Z2842 120),(R Z4147 u127 127)⟩,⟨Z908,(R u37 Z1906 37),Z3475,Z908⟩,⟨(R u85 Z1108 85),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3900,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1170 85),Z2345,Z3952⟩,⟨(R u1 Z420 1),Z1513,(R Z2590 u113 113),Z4082⟩,⟨(R u15 Z729 15),(R u101 (R u65 Z1698 65) 101),Z3129,(R u15 Z729 15)⟩,⟨(R u91 Z970 91),(R u37 Z1972 37),Z3559,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),Z2372,Z4000⟩,⟨(R u76 Z486 76),Z1537,(R u36 Z2657 36),Z4115⟩,⟨Z792,(R u36 Z1774 36),Z3231,Z792⟩,⟨(R Z1039 u92 92),Z2046,Z3689,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z162 u12 12),Z1294,(R u15 Z2398 15),Z4025⟩,⟨(R u91 (R u76 Z541 76) 91),(R u15 Z1561 15),(R Z2776 u56 56),Z4133⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z3375,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3820,Z1076⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u21 Z1456 21),(R Z2485 u128 128),Z4044⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2908 120),(R Z4152 u115 115)⟩,⟨Z923,(R u37 Z1911 37),Z3493,Z923⟩,⟨Z1128,(R u37 Z2287 37),Z3907,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),Z2330,Z3913⟩,⟨(R Z376 u136 136),(R u85 Z1475 85),Z2541,Z4066⟩,⟨Z684,(R (R Z1654 u92 92) u128 128),(R u57 Z2925 57),(R Z4160 u127 127)⟩,⟨Z930,(R u101 Z1936 101),Z3501,Z930⟩⟩,⟨⟨(R u1 Z45 1),Z1188,Z2351,(R Z3958 u124 124)⟩,⟨Z459,Z1518,Z2613,Z4087⟩,⟨(R u15 Z736 15),(R u36 Z1727 36),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u15 Z736 15)⟩,⟨Z1001,(R u101 Z1988 101),Z3609,Z1001⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1223 120),Z2383,Z4008⟩,⟨(R u76 Z496 76),Z1542,(R (R (R Z2697 u100 100) u115 115) u124 124),(R Z4121 u124 124)⟩,⟨(R u76 Z815 76),(R u36 Z1819 36),(R (R Z3237 u59 59) u191 191),(R u76 Z815 76)⟩,⟨(R u21 Z1050 21),(R Z2059 u100 100),Z3746,(R u21 Z1050 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2434 u79 79) u107 107) u127 127),(R Z4031 u124 124)⟩,⟨(R u76 Z600 76),(R Z1575 u27 27),(R u120 Z2794 120),Z4139⟩,⟨Z896,(R u101 Z1894 101),Z3415,Z896⟩,⟨(R u21 Z1083 21),(R Z2169 u122 122),Z3854,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),Z2336,Z3942⟩,⟨Z403,Z1501,(R (R Z2563 u58 58) u178 178),Z4071⟩,⟨(R Z697 u142 142),(R (R Z1658 u92 92) u128 128),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4167 u127 127)⟩,⟨Z942,Z1958,Z3519,Z942⟩⟩,⟨⟨(R u65 Z64 65),Z1196,Z2358,Z3984⟩,⟨Z476,Z1524,(R (R Z2619 u59 59) u179 179),Z4093⟩,⟨Z777,Z1737,(R (R (R Z3184 u58 58) u64 64) u190 190),Z777⟩,⟨(R (R Z1015 u28 28) u148 148),Z2020,Z3641,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1228 120),Z2388,(R Z4016 u127 127)⟩,⟨(R u76 Z500 76),Z1546,(R u37 (R u21 Z2719 21) 37),(R Z4125 u107 107)⟩,⟨(R u76 Z820 76),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3321,(R u76 Z820 76)⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3765,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2457 u44 44) u176 176),Z4036⟩,⟨(R (R u76 Z615 76) u92 92),Z1608,(R Z2827 u56 56),Z4143⟩,⟨Z901,(R u101 Z1901 101),Z3445,Z901⟩,⟨(R u85 Z1105 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3872,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1158 85),Z2342,Z3948⟩,⟨(R u1 Z408 1),Z1510,Z2586,(R Z4076 u124 124)⟩,⟨Z723,(R u37 (R u1 Z1677 1) 37),(R u57 Z3117 57),Z723⟩,⟨(R Z962 u27 27),(R u37 Z1969 37),Z3545,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z69 65),Z1213,Z2367,Z3996⟩,⟨(R Z480 u12 12),Z1532,Z2651,(R Z4101 u127 127)⟩,⟨(R u15 Z786 15),(R Z1761 u100 100),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u15 Z786 15)⟩,⟨(R Z1036 u92 92),(R u36 Z2029 36),Z3666,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1256 u27 27),(R u15 Z2392 15),Z4021⟩,⟨Z512,Z1553,Z2753,(R (R Z4130 u107 107) u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1876 37),Z3327,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1069 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3810,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1449 21),(R Z2482 u128 128),Z4041⟩,⟨(R u15 Z621 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2904 120),(R Z4148 u115 115)⟩,⟨Z920,(R u37 Z1907 37),Z3488,Z920⟩,⟨(R u85 Z1110 85),(R u37 Z2278 37),Z3901,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),Z2346,Z3953⟩,⟨(R Z429 u137 137),Z1514,(R (R Z2591 u113 113) u122 122),(R Z4083 u107 107)⟩,⟨(R u15 Z730 15),Z1712,Z3158,(R u15 Z730 15)⟩,⟨Z989,(R u37 Z1974 37),Z3560,Z989⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),Z2373,Z4002⟩,⟨(R u76 Z488 76),Z1538,(R u36 Z2661 36),Z4116⟩,⟨Z793,(R u36 Z1775 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z793⟩,⟨(R Z1040 u92 92),(R u120 Z2047 120),Z3690,(R Z1040 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),Z1296,Z2399,Z4026⟩,⟨(R u91 (R u76 Z546 76) 91),Z1562,(R Z2777 u56 56),(R Z4134 u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z3385,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1077 21),(R (R Z2164 u105 105) u122 122),Z3821,(R u21 Z1077 21)⟩⟩,⟨⟨Z353,(R u21 Z1462 21),(R Z2486 u128 128),Z4045⟩,⟨(R (R Z670 u69 69) u79 79),Z1634,(R (R u120 Z2909 120) u128 128),(R (R Z4153 u115 115) u127 127)⟩,⟨Z924,(R u37 Z1913 37),Z3495,Z924⟩,⟨Z1129,(R u37 Z2296 37),(R Z3908 u107 107),Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
