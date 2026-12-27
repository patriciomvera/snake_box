import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2670142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (lf 1368103) (lf 110514274869385) (lf 16980484325)) (node (lf 92919001325703) (lf 1433647) (lf 123709085573321) (lf 68727664771132)) (node (lf 10182981044251920580612) (lf 3355754518) (lf 14967087323) (lf 3211591)) (node (lf 990879889287708812) (lf 1597507) (lf 1153045214564941984) (lf 125354526933016))) (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 12175328519692063703106) (lf 1076488969238724782)) (node (lf 11611021453) (lf 35737416622121) (lf 5704933395) (lf 141304224555201)) (node (lf 14295670933) (lf 12685107355) (lf 68725718556749) (lf 3178845)) (node (lf 6509830169) (lf 55531042021381) (lf 59380406452260) (lf 15033720928))) (node (node (node (lf 1543577607) (lf 15772336214) (lf 1543577607) (lf 1543577607)) (lf 8560118005452542083208) (lf 7315628109) (lf 1007667)) (node (lf 44533509398537) (lf 12953460905) (lf 46734747664404) (lf 3178773)) (node (lf 712727) (lf 106115557187765) (lf 139103053717709) (lf 3260783)) (node (lf 123708011454617) (lf 8412670170696942895236) (lf 9076870068535266394310) (lf 126455112319016))) (node (node (lf 1122313) (lf 1925307) (lf 14966989007) (lf 16577781975)) (node (lf 10403094675) (lf 29140480991253) (lf 122609976631495) (lf 3244331)) (node (lf 88520954929289) (lf 12819316910) (lf 123710025195735) (lf 117657408552976)) (node (lf 55528894341157) (lf 118210990497927) (lf 1049465172316979368) (lf 12885450816)))) (node (node (node (node (lf 548883) (lf 15302418532) (lf 548883) (lf 548883)) (lf 6912548903) (lf 114912455598217) (lf 16980484269)) (node (lf 110510650499205) (lf 7449468967) (lf 123709085556937) (lf 1153060609606910172)) (node (lf 117108257235091) (lf 106115288703129) (lf 16846151899) (lf 3162443)) (node (lf 2214813719) (lf 811075) (lf 1859683) (lf 138548666662936))) (node (node (node (lf 2483200005) (lf 138551887888456) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 1925325) (lf 15906709713)) (node (lf 1171471) (lf 35737416572945) (lf 14430150867) (lf 3187075)) (node (lf 1677910035) (lf 16845856923) (lf 123709890978005) (lf 3195235)) (node (lf 35736342700049) (lf 117111747322053) (lf 1044961022799544484) (lf 1335403))) (node (node (node (lf 2617434119) (lf 15033262176) (lf 2617434119) (lf 2617434119)) (lf 876589) (lf 15906513101) (lf 67076786634802)) (node (lf 7674566190327676371080) (lf 1466419) (lf 120960574963908) (lf 3293467)) (node (lf 117657945956498) (lf 139100906021045) (lf 1826911) (lf 3252619)) (node (lf 417827) (lf 56630151028807) (lf 9076870068535266164902) (lf 105565196386356))) (node (node (lf 40134925950983) (lf 4094042157) (lf 13893165199) (lf 8389615675)) (node (lf 12013756563) (lf 29140413874196) (lf 999917328870719638) (lf 3211569)) (node (lf 828750302635278484) (lf 4362567712) (lf 53332690051153) (lf 15771762704)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 876643) (lf 117660629778496)))) (node (node (node (node (lf 1335429) (lf 1925187) (lf 1335429) (lf 1335429)) (lf 6912532487) (lf 1044945627757707400) (lf 1957999)) (node (lf 92919001391241) (lf 16040468655) (lf 15101206729) (lf 1153060608667254972)) (node (lf 10268876933) (lf 105565532881048) (lf 9224371956933029675162) (lf 3293515)) (node (lf 6375530511) (lf 1859779) (lf 1876069) (lf 548899))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 26391030824968) (lf 1925339) (lf 1153052362330144976)) (node (lf 96216999387271) (lf 11879702697) (lf 14430134419) (lf 3260675)) (node (lf 204823) (lf 68723570860085) (lf 14832853205) (lf 3178861)) (node (lf 10805780625) (lf 125907571875973) (lf 61029808365639) (lf 105564391079976))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 1695823) (lf 2023603)) (node (lf 7674638256168252833928) (lf 483379) (lf 120960574849172) (lf 3227941)) (node (lf 18143619768341) (lf 139101174472885) (lf 6510338135) (lf 10939924496)) (node (lf 1466531) (lf 56629748359175) (lf 128108608659625) (lf 116560312827956))) (node (node (lf 40134925950981) (lf 7315365933) (lf 1712209) (lf 16980598971)) (node (lf 29138736029715) (lf 846777897163571364) (lf 9076798001593970114710) (lf 3195197)) (node (lf 1269787) (lf 141300197728433) (lf 53332622934048) (lf 98966247473176)) (node (lf 99517145063557) (lf 44535120453701) (lf 1925347) (lf 12885778496)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 630851) (lf 13503516619794991923246)) (node (lf 6198790635083801870468) (lf 12819226767) (lf 8265082710607389065360) (lf 901214)) (node (lf 117108257235077) (lf 4094124083) (lf 68725718605909) (lf 3244369)) (node (lf 51679194169358) (lf 55531042054213) (lf 59380406698052) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 128105521225897) (lf 6241787981) (lf 1153052362061512880)) (node (lf 1187857) (lf 11879686313) (lf 51132995624981) (lf 3178761)) (node (lf 5838675991) (lf 68723570810925) (lf 15101305045) (lf 3342701)) (node (lf 15100813457) (lf 125908377182341) (lf 60480052543526) (lf 116559507521576))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 6375989319) (lf 1859795)) (node (lf 1812127763) (lf 837768498751226002) (lf 51682885648406) (lf 3309863)) (node (lf 17593863946260) (lf 12685058221) (lf 778331) (lf 9664225296)) (node (lf 55528357437477) (lf 118211393167559) (lf 15638241481) (lf 126455917625396))) (node (node (lf 40134926082057) (lf 12684992677) (lf 53331750395921) (lf 68727732019293)) (node (lf 46730922074117) (lf 846777897163456660) (lf 8255152219) (lf 3178821)) (node (lf 10805797013) (lf 9445602264933595545760) (lf 123710025212065) (lf 109961363914776)) (node (lf 125906229436549) (lf 40136872591368) (lf 68726792429613) (lf 13423370312))))) (node (node (node (node (node (lf 548869) (lf 15033172035) (lf 548869) (lf 548869)) (lf 3154452519) (lf 128107132035271) (lf 15906676941)) (node (lf 110511187370119) (lf 3288719399) (lf 14027448521) (lf 563017030879117372)) (node (lf 10182981059645083369476) (lf 311318) (lf 16846135515) (lf 3227975)) (node (lf 990895282853200020) (lf 565315) (lf 9445746397716005126304) (lf 126454038577176))) (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 1695949) (lf 17248936173)) (node (lf 13758505101) (lf 35737416622097) (lf 6107619411) (lf 17248821441)) (node (lf 117110136283269) (lf 16845873339) (lf 12839366271999406669900) (lf 3277149)) (node (lf 4362346513) (lf 97926090784102505085681668) (lf 128108474179749) (lf 15301640227))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 7315496973) (lf 811091)) (node (lf 44533509529617) (lf 11879653521) (lf 414377900465750036) (lf 3227925)) (node (lf 118207768879251) (lf 12953559227) (lf 14832804045) (lf 3285391)) (node (lf 123708011454609) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 11275165736))) (node (node (lf 13745036271623) (lf 1053944579064430754) (lf 16040730831) (lf 2056315)) (node (lf 12013707411) (lf 33538661720085) (lf 122609976533143) (lf 3309867)) (node (lf 101715631349911) (lf 1581121) (lf 123710025162959) (lf 123154966773776)) (node (lf 55528357404677) (lf 127007083520135) (lf 1925227) (lf 13087801408)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 1044949476249747652) (lf 139104127590605)) (node (lf 92919001325701) (lf 11879702695) (lf 14027432137) (lf 1153060609606910140)) (node (lf 12147925139) (lf 101716973658265) (lf 14967070875) (lf 3195211)) (node (lf 6375612443) (lf 1614019) (lf 6913040483) (lf 11275624488))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 26391030841380) (lf 1695939) (lf 17248886993)) (node (lf 1140973575) (lf 11215841098488869093392) (lf 14698586323) (lf 3195139)) (node (lf 1677910035) (lf 1548349) (lf 139103322218715) (lf 3228003)) (node (lf 53328528744465) (lf 125907840344261) (lf 1062975421309026468) (lf 1925283))) (node (node (node (lf 4764917767) (lf 15772418144) (lf 4764917767) (lf 4764917767)) (lf 385059) (lf 14832738501) (lf 2056439)) (node (lf 7674638247921714299016) (lf 434227) (lf 120960574963860) (lf 3326235)) (node (lf 117657945956486) (lf 16980091067) (lf 6510338139) (lf 3187075)) (node (lf 811043) (lf 43435608825863) (lf 9076870067985174806694) (lf 12080144436))) (node (node (lf 13745036271621) (lf 7315267629) (lf 16040845519) (lf 1007707)) (node (lf 14161240211) (lf 32988905898004) (lf 1108007568553951382) (lf 3244337)) (node (lf 828746454143238280) (lf 4362469408) (lf 53332690051105) (lf 138548129792016)) (node (lf 88255274414894044026257412) (lf 7896134315035445444742) (lf 1007723) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 1597547) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 1044949476249747592) (lf 7449927759)) (node (lf 110511187435657) (lf 12819226791) (lf 123709085524113) (lf 8188182622)) (node (lf 12147957909) (lf 101716906541208) (lf 1810525) (lf 3342667)) (node (lf 17593931055118) (lf 1613893) (lf 59930162520101) (lf 1335363))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 1053962173398220994) (lf 1153052362330144944)) (node (lf 113811198713999) (lf 12953460911) (lf 14698569875) (lf 3293443)) (node (lf 5838675991) (lf 35738221977645) (lf 16980353243) (lf 3195245)) (node (lf 12953329817) (lf 125908377247941) (lf 61029808365607) (lf 11274838056))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 5436465223) (lf 2056419)) (node (lf 1543675923) (lf 417811) (lf 1761367) (lf 3309861)) (node (lf 13745439023113) (lf 12953559213) (lf 6510338127) (lf 92368640737296)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 15638257865) (lf 117659824472116))) (node (node (lf 22541666230281) (lf 11879686309) (lf 53331750412361) (lf 16846119099)) (node (lf 46730922074131) (lf 846777897163571348) (lf 1794139) (lf 3309885)) (node (lf 1270064576834265106) (lf 141300197695665) (lf 53332622835744) (lf 105563317338136)) (node (lf 125906229469349) (lf 44535120437257) (lf 2056427) (lf 15772155968)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 647235) (lf 16040911055)) (node (lf 7379454313395251101828) (lf 16040583343) (lf 1728595) (lf 8188182622)) (node (lf 117110136316053) (lf 8254890043) (lf 53332555767885) (lf 3293521)) (node (lf 1318945) (lf 46734143692805) (lf 59380406698020) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 6789194545579406164104) (lf 7315529805) (lf 1153051262549885104)) (node (lf 26939175854089) (lf 12953460909) (lf 51132995510293) (lf 3211529)) (node (lf 188435) (lf 11658630518499585720364) (lf 139103322218701) (lf 3162479)) (node (lf 15101075617) (lf 8412670172896167502018) (lf 56631426072614) (lf 117659019165736))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 7449731143) (lf 1859763)) (node (lf 3422740499) (lf 1482805) (lf 47834259308566) (lf 3326247)) (node (lf 13745371906056) (lf 139100905971885) (lf 6376054863) (lf 13087408144)) (node (lf 29139809902597) (lf 127007486189767) (lf 15638241449) (lf 12080472116))) (node (node (lf 79790579942186610048679940) (lf 11611185293) (lf 53331750363153) (lf 68726792364093)) (node (lf 46732801155093) (lf 3422871575) (lf 6376087635) (lf 3227973)) (node (lf 10805797005) (lf 9445602264933595480224) (lf 141302345490593) (lf 116558433779736)) (node (lf 6641602578041397330052) (lf 43985364631560) (lf 13429788191944845590604) (lf 14227767363))))) (node (node (node (node (node (lf 155655) (lf 15033983072) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 114912455614601) (lf 15906676909)) (node (lf 110512261111943) (lf 3288719375) (lf 15101206735) (lf 68726725247036)) (node (lf 10268876947) (lf 3355754518) (lf 14832853147) (lf 3293511)) (node (lf 990895282450497676) (lf 581699) (lf 1153045214564843680) (lf 10201423896))) (node (node (node (lf 2483101701) (lf 13422649416) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 1679555) (lf 16040960209)) (node (lf 13758472325) (lf 35737416605737) (lf 5839151123) (lf 141304157438144)) (node (lf 7822230218758660702340) (lf 12819325083) (lf 12839492374438441861196) (lf 3342685)) (node (lf 6509830161) (lf 97926681079912863791333380) (lf 1062977070778040516) (lf 15302156388))) (node (node (node (lf 4764803079) (lf 125359358771296) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 14027432133) (lf 811059)) (node (lf 2951623176328392572936) (lf 12953460881) (lf 50583239688212) (lf 3277077)) (node (lf 118207768879239) (lf 139101174472891) (lf 16980353237) (lf 3309935)) (node (lf 303139) (lf 1630279) (lf 8781695141208057757862) (lf 15771959336))) (node (node (lf 22541666164743) (lf 1417261) (lf 14966972615) (lf 1024123)) (node (lf 10403111059) (lf 32988906012708) (lf 135804653068439) (lf 3326251)) (node (lf 6789122479188201341064) (lf 35738221944865) (lf 123160269373646) (lf 125353990062096)) (node (lf 55528894275589) (lf 127008023109831) (lf 893035) (lf 109964048269376)))) (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 3154436103) (lf 936859236700815496) (lf 139104127590573)) (node (lf 110511187370117) (lf 12819243183) (lf 15101206733) (lf 1153060609606779068)) (node (lf 14295408787) (lf 106115288604825) (lf 14698569883) (lf 3244363)) (node (lf 6375612439) (lf 1630403) (lf 106993846205060452603936802) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 22542538801160) (lf 1925327) (lf 17248886961)) (node (lf 5301739535) (lf 11215908654132681342992) (lf 14295916691) (lf 3227907)) (node (lf 47830433718291) (lf 35738222026805) (lf 15101305051) (lf 3309923)) (node (lf 53330676293657) (lf 125908377215173) (lf 1062977070777794724) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 15906480325) (lf 2023651)) (node (lf 7674638256168252850316) (lf 3959857203) (lf 117112082825364) (lf 3178789)) (node (lf 117657878806662) (lf 106115557138605) (lf 6510338139) (lf 3219847)) (node (lf 1351843) (lf 56630687899719) (lf 15638257893) (lf 13087703092))) (node (node (lf 22541666164741) (lf 4094009381) (lf 16040714383) (lf 1007675)) (node (lf 7748434236364146507923) (lf 103915996995749) (lf 1108003719927611542) (lf 3260721)) (node (lf 828750302635278472) (lf 35738154827808) (lf 53332555735073) (lf 10939990040)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 1941739) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 1925315) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 1044949476249731208) (lf 7449927727)) (node (lf 110512261177481) (lf 11745419407) (lf 14027399313) (lf 999534)) (node (lf 14295441557) (lf 105565532782744) (lf 53332555817045) (lf 3178833)) (node (lf 51679194202134) (lf 46734412161093) (lf 55531981545509) (lf 1597603))) (node (node (node (lf 11074117765) (lf 15772319828) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 1679437) (lf 1071986469257216176)) (node (lf 95667176464518) (lf 11879702673) (lf 1744981) (lf 3326211)) (node (lf 1677910023) (lf 68723839311925) (lf 123709890928845) (lf 3244397)) (node (lf 15100813465) (lf 117111747289221) (lf 61029808136231) (lf 13087604776))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 6376005711) (lf 2056403)) (node (lf 3422724115) (lf 12550840499) (lf 52232641372183) (lf 3326245)) (node (lf 18143619768329) (lf 139101174472877) (lf 6510338127) (lf 98965710602256)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 15638257833) (lf 123157382692916))) (node (node (lf 40133852274697) (lf 12685025453) (lf 53331750412305) (lf 1135045110511911098)) (node (lf 46732801122323) (lf 828761849185206420) (lf 6376104027) (lf 3326269)) (node (lf 14698111123) (lf 7121298999747529801888) (lf 53332488618016) (lf 10201096216)) (node (lf 125905424130181) (lf 43985364631620) (lf 1941613) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 783718705347707014) (lf 745551) (lf 16040911023)) (node (lf 1207006484530044932) (lf 16040452239) (lf 5839167571) (lf 17249050849)) (node (lf 12147925125) (lf 549472143847866394) (lf 68725987057749) (lf 3227987)) (node (lf 2214797329) (lf 55530236715013) (lf 55531914428452) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 6241755205) (lf 1007715)) (node (lf 44533509398543) (lf 11879686289) (lf 50583239802948) (lf 3260685)) (node (lf 5838659603) (lf 11658900736126696767532) (lf 15101305037) (lf 3211631)) (node (lf 106113677861009) (lf 7822338331541218279556) (lf 60480052314150) (lf 123156577386536))) (node (node (node (lf 13356032135) (lf 16912449643) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 7449862223) (lf 1728691)) (node (lf 5570224147) (lf 33538661834789) (lf 51682885550102) (lf 3162411)) (node (lf 17593863946248) (lf 16980091061) (lf 778327) (lf 109960827043856)) (node (lf 55528894308389) (lf 113812943986823) (lf 128108474212521) (lf 15772057652))) (node (node (lf 79791760605864921497911300) (lf 15906218149) (lf 12396576851988690042896) (lf 68727664902236)) (node (lf 46732801122309) (lf 409638) (lf 8255168603) (lf 3293509)) (node (lf 12684894363) (lf 9445602264933327044768) (lf 1153045214564942032) (lf 117657945423896)) (node (lf 8412490009117514285188) (lf 43985364615176) (lf 13429720636300764741676) (lf 14228676692))))) (node (node (node (node (node (lf 548871) (lf 15301640259) (lf 548871) (lf 548871)) (lf 2751782919) (lf 128106595147913) (lf 16980484301)) (node (lf 84122371432581) (lf 7449485359) (lf 123709085573265) (lf 141304224768189)) (node (lf 99516071190675) (lf 106115288703145) (lf 14967070931) (lf 3342663)) (node (lf 990895282853150860) (lf 680003) (lf 1153045214430625952) (lf 15771828248))) (node (node (node (lf 4630585349) (lf 15772221512) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 1794253) (lf 17248936169)) (node (lf 918828891648401540) (lf 35737416605713) (lf 102157552558725185994768402) (lf 3162371)) (node (lf 1237015) (lf 12550824091) (lf 12839492372788973043788) (lf 3318163)) (node (lf 6510092321) (lf 97926681115943859833552900) (lf 1062977070778040484) (lf 15436374118))) (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 385069) (lf 14832771277) (lf 679987)) (node (lf 2951695242168969052172) (lf 7084346957107568115856) (lf 121510330671253) (lf 3293461)) (node (lf 83573018345606) (lf 12685107381) (lf 16980353229) (lf 3342703)) (node (lf 319523) (lf 47834058006599) (lf 9076843046387410583718) (lf 138549740404776))) (node (node (lf 40133852209159) (lf 3288703013) (lf 16040714439) (lf 8389615707)) (node (lf 12013723795) (lf 32988906012692) (lf 1108007568553951430) (lf 3178801)) (node (lf 720660063086346376) (lf 4362567728) (lf 1843297) (lf 126453501706256)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 909419) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 876611) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 8560226109437932765320) (lf 9298226494919463764140)) (node (lf 110512261111941) (lf 11879702671) (lf 123709085556881) (lf 1139548160517701820)) (node (lf 117110136283283) (lf 105565532881064) (lf 16846119067) (lf 3260747)) (node (lf 6375563287) (lf 1728707) (lf 15504023779) (lf 12886237248))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 26391030841352) (lf 1794243) (lf 15638077617)) (node (lf 9961593105863934074886) (lf 106114751783081) (lf 14698602707) (lf 3252619)) (node (lf 1677910023) (lf 68723839311931) (lf 139103053766869) (lf 3342691)) (node (lf 53330676293649) (lf 117111478853765) (lf 1892455) (lf 98967321215016))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 876603) (lf 13758931085) (lf 2023635)) (node (lf 7674638256168252850312) (lf 3557187603) (lf 990909030104334484) (lf 3195173)) (node (lf 1253401) (lf 12953559221) (lf 6510338135) (lf 83572547584016)) (node (lf 1368227) (lf 47833655336967) (lf 128108608659657) (lf 109963242962996))) (node (node (lf 40133852209157) (lf 7315234853) (lf 8781650092566125265038) (lf 16980599003)) (node (lf 1220629) (lf 103916265447589) (lf 1108007568553853078) (lf 3178813)) (node (lf 828750302635262088) (lf 106115557105825) (lf 53332622934096) (lf 92369177608216)) (node (lf 125905692598437) (lf 1646665) (lf 1958123) (lf 126456722931776)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 647245) (lf 7449731119)) (node (lf 110512261243017) (lf 16040452263) (lf 15101206673) (lf 999518)) (node (lf 99516071190661) (lf 1531963) (lf 68725987057755) (lf 3211601)) (node (lf 51679194202126) (lf 55530505183301) (lf 59930162274341) (lf 13423108168))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 5436448837) (lf 1153052362329948336)) (node (lf 113261375774854) (lf 106114751766697) (lf 51132995625029) (lf 3350935)) (node (lf 47830433718279) (lf 68723839311917) (lf 139103322218709) (lf 3309933)) (node (lf 12953329809) (lf 125907840311429) (lf 60480052543558) (lf 109962437656616))) (node (node (node (lf 11208351879) (lf 15435915366) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 7449747535) (lf 2056371)) (node (lf 5570207763) (lf 12148170899) (lf 51682885648454) (lf 3211559)) (node (lf 18143619751945) (lf 16980123837) (lf 794719) (lf 105562780467216)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 128108608430249) (lf 125356405981236))) (node (node (lf 40134926016521) (lf 15906250925) (lf 53331750395977) (lf 2072701)) (node (lf 29138736029701) (lf 846776247694688404) (lf 6241869907) (lf 3350935)) (node (lf 119859250946194) (lf 9445602264933595545776) (lf 141302345490653) (lf 13087473688)) (node (lf 125906229502117) (lf 360328107062231048) (lf 68726792429645) (lf 13422362691)))) (node (node (node (node (lf 873787397950718084) (lf 123158724870216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583015338118) (lf 745539) (lf 16040714415)) (node (lf 9731940485) (lf 1450033) (lf 6107603027) (lf 17249050817)) (node (lf 14295408773) (lf 12819341499) (lf 68725987057741) (lf 3277139)) (node (lf 4362346521) (lf 55531042086981) (lf 486444291670442020) (lf 14362632278))) (node (node (node (lf 1105927) (lf 14362173526) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 7315497029) (lf 1007699)) (node (lf 44532435656713) (lf 106114751733905) (lf 50583239802900) (lf 3211535)) (node (lf 188423) (lf 11658900734477227950124) (lf 16980386013) (lf 3244399)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 131407277777095) (lf 125355600674856))) (node (node (node (lf 7305658333200028598407) (lf 16913358972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 14027448519) (lf 1126035161941164210)) (node (lf 10134659219) (lf 33538661834773) (lf 423386199232135190) (lf 3195179)) (node (lf 17593863929864) (lf 16980091053) (lf 778319) (lf 116557896908816)) (node (lf 55528088969221) (lf 127008023060679) (lf 15638012073) (lf 138550545711156))) (node (node (lf 84122371432583) (lf 15906349229) (lf 12396644407632502292496) (lf 68727664902204)) (node (lf 10182836929063844724740) (lf 409622) (lf 6376087579) (lf 3342661)) (node (lf 12684894357) (lf 9445602263833815416992) (lf 1013431976714698912) (lf 123155503644696)) (node (lf 8412526040113556504708) (lf 114912455614661) (lf 13429788191944845393964) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe2430c5450d1d 0x1a5a431c11d03e2 0x44c0fd48658cca 0x18fc25e48678222) (w 0x18fc34b48698cfa 0x29e22780a690d7 0x21b616580fb05cd 0x21be1a7830905e5)) (q (w 0x21c62dd86450601 0xbf2439c55710c9 0x7a412888758406 0x1aa435786cd0dc2) (w 0x21de00586a70d5a 0x21e6328865b0b85 0x132c300803b077d 0x12ac33786890992))) (q (q (w 0x61c190817690f7 0x190417f41818302 0x136243ec6970643 0x1954265487f8c8e) (w 0xbfa441c6891103 0x221e0a088858596 0x1362444c14109b5 0x222e24e81410aba)) (q (w 0x13a6274864f09dd 0x1332277c56307b2 0x1a6a446c123075e 0x18043eb469b8c7a) (w 0xc243d8488f8fbe 0x46c26548918616 0x1a6e34d85b69127 0x167244ac74d0e15)))) (q (q (q (w 0x18042d248978c86 0x226e1ef85c69133 0x1a4a44ec3df09d9 0x18fc349489f8cca) (w 0x1dbc18387729143 0xea426448a39122 0x229e3328694914b 0x7b40f9885304c5)) (q (w 0xf8427448a9839a 0xade15b82629157 0x1342456c2cb05d1 0xb041bf43a98752) (w 0x22c62488586915f 0x22ce28985f50d1d 0x1a2a45ac6010d21 0xc343d748b78cae))) (q (q (w 0x1c42448c8910f92 0x94421086e30e4e 0x22ee16b82f29173 0xf8400f48bd821e) (w 0x23061a8868c917f 0x1b9612886b70dc9 0x132a461c1b302d9 0x19142ce48c58952)) (q (w 0x23261ae868c918f 0x232e08981150fa1 0x104a466c5450995 0x98a467c411088a) (w 0x181c34848d184e6 0x1e2246ac54711a7 0x7043e448d78a3a 0xe3445f48d98faa))))) (q (q (q (q (w 0x20e40e087e8917f 0x6d40d987ea91b7 0x15ee2bd868c91bb 0x22aa46fc5f50d21) (w 0x6d40b348e18ac2 0x2396335869691c7 0x1a5a473c6010c61 0x19bc28848e98c82)) (q (w 0x23b629d857c91d7 0x942477c6470981 0xa4c1b046e38dc6 0x14fc46448f1863e) (w 0x23d6351863891e7 0x1194280844b0865 0x144247bc5850b0e 0x1a62259c4b302ea))) (q (q (w 0x21ac26c48f98c22 0x6cc089816e91f7 0x177c160824291fb 0x6cc1ab837e91ff) (w 0xea62a183a89203 0x1a02481c09302cd 0x18420a49058cca 0x199433f490788e2)) (q (w 0x1a5a485c5f51213 0xa2c1ba490d8a92 0x4440b7490f8526 0x244e1d685a89223) (w 0x135a339c6730cbd 0x69c2b849158a9e 0x108444a873c922f 0x8aa48cc619112b)))) (q (q (q (w 0x69c1b5491b83aa 0x247e03b874e923b 0x1b84490c7490d59 0x88410e49238016) (w 0x144c2674925839e 0x2c490870c924f 0xb2c17249218842 0x24ae31e859a9253)) (q (w 0xbf2496c64505f9 0x28c064492f8596 0xd2c1af82629263 0xd7e0ee859c8697) (w 0x1ad2499c5570d2d 0xb5c07646b58d6e 0x24d632185988d6f 0x73c10e4937897a))) (q (q (w 0x22ea49cc05d043b 0x198c34b48bb8216 0x24f62a488649277 0x168249fc6650cf9) (w 0xe643f2494183ba 0x1e41fd49438fda 0x251e0d6836a928b 0x2a4a4c3990979)) (q (w 0x12fa356c6af0d5a 0xdea357c2e90c8e 0x183a4a5c2930516 0x253631986390892) (w 0x15c24a7c39907f1 0x12bc33949518aae 0x254e03c83f88ce7 0x25563e783990fad)))))) (q (q (q (q (q (w 0x19f24abc12702b1 0x3bc2624959887e 0x248e491825092b7 0x9424aec5f50cf9) (w 0x18fc33e46e18dc2 0x18f42cc495f897e 0x1c36386842092c3 0x98a4b1c34104c5)) (q (w 0x1a021acc359068e 0x259e25e89658c7e 0xbda4b4c39907e9 0xbca4b5c8c90cae) (w 0x3ec174496d84f2 0x25c631f869492df 0xbf216cc0e905b1 0x27c0c3497391d2))) (q (q (w 0x1e403a875292eb 0x25e630685a692ef 0x12f24bdc1310605 0x1a9c005497d8a36) (w 0x4d40ae46a78d52 0x246e48d85a88d53 0x1a424bfc2010605 0xb2c18049818a8a)) (q (w 0x26161dc85a89307 0x5724c3c07902b9 0x3dc0af49898262 0x26360ee822c9317) (w 0xb9c4c7c6410d01 0x264e1dc84d09323 0x265617380ef099d 0x1a0a4cbc0791319)))) (q (q (q (w 0x26662fa86838cca 0x33a4cdc0870191 0x222c3f3499d8122 0x12a4275499f8fd2) (w 0xca4193865e9343 0x266e04f899a8653 0x258a4d1c09702dd 0xb0c4ce4963869a)) (q (w 0xd0c1a98262933b 0xd4e31f84c08687 0x26962d4844d0b4d 0x15fa4d3c39309a1) (w 0x12a426649a988be 0x26b60cd83689357 0x166a4d7c55d0d2d 0x8ba4d8c2e90c8a))) (q (q (w 0x157426e49b380f2 0xbc24dbc3cd136b 0x9dc345865704e6 0x26e6248840c84ef) (w 0x139a4ddc56309cd 0x13024dec4af0ac2 0x19f24dfc399112e 0x1cc3ae49c18c7a)) (q (w 0x217c4b1475d80f2 0x7f417849c386a2 0x22e24e2c25705aa 0x170a4e3c6130c2a) (w 0xc417a49c98b1e 0x21924e5c11702de 0x12242c349cd8aba 0x125c3b049cf8a76))))) (q (q (q (q (w 0xfc61f884bc93a3 0x274e24285630b09 0x2756246853d0b0d 0x275e2b0852d0b01) (w 0x5a24ecc08d1221 0x13424edc16d005e 0x44c17c49dd8a26 0x1a3432b82f293bf)) (q (w 0x12f4260851301de 0xbc01882f893c3 0x2796300868a93c7 0x23424f3c6a111e5) (w 0x14c2e348d1851a 0xbe416a88d093d3 0x1332468c37f05e6 0x196c17849eb8236))) (q (q (w 0x27be33085ca93db 0x161a4f8c4a913d5 0x124431c49f38892 0x1ad400549f58bb2) (w 0x27de2b084e88d6b 0x163c2e686610b8d 0x27ee03b83fc93f3 0xbd24fec58b0b71)) (q (w 0x162c2dd496d92da 0x2806331868e93ff 0xbd426683ad03f9 0x12442e984129407) (w 0x52c00a8148940b 0x52e29b84ca8293 0xd161aa834504c5 0x13321aac58f0b81)))) (q (q (q (w 0xf8c5024a078066 0xd3415d837e940b 0x282e32985aa9413 0x234432b85ed0d15) (w 0xde61a8837905e6 0x2346414839910a9 0x7f2506c2d70299 0x29a507c03504f6)) (q (w 0x73450740a7806e 0x19d62f98674941f 0xfb2310c5ef0c41 0xe341f543ed871a) (w 0xeee1c583ba87d7 0xef21e1c38b0785 0xe2c1df43bd8716 0xf061c583c0877f))) (q (q (w 0x183a10fc1cf043d 0x7340fe460f8bda 0x7ee0e681fa83fb 0xb620ffc1cd03fd) (w 0x44c43742d9864e 0x17ee2f285fa864f 0x17f22ffc5e50bfd 0x71c10945fd8bca)) (q (w 0x219e0e688668427 0xe9a253c387094d 0xe0c1d243a78706 0xf4e1c283d2874b) (w 0xf521ebc38507ad 0x7140f343d5870a 0xe8e1c183a283cf 0x163230cc5e70c31))))))) (q (q (q (q (q (q (w 0x7140f4458d8bd2 0x7ae0e281ea83d3 0x266a437c30911f9 0x4cc4db48fd8362) (w 0x26de0a083029337 0x23da13bc35b04ed 0x97c4e2435b8716 0x21ee217887a84bf)) (q (w 0x21da47bc5e7138d 0x1acc0054877838a 0x1aae355800a8d67 0x942005c6b10015) (w 0x1b7c12846b18dba 0x1b76384842084a3 0x108236fc70b0841 0x1c4421047098e1e))) (q (q (w 0x108638984208e17 0x129a387c71d094d 0x1cac2c644a78e3e 0x1c4e397858c8e23) (w 0x163238ec7290b19 0x1d2c39d458d8e5a 0x1ac63a586b08e3f 0x1b3a36ec74b0db9)) (q (w 0x1d3437846cf8e9a 0x1ca63a687328de3 0x942355c74d0d55 0x1d3436f42518e9a) (w 0x1c763a6871c8dbf 0x1b42361c7490d85 0x1d2437d46d18e92 0x1c0e3a487028df7)))) (q (q (q (w 0x1c42387c7490e1d 0x1d0c3a047118e92 0x1af63a186bc8e57 0x2a376c7430dd9) (w 0x1d0c384400b8e86 0x1b1e39386c68e13 0x1bf2364c7270d91 0x1c9c38246fd8e4e)) (q (w 0x1c6e393871a8e0b 0x1c2a359c7270d65 0x1bdc36a470b8e4e 0x1b2e37b86ca8dab) (w 0x1bd236dc6f70db5 0x205400f46f58dee 0x10ae215801e8def 0x7a1c7c38f003d))) (q (q (w 0x204c00f438b8716 0xe061c0801e8e4f 0x7a1c6c38d003d 0x109400f43918722) (w 0x10be217801e884b 0x7a396c7b5003d 0x1fe400f472f9012 0x1cee3fe801e8e67)) (q (w 0x7a3a0c7e3003d 0x200400f47439032 0x1d2e406801e8e93 0x7a3a6c777003d) (w 0x1f3400f4777900a 0x7e3ad801e8f6b 0x10ca00ec01d0865 0x4c219475b8f2a))))) (q (q (q (q (w 0x6600c84328027 0x1bda219c7ab0eb5 0x74416c46f78f56 0x1c9e3d4872685b3) (w 0xe421c0c7930701 0x72c389439183a6 0x16360e5858c8e27 0x1c4238ec1cb0e39)) (q (w 0x1e2c39647118396 0x1cbe3d2872e8e5b 0x1cea399c7970e65 0x1e3c3a0473b8f36) (w 0x1d0e3d687428e83 0x1d2a3a4c79f0e91 0x1db43a6474b8f4e 0x1d6e3d087768e9b))) (q (q (w 0x7a3bbc78d0f69 0x109c43d401f8ea2 0x1e5632282e88ea3 0xb923d2c1dd1361) (w 0x1f360ee87b5918e 0x248a3f1c0831409 0x76c167c2cf059a 0x10523fcc2eb05ce)) (q (w 0x1ff62ec84910762 0xb9a400c14105fd 0xb5c17a48058596 0x177c209480983e6) (w 0x1ab2409c491101b 0x136426e84a5079e 0x2066242857c902b 0xbfa43dc4ad0715)))) (q (q (q (w 0xe4c26749b18262 0x271e3088694938b 0x97c16a803905e1 0x27064e0859a84bf) (w 0x2816250849f1241 0x190c17c81d50b39 0x284626284bd01de 0x248a509c8ef05cd)) (q (w 0x7f2491c2050416 0xbc4179803904fa 0x2856348868d0cae 0x97e16a825f05e5) (w 0x283c118806101a1 0x1ab250bc22103aa 0x4c40ac4a198256 0x23962a588e49437))) (q (q (w 0x27f250ec65509d9 0x15342b84a1f8412 0x288609589208a9b 0x155c511c13110f9) (w 0x289e331868c944b 0x28a635886ef067d 0x28ae0e381c50455 0x172a516c5150841)) (q (w 0x54417f4a2f87be 0x3cc09a86b49463 0x28ce0af815d01f2 0x28d609580f302b1) (w 0x28cc03680650d69 0xb4c17f4a33946a 0x56251cc12b146f 0x3bc2604a3b8252)))))) (q (q (q (q (q (w 0x255e0cd8956947b 0x153251fc5150979 0x144c46f454d8a2a 0x290e32382fe9483) (w 0x4d4522c00b0d89 0x4842654a478206 0xe8a525c5451493 0x29362cc859b03be)) (q (w 0x13d436e87210a4d 0x13ac331890c949f 0x294e10485ba94a3 0xe0252ac5570d31) (w 0x21f252bc10f0246 0x296e2a48a59824e 0x229252ec4e709da 0x743a04a5f8a82))) (q (q (w 0xbf2530c0130032 0x5541164a638c82 0x71c0e481c50602 0x1e41cc83fc94cb) (w 0x27c04480d094cf 0x29a628984be8113 0x19b44994a6b8d1e 0x29be03286a894db)) (q (w 0x1e8a25bc4b70c91 0x29c60e281cb0b36 0x249a50cc1351431 0x14742ba492781de) (w 0x17ac33f885c94e7 0x1bbc19d4a758bca 0x29e607784ca94ef 0x19f253dc56b10c9)))) (q (q (q (w 0x12a45244a7d8bd6 0x29fe16886489493 0x132a540c6690d01 0xa1c34a4a838cba) (w 0xe1c1c184bc950b 0x2a261438698950f 0x8b2545c31505f1 0x2a36032815d0092)) (q (w 0x1ba2547c1a112a1 0x1ca615685ff0e52 0x17fa548c26b0876 0x8b2549c6dd0e62) (w 0x17945494a9580da 0x2a1254bc26b1527 0x1a4a54cc28314c6 0x18f42c58a9b8c32))) (q (q (w 0x2a7e35886e6953b 0xac2d04aa1855a 0x1c5636e87149547 0xf7c2734aa588fa) (w 0x9ac2ff4aa78cc2 0x2aae16882fc9553 0xac1d186b50dfd 0x89c1804aad8706)) (q (w 0xac0af4aaf82ba 0x2ace2f4859a9563 0x16ea55ac6190d29 0xa0c1814ab78c8a) (w 0x29f62f28a7c9573 0x2aee0e381c50459 0x24da342c2690d09 0x2a0255ec5f7073e))))) (q (q (q (q (w 0x29140814abf865e 0x2b060ea8a8a948b 0x27f2561c04b0b75 0x57a562c2870506) (w 0x166a563c06d01f2 0xe7c5024ac98b16 0x2b2e54384bf098a 0x1164566c45d0b6d)) (q (w 0x2ac60368ab0959f 0x57c0ae80d30d69 0x2b0a568c22903be 0xac2ce4ac38092) (w 0x1ab43754ad383be 0x1914548859a8dd7 0x5745578ab90452 0x2b5e21d8aa895ab))) (q (q (w 0x92e1258a9114e1 0x2a8a56cc58b0b31 0x2b4454a4aa383be 0x2a5639887390d4e) (w 0x2b6e21e84410b41 0x1ab439180f30a4d 0x1f82293c70d0e12 0x2b7e40b8add8d3e)) (q (w 0x2a2a394c26b0e51 0x4ac3554ae186ba 0x5743748ae3826a 0x99c11481df055a) (w 0x28845574ae5838a 0x168432285e91562 0x2b6c54b8a710b36 0x88c1814a21951a)))) (q (q (q (w 0x77c15686e915c6 0x18f434b4a7184ce 0x2b6c3948aaf8b36 0x2a640d58a6514e2) (w 0x1cfc22b86188e53 0x18f455886ad0d26 0x166c2d08a8d0256 0x92c5728ad51592)) (q (w 0x1662125ca991522 0x2a74526ca4d0976 0x2a5437f874715ae 0x1bfe21c822315a2) (w 0x4ac37f88e51441 0x5740af8abb026a 0x92c039847b08ea 0x155c394824b8ae6))) (q (q (w 0x1bfe5478adf1532 0x92a394c35112d5 0x68454785571512 0x16641a888de8497) (w 0xe2440b87e11443 0x144c37f824b0706 0x110454b424b951e 0x1b7c39e8ab48dff)) (q (w 0x166c564863d0bd2 0x1b9439c4a6595b6 0x1a4a538c5e51552 0x40a546c5eb0bce) (w 0xcac1b44a918a2a 0x57c0778a8b152b 0x8840a781d50452 0x1bfa54ec1ad06c6)))))))) (q (q (q (q (q (q (q (w 0x1a6237fcaaf11ca 0x2a7437f8aa988ae 0x2a3c2ab86ff8ae6 0x293254ec24b035a) (w 0x1a541fd86190b16 0x1cf437d866d0096 0x1b7c38688b90a4e 0x2abe3368696949b)) (q (w 0x10642cc8a6d14e1 0x2a743c883830712 0x92e12582a1054a 0x166254eca490fcd) (w 0x146c5224ab18882 0x2c3628a910842 0x57c09581350d6a 0xf7c2e04a9182ba))) (q (q (w 0x2b462c58ac29577 0x103a56ac4a9099d 0x11d454d4ae3892a 0x27415680c50ad2) (w 0x1b1438f86bd0dda 0x40c0238ad10d82 0x5740af80d3148a 0x99c11481df14f6)) (q (w 0x1994542851f0a3a 0x15cc22b8692808f 0x1794559409d8aa6 0x17e4134867e8207) (w 0x8b41048ab48d7b 0x1b9c39e82ad00e6 0x68404e86dd0dbe 0x147c16d80470206)))) (q (q (q (w 0x199435e8a850a2e 0x57c0698a46808f 0x40e11481df02ba 0x40c532867b06d1) (w 0xb6c02381ad013a 0x199454285170a3a 0x40e52487fa808f 0x167425481211389)) (q (w 0x72e0e281cb0f32 0x19e4156c5930c91 0x1bb64b0867e8d8b 0xe2a38fc0d31489) (w 0x19ec2d04799807a 0x29ee1978368948f 0x1af254dc47b07f9 0x11a35ec5f91256))) (q (q (w 0x92c28e81030396 0x8b2023ca8f0a26 0x292441741cb8412 0x92e28980470a3a) (w 0x4c42548a7902b1 0x12e4324492b8a26 0x8240af858d1567 0xda417e831b044e)) (q (w 0xa9415086e305a2 0x2b1c51a8a6f0d66 0x2324331809c956b 0x108455a87ed0d3e) (w 0x20bc28d85151466 0x201c3d188511256 0x92c0d088550a26 0xa41164047808e))))) (q (q (q (q (w 0x7400c872e8497 0x11c547492b8026 0x1a161358684808f 0x2ad60ef806d0461) (w 0x1c7a572c04706d5 0x8bc0ae815f0092 0x1eb44e14ae79456 0x113c1e149c386a2)) (q (w 0xf7c0c38089081e 0x6dc24a82c50ba6 0x231440d875f1062 0x291416983010412) (w 0x29bc16d815901de 0x1cc54e8131069e 0x40c573806100f2 0x40e55a8a2b05b6))) (q (q (w 0x1a7c3868a270139 0x2882513c829104a 0xe0c1c4881715be 0x144c02381029443) (w 0x3bc560410395ca 0x15ca54ec15f0462 0x1ab438685531552 0x28ac53787e10fe2)) (q (w 0x98c05887429553 0x217c3d682d505ae 0x2b060778a1a8163 0x34405080b105ee) (w 0xb140448a17019e 0xd3c3b581b7092a 0x5da044c07300c2 0x283c0fe8185001e)))) (q (q (q (w 0x1ca430486710cde 0x2b0434f86911192 0x1ab451380890442 0x28ac5638a3514de) (w 0x28844c4834f00f2 0x14545638a351552 0x2b94081851d0a36 0x133a044c513008e)) (q (w 0x222058c4a90242 0x7343cc40898342 0x1ca62a484e88207 0x1e66110814f1539) (w 0x1c62507c7f314c1 0x2b2c23e80f30d5a 0x285e543806500e6 0x1e64510c32b1209))) (q (q (w 0x2b1c55e8a7d142e 0x10ec49b4a2788aa 0x1bc419f4a61886e 0x9243f8871706da) (w 0x1cc50b847d049e 0xdb41ae87f48493 0xb6c12487990656 0x11545138a61158e)) (q (w 0x92651585750ae2 0x2542127c3c50e51 0x12450240898112 0x8bc54384bd0bca) (w 0x2984239893702ba 0x7140af80f907fa 0x71603c83990462 0x1662044c1a10111)))))) (q (q (q (q (q (w 0x1a52378c5e50bd2 0x71412447298cda 0x92600e838c838b 0x22402389470fd9) (w 0x10dc21d8868808f 0x29bc51a89208f33 0x17f2490cac70a9a 0x9c450bc70b0e6e)) (q (w 0x241433e8799144f 0x19942a6851d0aea 0x9c421d8a169457 0x15c4482867d0a96) (w 0x20bc52485130aea 0x2144332809d1456 0x1d1c30c4a2b900e 0x108428d895094fb))) (q (q (w 0x2924417854d1466 0x21443468663013a 0xd4434f88070f46 0x28ce28989508f47) (w 0x1e8e51588550f46 0x1e8a515c7030e19 0x11e04480470342 0x299c23984771241)) (q (w 0x167431e89328113 0xfe4025871f03be 0x22441584d10726 0x1e40ae815f01de) (w 0x1ffc3ce82db103a 0x226023883b107e 0x1c7e15082a50dc5 0x2743858a7b06d6)))) (q (q (q (w 0x1e8e332851f0a2e 0x77c0ae8a4d02bd 0xa8454b8a650452 0x4845704921854a) (w 0x2482526cadb03aa 0x1bfc2b484f50aa6 0x293437fc36b0f46 0x8840a787a31086)) (q (w 0x1fa441f87ff0f3a 0x1e8e023883b12a2 0x1ffc3ce851b0dfd 0x115455246ff907e) (w 0x15c42ba8a610552 0x20ac2a686ff038a 0x1ffc04483ef0f46 0x11c41d87e9107e))) (q (q (w 0x643a440899466 0x716420801d0026 0x1bfe0af8aa31521 0x120c05981b7019d) (w 0x1e4039881d0ec2 0x27415986ff00c2 0x19c433781c504c6 0x17d430386090cc6)) (q (w 0xb6c28986910d1a 0x1ffc3ce879f1082 0x1a7c1a8883b107e 0x224439884312a2) (w 0x280a023c1a1008e 0x223416b810f12da 0x2ce55788b88113 0x1a3a37fc49f0979))))) (q (q (q (q (w 0x1afc057479d8ce2 0x24861ce83f88f47 0x16ea3a2c7450c31 0x8242c58a1f08b6) (w 0x287e2548aa69407 0x293609383c509d1 0x104a532c4230ac9 0x2a5e2e98a9187be)) (q (w 0x132c266844b077d 0x1a2a54ec00f021e 0x11542b84aa38ce2 0x139c02d8146954f) (w 0x2b1c3564aa989d6 0x40a51aca6f146a 0x51c2764ac78032 0x154c2a5870a95c3))) (q (q (w 0x154c2a5870c95cb 0x28fe24f8a3e95cf 0x15d2574c35d12d5 0xacc131447988f2) (w 0x73417842bb8576 0x19642e34aeb83a2 0xfa427644f189e2 0x2844195896695db)) (q (w 0x2bc6162837e95df 0x922579c34f15d5 0x2952124c3d907c2 0x43c1c64af588ae) (w 0x2be62ab887c95ef 0x13a257dc4a91119 0x104257ec12707be 0x87257fc8cf0786)))) (q (q (q (w 0x2c062e385c1052e 0x102a581c35d05ed 0x102a582c4130066 0x43c2664b078786) (w 0x2c2e104822a9613 0x61a586c4b1071d 0x131c17b40a38146 0x2c3e03a8a9a898f)) (q (w 0xfd4588c4590ae5 0x2c5636a81e69627 0xdaa589c4731625 0x48417b42a38546) (w 0x2b16562836a962f 0x1662566c3c91599 0x1fea58cc3970bee 0xf142734b1b950e))) (q (q (w 0x2c7e22683be963b 0x15d2567cacf0ae5 0x2a7c1554aa7954e 0x2c8610782fc953f) (w 0x16da591c2110601 0x2b3c592c45708a6 0xe0c1fa87f6959f 0xa9c1b64b27870a)) (q (w 0x2cae2aa85729653 0x1a92596c26f03cd 0x3e42624b2f8ace 0xcd433f4b318742) (w 0x16fc23383ec9667 0x2cd607281768b7f 0xbca59bc3ad03f9 0x12042c24b398226))))))) (q (q (q (q (q (q (w 0x2cf608b816e9677 0x15ea59fc6a106f1 0x1a7434445798af2 0x2d0630086888af7) (w 0xfb2577c39915dd 0x17d42d64b4380a6 0x27a602889e8968b 0x16625a3c6030c75)) (q (w 0x20c1c74b498bea 0xf42d181fc9697 0x5a4027816e8b47 0x2cde1d78b36969b) (w 0xe9635386f90749 0x169a37cc96d03f9 0x1cb24b6c60503ee 0x169a5a7c1050222))) (q (q (w 0x12a42764b518b1e 0x4b409b86b496a7 0x20563868421102a 0x13225aac6d10e19) (w 0x14dc3484b578952 0x2d6e248863a96b3 0x131249ac9350981 0x1a141b64b5d8732)) (q (w 0x12442c24685866e 0x13d427d84be96bf 0x2d8e09c84da96c3 0xfdc5b2c0750eb1) (w 0xe0c1c28471092e 0x6e45b2815c87ef 0xcdc54f4b658336 0x5741b4822700ea)))) (q (q (q (w 0x1a8c3f0819f06d6 0x1e441fb8b650b06 0x1b8c364817287ef 0xdac05d82a70326) (w 0x6ec0ae87590fc2 0x2d963c8819b0372 0x2d9e1c3838516c5 0xe0c1c380fb0981)) (q (w 0x18042cf880696d3 0x25ac34881d50bea 0x167e1c483830d3e 0x26225b5c307115d) (w 0x1d640398b6d833a 0xfdc3fb4b6f858a 0x19242a489f505a2 0x25ec140829b0262))) (q (q (w 0x7f4131866510ca 0x20443c9827b006a 0x1a8c1c4880f070e 0xbfc16482f684f7) (w 0xdec192827b0262 0x60c5b587b316de 0x200c35181bb030e 0xd3c2cf88170a3a)) (q (w 0x2c6c260851301de 0x1f2c1c18387096a 0x199440b427b96d2 0x197a192c5810d42) (w 0x155c0ca437b8b1e 0x167e332864887ef 0x27d6264803b0995 0x40a5b7c51d150d))))) (q (q (q (q (w 0x2dc617c82f305ae 0x5625b9c3570d19 0xe141fc4b75835a 0x157426f4b778706) (w 0xe0226fc387070a 0x27d42658b7981c2 0x2df60da858096f7 0x2de25bfc9150ffd)) (q (w 0x2e062658b798232 0x143c1ab8adf0d19 0x2e0e40b83630a0a 0x2e161c483870b3d) (w 0x2dbc3fd4b878596 0x2dbc5c087fa9713 0x2e0e28685051706 0xe241c383250c91))) (q (q (w 0x14142858580864b 0x2e0c40186a30382 0x2e2e5b387fe9707 0x9ec3fd8a570995) (w 0x15f25c6c5050a1a 0x6ec1924b8f8922 0xebc26843258596 0xc943e54b91823e)) (q (w 0x1dd4282850b171a 0x2e1440b43259706 0x5c409883f6971b 0x1dd419288030342) (w 0x2a5434743259706 0x18042cc88069707 0xe241c18b938bea 0x69c5c98b82972b)))) (q (q (q (w 0x141428783890706 0x2a543464b93902e 0x2e5e282850f0d3a 0x22261c383851111) (w 0x2e662388493164d 0x200a5cdc1b90afd 0x2e5e40b8b93172e 0x68c3ac8b990afd)) (q (w 0x2e66282850b0336 0x1436282850d1701 0x2e7634e84970b05 0x2e4c4018b99172d) (w 0x2c9a5c9c3250fc2 0x1e8a5cbc4710922 0x64c19b82510176 0xda453d8ab902ba))) (q (q (w 0x203c3c8841b06d6 0x2ee098819f000e 0x142c0da8b970afd 0x5c405d47a38a0a) (w 0x1e8c5ccc7750177 0x1e8e19287e11726 0x1ffa5cfc1271109 0x14343ba4ba19112)) (q (w 0x200c5b787fb0176 0xc943f08b930f46 0x14361ed85c0864b 0xbe23d1c59d100d) (w 0x24525c9c30b03e6 0x33a48ac387070a 0x1d6404880cb02f6 0xa7c2b98471017a)))))) (q (q (q (q (q (w 0xdac0b881970152 0xc6c53f40bd834e 0x2bc35f82510197 0xa1405e87b30552) (w 0xda41b5819704d2 0x203c3c883870836 0x69c0b88389000e 0x1f8440180078aae)) (q (w 0xe241c380ca815f 0x32e2548b80817b 0x192c34e8b950d11 0xa16238857e82f7) (w 0x6d44328549164e 0x26a20bdc17b102e 0x2940c0431b8ac6 0x20441c08013014b))) (q (q (w 0x1afe03083f88303 0xc6c0c080e502ce 0x1fdc1c1838514ba 0x15fa0bdc1b502f6) (w 0x6042b189a9890a 0x28f40bd84b1036a 0x32c3fd8383070e 0x158c240857e8197)) (q (w 0xe04088818082f7 0x198455d418182f6 0x2e060d1836a94bb 0x1ecc3ac8ba38552) (w 0x3940b380970126 0x6d4065818101c2 0xe0c1c286be8197 0x2bc0658ba08303)))) (q (q (q (w 0x170a065c3250fc2 0x4c1c042338466 0x2e9624286bf803a 0x1fec5d3c513150d) (w 0x2e9c29c87fa9753 0x2be05780cb174f 0xbe40ea81f90f45 0xe241c18381069e)) (q (w 0xc9a065c30916f2 0x5a2065c0cb01d2 0x2eb60728bab8366 0x200a5d7c1810fed) (w 0x1d643fb85391536 0x5bc0308087011a 0xe0c5d683810366 0x2a6e0578ba916f2))) (q (q (w 0x6cc0b3808d175d 0x19842764bad8702 0x150440582491763 0x199449788170412) (w 0x12a43d988110f26 0xb2c1c48649001e 0x2ddc3fb83870f96 0xe0c1af4bb380c2)) (q (w 0x1dc5bb4bb58712 0x201c26683ad0fee 0x59c0de8759176a 0x12a43d987cb1766) (w 0x13341dc838101ca 0x2ea425480cb16f2 0x2ecc5da88069767 0xc945d480cb0f96))))) (q (q (q (q (w 0x2bc54d830d0f66 0x2a6e13e81fa8197 0x1a42065c0cb1741 0x2ece5ca8ba986ae) (w 0x5ba5dbc2c11201 0x23143ff4bb98366 0x5aa5bccb791112 0x2340b74bbb812e)) (q (w 0x3945d783810366 0xbfa072c16902de 0x198444e4baf824e 0xe241c28a52913b) (w 0x197c2588bac977b 0x2ef4405858f0cc2 0x198c5d788890ffe 0xb2c5da8649100e))) (q (q (w 0xc343e582d90f66 0xe241c380e50612 0x1fec51e80af0366 0x32c1c1838716f2) (w 0x32e2468ba4815f 0x3960f9830705f1 0x202a16cc07916ed 0xec45de85a90b9e)) (q (w 0x2de63d982d90fee 0x200c5bc8b63008d 0xb5c3d9838113ce 0xbdc18386570cb6) (w 0x1dd41c3838505f2 0x16724f3c351015e 0x7545bcc3890706 0xeb42664ba5900e)))) (q (q (q (w 0xf7c2e78b00975b 0x2ef4405858f0cc2 0x2d9c16c87ff0fee 0x279c5d280e50f66) (w 0x396057877506a2 0x198432f83290ce9 0xc945de880b0b1e 0x3ac0748b8b0f66)) (q (w 0x1dd40fc81f30702 0x201a075c0e5015e 0x3ac3d1432996f2 0x3ae1c4838303aa) (w 0x19d61ef84911609 0xd3c17b82c90b3d 0x3ac40b8389070e 0x13043fd40e581ca))) (q (q (w 0xe1c07280ef14ae 0x2c1458340e58706 0x2d6c248860701d7 0x12a42a28b7a93cf) (w 0x1ffc5b487fb160b 0x1f2c1658b8d16ce 0x396057877501ca 0xe1c3e582cb0b3d)) (q (w 0x2bc5cc459f8712 0x2c1e07287e1102e 0xca60ea81f30651 0xd7417982f7062a) (w 0x39405780e901c2 0xb2c4d840e1960e 0x3845bdc7cb01d3 0x2e2a070c0af0eea))))))))) (q (q (q (q (q (q (q (q (w 0xe0429b89f50952 0xbdc0f883149733 0xb540bb4ba585e6 0x1304077835d174a) (w 0xe0c1c38b690f96 0xc945cc87750ff6 0x2c1c07280af0eea 0x28a2070c0e10702)) (q (w 0xda454c80bd04d2 0x1e445b4832586d6 0x1f840d68677101e 0x2c143ff4b998eea) (w 0x295c5d24b05922a 0x2e6458287fa974b 0x39458380e11006 0x198c32440af815e))) (q (q (w 0x5da070c389070e 0x121c2c240e58ce2 0x13ac23284ec960b 0x2e660e08168960f) (w 0x2ed6265844b0999 0x1eca5dfc2c301a1 0x200a5e0c80b177a 0xaa41b54bc396de)) (q (w 0x2f1e104892e978b 0x2f2640586110b6d 0x1922065c8110195 0x67c1b54bcb8596) (w 0x2f3e1ef87fe979b 0x13425e8c1bb0b05 0x16c2754bd38a6a 0x14f42c0405b89ce)))) (q (q (q (w 0x2f5e1f384e897ab 0x1e8a5ecc471164d 0xb0c11f47a383e6 0x18042d34bdb80c2) (w 0x2f7e2a4857c97bb 0x2f863008607077d 0x142c230848d0031 0x5ba5f1c5810b0e)) (q (w 0x1d40ae4be5836a 0x2fa62a7886497cf 0x202a5f5c4a914bd 0x6841fb4bed8b76) (w 0x1dd4098877502e2 0x12a408a88cc87ef 0xe1c51e816697df 0xe1c5e54a3d8706))) (q (q (w 0x46c5d54bf18712 0x1f2c5c48bab8612 0x2b7440b866517e2 0x1ffc0a280070fc2) (w 0x1e057891507ee 0x205a56ec4830829 0x2fc43328b8997de 0x2eae0a28bab0f96)) (q (w 0x2dbc2898bb3102d 0x2eae5d587fb150e 0xf9c5da85050031 0x1f2c274811b1126) (w 0x19944328bf10a92 0x2e2425481451022 0x5a4040830e87cf 0x2bc1ae817d147a))))) (q (q (q (q (w 0xe1c1c184c101de 0x198c486805a8a0b 0x1a32486c68d0c96 0x514282890d0caa) (w 0x205c5438513015e 0x2eac1f387fb16de 0x1ffa003c007015e 0x11a003c007122a)) (q (w 0x2d5c3ff43e796ce 0x14162b8851316ce 0xfda486c4710add 0x540724007800e) (w 0x14fc1ab868d0a1e 0x1e4419240e58d42 0x1a744014325901e 0x192c32a805a87ef))) (q (q (w 0x24560be868c8a1f 0x143c1fb853f0b02 0x1c40188890ffe 0x67c0ca43f7815e) (w 0x1f841fb85490262 0x2bc0b8877501ca 0x2f8a072c0071006 0x27cc34841718d3a)) (q (w 0x6d429f8170832b 0x200c05780e51022 0x24f427440e5800e 0x5141fbc3e102e3) (w 0x2a1e08a87fa93e7 0x2ec3ba89f31741 0x27ce05780e5102e 0x49c0a284df0ffd)))) (q (q (q (w 0x59c51e8a8689bf 0x2a1e26f8181147b 0x15fa5c4c5390995 0x6d45434ba1891a) (w 0x27cc3fb80bb0eea 0x39440b80071006 0x137c51e40bb815e 0x167a0c0c1810382)) (q (w 0x6043fb808310de 0x2d9c1fb87fe8303 0x15fa1fbc1810eea 0x29245bd44df8912) (w 0xeac20649f38a72 0x9ec3fd4a3d8912 0x6043ba814913e6 0x205c05d87e107ee))) (q (q (w 0x2bc003880301ca 0x52649e857e815f 0x2bc0dd8bd9174e 0x39440b80bb0fc2) (w 0x60a003c0071006 0xda2057c1bb069e 0x39619580bb833e 0x144c07780af0f95)) (q (w 0xe1c58d84c116d2 0x1d62057c7fb0706 0x6e40c0c7e1178a 0x6121fbc19b0376) (w 0x6e43f080a7152a 0x4c40ac80ef0376 0x18142d4819b000e 0xfdc3d981f30b4e)))))) (q (q (q (q (q (w 0x205a053c1b50eea 0x161c2a4869d10ca 0x6406543f78afe 0x27ce5cb83f68197) (w 0x2d9e08d83ad09a1 0xfda053c0a713e5 0xfda5cbc491036a 0x2e5e5cb81b517b2)) (q (w 0x2ec15180bd16c9 0x1f840dc87590262 0x107c004880f015e 0x12d4004c19b000e) (w 0x2e5c3ba89f3015f 0x1fec56084ca817b 0x1dd44f9819b017a 0x29e0538659172e))) (q (q (w 0x1dd43ac81bf07ed 0x2c9c03c807708e2 0x2f0205ec7f716ee 0x29c20fc5cd0bb6) (w 0x7040df8180814f 0xfdc0c0c7b30336 0xb5c25880ec93e7 0x62560c143020e)) (q (w 0x98a470c4ef11c2 0xae415886b1062e 0xa240f386350d9a 0x16ec2fa826f0c22) (w 0x177c2ce85990b6e 0x2a5c4058bbd0f66 0x1e4c1c288890ffe 0xc40787911022)))) (q (q (q (w 0x124416d83890706 0x2a5e25684ca862f 0x1dd41c0800914ae 0xfdc04b80850013) (w 0x201c18b80330922 0x12a444e4b65814e 0x1fec09387ff1757 0x1dd4057815d16c6)) (q (w 0x1ecc5de89f31016 0xe1418b806116ca 0x66c0538807070e 0x2f3a057c49107ee) (w 0x604205877516c6 0x1ecc5de880b0ba6 0x6062488387070a 0x25c042808f0011))) (q (q (w 0x2bc0c085df082a 0x1dd2004c49107ee 0x1c6c23f8075036a 0x159c20c841b0da6) (w 0x2bc05e81e6815f 0xfe4137847107ee 0x1fdc2ce8599164e 0xe1405388070012)) (q (w 0xb6c1c483830006 0x6435f4009974e 0x2be3008aa2814f 0x2f624288110195) (w 0x2f5a053c811014d 0x6062b180cb828a 0x238218bc08d0ff9 0x20c0a283e1147a))))) (q (q (q (q (w 0x1afe09381668837 0x23aa38dc4ad1759 0x1840b347fd8ac2 0xfda475c12711c3) (w 0x2e5a4f9c48d0a7a 0x2da43ba8b1b0a26 0x28f600487fb0f96 0x1dd2551cbef0ee9)) (q (w 0x1ffa5b2c1b51362 0x14442a4856109ae 0xe1c1c28bf10cc6 0xfdc05e84ab000e) (w 0xb2c5b289f30a72 0x2651e80090f96 0x172205ec08d0819 0x16121fbc66107be))) (q (q (w 0x12bc02d49f38382 0x2d96258889c947b 0x23125cbc11302d1 0xd7445a4ba7822a) (w 0x144c28e88171767 0x2dbc0d68324979f 0x2da65b480091006 0x9ee5b4827b0fc1)) (q (w 0x2da613d85450ff5 0x22d43488b49100d 0xd5c1c4838316d2 0x21cc3f0881715be) (w 0x2e925b4c0091006 0xd8c0a782c9152a 0x2da413d87fb035a 0x205a5b7c0091006)))) (q (q (q (w 0x53c5d28b8506ba 0x1fec5b78b6906c6 0x1e4454f4b8584f6 0x2a544304791901e) (w 0x2da40d6827b0ff6 0x2e5432b80091006 0x203e5b78b85171a 0xb5c076812715f1)) (q (w 0x1c52b880f0702 0x1fec25480091006 0x2eb43fb40ed84f6 0xca43d983e705b2) (w 0x1fec25480091006 0xf84208432984f6 0x107c0fb87f7166e 0x1fec3d983e705b2))) (q (q (w 0x3b4004880304f6 0x3bc0af80610f46 0xe241c181d50652 0x244018b69035a) (w 0x1524287851083ef 0x15d42b980a70a26 0x233c20984710906 0x1c1f085df010a)) (q (w 0x29e25480091006 0x18ec31b85d51791 0x1ce42ff8677165e 0x9bc0f382c30daa) (w 0x16742fa84710eb2 0x201c2cc8b27161e 0xe241c18003070a 0xd8c00488030832))))))) (q (q (q (q (q (q (w 0x1fdc11082db16d2 0x80410c8bec8007 0x1843ac82c3047e 0xc20f8b77161e) (w 0xe0c1c280a70fee 0x6b413d87fb0712 0x3b4004880316d2 0x152402d400383ee)) (q (w 0xeb448985050c9a 0xf9c16c841f0fee 0x6b40fb80030f66 0x12a4004880316d2) (w 0x2e2c076827b0ff6 0x1514264400396f6 0x17641d6840a814f 0x2f02076c3d90906))) (q (q (w 0x10320fbc5df0ba6 0x514274808308c2 0x5140a1838084f7 0x15145c3881685b3) (w 0x1fdc54383808653 0x12a408d8bad0772 0x1dd44f880071582 0x245c3f043e78006)) (q (w 0x24401816f0612 0xe0220cc0030eea 0x106401983bf0106 0x2b044f88bb507ce) (w 0x15c43ff819b0952 0x1c1c3838509ae 0x1dd408d80091006 0x20c0b344198006)))) (q (q (q (w 0x107e16c83bf0702 0x2ddc3d982250605 0x5bc093830b0b3a 0x2bec01987f702ce) (w 0xe0c1f38807083e 0x27c40038ac10712 0x1dd408d84a9176a 0x6c43ba441f8006)) (q (w 0x22ac1c045058006 0x11ec3fb888d05b2 0x66c2ba85050eb2 0x1c2548ac1083e) (w 0xc3ba80091006 0xe145bf84190a92 0xb660048803070e 0xca628983290f96))) (q (q (w 0x144c19484bd0ff5 0x60a194c383070e 0x2dfa20cc1b30226 0x1d641c3850507ce) (w 0xe141c183f508f6 0xc3ba8b670fee 0xf9e00488030652 0x1fea20fc0091785)) (q (w 0xdb216cc41f05b2 0x2c9c5bb856d0452 0x8a600488030fee 0x12b41c083e30b81) (w 0x224c1d7864f0cb2 0x187411481f709a2 0x1f843d98bbd1016 0xbd41a783590616))))) (q (q (q (q (w 0x1b1433d82c905ee 0x16742cc81d505b2 0xe0c1c388110f26 0x1dd408d83290712) (w 0x1fec1f388070006 0x205c2cf8817083e 0xe241c1859883ef 0xc55142298bea)) (q (w 0xb6644487ff03ee 0xda426082e316f1 0xe1c16c87fb034e 0xb6600488030706) (w 0x2ea21f1c2670f21 0xca416c87e115be 0x8a611481f70cee 0x60c16cc19b0649))) (q (q (w 0x1dd4003835d0226 0x7dc33b83290006 0x2312192c2290f96 0x10643f043e78236) (w 0x1dd4003835d064a 0x1f2c0fb83290006 0x2b7a114c8070452 0xd745e7818305b2)) (q (w 0x1fec58d84c101de 0xe0c1c382db07ce 0x1dd40048803000e 0x1ffc33b83290006) (w 0xe0fb82291112 0xd9c141822307c5 0xb945c1892f035e 0x1a24336832b15be)))) (q (q (q (w 0xb2c5f880e10d1e 0x2440180030f96 0x8a430086770652 0xeb45ab400383ee) (w 0x262138a64800f 0x1692070c4af09d5 0x7de32c85a91536 0x1052114c4910afd)) (q (w 0x42438d42d98922 0xca6041816c864b 0x22d21f1c1b502d1 0x14042b244198d3a) (w 0x141604b8414883f 0xbd22cfc5370991 0x144c347464f8236 0x7cc08382f48e37))) (q (q (w 0x1dd604b816c8eb3 0xc023d1c33506d1 0x7439d47e190fe 0x1fee41a80190026) (w 0x202e08381170e75 0x13a427583e91619 0xb54178480f8cc2 0xabc15b487f83e6)) (q (w 0x171433083ea856f 0x13d421048898b86 0xf40fd488d8882 0x233e2d282791157) (w 0x1a4252bc12105e9 0x1e72532c3570d3e 0x1ad2543c2630696 0x259a54dc0f501fa)))))) (q (q (q (q (q (w 0x743a64a9f8a3a 0x2a8e3c380130032 0x1ff629584af0ff9 0x19fc01486b51119) (w 0x2b06172868105ce 0x2b7e01c802f0475 0x1a02167c2cf05cd 0x6942b94af98672)) (q (w 0xd5c3454afb88f6 0x229629a88a4961b 0x167258dc73d0c31 0x1840af4b278732) (w 0x2d9e099815a966f 0x2da624b81bf019d 0x13625b7c4371549 0x1cc0af48a19142))) (q (q (w 0x7240e382fc96ef 0x7263308b00838f 0x2aea5bcc65d05e9 0x10fc1fa4abb8b1e) (w 0x2dfe38484a696f7 0xdf25c1c44d0779 0x12b40444b858382 0x171422f88888113)) (q (w 0xc1c1a0887e970f 0xb042ea82428683 0x2e2e19588de90ff 0x1a325c6c0610459) (w 0x19542674b958a8a 0x269e07789a6974b 0x59a4c0c32b1301 0x11842c34bbd812e)))) (q (q (q (w 0x2f0e0d6836c9783 0x29025e4c08b02dd 0x50c5b24a418656 0x2f3e01e83bc96cb) (w 0x2f5e303848d0c75 0x16120cac53b0329 0x52a5ecc1bf092e 0xd5c46a4be38952)) (q (w 0x2fc62fa863097db 0x1c422c6c3890b19 0xe2438947118712 0xe261c4871c8e27) (w 0x2fb238ec11b1015 0x1794446480b8d3e 0x1d661858758911b 0x2223a8c52f0ea1))) (q (q (w 0x148455e40898036 0xa8e0d182a2957b 0x279a35ec2670d79 0x19342e449e78d3a) (w 0xb5c3ac45c58b8a 0x1d662568a9c8b93 0x1e62530c43914c1 0xec57f47998a42)) (q (w 0x7744564a9d8822 0x2a6c51684bc95ff 0x11dc2398069140a 0x71c07e83f507f2) (w 0x145428d8420945b 0x2fce2c5835e97db 0x71c19883391541 0x2ece29f8bb297eb))))) (q (q (q (q (w 0x2322563c01d158d 0x22062a281211102 0x1d763ae891f0ef1 0x1f344a48a411281) (w 0x29060f282e8923f 0x2fde10580650459 0x23221d2c1c70749 0x169a5fcc66f0a66)) (q (w 0x2fee30089e50ca6 0x2f3a5fec44d0d21 0x4b426d4bff8896 0x1e44375412d894a) (w 0xbf2375c1c70556 0x24b42dc47918632 0x126c4e2492d850e 0x24aa4e2c4d707ea))) (q (q (w 0xc2c59c492b90a6 0x5740698aac9673 0x161a600c1c702be 0x1a8c24885390376) (w 0x132c0918af69807 0x108428c84bc8247 0xe960e386b5074a 0x4f457bc2d30601)) (q (w 0x14844ac84bc980b 0x1a9c36080fe980f 0x99c0f54c09838e 0x50c08381689817) (w 0x46c37c864e981b 0x303e0e0816e8df3 0x23ea608c1b316d5 0xff2609c1410aba)))) (q (q (q (w 0x2054037815b0056 0x71c09c84dd078e 0x166413785fe902b 0x7a60ac6430b3a) (w 0x1da400c8013003a 0x2f065e08580982f 0x129a60cc53f0d1d 0xcdc34044a789f6)) (q (w 0x2ca60d48b289837 0x43e08788090eb1 0x2026027805309d1 0x307633083df1379) (w 0x57260fc3210d29 0x10e42b84c21833e 0x71c47b4c238ae6 0x1fe60e387f891ef))) (q (q (w 0x1a9a491c1c71245 0x71c00546a7838e 0x1aae0e386aa8017 0x1ad2502c1c71409) (w 0x71c35646b5838e 0x1ace0e386b28d5b 0x1b92371c1c70dc5 0x71c37046e5838e)) (q (w 0x1ac60e386b08dc3 0x2b2a128c1c704a1 0x71c0594acb838e 0x22e60e388b88167) (w 0x2a8238fc1c70e3d 0x71c5144aa1838e 0x28d60e38a349453 0x2912293c1c70a4d)))))))) (q (q (q (q (q (q (q (w 0x71c5564a45838e 0x29c60e38a70955b 0xb3a50cc1c71431 0x71c56042cf838e) (w 0x71e0e38a9a9583 0x1b6635986d90425 0x1b8a54dc5cf1575 0x1ab439f4abb8d66)) (q (w 0xa9c45c473f8c32 0x69c1b442a7954a 0x20ec0ee87ba954b 0x20a423d876a984b) (w 0x30a60e38420984f 0x612615c6210c69 0x3c01c803502ee 0x1f435386b8806b))) (q (q (w 0x4c00c875a80fb 0x10820c2c84b003a 0xb5c3a646b98d6a 0x16e2616c2f113c6) (w 0x24ba617c3010c8a 0x112c5fe4c31841e 0x30ce0ee82e897fb 0x59a61ac1c10b0d)) (q (w 0x148a61bc1451012 0x13a2291c6dd0e42 0x24ba390c80f07da 0x22e44538c398512) (w 0xce419885210a32 0x8641f485c69877 0x34c6044c3d8cc2 0x31061438618987f)))) (q (q (q (w 0x134235cc3950d71 0x1032621c3af0232 0x31161d784d1005e 0x311e174864506bd) (w 0x18c2624c53f0d21 0x312e2f685ef0922 0x10a42d28bcf0b4d 0xd82626c5f10bda)) (q (w 0x172a627c26104ba 0x1a4442f4c518402 0x314e2f685130a3a 0x1a2a62ac2c50ed1) (w 0x160262bc5ed0be6 0x16b44294c598a72 0x31760ee823098b7 0xbcc5b8865d13d5))) (q (q (w 0x8ca62fc11b169a 0x8ce2f885ef046e 0x31862e1805d0b81 0x133408182330b46) (w 0xbcc328865d05ae 0x17c42f7825905f2 0x17c42f78c608b47 0x2cf64f18b3c98c7)) (q (w 0x24aa632c20905f9 0x315c42f4c6783ba 0x31ae082816898d3 0x31b60b680df02dd) (w 0x25ea637c8f70d29 0xeb42d24c718412 0x23da639c5f10bda 0x31d634a88650ab2))))) (q (q (q (q (w 0xb1460b89fb104d 0xe4c2148431085a 0x18c423885f10b4a 0x15d263bc5ef0bda) (w 0xd3c5518c530356 0x10240c2883510de 0x11c463b8c4b18e6 0x16942d386311156)) (q (w 0x17c42f685ef04b2 0x10b41628c170f8a 0x572625c4290862 0x8241174c53833a) (w 0x1764413807718ef 0x305c3e2829f1896 0x10a4218842d058a 0x169c0ea8b0a9897))) (q (q (w 0x17b414f8c4b0c5a 0x15ba625c7c50be2 0x51437b4c798aae 0x214a63dcc6d02da) (w 0x144c4824c4b9896 0x31fe104830298fb 0x18463b4c81824e 0x320414f88c30f8a)) (q (w 0x2f1c3ee4c838f8a 0x16446418aa3008e 0x10a421684310f8a 0x1cc62a4c839896) (w 0x2bfc3ee4c858f8a 0x5bc63d80ef022e 0x18464287870382 0x212c63b8c4b0f8a)))) (q (q (q (w 0x7143e2829f1906 0x31ee214842d0862 0x1f1414f8c8518ed 0x8240ee822a9907) (w 0x320c3c383090fba 0x1f14625829f18f6 0x31ee19886e29897 0x26da641c651064d)) (q (w 0x1f1462589b78412 0x321608c8c0e9897 0x312a643c11b1345 0x70c2c34c4b8582) (w 0x322e60988409913 0x21642f88c8d94ba 0x1712647c5ef1896 0x4e43f04c91878a))) (q (q (w 0x80433088410a9e 0x17c42f785c50b82 0x1d415f87689927 0xafe4a283fb0f8a) (w 0x171464ac20112f5 0x2a8c2f78c4b10b2 0x325e214842d0862 0x17b415f84710c61)) (q (w 0x325c1e288270bde 0x10b42188aa3191e 0x11ec62a4c8f8852 0x24fc42f4c55904e) (w 0x210264bc5130a6e 0x126c254854909ae 0x20d464b84c90afa 0x8c41c983990b2e)))))) (q (q (q (q (q (w 0x1f14495807512a6 0xb1416085cd182e 0xa7c41382bf08e2 0x2a8c6478c4b10b2) (w 0x135e214842d0862 0xf1426b83df1915 0x172a26bcc4b10b2 0x17c42f78661192a)) (q (w 0x325e62588591916 0x70c0ae8075182d 0x10c421684290336 0x2a8c26b8c969933) (w 0x135e214842d0862 0xf7c4138c55057d 0x17bc33085cb078a 0xafe62588590be2))) (q (q (w 0x144c28f868910bd 0x209c62a856f102a 0x128c40885ed0bc6 0x17cc2a7813909b2) (w 0x1c0455a86aa8947 0x173c1ea87c51256 0x116c25183ef0bae 0x1f8445084a5009a)) (q (w 0x4e42a784d909ba 0x61464a82bf1082 0x2164408829f09ae 0x10b42188aa31896) (w 0x217a15fcc8f0852 0xec1de44a390c2 0x1f8631682be89af 0xbc42d38c670fb9)))) (q (q (q (w 0x8c410081d510f2 0xb043e28079045e 0x17c42f685ef053e 0x2a8c15f837306e2) (w 0x2164214842d0862 0x1f7215fc7e11896 0x318c10e437183ba 0x21e6646882686e7)) (q (w 0x17bc2f887e1057e 0x1a2215fcc4b10b2 0x315a3f0c5ed0be6 0x228642f825d1386) (w 0x209c495807718b9 0x10b421485d30b9a 0x169c4294ab58862 0x8c40ea81dd18c7))) (q (q (w 0x305c2f6829f00ee 0x17c416087c5058a 0x319e214842d0862 0x32362d388ab0b49) (w 0x323e2f885ed04b2 0x17bc2f88c6710f1 0xbfa43ccc4b10b2 0x2ad460b4c6781a6)) (q (w 0x10b4214829f058a 0x1f1462588590862 0x1bda43cc2c110f2 0x2cf255ac107022e) (w 0x704606838d069e 0x1f741848c8b0f56 0x313259ec2bf10f2 0xfd41cc88530b9a))))) (q (q (q (q (w 0x12d459e884b18aa 0x322c1ef8827078a 0x270a59ecc4b10b2 0x168c289832b120a) (w 0x2cf441a871d07ce 0x97443c87dd0612 0x312c42c8c8b057e 0x168c1f48c8a8b47)) (q (w 0x214a2d1cc4b10b2 0x44c3ee49c38732 0xbe259ec2bf10f2 0x75459e816506de) (w 0x16402887c50456 0x17041008235043a 0x1f741848c830b96 0x17c412e85ef10f2))) (q (q (w 0x312c42c82bf053e 0xcac17b42bf8b46 0xdcc2e1436f86ce 0x168e3308c8a86e7) (w 0x9742f885ef06e6 0xe4c1cc8c5a86e7 0x50426e48798bda 0x444082838c89bb)) (q (w 0x2f3259ec1b102ce 0x312e15f87f3053e 0x302206ac0d50d89 0x4f451b4c559022) (w 0x247c19a885e827b 0x4f462a8c5b8f9a 0x1a41cc849d0982 0x59a09ec07900e2)))) (q (q (q (w 0xb1c0d8849d8226 0x1f7412e82bf04b2 0x874115805903ba 0x210433085cb0402) (w 0x18403c8787027a 0x18b414f85f10bde 0x214c3f985d3104e 0x97415f83730b9a)) (q (w 0x3bc1b7413d8f8a 0x1f7450286510982 0x7742298a610b96 0x80410381d503be) (w 0x8bc11883f907fa 0x17c42f185ef027a 0x1f143f9829f1022 0x214c2e988270732))) (q (q (w 0x4f615f83730b9a 0x13046048c3f146d 0x1a403889531022 0xf143e2839907f2) (w 0x209c2e68853027a 0xbf21b7c3730ba6 0x191c321859d044a 0x316c1b74a378732)) (q (w 0x4f41e283f9146e 0x174c413862d0732 0xdcc2e688530fe6 0xd9a09ec7c5057e) (w 0xafc3f9836f853e 0x315629c8582946f 0x66c62a891d1095 0x217c432836b0a92))))))) (q (q (q (q (q (q (w 0x20d451b832b18ae 0xdcc316862f027a 0x4f615f87f3053e 0xdce15f81a70fe5) (w 0xdaa51bc5d50279 0xafc3f9829f06e6 0xdaa62ac84b06e7 0x22a42d34c5b853e)) (q (w 0x17b4130825d10a6 0x63418148a98be2 0xa7c100897306d6 0x2d8a641c2bf0fe6) (w 0x170a521c1391486 0x17c42f78c830b46 0x20d414289688b47 0xcd442f853f10c2))) (q (q (w 0xcac0cd85ed0be6 0xfa45218840850b 0x42c089838d0f0e 0xbe41e287ab10c6) (w 0x172c1e282850fba 0x31542f885ef0466 0x174c4138239046a 0xcac2e8885306d6)) (q (w 0xa7c09e85a306ce 0x217a119c2bf0fe6 0xbc43ee83351832 0xcac11982370ca2) (w 0x17cc2d1823906ce 0x315409e829f0bda 0x167a09ec2bf0fe6 0x12a44fa42338952)))) (q (q (q (w 0x152426e42358a6e 0xfa4420813d078a 0x8e626e8840846f 0x4f4142c54912e5) (w 0x17bc2f885c30402 0x8dc1f58a370cc2 0x28dc2e24237885a 0x8044b943eb8bde)) (q (w 0xfae09e854907d6 0xf1411b83df0471 0x4f609e854907d6 0x17cc19583350945) (w 0x50c37b42378bda 0xb8c2624239828a 0x128e01481e687d7 0x137613682710b35))) (q (q (w 0xdac16181a30ed1 0x168e15f87f3053e 0x25a60408c0d0ded 0x28de19683330dc9) (w 0x243262ac0930825 0x16d4453490d8a26 0x27c41b84c8387f2 0x21e42d6883510a6)) (q (w 0x8c41fc81d50726 0xa7c58543718bda 0x318a43cc13d10b2 0x21e40ea822513fe) (w 0xa7c2f885ed06e2 0xdc6413813d10b2 0x32041b883c502e1 0x4f442c8c4b0f0e))))) (q (q (q (q (w 0xdc44d7884086e3 0x18c434e885f0cca 0x212c2f785ed092e 0x97412c82bf058e) (w 0xbf21b8c5a30f8a 0x1c1a43cc209156e 0x116c4d7c3d30d6a 0x10401282d309aa)) (q (w 0x21e411583030d2a 0x8244328c7705fa 0x217c1b883ef0cca 0xb1c24b86310d3a) (w 0x97412c85ef0bda 0x21642d187c51096 0x204414f82bf027a 0xe645f942c786e6))) (q (q (w 0x199c28c867c86e3 0x168e104897286e7 0xb0c2c287c50a92 0x212c3b4862d0c5e) (w 0xdac48e819b0346 0x4f442c82c7053e 0x8c209ec2bf0fe6 0x2d0c0b342bf80f2)) (q (w 0x1b943a342c789da 0x18be347885e8c5b 0x20d23a3c53f0d11 0xd3c1bf4ab787ce) (w 0x2d0e07d8a129617 0x7f2625c11502d1 0x17cc3a34035806a 0xe4c4ee47478bda)))) (q (q (q (w 0x318e0ee82e493bb 0x315a645c3990981 0x145c40a4c5786ae 0x2284023854f0ade) (w 0xff41cb88110bc6 0x31a240ac85300f2 0x8c4101832b17ea 0x774165898d05ca)) (q (w 0x1e42f188150fba 0x1f1441384710fe6 0x212c2e688530baa 0x18dc21684990172) (w 0x4f431985d30852 0x2c2a40ac5ed0bde 0x1342450c13d1932 0x56c0778b0b8a72))) (q (q (w 0x214c53388350262 0x1e423883fd0726 0x17bc31b87c50f0e 0x209c40a813d0bda) (w 0x1e1c2e685d30baa 0x4f42f685ef0c66 0x2fd6439885e902b 0x315e3f9884b18ae)) (q (w 0x15242a784e91081 0x6ac0ae8573024e 0x12543e2876900e6 0x11c431985df0806) (w 0x4f42f685ef0c6e 0xc1c09888a08807 0x4f431b8491104e 0x16aa450c5ed0bde)))))) (q (q (q (q (q (w 0x1784104822d03aa 0x21642f888a10f8a 0x1d423883fd0726 0x209c31984970ed2) (w 0x17b42f786370922 0x129c34948a1827a 0x3c42da86490016 0x217c0ad83010cca)) (q (w 0xe7441a82330262 0xf44408858b0732 0xb2c1e688410726 0x176c5e387c48017) (w 0x22843ee800b10a6 0x11c431983fb07fa 0x125c3b4807510b2 0x17bc31b8491104e))) (q (q (w 0x205462b813d0bda 0x2bba005c7870fe6 0x2cb42cc48158a3a 0x1a7c5fa48a18b3a) (w 0xb92596c6a31096 0x2cb43f94bf5859a 0x2aae5558aa0965b 0x315e2a986130d25)) (q (w 0x2cba005cb2d0015 0x2c596c67706c6 0x1d40d48988965f 0x17bc31a84970ed2) (w 0x284a634c13d0bda 0x2aea64bc0fb0732 0x28e430a86bd8d7a 0x20442f188a706d6)))) (q (q (q (w 0x1bc0338c9994f6 0x326e0cf89899312 0x1bfa64ec6d303cd 0x327e1cc86ff8a32) (w 0x176c42c8c9b10a5 0x31a64258c690baa 0x1da415481a906d5 0x1ac43984c9b892e)) (q (w 0x9ac2fe8a851943 0x241433f836d0882 0x328e53d86650bc6 0x8b4491802b1905) (w 0xcdc3ee8a8b03aa 0x3bc651832b066a 0x29ec0ae815f01a6 0x2c1b188110bc6))) (q (q (w 0x16443c387c500f2 0xfbc2d785e1033e 0x212c3e28c9b0c6a 0x17bc09e87870016) (w 0x1acc38f45e18bda 0x262c1b680491517 0x20442f18335131a 0x1e40af815d01a6)) (q (w 0x12c1ce8a449907 0x20444a283fd14ce 0x26ca651c0d300f2 0x172c38282010e3e) (w 0x17bc269866107ae 0xf1442c85f10bc6 0x76415282308e0b 0x1a5c26a8840994b))))) (q (q (q (q (w 0x135602584530e0a 0x26ac42081371489 0xe4c1cc839d106a 0x320c65184d512a6) (w 0x5740af80d301de 0x214c332881114f6 0x326c31a88590b9a 0x1e42f685ef027a)) (q (w 0x1c1638a847e89ab 0x1f142f0819f09a9 0x1e1c597884b18d2 0x124435244d58016) (w 0x17b42f785df0c6a 0x209c33b8363027a 0x248c38f822e8bc3 0x2b4c40885e30d66))) (q (q (w 0x57c6528ad101a6 0x3262352c58b02ba 0x29ec352806500da 0x1a963c388590f8a) (w 0x1c560ef83a10b39 0x214c3c3819f0d49 0x124431a85d90ba6 0x209c2f08b2d1096)) (q (w 0x4f42f685ef09aa 0x125c3b444d58016 0x17860d681a91096 0x209c24884031095) (w 0x4f42f685ef0c6e 0x17bc64d86368807 0x1c32352c13d0bda 0x15cc28b851f08b2)))) (q (q (q (w 0x1ab4352884b0aea 0x57c02580d30056 0x251403c83fd02ba 0x11c440885e30806) (w 0x17b42f786370bc2 0x17844c44403827a 0x175442c85df104e 0x100c3e285db10a6)) (q (w 0x17bc09e86330c6e 0x1e1c00584d50bda 0x135611b83688807 0x11dc1fe843d0ae9) (w 0x144c072868e8d4b 0x17b42f985570ae2 0x212c3c3800b035a 0x1c7e201885f0d3a))) (q (q (w 0x1f1424b8bc50ed1 0x1c7c31b800b0bc2 0x1e1c09e85ed0bde 0x15d428987e09313) (w 0x11c42f089891096 0x17b42f7871f0c6e 0x217c3c3800b027a 0x2b4445445e18806)) (q (w 0x3ec07c87dd0a4e 0x20d428d88110bc6 0x5740af80ef118a 0x17c452e88590a26) (w 0x28ec356471f8bde 0x178c57387e18a4e 0x26262a984f51022 0x20d46398ad910a5)))))))))) (q (w 0x262428d843d0882 0x216438f806b00c6 0x154c2a7884114ba 0x15d42b9876909ea) (w 0x177c31a8471092a 0x17c42f685ef104e 0x63827a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1031445275377049801),(4,15034212557),(5,15771828288),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(26,564567156877839405092045127845),(35,8412530502476195242009),(45,1108007568553951367),(49,71030627460356062782423065),(62,178283314408939000453610389508),(68,7859218300092588294291),(78,67076719501344),(81,8117490733720645304465),(82,66498963782546636447826053),(83,139102516822212),(87,1153060608197230779),(88,990910129817288885),(89,262471701406026817888745537580),(93,4362567705),(94,7674750867053080682629),(101,999917328669024391),(106,309517956776590750106926620691),(112,1108007568822427798),(114,12684107801),(116,434201),(117,70126110207823587592184006),(118,1031442526463713481),(129,108312969494662),(135,7859213796492960931987),(145,66498779337645340180627590),(150,47833453633555),(158,1925297),(164,1013430876397371517),(165,1139534415078768788),(184,118210788769917),(189,8302025743298712903840),(192,1013428127551135879),(194,1008926177124515936),(202,9445872500153832145056),(226,981902380337037398),(227,15089819494550180372486),(228,70126220951342272520454278),(229,56627600588808),(243,10773132750418941878276),(244,10773348923201055662084),(245,10773348927599370608644),(251,70126147096801536703266948),(253,810742502202318980),(254,1026915284316102788),(255,1026919682631049348),(265,10847144907794660253702),(270,95668787273862),(271,126455515504774),(276,1013431976714641568),(281,1139534415213011140),(282,1139534415213011077),(283,1058463014783000629),(284,1058464120200945796),(292,579421832775745762476176982148),(293,184668476852469765),(295,118207567093831),(296,1769972931565568044),(303,8412562077158187901096),(315,9445872477612233072813),(317,64987400661665223802036359),(322,1826854),(337,4362461201),(339,144294679032498808326202026140991415001134),(342,4501496501875354517541),(347,8633945523490613698722),(349,1053948428160475298),(351,328789163828871193),(355,40878426356972696075192227474720342164),(359,2150098844208105591415719610859524),(364,1044958822098567304),(395,1031448023216103557),(397,8302025743298712887456),(400,1007638),(402,1031441426146336915),(403,106115020243097),(404,7416419867933875028103),(416,1031430430090764457),(417,1053948428361777314),(418,9335106449725394895010),(421,1139539361270186146),(425,67625669918740),(426,9076870068535266418886),(428,1053946228801650850),(429,77379886544987041975279776),(431,454917442998018089),(439,11878801468),(440,3800484189480675614761),(441,68726725238869),(444,633901771793477300343650123924),(445,9224480049372071608498),(448,80273342496835),(452,216060880781411),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(465,11953868503918762827780),(466,1393940871248812579427992966671942448186441732),(467,11953940565911115702276),(468,117111747322004),(477,1026937276964864197),(478,954875284611965060),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(489,12027664488512367419398),(490,12027736546106405347334),(491,12027736550504854511622),(497,1013411081497002132),(499,990910129817165977),(501,3394583752918373408805),(502,1035941177416278150),(504,3394583760616297144391),(507,8781695141207319584934),(513,15771828349),(524,1139536614907412668),(525,70730610069669692843434119),(527,123160269398222),(528,15053020595190753755202),(530,923326993851793540),(533,932334193106534532),(535,986377388634980484),(537,119860593524899),(572,436899746557460497),(590,815239503753166984),(593,10773132750418941878293),(595,14757823148216879308818),(601,1126021967399051411),(603,4501446957881608413234),(611,66801010733996155004666020),(618,1058463014782935072),(619,954875284611965077),(622,55531914371117),(623,8302034753246612496544),(628,122060220711062),(631,1013428127551529110),(632,609136625549340423124380074134),(642,8560226109437798326425),(646,74357719601440902302261449),(647,138003609215111),(657,262472305979671137239970709570),(659,168797668150216573936684183442075429158916),(678,53332421550112),(700,9335178524913900683425),(701,1139548160517742812),(710,222108194734179),(719,1139534415078768836),(721,6912983081),(735,1076488417469587590),(738,1071984270166769830),(740,1031423831812808851),(752,15771959448),(765,1639378441399468108),(766,1639370194458083372),(767,1639378441399271468),(775,1135037413527748780),(780,1648378493358686254),(784,131407076245678),(790,1652879341253935148),(791,9224435015574216999036),(807,7859141737249454194841),(825,9076816018191838306482),(826,8560329705424642711685),(833,68726725247036),(834,563000535318634528),(845,60480052510790),(850,436891499951816712),(851,1751936540138848260),(852,17593863831559),(853,1769950938648330244),(854,1787965337157812228),(855,414377898519330836),(856,1751958533056086060),(857,1823994134176776196),(858,1842008532686258180),(859,7748447747163028619411),(860,17614096571487847391846150224063021060),(862,20771337619641134942900394858547036164),(863,720660062952030231),(865,3252501),(866,37782953708079925550268453),(867,3318037),(868,3318043),(869,3350811),(871,3219749),(872,3252517),(874,3350821),(876,252559716987521837668862312452),(877,3350823),(878,14352044320389790793794),(879,14499618272979467206722),(880,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(885,1176501089039917271056484411686916),(886,563009333827764284),(888,7181475908),(890,3350845),(891,129202415255684),(892,564565040003244952883033219204),(893,3252549),(894,3318085),(895,68725584339012),(897,3252551),(898,262472305868950137102397882384),(900,14794766178158820032578),(901,14942340130748496445506),(902,14610298737421724516418),(903,14647120165776485146642),(904,218259904036963),(905,224307217989731),(906,454917444138770437),(909,1139548160517439581),(910,815235655193903188),(912,549710364806472495737670254724),(915,80273342496875),(916,901179),(917,3285359),(918,756685010740740136),(919,1026900988382969956),(921,900800198816596040),(925,954843394345042004),(927,274853519207743932435632537604),(928,864771401797632064),(929,1134987379439861884),(930,1819515279198765102),(931,140754468823265),(932,963850593599782998),(933,1035908187637710950),(934,684627416702812184),(936,1153060607526346952),(940,1026937826452086931),(941,1008886589873487968),(942,900803498021822473),(954,7416419872882147139734),(955,810728206269186100),(968,4094124070),(970,54429382639636),(972,68725181653069),(974,1139540462862303419),(977,68723839246368),(978,486444288650321940),(986,454900949786730532),(998,454900949786730537),(1008,4426866719576478910168776761304145682925404164),(1009,1040455222470844551),(1020,2150098844208105591415721020260358),(1021,981901280825409620),(1022,1139534415481462938),(1024,712754),(1026,4026966036),(1028,122060220211335),(1029,16980222145),(1030,936859236700594312),(1031,8523395679379461947524),(1033,1013420430365892744),(1034,55617265986633110162939977),(1036,1153045214564942031),(1072,1139548160517644476),(1073,846777897163497605),(1074,1024094),(1075,774711505958674581),(1076,563009333223923780),(1077,770131),(1078,46733271146521),(1079,106115020038280),(1080,56629546762262),(1081,1024097),(1082,3355828265),(1083,17614299348536116937945032780293390340),(1084,6912786473),(1085,7859263343234412232836),(1086,770070),(1087,8523265057948307865736),(1088,140754468642997),(1089,9445872506202152935572),(1090,434198),(1091,712757),(1092,589329584920792348176835461254),(1093,712789),(1094,15053034108739421585474),(1095,1067452076055625780),(1096,833250047998459944),(1097,990909030104211609),(1098,13540387581146570522690),(1099,55530907795492),(1100,1139538264443338948),(1101,74357498236005668642955430),(1102,1040449725517078678),(1103,8389509214),(1104,88255311515560969450618884),(1105,833265441161150488),(1106,1013427028241260745),(1107,1024110),(1108,1058473467928977508),(1109,887308094182588581),(1110,3557064724),(1111,9445602263833815359648),(1112,1153045214430568608),(1113,1139548157295566941),(1114,1153060608197492924),(1115,1153060608666992819),(1116,262470492037476332793191841836),(1117,103366442524819),(1118,959370087072440467),(1119,7933005284632488460420),(1120,9445872513898734166197),(1121,869295893421146248),(1122,120960709206164),(1123,55529901023268),(1124,1153060609606779061),(1125,84122639433780),(1126,139102516822164),(1127,584377824689863841435209760933),(1128,9298185943824139460677),(1129,1153060607593390268),(1130,140754468577468),(1131,9297843613625530097688),(1132,6641553030194527731764),(1133,7895931627206777421888),(1134,88520954478656),(1135,1153060607593250925),(1136,720660063086346249),(1137,1013394038865428616),(1138,794715),(1139,9445872507302470000848),(1140,770099),(1141,720660062951104521),(1142,9445872500154973159629),(1143,46733808001044),(1144,12819341479),(1145,1153060609606820021),(1146,8781695137908314874032),(1147,33551491928950896100589612),(1148,1957982),(1149,6308945942),(1150,936832844864536709),(1151,7416460413525734768776),(1152,9445872482560236716185),(1153,7416311777694326096017),(1154,8389361724),(1155,1044945627622547465),(1156,8389492796),(1157,15905824828),(1158,121510061416542),(1159,7121289990348647751840),(1160,828750302635163781),(1161,8560320698775009566884),(1162,9445872513898733904027),(1163,53332622934081),(1164,274854729019115366590001463342),(1165,70126147164355522254413862),(1166,6510092336),(1167,5192923286723219292046818753814569),(1168,454903699236519941),(1169,2150190453584585897409895756611588),(1170,95668719894569),(1171,959382182504931349),(1172,4026966052),(1173,1026940575633997924),(1174,56628137549862),(1175,434214),(1176,7674768860557446594696),(1177,999521),(1178,486444290798026772),(1179,486444291267928132),(1180,109413085282471),(1181,2056286),(1182,1826941),(1183,8389492828),(1184,486444289657053225),(1185,8412616123095850721344),(1186,360328107062009881),(1187,53330676416537),(1188,454914145604223049),(1189,9445602263833211363488),(1190,633901471222454571343560442028),(1191,454910296508121096),(1192,6510313504),(1193,328801260268757017),(1194,8412616116498780954676),(1195,88520819679252),(1196,563017029805252677),(1197,81919790981188),(1198,130300517498972),(1199,563009333223923732),(1200,67627213692996),(1201,8633945525140149616802),(1202,68725651431484),(1203,563000536661000252),(1204,4766898626692301447969743794413700),(1205,77380587498732848476881044),(1206,1044961022799421613),(1207,382835108740366361),(1208,901203),(1209,770086),(1210,8117414157133011886213),(1211,756683907134595081),(1212,9335097462319832473764),(1213,311321),(1214,436895898602676292),(1215,1368086),(1216,1153060608667197501),(1217,3557081110),(1218,8560320698775009263749),(1219,328785314934104086),(1221,238708374114467845),(1222,454892702174330888),(1223,68725651243059),(1224,563000534983155732),(1225,1031445275242299525),(1226,66498779337643682792120370),(1227,3726571094801937383449),(1228,130300517253180),(1229,56630687899673),(1230,7674606730971398152334),(1231,117661972824128),(1232,1108007568553975958),(1233,7416419872882147139732),(1234,1044961022799618212),(1235,120960573808661),(1236,1013431976714690720),(1237,118211795779732),(1238,10805059644),(1239,212949263467218831024366600196),(1240,409625),(1241,328789163828887577),(1242,5839044630),(1243,6912925737),(1244,1013420430366113928),(1245,9076811512392852299974),(1246,1108009218089869510),(1247,454910296507842580),(1248,563009333827960868),(1249,1058471262462484549),(1250,544757998046121431976292982854),(1251,1958010),(1252,9076870068535266418854),(1253,6789217068524942598277),(1254,1024087),(1255,9445872500153832251552),(1256,1013427577928990736),(1257,1153045214095073440),(1258,140752589529248),(1259,1153045214363574432),(1260,905324690909896837),(1261,828750302635278469),(1262,117107921231941),(1263,846777897163456665),(1264,633901771609009859601386586180),(1265,846777897163235461),(1266,1153060609606852796),(1267,626467785988668791680526762160),(1268,9076843046387410083975),(1269,959382182505652377),(1270,1022420481855627428),(1271,8781690634858913120422),(1272,968391031027835033),(1273,9445746397715199697049),(1274,120960574963845),(1275,1013430327111630998),(1276,1040457422433992870),(1277,360328106927792145),(1278,60480052568102),(1279,56631627399206),(1280,1139540462862303355),(1281,56631627472937),(1282,262468981064678267941168398340),(1283,959382179284066437),(1284,9445602261634590810272),(1285,1130533264211607716),(1286,963869838073323654),(1287,981897982156210240),(1288,56826302738913760392159300),(1289,382843355748802580),(1290,633901773084911518939671339176),(1291,269902968788186869195566759980),(1292,1787965337627713540),(1293,2147688468),(1294,1130538760830238870),(1295,1040453574143418569),(1296,12684599388),(1297,770073),(1298,794649),(1299,269902968788186869195566759997),(1300,37480611392548597437677612),(1301,12064648055249806393410),(1302,17614238548353561685579631528818057237),(1303,74357719596934553157574822),(1304,27490005491733),(1305,14831853600),(1306,14647097636780345917465),(1307,15089914069593136472110),(1308,204819),(1309,17593863929875),(1310,1108007568822427783),(1311,53332421550148),(1312,454892702778163205),(1313,5839044633),(1314,25389877416323669033009156),(1315,4612140933121606918180),(1316,120960709206197),(1317,139102516822197),(1318,122060219670551),(1319,307041169782294350802996265026),(1320,1130538760830337174),(1321,56631426072617),(1322,901217),(1323,959367887847833764),(1324,1237086),(1325,1826967),(1326,8781695141208057897161),(1327,1139527817807634633),(1328,55531042119757),(1329,1007654),(1330,139104060408001),(1331,3726625152843020312601),(1332,121501739794452),(1333,76473782525615021933346836),(1334,794683),(1335,22542136057863),(1336,37480722140567033904218156),(1337,563003285440167968),(1338,16912310332),(1339,14314961665113761153068),(1340,120960574963733),(1341,68723839295520),(1342,1837529677708247086),(1343,67076786634811),(1344,68725651243067),(1345,120960574709908),(1346,8187682863),(1347,76473266007791356970631330),(1348,6308634671),(1349,2150098845719447346883892655210500),(1350,876638),(1351,6510313497),(1352,8560329699926614810760),(1353,37480722203628425615786028),(1354,12684107808),(1355,120960574455955),(1356,401455),(1357,9076870067985376272585),(1358,70126110207819738898407560),(1359,563003285440069692),(1360,32038895664264827462058000),(1361,981897982155882520),(1362,6510092348),(1363,53332488609824),(1364,9076798001593969737874),(1365,32038895623730781414014992),(1366,25390246441303524251942918),(1367,770107),(1368,454917444675936324),(1369,4501446957881608257557),(1370,1058445428503257222),(1371,8670960624771158712404),(1372,3288719382),(1373,262463237744553761983627837444),(1374,68726255427661),(1375,68725651284027),(1376,170161456337575601869779096912309474443270),(1377,56631425687559),(1378,463926291318824992),(1379,8634058124478226407589),(1380,59380540940324),(1381,262473817100029646078455365636),(1382,463924644064911433),(1383,463924644199129120),(1384,56631627014151),(1386,990910129817288852),(1387,1639378441399312433),(1388,59380540940356),(1389,55531578957860),(1390,1044948926493917320),(1391,6789194545579406041221),(1392,74356870952116172952322182),(1393,8560194582591139094664),(1394,14942340134597927993410),(1395,14610298741271156064322),(1396,9445872497403442266260),(1397,103366442524835),(1398,9076838533990616055943),(1399,55617265986633109827395657),(1400,9445602263833815285905),(1401,106115221594275),(1402,6510223439),(1403,2550317075),(1404,563017029805056045),(1405,53332622778385),(1406,1040453574143320087),(1407,55528894308372),(1408,74357498236005667501834374),(1409,1139510223473770644),(1410,9445746397715132317841),(1411,1108003719927685270),(1412,959382182505652371),(1413,123709353918612),(1414,1153060609606910145),(1415,436889300592959505),(1416,436893149622231072),(1417,436892599463739424),(1418,15089670863666976956420),(1419,959370086871089316),(1420,563005485335814217),(1421,1765472083670319150),(1422,1108007568553951303),(1423,1067478469435760772),(1424,6912622639),(1425,56628204453895),(1426,56631426162767),(1427,454917444139032612),(1428,292766964148019217),(1429,53331683303456),(1432,454914145603756037),(1433,563017030878896181),(1434,119859250946199),(1435,75318694191124),(1436,846776247694729369),(1437,9445746397715132653728),(1438,60150036960040899428024454),(1439,626465669077027716290032435348),(1440,1153060609606852828),(1441,382843355748802585),(1442,1044961020786016365),(1443,9445777926760882086064),(1444,130298906689604),(1445,63778253305456582278062212),(1446,828750302635262087),(1447,756688860038086696),(1448,1062977070912282788),(1449,1108003720128938134),(1450,10810269458237556883522),(1451,120960709206212),(1452,9445872506202488479932),(1453,9445795942809799827632),(1454,454914145604149268),(1455,1153045214564786336),(1456,52232909922324),(1457,47834259308569),(1458,1040449724912705683),(1459,47830433693704),(1460,8301827550826086908040),(1461,9445602263833614033056),(1462,1677860872),(1463,262470492148165807733977137168),(1464,7268863942938726662278),(1465,1153060609606779073),(1466,436884899660742676),(1467,184665178586120209),(1468,950360688592978068),(1469,490936345016475718),(1470,1153045214564941977),(1471,2150158273189152981948456065581074),(1472,4362469393),(1473,1067469673342738564),(1474,77379554359468630516039833),(1475,589329584920792349826102902918),(1476,123709354033300),(1477,1153060607592603709),(1478,75319298277412),(1479,1153045214564942025),(1480,120960574890117),(1481,8449455562006065258644),(1482,1153060609606721724),(1483,828761847977156758),(1484,8301904129062719373460),(1485,1013431976714698897),(1486,9335065933273747423377),(1487,1237045),(1488,1013431976714674336),(1489,4362412049),(1490,1130524467044843668),(1491,120960709206169),(1492,1153060608667254977),(1493,1040449725718405270),(1494,1031441426750709908),(1495,1237042),(1496,1040449725517054102),(1497,1153060608197533877),(1498,117112082899092),(1499,9445872482560236658841),(1500,869295893421129864),(1501,7416419872881677353108),(1502,7416352313939464470676),(1503,7674606730970861240456),(1504,1153045214430617760),(1505,436884902009765913),(1506,35736879628305),(1507,6912647209),(1508,6789163015433339699333),(1509,67076786634805),(1510,4362469401),(1511,954875284611965093),(1512,9445746397716005126337),(1513,1013427027905642644),(1514,1153045214564819104),(1515,9445872504003465158832),(1516,1153045214564393105),(1517,8560050449808729710601),(1518,1139538264443338916),(1519,1153045214430625887),(1520,1139541011276013700),(1521,1139534415213011092),(1522,1013411081496985736),(1523,328780366661992465),(1524,8389402711),(1525,1139528917520589001),(1526,123314344747336099095494722),(1527,139102651064473),(1528,1153052362061512813),(1529,463926291520200745),(1530,32989308690468),(1531,463893304023654407),(1532,140754468692149),(1533,9445872504003733455012),(1534,1153060606586691772),(1535,995412079304810661),(1536,207996898847158476719700115462),(1537,123709353959617),(1538,5838782483),(1539,563017029335531597),(1540,19949194593122984313012228),(1541,10773348927599706152964),(1542,7932928713543084351635),(1543,8301904129062719357064),(1544,9445602263833614033049),(1545,87),(1546,13429788187545255379012),(1547,981897982155816976),(1548,1139548160517742780),(1549,563017029805154349),(1550,1040455223679312073),(1551,901142),(1552,35735805804552),(1553,53332622811168),(1554,8412679160296561352741),(1555,9298059812248247607377),(1556,2150158272886700134584118252052486),(1557,71335183682455599869984942),(1558,465521072037465284897932361752),(1559,60480052051990),(1560,6912647215),(1561,454892702778335252),(1562,9445746396615688069273),(1563,8191322730618124664967),(1564,7449518127),(1565,309517049787042102961597030453),(1566,8560329705974398263431),(1567,19949194593124084025966596),(1568,1648378493358686257),(1569,990909029500002437),(1570,8117526773515532419205),(1571,3726548576803800514580),(1572,1153060608667295932),(1573,959367886438342806),(1574,1058473471150555336),(1575,1925311),(1576,9076870067985174806567),(1577,13745371881480),(1578,8560226109437932413073),(1579,67077122302031),(1580,1153045214564884640),(1581,11878801440),(1582,454892702644117512),(1583,7859159753297432412313),(1584,9076870068535266394247),(1585,454896551270432809),(1586,6912622633),(1587,3355615251),(1589,828750302635278483),(1590,828750302635253896),(1591,36876037932891126331031596),(1592,6912548889),(1594,37783433332423694330839084),(1595,56628070391816),(1596,6510313552),(1597,122106119944511073196294188),(1598,14832083004),(1599,6912548886),(1600,10134282281),(1602,68009936535594184767242373),(1603,64382716314358483374047385),(1604,9445746396615688069265),(1605,454910297112125460),(1606,71335183677961894102401192),(1607,1058473471150293160),(1608,1071984270166507591),(1609,8671014676763920572441),(1610,1368089),(1611,3726625148993857298457),(1614,14905203422929881440260),(1615,563005484866117705),(1616,1643872141999194156),(1618,454899299512557576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2670142,get4 s2670142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2670142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab41ce80290b39 0x5740af8ad101a6 0x1302035c58b1022 0x178c502839901e6) (w 0x204450c454f9022 0x1f741ae88608e3f 0x20d438f815901e2 0x1bc03386ad0a9e)) (q (w 0x178c2f98ae700d6 0x15d22a7c8110bda 0x1c7e23b83971562 0x26262b884f90d2d) (w 0x1ac03780670fc1 0x153c2b889890e1a 0x178c2c58acf0e3e 0x1ae0d6885f1022))) (q (q (w 0x22a462684d50fb9 0x1ba226ac8530bb6 0xaac03780670d56 0xf1454c826907f6) (w 0x2e41b583691472 0x18d423884991926 0x135403588590baa 0x10a42f7806307de)) (q (w 0x4f440885ed085a 0x1a7442581ad0442 0x8cc420406390be 0xe4c1cc83cd106a) (w 0x1da403a83fd07f6 0x212a05cc471092e 0x216442980b900d6 0x177c2ea85db104e)))) (q (q (q (w 0x178403186330c6e 0x17bc005840310be 0x2e3c3813d0bda 0x17b42f9835d1831) (w 0x1ae16d831280c7 0x26c205cc4930afd 0x1e41fe43138632 0x126639488b88807)) (q (w 0x135637082070d59 0x15d22a7c9710979 0x13d433e45e18882 0xcc433f47878cce) (w 0x22a645c87e18cd2 0x1ab24b8c32b0d21 0xb2432f49898046 0x12a44d0812705fe))) (q (q (w 0x1492569c5f10be6 0xfd2384c7090e46 0x10f43844397872e 0x2cb628d85748e47) (w 0x2cbe2f885ed0b55 0xfd236bc2510dad 0x198442c4c4d88b2 0x313622a8c4c98d3)) (q (w 0x217a36bc6d70425 0x31ce4e6806380c6 0x270e2e689c307f1 0x20d40b385c300c2) (w 0x2b4c08b8827043a 0x198440783df07d2 0x17bc110887910b2 0xf142f8825d0f56))))) (q (q (q (q (w 0x2c432854909d2 0x2b4e0318c731082 0xc2c0b689db12d1 0x31cc4208ad30f8a) (w 0x81c39f49698016 0xbfc16988111902 0x8409383030512 0x2c0a281430dee)) (q (w 0x1f141858bc895a7 0x50c55a86f715a6 0x219422e8969028a 0x210403186650d2a) (w 0x2c0da800b18e6 0x25a61a7837480c7 0x22e255ac1130015 0x202437b4ad38bf2))) (q (q (w 0x2f26005816d13b6 0x2a639c1050015 0x1a743a34c818222 0x1bda3a3c84b10be) (w 0x148a639c08118e6 0x13d44468049038e 0x201417f869508ba 0x1104165892f10ca)) (q (w 0x199419a867f120a 0x20442f187f30e8e 0x1d1e42580630fba 0x2236350853f1751) (w 0x47c4c94c838bda 0x1b8c54c82309327 0x3f40b386b300c2 0x178c07782e301ea)))) (q (q (q (w 0x217a649c00b1022 0x160264ccc83139a 0x1a042898c9b8d46 0x2e32651c00b0382) (w 0xb8c6498167040e 0x2162649c00b01de 0x4444078ca7978e 0xb2c5d7800b0f56)) (q (w 0x101c20085ac9953 0x1c8401985aa8803 0x7540ee88530802 0x17c42f6842d0f56) (w 0x19844d0440189d2 0x324c42c8835080f 0x100411688ad0412 0x32a461b816700c2))) (q (q (w 0x1f741658baf0016 0x4145e4440180c6 0x10043e2830d02d2 0x2ebc65183390662) (w 0xb2c64c8841127a 0x704641885f0cca 0x2c03187dd0e8e 0x125c31b40639096)) (q (w 0x1d1e31e85b88803 0xcf2425c4571171 0x217a377c6b10dde 0x50447d49a18d3e) (w 0x147c23c41418aa2 0x1fcc552806288f3 0x24bc11182e48aa3 0x66c4b4422386ce)))))) (q (q (q (q (q (w 0x23ee0058309027a 0x20d431b851d1341 0x15cc289847107ce 0x17b42f788fb0ae2) (w 0x2104031800b027a 0x2bec3b448fb9826 0x268641389698122 0x214a57dc8fb0aa1)) (q (w 0xf144e14bc98b9a 0x216433085cb0b86 0x17c42f782010412 0x2bea4e1cc131082) (w 0x6cc0054afb989e 0x19845e485c2989f 0xb94100885903ba 0x17bc165892f178e))) (q (q (w 0x1f1460988410be2 0x230a5e4cafb0fba 0x8ea461c30d012e 0x8040ea8bbb1342) (w 0x201449782e501de 0x1f74031813d0596 0x2c5e4830d15f6 0x2bec3ee8b9f0aa2)) (q (w 0x21643308a2e8aa3 0x17c42f782010412 0xa8428e8a289343 0x178c1b5857104d2) (w 0x1da2517c7c500c6 0x2c0cd81af1206 0x144c55b490380c6 0x1e444818571145e)))) (q (q (q (w 0x1f14031800b1342 0x247255bc7dd156a 0x1f1403189c3044e 0x1e440d38a2e95f7) (w 0x28be2a8806315f6 0x20d41f38513122d 0x2c55b8827145e 0x18c2a88c131082)) (q (w 0x9a437049178fba 0x69c01086ad06d6 0xb441698203040e 0x50c17f83030dee) (w 0x178c48b8127028a 0x304c420800b1022 0x245e3e280630aa2 0x284440a85130c5d))) (q (q (w 0xefc4f888350732 0x17b421485f3104e 0x304c42080630016 0x8e45dd462f90a6) (w 0x2e4c17c81f10c5e 0xcac6098841156a 0x1f7448b830b0aa2 0x126c53542398016)) (q (w 0x329a317c5ed0be6 0xe646234917913a 0x2cbc4298a2f83ba 0x18bc48b8827077a) (w 0x9640778c8110ce 0x1f1441a800b0852 0x240c38d857084b3 0x217c19585ed0be6))))) (q (q (q (q (w 0x8e40318551066a 0x8ac1508a708c5f 0x146c1e285cb0402 0x190c3ca84bd145a) (w 0xdc41af85a110b2 0x178c2f781dd0732 0xd7e03188110be2 0x216434c88e511ed)) (q (w 0x144c2b784770b9a 0x17b42f98c8f0d1e 0x17b6031832b1022 0x214c1b88c6906bd) (w 0xb6c60988410bda 0xcd442f832d0666 0x8e42a88237106a 0x964317435f8f8a))) (q (q (w 0x217c1958c131082 0x8e42a88237066a 0x8e45cf835f104e 0x177c11f42598fe6) (w 0x24bc456820103aa 0xd7e0058081027a 0x166435687350bfd 0x130428d86430942)) (q (w 0x214c1cc8b5d1482 0xb2c45681d5165e 0xfc1af8827077a 0x3bc08881050dee) (w 0xccc00588110852 0x18c11b8835066a 0x11d445c435f8fe6 0x6c428a87690546)))) (q (q (q (w 0x59c2b885731846 0x20442f180971206 0x22e2214c0630016 0xdac28a84730506) (w 0x178c2b885731846 0x24bc0d380631022 0xccc1af8429104e 0x154411b8835065a)) (q (w 0x9643f9823900c6 0x8de3f98239173e 0x98412e836111f5 0x26844974239846e) (w 0x8e43ee8c131082 0x12ec1f9856e84b3 0x172c45683c5145a 0x270c42c82250cc2))) (q (q (w 0x209c4978bc70402 0x17c42f185ef04b2 0x18c60988411022 0x245a112c2390fba) (w 0x210411288350952 0x8e43ee87c51826 0x97608a800a84b3 0x1fc04385650e41)) (q (w 0x144c2b7847b0ed2 0x9740d984cb02ce 0x10b43d58259104e 0x8dc03185670862) (w 0x1f1411288350952 0x2e7c0058c131082 0x8ea112c2390fba 0x2b7c45681d518e6))))))) (q (q (q (q (q (q (w 0x4f6005813d01de 0x209c09e896902c9 0x313c49782010eea 0x1f74031800b061a) (w 0x2e11b82250472 0x2a09ec1b31895 0x2e11c87dd173e 0x2e005855700c5)) (q (w 0x2f12031c399112d 0x3f43564225835e 0x8e60ea88ac846f 0x12f212cc69d11e5) (w 0x2ba212ec39f1562 0x1922130c69d0a7e 0x116c44f435f89f2 0x107620e85248853))) (q (q (w 0x1a02214c4590851 0x17e433f442d8cce 0x149634e8bb28863 0x8ba2a8c6690cfd) (w 0xbaa2f1c22d1816 0x2ccc3f845ed8cf6 0x1bba2f7c5e50bd6 0x78417545f184d2)) (q (w 0xcdc21845f38666 0x18be34e88b08863 0x174c37bc4910815 0x1da62e9840a8e37) (w 0x18ea3bac0830e85 0x17123cac6010bb2 0xcbc2a847ab91f2 0x92e011824a8aa3)))) (q (q (q (w 0x1f1601180290461 0x19223eec70507f9 0x21723f9c5eb0bd2 0xbaa408c5e5127e) (w 0x1b82413c1d70666 0x19ac21048358512 0x210634c869708b6 0x247a429c003187d)) (q (w 0x75c43b48598732 0x163242fc1dd0596 0x6d4458458d8e16 0x148428c870c90cf) (w 0x225e29f884490ef 0x2fd2479c53f0fd5 0x105c20e48f98662 0x6260c4831c883b))) (q (q (w 0x219a47dc30905f1 0x1a7c3f548678a7e 0x180453249038d3a 0x247e2b48708922f) (w 0x1f524b4c33306cd 0x1bf436949a18d3a 0x270e32985a48dfb 0xff2516c5cd0b49)) (q (w 0x8241ea4a6b8046 0x28b62c78a2c87ab 0x2ac63eb87d9111e 0xd6a131c00b04c5) (w 0x2c4a6435b8016 0xd2e005834a929b 0x258a1acc00b06b1 0x2c1a149638016))))) (q (q (q (q (w 0xd1600583448687 0x62009c00b0025 0x2c00e40198016 0xaee00582ba803b) (w 0x106a124c00b0491 0x2c15b441b8016 0x2a1e0058a86856f 0x3022005c00b158d)) (q (w 0x19a453f4ab58006 0x29fe00987768cd3 0x1d0a53bc6b114ed 0x643a54ab7803a) (w 0x18e2563c013003a 0x6ec5b54adf8c22 0x6453f4ae9869e 0x1cb257dc01d14ff))) (q (q (w 0x2daa597c013003a 0x19041724bb386a2 0x4c00c8ab6978b 0xcb419986e2956f) (w 0x268e0da89a29793 0x2fd63bf80fb0fa9 0x204a5e2cbc50d01 0x162c2ce4c09812e)) (q (w 0x6fc24b8bbe9817 0x2d6e2ef8b5a977f 0x30fe08281110eb5 0x311e15882b904c5) (w 0xd7459c865704b1 0x312e2ef84109673 0x1a42627c09102cd 0x4743a64c6984f2)))) (q (q (q (w 0x177c31c410b8216 0x784172411d8922 0x21dc25e4c738666 0x2cbe00c8b2e9903) (w 0x2ba25d9c6a11765 0x17d42d04ae98d46 0x223c2ed86329907 0xe6c35c4c8f8fae)) (q (w 0x3cc07c86b48d73 0x3266133836c9927 0xe0c3914ca384da 0x32a621c83fc994f) (w 0xd9a655c58b04b9 0x160a656c6951882 0x1fd2657c69d090a 0xd9a658c6a30d3a))) (q (q (w 0x18044e14cb3950a 0x2eda4e1cb410bb6 0x120c3104bb78d3e 0x10e621c83f4996b) (w 0x13024d1c1131345 0x7bc4bc4cb78d72 0x32ee30e85c29973 0x32f634e84970b0d)) (q (w 0x2d0265fc1131725 0x176c2d34cc18d3a 0xd744ef4cc38c02 0x22c040874293bf) (w 0x44c1ac82f8998b 0x1a5430885c286b3 0x169c01d8b82998f 0x32ac210403b8b52)))))) (q (q (q (q (q (w 0x14b429e801c9707 0x332e1ab87c89993 0x1862666c2890d29 0x7d41de4ccf8512) (w 0x14b46648a7e99a3 0x14ac29d8afa94ff 0x3356033815a99a7 0x17740fa83b10b59)) (q (w 0x33660168a1299af 0x87a66dc64d0b51 0x146445c4cdd8516 0x16542604cdf8a42) (w 0x338665085fc8b2b 0x2a8a671c48d0b0d 0xd0c1bf4ce58a7a 0x73c11e4ce78366))) (q (q (w 0x9743844ce9839a 0x32e63298cb899d7 0x1c8e2608723097d 0xff2676c26d0ddd) (w 0x23dc34d4cef80f6 0x32de0018cb68d37 0x217a678c1cd1985 0xa7c118485f83b6)) (q (w 0x33d623d89fa99e7 0x33de2c581dd0b35 0x1ae267cc52b165d 0x140457d43838706) (w 0xbac5c587a48d73 0x19c413e80349717 0x171201ac96b0d22 0x7e42d4496b8c36)))) (q (q (q (w 0x1642e34cfb8762 0x2c241863a99fb 0x169433782bb0756 0x279405786530b4e) (w 0x884035400b8c02 0x2e2ec800a80d7 0x1cca3cac4910f29 0x33fe00e80130032)) (q (w 0x3406319861d0689 0x25aa681c0af0575 0x14cc346496b87b6 0x182630482629a0b) (w 0x2a4a286c61b0a19 0x9cc2d34d078a2a 0x14cc3474d09991a 0x273c67c4d0b8cde))) (q (q (w 0x34363378b2e99f3 0x2f225a8c5cd16a1 0x1940ae4d0f8d66 0x1834634897880cb) (w 0x31a60eb82e492f3 0x5da4bac11112e9 0x1a411741778a16 0x2a6e3308a9a8a17)) (q (w 0x2f5a4b5c5d312d5 0x1a744334bd78d3a 0x268e18589a290cf 0x33c25dfc091177d) (w 0x1a743ca4cf183a6 0x14362e9850c8f2b 0x29c2502c3871409 0xc2c6434a7184d6))))) (q (q (q (q (w 0x13c633084f0990f 0x279a558c6771561 0x83c49649e78f2a 0xe161c28840925b) (w 0x22ea1d2ca050749 0x2a0c179484186ba 0x2a0e1ae81210a8a 0x2d9a1c2ca8d0709)) (q (w 0x11dc5494d1180f2 0x1a4433886089a27 0x34561a586098d1a 0x345e241861f0c71) (w 0x34660d4807502bd 0x28a268dc5d91131 0xa841528d1d955e 0x347e0d6894706d2))) (q (q (w 0xd2690c08702cd 0xd7429f88c917f2 0x11141de40358d3a 0x233c5a843ff87fe) (w 0x3f468748cf8b1e 0x3496329868c9a47 0xb3a5c5c1dd1715 0xb3e2f982eb03ca)) (q (w 0x2cba693c66f0d11 0x2332694c52f0a82 0x2ea2695c10d095a 0x1e40af4d2d8a8a) (w 0x5c2a2873a9a5f 0x1fea698c01b0022 0x98a699c52b0a76 0x7d44c2428d851a)))) (q (q (q (w 0x2f2416741f58b1e 0x29041ce88c6859f 0x11141df48c783ca 0x297c32a857a9a6b) (w 0xb341734a5f8c0e 0x18446488a429a6f 0x4e44bf8139183e 0x290e086877692ff)) (q (w 0xbaa648c4870ff5 0x331a64cc3331932 0x331e32586530cc6 0xe2a5cec1b91739) (w 0xecc2198019003a 0xe4c3e64d398772 0x19609b80649a77 0x7209bc1a917cd))) (q (q (w 0x150457d44b38966 0x1b040804d3d8a5e 0x34c080c0030d4e 0x3506101892e9a7f) (w 0x167a5c5c0ef1715 0x74219838f0716 0x1d4424680190026 0x14dc45885871782)) (q (w 0x35160da8d438d3a 0x269e3e689a705d5 0x167a53ec6e514f9 0x2f043fd459f877e) (w 0x351e19581950a7e 0xc026a4c2cb18c5 0x20126a5c2cb0412 0x23fa6a6c32b01de)))))))) (q (q (q (q (q (q (q (w 0x233a6a7c30d012e 0xe5a467c6010b9a 0x131c2d5439788ee 0x94c12b8360898f) (w 0xd861ab8b9484af 0x2d8e5b186470601 0x25025cac1c11a85 0x19542644d518726)) (q (w 0x32bc23586369aa7 0xe742ce4caf890a 0xd14304439d83be 0x355624184128c13) (w 0x7441a8830705e1 0x27d42cf42f1839a 0x4e45b1459f8a6e 0x15f21e6c209079a))) (q (q (w 0x19542cf4b638902 0x167e5ac868d0c0e 0xe3a6abc6210c6d 0x17c43e24d598866) (w 0xa841b541018202 0x1f162fa8ac88be3 0x1dc26adc8810ee1 0x24ec5a04d5d8242)) (q (w 0x3586557885e9abf 0x332a15ac2b504c5 0x24c2064ccb86ba 0x354e6a9868c9ac7) (w 0x317a575caeb0f19 0x77c1154d658612 0x35a6036898a9acf 0x1ec26b5c11509a1)))) (q (q (q (w 0x353c3cb4d6d8d3e 0xc345db4d4f839e 0xfd401383a6976f 0xeb42074d6f87f6) (w 0x11142d2440f8bba 0x1a7c69644458892 0x177629b8a5e8893 0x4a52fc11903ed)) (q (w 0x24826b8c4830916 0x6e405c492180de 0xbc6178878e8173 0x34b26b9c32b1359) (w 0x1ac43734d758bea 0x6e42c146e78556 0x4c00e87269aef 0x12a42734d798032))) (q (q (w 0x17a42f385b89af7 0x17a61cc86f08b73 0x2f421aac61b06a9 0x3ec0ac46f18d46) (w 0x135610184d497a3 0x13226bec0490db1 0x17f252fc4d114be 0x83c4fe4d7f887e)) (q (w 0x170c49c85c093fb 0x1d4624887509273 0x2e3a6c0c52b16f9 0x3ec0af4d838a56) (w 0x1df440e87d300ea 0x24543fe4d858ec2 0x1ff6295866f0b02 0x23243fe888b1b09))))) (q (q (q (q (w 0x36046c185810336 0x14ac2be84970cde 0x206c0998be69193 0x1d443bd875f1056) (w 0x1d4660987e88267 0x15f46c081b90265 0x232429585810336 0x14ac2be84910ffa)) (q (w 0x4a409786b48267 0x24d43eb412f8842 0x74c32f47fd92aa 0x6743ab48c983a2) (w 0x1d440d4915833e 0x222c39d49358ebe 0x3606609879e97cf 0x8c26c1c3d909cd))) (q (q (w 0x77403c898d0506 0x2d8e2b18b629b0b 0x2b626c3c19b02bd 0x158c6c14d898732) (w 0x2cd659a81829b07 0x362e4bb875d0f6d 0x314a59dc5631675 0x92438d4d8d80e6)) (q (w 0x740098ac70716 0x6ec4e74d8f8032 0x2d8a6c9c6a11b23 0x222c3fd4d958a7e) (w 0x19642e54d97838a 0x366e33084e71b33 0xfb26cec65909cd 0x1fea6cfc45f0032)))) (q (q (q (w 0x15845e08c35091a 0x1fee35081c10b02 0x18044fd83991255 0x65467f8b2f182e) (w 0x1a845e083570d22 0xd5c0ca492b88e2 0x15844958c3493f7 0x1fec35081c10b02)) (q (w 0x24aa6d0c53f1257 0x14fc25a81c1197a 0x158c5828da09257 0x70435085371a66) (w 0x350c3fd4b059256 0x1fee0e0892b160a 0xc3435082af1201 0x158409942af8ff6))) (q (q (w 0x70435089fa9257 0x10cc1a288ae93f7 0x1a8449582af13f6 0xabe3fd81c1061a) (w 0xabc0e0853f1781 0x1d32157c8670d42 0x22be15787fb81d2 0x2eca4fdc1471139)) (q (w 0x31c43258b2f0af2 0x1a84495814709da 0x15e61a882af0e9a 0x15e4582c14709d1) (w 0x27ec3a588af0eee 0x24ac124842b055e 0x365400c45798d42 0x1a844958579115f)))))) (q (q (q (q (q (w 0x10cc0a384ee8af3 0x22bc1c749fb802e 0x24ac15789fb0af2 0x192c50e45798d42) (w 0x15e2344c689115f 0x7400986a11b22 0x2cec4ab84ee8af3 0x1a84495857892af)) (q (w 0x13b428385648af3 0x8c0ac450789d2 0x78c2cd456582ba 0x57c0208aca83c7) (w 0x1f3a4fdcb3102b2 0x31a250ec7550126 0x19545284c698672 0x9c5024a518c96))) (q (q (w 0x57c26284bf0082 0x1142dd4d3382b2 0x16ee568815d0086 0x2aea55ccab906d5) (w 0x15940ae82d10086 0x28e455c82ff0606 0x194432e84e69b23 0xe341c784e69b43)) (q (w 0x1474058873a9b47 0x31f43a140b18a26 0x1d0a6d2c32b06ba 0xf9c39d8a9f06ba) (w 0xe4c3a4832b1b4a 0x1f3c20187ae9b4b 0x171a6d3c7d112aa 0xf7c6d4c1cf03a6)))) (q (q (q (w 0x1f4a6d5c79f0cc2 0x14b42194dad9826 0x36c61608ce89b5f 0x36ce1e987030dc1) (w 0x764564826b0455 0x11406d89ae9b6b 0x24b463b830305fa 0xfbc6a749af8412)) (q (w 0x74c0e789ee9a9f 0x36de3008b5093df 0x247a6dcc4a91191 0x252412e83f5189a) (w 0x18fc6dc879b0732 0x331c4e384fd0c7a 0x7346db872f0d32 0xf1439987a90f26))) (q (q (w 0x19842e186110b8e 0x443d68c130e92 0x73c0e980170036 0x247e29e8dae89fb) (w 0x170c626c611114d 0x13f40e781d30cc2 0xbda27ecd810f4e 0xcac19a878d1196)) (q (w 0x10e2663c1cd03a2 0x11042914439887a 0x19fc43985591b5f 0x229c432845d120a) (w 0x1ea43c98cc70cca 0x36f65f787ac9b77 0x6c008873b1b76 0x6c0088741002e))))) (q (q (q (q (w 0x9a40594dbb802e 0x15a41b4836b0be2 0x1cb460a89490ada 0x298438585d50e6e) (w 0x1cbc1cc83f508e6 0x4400d88e50b9a 0x36fe3d48793002e 0x247c2c0862b0afd)) (q (w 0x21cc2a487a1036a 0x1a742c0462b90ca 0x15246e0c1b50a7e 0x370427088c89b87) (w 0x1e846e186970cc6 0x1d0431587ad1b7e 0x27bc1f28dbb078a 0x13f46c087a70cc2))) (q (q (w 0x6c00b80110e66 0x18ae2a4869889c3 0x18ac2748127183d 0x138430884fd0b7e) (w 0x36aa270cd81002e 0x1e9c60984fd8ba6 0x7342d344e189c2 0xf241fa45bf83a6)) (q (w 0x31f4265462b964a 0x12a4663880501de 0x5c00d80110e76 0x6c008873b1b7a) (w 0x6c3a08749002e 0x1e82464c0170022 0x27ac17b8da50a72 0x23243c6871d07ce)))) (q (q (q (w 0x7340e8873b0952 0x5c008801b0e92 0xa9416888b88e3b 0x117427a85210542) (w 0x24141b382fd114e 0x8241ae87ad10ca 0xbd4195830b0e5a 0x1e4c0e681d105ee)) (q (w 0x1c743a084e10f52 0x443c6876d1826 0x25ca464c01b002e 0x93e1048879049e) (w 0x1db446481130f19 0x182e30585aa9193 0x74c0e686010b55 0x33605b80cc93d7))) (q (q (w 0x442708bc70e59 0x137a4f7c01b002e 0x239434d44df8a7a 0x1a743d08ae5070a) (w 0x10d43d4879311aa 0xccc3d68bc90dca 0x20141958335065a 0xe161658b210f52)) (q (w 0x2f243598211125d 0xc0234dc7a90f26 0x1ab40f4821115a2 0x1ea43c986e10da2) (w 0x2b94336818895cb 0x22141b3836904ce 0x1a6c49489ef0442 0x2c841c280f501fa))))))) (q (q (q (q (q (q (w 0x1c743a084e10596 0x443b68c131192 0xc3a1c2c01b002e 0x313a34dc169177a) (w 0x2f1c17f878b024e 0x68c00f880501de 0x1d0427083690336 0x5c008876d0596)) (q (w 0x24aa4f7c8c90036 0x13a2592c4330d3a 0x158c18d8bbd973e 0xc6e29f81b5164a) (w 0x32ac499c63f1265 0x22e43c58cf10e5e 0xccc3c988e5178e 0xc6c3d08b21065a))) (q (q (w 0x138438e83350f5a 0xe144f787a90596 0x1d043b68c130e92 0x232400b80110036) (w 0x8de07a82368e3b 0x1e8438e861314a9 0x27bc19a87ad0636 0x1d241c284e11192)) (q (w 0x4400d87411826 0x16f218dc76d002e 0x12fa1c2c21107a2 0x1c7607a85bd8942) (w 0x74c0e685d91225 0x49c186813c9193 0x1db45e382ff0f16 0x4439d82cb0636)))) (q (q (q (w 0x230a4f7c0170036 0x2f1c17f878b024e 0x230e165831b0eda 0x281439b86690bfd) (w 0x7840f28ae50d66 0x362459383fd0876 0x1cbc030858b0732 0x36c416085db0476)) (q (w 0x4ec09f820f061a 0x2f1c17f892f0f16 0x1ea43c981cf039a 0x27bc165831b0eda) (w 0x6c00888c30e66 0x353c3c5420f802e 0x1db42ab89730412 0xd4457548c38636))) (q (q (w 0xc2457949ef8f1a 0xc6c3b6820f0f1a 0x230e4618796841f 0xf242db863d18ad) (w 0x230e10786131186 0xabc2af889f0f59 0x1e843098c130e92 0x5c008801b1186)) (q (w 0x83e107831b0eda 0x1e860e981cd1349 0x230e0e681d114ad 0x1e324d2c35717f9) (w 0x2c0c3c64a57962e 0x7340e880ef01f6 0xf4e51583d295cb 0x27ba515c7a90f26))))) (q (q (q (q (w 0x2aea4f7c78d0612 0x81c19880f701e2 0x26344948c3318d2 0x7743d487931b0a) (w 0x1e323c9c2cb00f2 0xcd452b47a99186 0x230e0e681d10656 0x26362b085290b01)) (q (w 0x7340e883090c9d 0x295e0d48b768c9f 0x1662524c5391491 0x190c28988df91be) (w 0x2bae0cf874c9577 0x1aca579c5190d01 0x712581c0f301f2 0xb8c3764b179826))) (q (q (w 0x2c961cc8c8b0b42 0x16a5bbc56300b5 0x125c6444bfd8ac2 0x45c3a44c4f8d46) (w 0x22c3a44c7d820e 0x263c6314c898102 0xaa40d1836c931f 0x33c62c58ace998f)) (q (w 0x1a1e32b868705e5 0x15d2031c0630979 0xd526a7c4770a3e 0x119469c4da587ca) (w 0x12a440784ed0a02 0x11ac27444658cc2 0x1e40e5446788ce 0x33f667e8b009b77)))) (q (q (q (w 0x26ee33083e51375 0x338a6dec30b1775 0x9ac1b64dbf8a6a 0x19c3544dc184e2) (w 0x2c262568b088d53 0x11f26e1c33109a9 0x11f62ba857108aa 0x1304195864311bd)) (q (w 0x334451648df9686 0x15840704cd19b6e 0xc1c160823c9b8b 0x1c6e1ef871a9b8f) (w 0x2c2a6e4c5310995 0xcc43d4b0b822a 0x2c2c5a6816f0996 0x454019c1b50a72))) (q (q (w 0x372e0a184ec90f7 0x4a6e6c5490e41 0x132a124c24907b2 0xecc5e948cb9196) (w 0x12342428a7e97a7 0x123c2438afa94ff 0x58c22f84e8890f 0x117e2b18bc10afa)) (q (w 0x296213853d0149 0x2da6e7c11102cd 0x50c3bb429d853a 0xa6c1314dd1828a) (w 0x3756108897a9ba7 0x25526ebcc931a31 0x25224e1c3931386 0x1a41eb4dd990d6)))))) (q (q (q (q (q (w 0x2bc60db8af09bb7 0x274c6698ce315f5 0x123457d4ddd9256 0x6e42c34ddf890a) (w 0x161c2b08dde9bc3 0x9fc6e94de38b02 0x9fe18f863b0c72 0x1eba6e9c3d107f1)) (q (w 0xb4426a4de598e2 0x1f3c4aa89529bcf 0x2d1a6f4c3c507be 0xd146814b478916) (w 0x180c35c42b38566 0x336c2d6805b160e 0x4246e881fb0eee 0x12a42668a5f0232))) (q (q (w 0x13ac284865e8d73 0x197a071c0df01c6 0x1334281846501ce 0x198425480e30996) (w 0x19846d240e38b1e 0x11963018a2c81cf 0x133a281c1ab02bd 0x199433e8513021a)) (q (w 0x2ac42d287df0bea 0x197e00780e28a13 0x16440718d390a11 0x1ddc25480e70b5e) (w 0x163c2e68c3d03ea 0x34e426641f58f1a 0x38e254810901c6 0x3234301865f15f5)))) (q (q (q (w 0x1734073858f0f1a 0x197c69c450983ea 0x1e3428486050b4a 0x14262e680e70b1e) (w 0x7ec2898039099d 0x1f7c2fa8605127e 0x16445588a2d0b52 0xe62e6858f0b5e)) (q (w 0x1c0c1338a990dc1 0xf5c117822d0e52 0x170422982010c22 0x1e41fc840313f2) (w 0x1ddc3e7803f07d2 0xe41c983b9075a 0x16bc25484d30fb6 0x14242e6858f0cc2))) (q (q (w 0x10ba01cc1f50f5e 0x34e46e880e315da 0x1984254878d0772 0x28b430286b881c7) (w 0xe43b880e30b9a 0xe62e680e703ea 0xa72071cbef0fbd 0x19c35641f588da)) (q (w 0x11c463c429d80de 0x35ea236c7d50a26 0x29fc23644cf8cc2 0x14260d0877088db) (w 0xbfc47b8647180d 0x35ba35cc6650d2a 0x11b44654a5f8df6 0x25c40684a9096a))))) (q (q (q (q (w 0x1f7c5f78dac901b 0x17fc30b8ca094ff 0x8cc3ea46179526 0x10dc1cf856f0fa2) (w 0xe4c3ef8dad087a 0x14162ef8504873f 0x1ebc2d18ccf12e5 0x115c36f873d0a0a)) (q (w 0x14163ed87cb08e2 0x10346e883e11679 0x1d5450e8975092a 0x66c0d381a51996) (w 0x14142b785730a26 0x1a643c68a230ee2 0x1f7c6d686970cd6 0xb043e4450590ca))) (q (q (w 0x1374133811d06ce 0x1f642d188f70f5e 0x14143ea89a10e36 0x2abc3e589550732) (w 0x184434b866b0c7a 0x21943ef8dad0d32 0x1dc208ec3930b22 0x28764328a2314fe)) (q (w 0x177c3ec85a30f5d 0x17d424886310e36 0x14142cd87d51342 0x1f444aa8399023a) (w 0x1a5c31e8393143a 0x1f7c6d686990c22 0x185a08ec59110ca 0x4742cc859d04de)))) (q (q (q (w 0x1a6455787db0f96 0x219434b866b0c7a 0x1f5429b857a823b 0x17d421d84410ade) (w 0x9741cf87d10b32 0x198c3ef886b023a 0x47643286970c7a 0x1a5c331853f1981)) (q (w 0x2b0c591439f8fbe 0x1d416c87ce8a0b 0x374444e461780c2 0x1a7c1a2800a943b) (w 0x1a3c311868c868b 0x2bb60d7836a8c47 0x36b43ea89a11255 0x2cf608287769647))) (q (q (w 0x36b466084ef19a5 0x30f457687d4987b 0x37443aa86710f92 0x335c1618c470582) (w 0xa7c3008dad0f1a 0x13b41e28a5295db 0x24743ea4c3d9b5a 0x1ebc61e8dd1062e)) (q (w 0x1a7c15943179b5a 0x1c0768d3c8567 0xc5c3ec40ed9b5a 0x193432c85890b1e) (w 0x17643008aed1a12 0x1e3415987c9053e 0x1f546c18cd2862f 0x193414f8dad128e))))))))) (q (q (q (q (q (q (q (q (w 0x18042ec8d090cb2 0x1dc43c682b30f92 0xcac5e14aed862e 0x2bb4660868f0faa) (w 0x17643008d090ca6 0x1f2418b8771053e 0x1f22576c78d0566 0x6a43c682b318b6)) (q (w 0x1dc457682c30eaa 0x1e3415987c9062e 0x1e540d387d4862f 0x2bd41534aed862e) (w 0x2abc61185731512 0xdac1f787db0f96 0x1e543ea8aed0a9a 0x155c07687d1062e))) (q (q (w 0x3b618b87950faa 0x345c57d846d1a4d 0x1a7c1a28b470c76 0x176418b80ed0f92) (w 0x2d2a076c78d0c02 0x273c57d42a7811a 0x24ac29f81bb16c6 0x1f2218bcdad0d42)) (q (w 0x4721a2c691152a 0x3b607687d70aae 0xd1208ec97106d1 0x66c30383170a76) (w 0x36b43ea89a11bba 0xc5c6ca8afa862f 0x36b43ea89a11646 0xd1660a84c0862f)))) (q (q (q (w 0x146c4b8ca6118f1 0x3b6076831695db 0x1eba18bc9610d2d 0x1dc2406c5a3101a) (w 0xa42604961944a 0x25f20f5c1eb0736 0x1734073497d872a 0xfd422d869881cf)) (q (w 0x1f2c549855308e6 0x2bd633b80ed0f9e 0x2c9c2cc826f15da 0x2bb607687cf147e) (w 0xfd4591c5690d2d 0x1c0c07f800507ae 0x2d1e36e870d0d82 0x1a4c22dc45b07e9))) (q (q (w 0xfe25a5c55308e6 0x1c0c000802307ae 0x322c5a5870d168e 0x190c2c5897d1292) (w 0x255451f8aed0c7a 0x36b426987db0f96 0x2bb607687cf0fae 0x1f442548d3d1195)) (q (w 0x232e0a78dad15da 0x2bec0cd86070239 0x334c4958ddd0f92 0x232c3ea89a1055e) (w 0x15b40ae411d9b5a 0x19c1fc83fd0096 0x3e431e8b4b0a4e 0x1f2c57a87fd0b32))))) (q (q (q (q (w 0x1dc43eb8a3f0fb6 0x3b44aa86770f9e 0x15a434948cb8a36 0x1cf4033861907fa) (w 0x18f45a586df0a4e 0x1ff46c4859901f2 0x1f5c51f87db0f96 0x3b44aa86770f9e)) (q (w 0x1141eb47fd8a36 0x15ba5a3c3f507fa 0x16825e1c55308e6 0x1f240d68dc11946) (w 0x16142368580982b 0x3e450284bc987b 0x13ec06b8b7e988f 0x2dfe1f48bb089f7))) (q (q (w 0x103e04283dd081d 0x100616286a30801 0xf842748dd112c1 0x3b40b887de9763) (w 0x204c6f24c8d87c2 0x13943ec8bb10faa 0x1dc41f0800d0cc2 0x1f7a409cc8d009e)) (q (w 0x16c2a480ed10ca 0x204e25487cf1026 0x1f6427485491019 0xf844098a1d028a) (w 0x20363e784a9001a 0x1dde3bb81091711 0x1ddc409c119140d 0x93c3ec47778952)))) (q (q (q (w 0x5140408b7f0f5e 0x38a127c4a90eee 0x93c3ea477790e6 0x11b40c3424f8eee) (w 0xa7c04f81b101a2 0x69c552836b0656 0xc3c04f8bbe8eef 0x1ddc3ea81bf02de)) (q (w 0x5ca3bbc3630232 0x2ac0cc819309fe 0xcdc37186c90d66 0x1d540d182a306d2) (w 0xbfc16882d30eee 0x2ae01087db0f96 0x1f5c0ec85f90b35 0x82426a87d90072))) (q (q (w 0xc0c32282d105a6 0x6cc0b7889105fe 0x46401087db0f96 0x49c6e880ab0f92) (w 0xb140684039849e 0xe407140ab837a 0x38e4328a7e8073 0x1f540c9c11511c5)) (q (w 0xe412780e30aae 0x38e20f84ca8073 0x168208fc11f1485 0xe44b041d984da) (w 0x14e4162c7d5049f 0x306227fc4a90996 0x67c1b4832b14a2 0x8cc226888d0f92)))))) (q (q (q (q (q (w 0x1dde16280390ee2 0x1d5424381b90291 0x1f7c2a180ef1a32 0x203421382c50eee) (w 0xe43b884ff023e 0x22462a48ba0911b 0x1a8c6df48e390ca 0x1f240dd88e292c3)) (q (w 0x1ddc3ef8543111a 0x121c49842c5858a 0x5640cd819d0eaa 0x1dc408f804f00aa) (w 0x49c21380ef0072 0x1422213c4ff058a 0x109c3ea81590072 0xe43b882c5024e))) (q (q (w 0x2bea162c4ff01de 0x1dc2213c5610ac6 0x66c0ac80390262 0x14e401c87710afe) (w 0x1d424b8754890f 0x121c284c47107fa 0x47c40684c90726 0x93c3ea84270a72)) (q (w 0x12a427f80ef058a 0xdaa01cc0390ee2 0x11cc595411f84d2 0xdc22783bc849f) (w 0xc7c13a828c806f 0x3dc01288ac84eb 0x362c0ad428d9316 0x1eb40e68db6858b)))) (q (q (q (w 0x4c1db860a863f 0xedc2d5448783f2 0x222c3be43b783f2 0x68c3b144ff8ef6) (w 0x1dde69c85a48c17 0x2462406c399126d 0x1a54143845d09ea 0x19dc53a83670d2e)) (q (w 0x24143328b330882 0x14d4597488d866a 0x174c20848e38a52 0x1052498c38d0716) (w 0x2ffc6db448b8916 0x22524c5c601145a 0x241433f8cad0882 0x199434084f50cca))) (q (q (w 0x2256453886508ba 0x1804503c5d90b4d 0x35da0e9c1d3039a 0x12846454a1d892e) (w 0x1b3436986a71606 0x1312521c06700de 0x2a643164a51988e 0x9ac33f462d9882)) (q (w 0x2dea53ac33706ce 0x29fe21c893f0876 0x2e724bac1b112e9 0x17341aa4b2b8a7e) (w 0x12be2578bfc86ab 0x2a5bdc4b11b95 0x1a7c304400b8d3e 0x3e00780a48c13))))) (q (q (q (q (w 0x29f2052c27504fd 0x1a7465742758bce 0x29f62198d8e84ff 0x18a5cec60119a1) (w 0x53c16240638732 0xb1e58382c6858b 0x2da46fc0fb11bd 0x2de06880c9051e)) (q (w 0x2d7a064c3670fd1 0x1192068c6a30382 0xa2c49c428f8756 0x3642232c6350b86) (w 0xcac4854ba1866e 0x2ca619b8b289763 0x19225dfc48508dd 0x17f22c6c7f30b1a))) (q (q (w 0x24a23f9c93f15f2 0x2be619c890904de 0x29f25fec51d0d01 0x1c6c0738c1d0756) (w 0x13d43404bff8b5e 0x222c4174c198cce 0x4d46494c419076 0xa74623c15f02ba)) (q (w 0x32362a98ae70842 0x2dd2596c4771659 0x1bc0338a190a4e 0x6b43868421188e) (w 0x149e28d85150a3a 0x19c35a8c931475 0x1d6a51dcc4700de 0xbfa5bac143028a)))) (q (q (q (w 0x173c44d43198632 0x27922e7c6610b1e 0x226e34f86011416 0x2a5a505c69d16b1) (w 0xffc2324a97821a 0x17040fc81f307ff 0x28b45a8858f0cc2 0x3e40ad44658b9a)) (q (w 0x29d426a406d80da 0x2d6616982d10c82 0x311e0dc853f1979 0x1a74072c0e511a9) (w 0x328e609883c9943 0x143c273848907d9 0x195432584230afa 0x143e0d1836887db))) (q (q (w 0x235419583570fde 0x20623b3cc470ece 0x1d9c56388198ac6 0x1a74651853f1256) (w 0x2db603a8b6c8ecf 0xc17f8b590605 0x115c22a889e96b3 0x32b619a850e988f)) (q (w 0xc24049811b02dd 0x281414e8dd2995f 0x127c250862b0e1a 0x20dc4458842999f) (w 0x334e46883fc99a3 0xc0c1688ca509a9 0x2346e74ca585fe 0x102c22580ea99af))))))) (q (q (q (q (q (q (w 0x340e26f824899b7 0x7cc1a082b70479 0x2f9215bc5db060e 0x41c3a14341822e) (w 0x2343ba4be5822e 0x204c32e89ca8eeb 0x21c03f87429397 0x31561ef8c54810f)) (q (w 0x34260a281430e85 0x349e25585291125 0x14e41f38c131085 0xc9c3fa4d3d909a) (w 0xcac6848a0d154a 0x2d340b78c5f1396 0x272e69e811b02d2 0x5044218a3307cd))) (q (q (w 0x34f418487f5034e 0x1daa4e5c9cb1467 0x1f1c1128c5f8362 0x35be69e811b1b7a) (w 0x5ac5dd80890ee9 0x35bc3fa40898236 0x2264e580890612 0x22f404382250ed5)) (q (w 0x1f1c69e8aa50656 0x1dd608d8a3302d6 0x1fd245ec1b31395 0x5aa3bac8bd0eea) (w 0x46c185810f198a 0x2dc2044c0890eea 0xda44f881450656 0x34f408d81411086)))) (q (q (q (w 0x2240b1819b0fea 0x2240b0886f1396 0xc45bc40899396 0x15d20a0c11b1026) (w 0x36f20b1c80d1a26 0x210c08988631a12 0x1dd604488371116 0x204e4148aa50656)) (q (w 0x75409f8c0b0425 0xbe412683190f22 0x1b6c37a8113067e 0x23445088b1317da) (w 0xb6c40b885d10aa 0xfbc1108089106e 0x9a41958cbf0656 0x84e0d3836b06d2))) (q (q (w 0xa941508d1d1549 0x2174109836b0f8e 0x155c3fa81a705b6 0xcfe1348a288427) (w 0xdac55c83690632 0x7d46cd46db834e 0x23f442d856307b2 0x27c1008209016e)) (q (w 0x2e8c3b583030926 0x21344d181b50f8e 0x49c16d885d0db6 0x210c684808d028a) (w 0x2de04488371116 0x1fd20fac30b0ee9 0xd044268813069e 0xfbc1858dbd1a12))))) (q (q (q (q (w 0x22441b888b1086 0x7d608981f5012e 0x7d4414830b0425 0x33140be86b68db7) (w 0xc2c5bc82f902d6 0x21341a786da82fb 0x5f468481610682 0x22441b888b1086)) (q (w 0x33120b0c30b05f2 0x210c0b0816f181a 0xc2c04488371116 0x309c2e48cd282c3) (w 0x20a40308091198a 0x5f6044883703ea 0x20a418581b30425 0x5f40b241f583ea))) (q (q (w 0x210c684830b03ea 0x7c404488371116 0xf8c426417d82c2 0x5840f88d0902fa) (w 0x20dc185888b1086 0x12841c141618112 0x44c0b0417d893e 0x13140be84be82c3)) (q (w 0x7d60a2832882fb 0x222c4218145172d 0x216a109c089106e 0x51424e432990f2) (w 0x1f1c5d1876b010e 0x20dc445884302c2 0xc243fa80150112 0xf7c6cc40158426)))) (q (q (q (w 0x216c043c89d0cc2 0x1a6410082090c22 0xf7c194421392e6 0x84c2a484e9078a) (w 0x1f1c4458843016e 0x2de044883702c2 0x253c42a8603076d 0x196455b816700c2)) (q (w 0xf9427580e1022e 0x21e442d8661101e 0x210c3d684e9078a 0x20dc0b087c71116) (w 0x173442a42138112 0x2152194c061129e 0xca44a785c30b1e 0x222c42186610c22))) (q (q (w 0x1964276432980c2 0xca41e283418b96 0x184442d866102ce 0x25cc34c82010412) (w 0x222c42182130a92 0x5843e3801517ca 0x2dc4148089106e 0x2a9419f891c816f)) (q (w 0x156455a87228427 0x155c32382d3040e 0xbfc181802108ba 0x49c6848c1f10fa) (w 0xb6c40b885d016e 0x1f1c4458843029e 0x2de044883702c2 0x2e640b780311a11)))))) (q (q (q (q (q (w 0xca42ab884c8653 0x222c421834f11f6 0x545f28089106e 0x22605b87f50612) (w 0xc240448a5902d1 0x545f280b70fea 0xdac1548c5e802b 0x1fd400a87c70336)) (q (w 0x5600a81b302c2 0x131464584411409 0x148438240898732 0x12c64940b78a32) (w 0x1c140d48a5702ba 0x327c53384530842 0x1e41cc8953157a 0x1484321894882c3))) (q (q (w 0x185453b42a99632 0x1a0444f8aaf0bf2 0x30f42898549127e 0x1f6c33281bb1bc6) (w 0x3b43ef86a306c6 0xca66d685d30fb2 0xcfe2fc84dd1211 0x28d21dbc0391b59)) (q (w 0x314411643e3833a 0x12761ce81df0b12 0xad21dac3b509a1 0x2c0c37142b5857a) (w 0x7dc0188912857b 0x28ec21040318cb2 0x10842fe83728d6f 0x13d434b46db8e72)))) (q (q (q (w 0x1dd6384866b8cd6 0x1262409c4970afd 0x22ac58982651232 0x15345588db70726) (w 0x1f2c3ed85f1165a 0x1f3c3e882210b5e 0xf5a132c59101da 0xfe41fe870708a6)) (q (w 0x228224cc1531926 0x322c0378a430c86 0x255456c481782be 0x106434887d70bea) (w 0x159c07689a10a7e 0x1f7c1cf811c90c7 0x4762b18549127a 0xa0c14387470cf9))) (q (q (w 0x22e4562836b0bfa 0x1c2c39b8a7b0d0a 0x2cb412786b6873f 0x44469046858a9a) (w 0x1a160d086848d6f 0x1f5a385c80b0fbd 0x100a194c3290bb2 0x332c45a4737872a)) (q (w 0x1f441b18a2515da 0x92c42947478d3e 0xe14104817d185e 0x18dc4c586110fb2) (w 0x11b430082b31786 0x28943a38aed0a26 0x1e34076869f0f9e 0x1d1e3d787d10fb6))))) (q (q (q (q (w 0x1f7a39bc4770e6d 0x1f543a3889d90e6 0x19842e689c88e8f 0x80410486110fb2) (w 0x191c31f82fd0d2a 0x82416982fc9157 0xe6c3608ab101fe 0x12fc25e86dd0726)) (q (w 0x2bb42c888ab12fa 0x23943ed87cb0fa2 0x1b0607687cf1786 0x347c39b8a391919) (w 0x1f3c3e587db035a 0x1cde47287df01da 0x1f6451482090f21 0xdac1b48265054a))) (q (q (w 0x9963ed87df0be2 0x198c3ec88cf0d1d 0x9942b586970b46 0x2bb436086010a26) (w 0x1f7c6d687d10e6e 0x1d1c3e488730f5e 0x21cc3ea42658faa 0x9961db82648b47)) (q (w 0x1b063ea80ed1139 0x9bc3238a3102c5 0x2bb45ae80631292 0x1f7c3e787cb0fae) (w 0x1cde49987d482c7 0x25f436e87310bf5 0x1f6c0b185910e6e 0x1f3c5e187d10f96)))) (q (q (q (w 0x1f5401c88e50d82 0x2b0c1c141638b46 0xb4c1c145fb81a6 0x17ec18182ff0422) (w 0x176c55885a50b12 0x12f43eb888f0726 0x9943ed8949097e 0x28122fdc7df0fa2)) (q (w 0xfd41fc84770046 0x16d44fc87d88e6f 0x1cdc3eb8201078a 0x1241c1817d101a) (w 0x128417e82ff0d2a 0x1f6c2fd86470c7e 0x1b043e78bc30fa2 0x168c3ea803911ca))) (q (q (w 0x2abc109416382c6 0x1f2414087db0aae 0x1f5428e87df14ca 0x58c28980390fa2) (w 0x2a1c65c868e8427 0x9943c682130696 0x58c28e87df0a26 0x84e3ea80390fa2)) (q (w 0x25540d68b130a4d 0x29943e4821315da 0x1f7c3e787cb0fb6 0x58c28987d10a3a) (w 0x84e01c87d50d82 0x53c3fe82471195 0x1f7c2fa860115da 0x305457a45278a3a)))))))) (q (q (q (q (q (q (q (w 0x1f5c57689551b12 0x84c2ea85db0fb2 0x146c3e7852714ca 0x1f4428e87df0a2a) (w 0x99436081630a26 0x58e6d680390faa 0x1a746ee4213836a 0xe7a132c1631b5a)) (q (w 0x219453f81a30ab2 0x1f3c4ce87d90eaa 0x13bc1e2846907ca 0x144c3e587db09d2) (w 0x2bec228842708da 0x1f7c0b1853d0a5a 0x156435c439f84ca 0x229c55c827510fa))) (q (q (w 0x1ae413a446994f6 0x21f418185590512 0x229c340832f066e 0x2bec228839f024e) (w 0x1f2c289853d0a5a 0x9943ef866502c6 0x27da1cfc0390fa2 0x22e40938a7f078a)) (q (w 0x68c151846914f6 0x219422e866514ea 0x377c3aa84f3114e 0x1f6c49e857f092e) (w 0x9943ef81630f96 0x2cf2234c0390fa2 0x138c1f0816719ae 0x124460480970afe)))) (q (q (q (w 0x58c1cf84690f9e 0x84e3e482131b5a 0x58c24b8ba30ea9 0xf9443c87d8873f) (w 0x845ac4469878a 0x11a427481271ba2 0x1f7c29e852d15f6 0x2f640df869d0afe)) (q (w 0xe7c5d1811d0eaa 0x58c60987d30fb6 0x4763e482130f5e 0x163c13a82811271) (w 0x184422e832f0b9a 0x29d443288950fae 0x1f6c3328161114e 0x4743b885670f96))) (q (q (w 0x1f4c3ec86610f92 0x1ebc1db87d11826 0x233c45a416182c6 0x115c3ba8a508427) (w 0x184424e8ca5026a 0x153a1cfc0791472 0x29841cf84530eea 0x25546f48da7129e)) (q (w 0x1a7429f82130fae 0x1f6433081610fbe 0x1f4c2b387cb0fb6 0xedc3e881631826) (w 0x1dc403c83ef0f92 0x7aa0b0c7af023a 0x1b843668a190e2a 0x191432382d10d62))))) (q (q (q (q (w 0xbf418182670542 0x5841048dbb18ee 0x1f443e587db00f2 0x4743b887af076e) (w 0x293418141618f92 0x29720f5c20910f2 0x19841ef85d31b3a 0x18440f587d90427)) (q (w 0x3b43ef88a7127a 0x304c3e981610f9e 0x67c5d041618f5e 0x87a1cfc0bb0262) (w 0x142431b421f80a2 0x1f5c4aa8d890bea 0x337a234c7cf02c6 0x1854309893f0aa2))) (q (q (w 0x199445385f514ea 0x176c6478633093b 0x1f2c3ed84690b22 0x1dc43e887d902c2) (w 0x1d52234c7c9023a 0xa7c161836b0352 0x1f240b0811d0ee2 0x29ec35482bc89c7)) (q (w 0x199453a81a91a32 0xdac53d86e6857b 0x29d430a82bd033e 0x1a743ef8665114e) (w 0x1f2c3ed87cf08d2 0x1f640b0822102c6 0x4743b887d109c6 0x18d215ec7c90072)))) (q (q (q (w 0x12442ef87df093a 0x1f4427182bd01da 0x58c3e587db0072 0xaf63e487d902c2) (w 0x18fc1b481510981 0x218c60f86950656 0x3b434e853f1386 0x1f4430888a70fbe)) (q (w 0x1f646d68039057a 0x4743b887c902c6 0x12641a942bd82c2 0xd4e60f8695026a) (w 0x125c1fe86170ea9 0xd4c308863908e2 0x138c5eb8b9d0776 0xe43e8853f1386))) (q (q (w 0x304c6d6869d0f9e 0x1dc40b187cb01da 0xaf42ea85af023a 0x2d8465b435382c2) (w 0xc0c0a88647026a 0x18b4144836b05fa 0xeee22e8a3904ea 0x2afc29085191231)) (q (w 0x2bf4181424d849a 0x9d41dd82890f9e 0x24f4432845d049a 0xe43e888a714ea) (w 0x1f7c332897f0fa6 0x1f243e587db06a6 0x17542d7811d0ee2 0x1bc401cc161057a)))))) (q (q (q (q (q (w 0x2194385411d82c6 0x58c08e8549084e 0x36b208ecdad0072 0x4ca0b0c1630ac2) (w 0x4ce0b180390d46 0xe54210819d1475 0x1f42126c7cb0fb6 0x1f7c214824d076e)) (q (w 0x5841fe83fb0266 0x377c3aa84f300ea 0x1f3c08e8471092e 0x1a8c5c7411d82c6) (w 0x1f7c49e81630072 0x24fa08ec11d01da 0xca4453861117e2 0xe435180ed0fbe))) (q (q (w 0x474236851302c6 0xe0c108891881db 0x157c2ac84bd072a 0x1a5c34a82890c8e) (w 0xc844bd8a391362 0x144c3e587db0262 0x1f4407687cf023a 0x4ce09a8cd481db)) (q (w 0x14e4076416182fa 0x30f2076c163023a 0x9943ef86a3127a 0x159c01c836311b2) (w 0xe6076877102c6 0x2e6a076c07518a5 0x4e4181411d8a72 0x936219824882c7)))) (q (q (q (w 0xd44159825f0575 0x1e7c34f89010582 0xd3c608425f8612 0x97c439801484cb) (w 0x99613286a31072 0x1aca15dc69d11cd 0x1b8c262879914d6 0xdac5428cdf1172)) (q (w 0x4fc0c6838314f6 0x157c3328a750276 0x22e215ec8650ab2 0x191c1688289180e) (w 0x229c15e82ff0606 0x15642af866514ea 0x9a442542bd90ca 0x23945578c230ae6))) (q (q (w 0xdac1b48a551512 0x258c01c4329834e 0xd4e5d2836086a3 0x25621b0c0e90ef9) (w 0x1e7c1a143b7887a 0x14a424281c48687 0xeee6df85810b0a 0x109e1048a630d29)) (q (w 0x10f62578b770031 0x11a62c785cd12d9 0x11b633682d10639 0xed224cc69d11d9) (w 0x5145bf43b58a6a 0x12be1698de6893b 0x2b2a271c34f0071 0x20aa284c51d1662))))) (q (q (q (q (w 0x32d431945279826 0xa3450c454f8c76 0x168e1988a80851b 0x13422fdc1bb18b1) (w 0x185e289867b1aa2 0x102a0b8cb9f02e1 0x2a9c4fd43dd87ba 0x1ae666f84be8c5b)) (q (w 0x11be1ec856308dd 0x161a360cc130ef9 0x1aba385c5850a02 0x1c2c219473781f6) (w 0x1d5619f88b88e8f 0x13141db849f142d 0x1abc13881dd097e 0x1dc6332895f0d02))) (q (q (w 0xbaa3baca171151 0x1e3619c890904de 0x24fa3d7c0150f11 0x271c31b47c98bea) (w 0x1f3e60988388f97 0x2ab23e8cc131075 0x3bc30b47d3887e 0x185e0ee89c10f4a)) (q (w 0x269a3eac3370dc9 0x144c4c747d783ba 0x11c01c47d78fae 0x14f42968012808f) (w 0x1c2c67285868fb3 0x186c1f285c48e17 0x1f7e19a87cc8fb7 0xe3a3fec53f1bc1)))) (q (q (q (w 0x1ade0b386b700fe 0x212e4428d7d125d 0xb94174813f1a45 0x218e1658003110a) (w 0x24bc093820109e1 0x21dc0be44f1910a 0x2f2c3898711038e 0x12bc18147118006)) (q (w 0x88a257c00305fe 0x2fbc3f442238596 0xc19c8dc2911f 0x372244ec0f501fa) (w 0x44c01c48a98956 0x22f614183669157 0x12ac1bd82ed0d1d 0x2fb2176c66f0a5e))) (q (q (w 0xe643dc437b8aaa 0x293c2b945558f6e 0x33241c648cb8aea 0x4c6ac47d98fb2) (w 0x236644587b891a3 0x13a2473c49b1375 0x33f423348ed99fa 0x3674476446787ca)) (q (w 0x23f60988c2091db 0xdaa489c66f1b2d 0xa74573491d950a 0x234600c88d09267) (w 0x13aa49ac93502b9 0xb7425b44eb973e 0x12de0cf87b085bb 0x16042448561165d))))))) (q (q (q (q (q (w 0x1eea244cb3b0b0e 0x275459749399826 0x256669c84c892ab 0x144c5d4495f91c6) (w 0x278c5a6872c92c7 0x354a089c86f0226 0x21b401c496d86ae 0x22121a7c32b069e)) (q (w 0x21943e3486d831a 0x161c67c854912fb 0x6ec35184910b0a 0x16140dd89d28b0b) (w 0x2dba2c2c9390d46 0x15c42b784bd034a 0x17d40f187be931f 0x2d0445c81e38d6a))) (q (q (w 0x144c28d8bed12c6 0xc8409d813f131e 0x21ac14486630c7a 0x29544b9869711ca) (w 0x2abc43987c71ada 0xd8c3e187b30aae 0x11442c287bd07de 0x23146a68038933b)) (q (w 0x35b43dd88c10d1a 0x1a5c3e38c130cc6 0x26863dc836310ca 0x16143de85570a26) (w 0xe45cf81669347 0x1d4c08a8caf0126 0x268c2b8819b034a 0x16143de85570f72)))) (q (q (q (w 0x28943b7499d933a 0x16143de899d1347 0x1ef42ab89a0933b 0x34a44be49a18b0a) (w 0x1ef42ab899d1342 0xfda4cec7b90b0a 0x78c47b43f78ba6 0x146c5f689631682)) (q (w 0x1f04309898f0a26 0x804024813b07ee 0x1844331863d0642 0x1a5c472886b12e6) (w 0x21cc3e38d6d14aa 0x155c4ce8aaf1272 0xfbc1b187c30f66 0xe20f1c5850f7a))) (q (q (w 0xf6413d43f79146 0x190c2ca896e84f7 0x24fa2c2c0fb0c8a 0x147453f8bfd144e) (w 0x16562a9854b0cca 0x1ecc194c5570651 0x48401c48a38f86 0x258e52480388243)) (q (w 0x274c597853b19c5 0x12662468498931f 0x158c242853f0de1 0xb5e16b8038933b) (w 0x58a4d0c5170ae1 0xc2401c41638412 0x123e2478c908613 0xe24d3c5391351))))) (q (q (q (q (w 0x5145d549a99aca 0x7b60f680389383 0xe2193c3270071 0xbcc01c42f585ea) (w 0xd361a6803885e7 0xe208dc11b0071 0xbe401c42f785ee 0x49616d812485f3)) (q (w 0xe2083c1070071 0xc1c01c4117822e 0xc2e1858038860f 0xe20f8c1f10071) (w 0xd1c01c42d585aa 0xd261a48038868f 0xe20f9c1f30071 0xb6c18841f983f2))) (q (q (w 0xc3e16d830e8623 0x7fa0fdc2db03f5 0xbbc01c41ff85b6 0xd761ae803885df) (w 0xe2437c86f0071 0x278c01c49c39412 0x27264f88038938f 0xe24e5c9e10071)) (q (w 0x27b401c427784ee 0x2786525803893ab 0xe21bcc3790071 0x283401c49e39422) (w 0x1d663ac803893db 0xe24f8ca150071 0x2dac01c49fb9726 0x28365b880389413)))) (q (q (q (w 0xe2460c8c10071 0xb6c0fb48939126 0xf9e1f3803883ef 0xe22e4c5c90071) (w 0x149401c41238246 0x28465fc80388a4b 0xe250acc0d0071 0x220401c4a1995de)) (q (w 0x43e08780389103 0xe237cc6f90071 0x30b401c4a27990e 0x205640a80389463) (w 0xe212cc2590071 0xb6c5fa426184c2 0x42e08580389467 0xe251acbb30071))) (q (q (w 0x2ce401c4a49967e 0x293657480389497 0xe21acc3590071 0x22ec01c49df93be) (w 0x293e54180389177 0xe201ac0350071 0x33ec01c48419082 0x131e263803894af)) (w 0xe2467c2db119d 0x2c401c42f185e2 0x193e32780388163 0x47dc8fb0071))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,1031445275377049801),(4,15034212557),(5,9335083936125573103778),(7,1013422626838839429),(9,119860593524869),(10,138550613057660),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,4706086068968265568331064403099785),(25,8301994201055870787732),(26,9335079445718407217204),(27,116561655931021),(28,1474612),(29,70126147164364328548991125),(35,8412152194057900466201),(45,1108007568553951367),(49,454914145604149284),(50,391835709717291015),(53,101715026550825),(54,382828509992763397),(62,178283314408939000453610389508),(67,8781690628810659381398),(68,2211045120614873819911350741155844),(78,67076719501344),(81,8117490733720645304465),(82,9445777915214869012642),(83,139102516822212),(85,7674714813513627435144),(87,1153060608197230779),(88,4361203381411245748106015319760948),(89,262471701406026817888745537580),(91,2535563672762438451610998977085456),(92,1013431976714641553),(93,4362567705),(94,7674750867053080682629),(100,963875879145406512),(101,999917328669024391),(102,515045322516465976012119834758),(104,1013431975439507609),(106,309517956776590750106926620691),(112,1108007568822427798),(113,8265145764850865651860),(114,1153060606585610265),(115,127008962699471),(116,434201),(117,70126110207823587592184006),(118,40133852315665),(128,1382790495990665293686189290620777462394667014),(129,108312969494662),(131,84122639949876),(133,684629065969598488),(135,7859213796492155445300),(137,3914970574576809875125515060396072),(139,84122639835188),(141,117108257234996),(142,1013431976244936849),(143,35738221912096),(144,14295408692),(145,66498779337645338905329716),(146,7822104116319625445429),(150,47833453633555),(151,262470492037476332790977060868),(153,40133852299271),(155,328798508603850769),(158,959372835851280534),(160,7859141737247776252037),(164,1013430876397371517),(165,1139534415078768788),(176,32039928803546089866338324),(177,56630687637529),(184,118210788565045),(187,122608030015634),(189,8302025743298712903840),(190,32039928803546089866297350),(192,1013428127551135879),(194,1008926177124515936),(196,4501275802401721557015),(201,1013427024415604872),(202,9445872500153832145056),(226,981902380337037398),(227,15089819494550180372486),(228,70126220951342272520454278),(229,56627600588808),(233,139103590490275),(236,486444289657118765),(241,110513871978536),(243,10773132750418941878276),(244,10773348923201055662084),(245,122060219932713),(246,95119098552372),(248,92919806599220),(249,125905424130100),(250,7933005276386017091719),(251,70126147096801535897665589),(252,125905155432500),(253,774711505958502453),(254,1026915284316102788),(255,1026915284114505781),(263,10939588632),(265,1071983719807115465),(270,95668787273862),(271,126455515504777),(273,35738154868777),(274,53330676359185),(276,1013431976714641568),(281,1139534415213011140),(282,1139534415213011077),(283,14647097636781151133702),(284,11073396756),(292,8043748802220925706402),(293,22542538678277),(294,8043748803320638677191),(295,53331616145440),(296,1769972931565568044),(299,1564845),(300,139104999972916),(302,454917444139106381),(303,9335016377732310442070),(304,1139534411789926452),(305,102266259734690),(306,7896075757792915562582),(314,4095636594410358423596),(315,9445872477611964604468),(317,7933032307332046069895),(319,76473265967258962538922144),(322,1826854),(326,14647012061239996260375),(327,127008962617545),(334,14647043593583743614985),(337,4362461201),(339,7785431311701242953865),(340,563005484463398985),(342,4501496501875354517541),(343,1139534415212847257),(345,1139536612759576738),(346,102266460979345),(347,8449478080004202217634),(349,9335124485567065891024),(350,4612163446722032844865),(351,328789163828871193),(354,7379454313387733991444),(355,4990042279903893536822650238845076),(359,8194355953691415560143200380420102),(362,12550823988),(363,12013690932),(364,1044958822098567304),(366,302086991699690587105714937893),(374,5132058767558347808823805551747237),(375,103916265316404),(376,1139503625396551732),(377,846777896961998900),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(387,106115288604724),(388,106115288473652),(389,101716168220724),(391,105565532782645),(392,105565532651573),(393,4094124057),(395,59380406665284),(396,4094124054),(397,12886237208),(399,127008962273404),(400,1007638),(402,1031441426146336915),(403,106114818711604),(404,58280626372673),(415,68726255534125),(416,74357719596928504702484630),(417,963876435814367318),(418,110016824832371831576494100),(419,12685107252),(420,139100906020916),(421,139100905914530),(422,106115557072948),(423,106115556352025),(424,869298643609600052),(425,77380587498746593379098772),(426,1108012517295775942),(428,6789185535631103828020),(429,9445746390018014355616),(430,16980090932),(431,441403896880578610),(432,117657945423925),(439,11878801468),(440,3800484189480675614761),(441,68726725238869),(444,633901771793477289898155343924),(445,123314344747337199144050754),(448,80273342496835),(449,262470492295739760873408970758),(450,60480052338695),(452,216060880781411),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(459,454916893846347846),(462,454917443333464069),(463,563008231967301657),(465,11953868503918762827780),(466,170158797759864815615706548080821821030404),(467,11953940565911115702276),(468,117111747322004),(474,1013427027905249413),(475,68727664648261),(477,77379554490086215795343446),(478,954875284611965060),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(486,463918595274252313),(489,2150158273188931589491075288940550),(490,98530332314965985013850118),(491,12027736550504854511622),(494,8560226112736668975239),(497,14647097636780345860113),(499,990910129816936500),(501,3394583752918373408805),(502,633901168695811224612172914893),(504,3394583760616297144391),(507,833201118925619224),(511,334877398370301189759007104410694945407108),(512,1071986468787331217),(513,360328106927792153),(515,1040453574143418518),(519,69218862422775455957721223),(524,1139536614907412668),(525,8449622213886123122823),(526,1567320846489067599),(527,123160269398222),(528,15053020595190753755202),(530,923326993851793540),(531,7382818857),(532,8389255239),(533,932334193106534532),(534,68725651497020),(535,986377388634980484),(536,563017030409134125),(537,119860593524899),(540,51132458672198),(542,9076811512392852275335),(546,1044961022799651021),(548,139104060350657),(557,499943544405434436),(559,77379554481079565893968025),(562,71939794170730649237487797),(563,609138741206458775317956386984),(564,127008962420909),(566,4027015194),(567,71939388270291888180371598),(572,563003284902903825),(574,101553347930352102320373776),(579,76473007717344430653874309),(580,633893310309003800503710384168),(581,1044947826982289544),(583,8302016734450324480084),(588,139103322226893),(590,1040449725516685447),(593,10773132750418941878293),(595,14757823148216879308818),(599,477405752508727300),(601,9224371956932157210771),(603,864783490116493337),(611,4787215711312250152694669764755508),(615,1040453574143418566),(618,262463237744544753136515039236),(619,954875284611965077),(622,55531914371117),(623,1013431975708008608),(624,105564056264806),(625,12953559092),(628,122060220711062),(629,1108007568553951285),(631,1013428127551529110),(632,8560329703775375245365),(637,2150170652589545835751205056823317),(638,127007083225174),(639,117661972496408),(641,436862909092601864),(642,56631425908743),(643,9076807008792956420246),(644,2535563674273743300080222297292806),(645,328789163828887559),(646,1108012517094449353),(647,4362567697),(657,262472305979671137239970709570),(658,139103590686772),(659,14363033684),(678,53332421550112),(679,77379960363500628967030958),(680,68726725025851),(682,7822320299544079278120),(690,17593863946245),(700,76472860093845647872565441),(701,1139548160517742812),(706,454917993894682649),(710,2474706541639984282934696663859250),(714,2535563673971511890216412789653570),(719,633901773084934054531940548796),(721,68725651234869),(732,7181492262),(733,3800484196624749502471),(734,50583239294995),(735,129757943210147),(738,1071984270166769830),(740,1031417233669251124),(743,1040457422434017446),(750,1139534415078727881),(752,490945691066671136),(753,88255274414892394825711620),(756,58830650777673),(758,4612176961917619044372),(759,105561505751093),(760,35737282355232),(761,454899300049461268),(765,1153045214564884673),(766,1639370194458083372),(767,1639378441399271468),(772,1139531664957227170),(773,1008885487811174433),(775,1135037413527748780),(779,64379912066941720128299049),(780,1648378493358686254),(784,131407076245678),(785,1139548160719028412),(789,463924642991120452),(790,262473817284528615862038634516),(791,1139534415548457120),(807,959372834441994292),(815,69823915677937124003561619),(820,68726054076475),(821,761947),(825,9076816018191838306482),(826,8560329705424642711685),(833,68726725247036),(834,3911146639524423548953),(835,9482766002593493065876),(836,77380587570808036982833302),(845,60755606796095324622602388),(850,436891499951816712),(851,1751936540138848260),(852,40134322102279),(853,1769950938648330244),(854,1787965337157812228),(855,414377898519330836),(856,1751958533056086060),(857,1823994134176776196),(858,1842008532686258180),(859,522459663977772105292355616913),(860,20771337580031890126993015319470374932),(862,20771337619641134942900394858547036164),(863,720660062952030231),(864,14362542104),(865,3252501),(866,37782953708079925550268453),(867,3318037),(868,3318043),(869,3350811),(871,3219749),(872,3252517),(874,3350821),(875,262474118076930293647676858374),(876,252559716987521837668862312452),(877,8275532635339926829490472726577196),(878,14352044320389790793794),(879,14499618272979467206722),(880,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(883,32038674262801896899411984),(885,1176501089039917271056484411686916),(886,563009333827764284),(887,37480611406061045989883948),(888,1013431976714698945),(890,3350845),(891,1044958822098583748),(892,564565040003231436585586163764),(893,3252549),(894,2662693),(895,68725584339012),(897,3252551),(898,262472305868950137102397882384),(900,307041169819187842248950251586),(901,77379554427031419408810008),(902,14610298737421724516418),(903,14647120165776485146642),(904,170161456337592939680122175484356727316486),(905,224307217989731),(906,454917444138770437),(909,1040455223410761924),(910,50583239565331),(911,3726683708984293662752),(912,549710364806472495737670254724),(913,2515281263158676100723159224303636),(915,80273342496875),(916,901179),(917,3285359),(918,756685010740740136),(919,1026900988382969956),(921,900800198816596040),(923,414377898519330841),(925,954843394345042004),(927,274853519207743932435632537604),(928,864771401797632064),(929,1134987379439861884),(930,1819515279198765102),(931,77379554427031422361690272),(932,963850593599782998),(933,1035908187637710950),(934,684627416702812184),(936,14362869824),(938,20771337619650807530179553494445801518),(940,1026937826451808308),(941,1008886589873487968),(942,900803498021822473),(947,139103657795686),(948,1040445876622377156),(952,2535563671553217452557745042825236),(954,20771337617172509157238693219583508524),(955,71335183677961896652873934),(963,68726725271643),(966,68723033874452),(968,4094124070),(969,49268339290218264353120281),(970,1139536614907257008),(972,68725181653069),(974,1139540462862303419),(976,127558718431395),(977,68723839246368),(978,486444288650321940),(980,117110337724468),(981,1044962120431878238),(983,138550612819992),(986,454900949786730532),(994,130299040931876),(996,15905824860),(997,1153051260939010170),(998,454900949786730537),(999,15034138720),(1000,15302574180),(1001,32946327961800135946682374),(1002,123617277219031559224901678),(1003,7858875980883054469161),(1004,8302030241950000758918),(1005,1044962121573064870),(1006,17614218278324869805420976600061706248),(1007,4612140919377510178857),(1008,68726724976693),(1009,1040455222470844551),(1017,110016861820443818581393461),(1020,2150098844208105591415721020260358),(1021,684627416702812213),(1022,1153060607928959121),(1024,712754),(1026,4026966036),(1028,122060220211335),(1029,16980222145),(1030,486444291267928137),(1031,8523395679379461947524),(1032,16912310364),(1033,1013431976714305681),(1034,55615199843208263807606836),(1035,16783227632360673197199995386305126420),(1036,1153045214430683343),(1043,292763115857453076),(1050,14610321264214611951655),(1056,139100570148916),(1061,30830043609106845318397956),(1065,1918569482702643314692),(1068,633901768398830479986183807017),(1071,262463237744585285533027155974),(1072,1139548160517644476),(1073,32039670459043319678009362),(1074,1024094),(1075,139103322054809),(1076,563009333223923780),(1077,770131),(1078,6375776289),(1079,106113140850740),(1080,56629546762262),(1081,1024097),(1082,3355828265),(1083,119688268305299409180672066),(1084,6912786473),(1085,1013427026496077977),(1086,770070),(1087,8523265057948307865736),(1088,140754468642868),(1089,9445872506202152935572),(1090,434198),(1091,712757),(1092,589329584920792348176835461254),(1093,712789),(1094,563006032944046133),(1095,9335011873581047660608),(1096,1013430876196044895),(1097,990909030103982132),(1098,4612163456067411910716),(1099,1139536064882180192),(1100,1139538264443338948),(1101,9335083933376794034340),(1102,309517049491786097645614063637),(1103,8389509214),(1104,88255311515560969450618884),(1105,92365486825512),(1106,1013427028241260745),(1107,1024110),(1108,14698586260),(1109,10268876852),(1110,3557064724),(1111,138003139313814),(1112,1153045214430568608),(1113,1139548157295566941),(1114,1153060608197492924),(1115,1153060608666992819),(1116,262470492037476332793191841836),(1117,103366442246196),(1118,35738154819623),(1119,7933005284632488460420),(1120,9445872513898734166068),(1121,959356339216719933),(1122,120960709206164),(1123,454903698095767557),(1124,125908377215139),(1125,2515281263460686172177734709035040),(1126,139102516822164),(1127,9335092958717722034229),(1128,981900731069595794),(1129,1153060607593390268),(1130,140754468577468),(1131,9297843613625530097688),(1132,116559507546152),(1133,7895931627206777421888),(1134,88520954478656),(1135,633901772789227628772026916889),(1136,720660063086346249),(1137,8302030245798761267240),(1138,794715),(1139,1040455223410810963),(1140,770099),(1141,720660062951104521),(1142,74357498236003469619675304),(1143,46733808001044),(1144,12819341479),(1145,1139532214645293120),(1146,8781695137908314874032),(1147,33551491928950896100589612),(1148,68723436593188),(1149,7121289979352054923316),(1150,4362280968),(1151,7416460413525734768776),(1152,9445872482560236716185),(1153,141304223498304),(1154,8389361724),(1155,1044945627622547465),(1156,8389492796),(1157,15905824828),(1158,121510061416542),(1159,7121289990348647751840),(1160,828750302635163781),(1161,9335183022465476051148),(1162,105562780213273),(1163,139103590645953),(1164,274854729019115366590001463342),(1165,70126147164355522254413862),(1166,67074571755552),(1167,123709890871459),(1168,454903699236659205),(1169,2150190453584585897409895756611588),(1170,95668719894569),(1171,959382182504931349),(1172,4026966052),(1173,1153060607929049303),(1174,6912614447),(1175,434214),(1176,69822882403525879189782660),(1177,2150175607069490878457444177166345),(1178,64080447785769358057480214),(1179,486444291267928132),(1180,14362673192),(1181,2056286),(1182,1826941),(1183,8389492828),(1184,486444289657053225),(1185,8412616123095850721344),(1186,360328107062009881),(1187,53330676416537),(1188,454914145604223049),(1189,9445602263833211363488),(1190,77380550686333686760472748),(1191,454910296508121096),(1192,6510313504),(1193,328801260268757017),(1194,77379554472067416219451432),(1195,77379554458557169306640404),(1196,8449599697538059485390),(1197,81919790981188),(1198,130300517498972),(1199,567044548113797287115417255976),(1200,1013427027905618080),(1201,123709488275508),(1202,68725651431484),(1203,563000536661000252),(1204,35737685065773),(1205,127007486189734),(1206,9445872497405590012097),(1207,382835108740366361),(1208,454916894853079117),(1209,770086),(1210,990895282383364229),(1211,756683907134595081),(1212,77380587552798587014054061),(1213,311321),(1214,138549740159016),(1215,127558851682329),(1216,1153060608667197501),(1217,3557081110),(1218,8560320698775009263749),(1219,328785314934104086),(1220,14647012043646870560774),(1221,9335092958719869878472),(1222,9445746396066402181280),(1223,633901772974222062140492349480),(1224,563000534983155732),(1225,125908847075461),(1226,66498779337643682792120370),(1227,3726571094801937383449),(1228,130300517253180),(1229,56630687899673),(1230,1139534415212961985),(1231,117661972824128),(1232,563003286044237856),(1233,92369178075176),(1234,1153060606586691777),(1235,1013431976244928672),(1236,7859182273493183176756),(1237,118211795779732),(1238,10805059644),(1239,2089301138439589272497593195503620),(1240,409625),(1241,328789163828887577),(1242,5839044630),(1243,6912925737),(1244,1013420430366113928),(1245,1040455223410835663),(1246,1108009218089869510),(1247,454910296507842580),(1248,8523364153085175996551),(1249,9445602261634053832756),(1250,544757998046121431976292982854),(1251,846777894210412596),(1252,968391031027605556),(1253,633901771609009806824627011636),(1254,1024087),(1255,9445872500153832251552),(1256,1013427577928990736),(1257,1153045214095073440),(1258,1022420481855488052),(1259,1153045214363574432),(1260,905324690909896837),(1261,828750302635278469),(1262,117107921231941),(1263,1139511871801598004),(1264,139102516822068),(1265,56826302378620841930293300),(1266,1153060609606852796),(1267,76473118393301974413525168),(1268,9076843046387410083975),(1269,139103590449315),(1270,963868736682508340),(1271,1139516819536814132),(1272,633901773084911518939671232564),(1273,9445746397715199697049),(1274,120960574963845),(1275,1013430327111630998),(1276,1040457422433992870),(1277,8449455555407921709108),(1278,60480052568111),(1279,56631627399206),(1280,1139540462862303355),(1281,56631627472937),(1282,32039670540121858879045636),(1283,1062975421309067428),(1284,9445602263832808652852),(1285,1139540463198052540),(1286,7268863942936511954996),(1287,981897982156210240),(1288,140754468692020),(1289,382843355748802580),(1290,7932928701997742448692),(1291,269902968788186869195566759980),(1292,55615199843205515028537396),(1293,2147688468),(1294,1153045214564941969),(1295,1040453574143418569),(1296,12684599388),(1297,770073),(1298,794649),(1299,7859218291844841676852),(1300,37480611392548597437677612),(1301,403595656811166602008797437958),(1302,129757876101316),(1303,3726625148993387438100),(1304,465521071410221934949739954200),(1305,8264825944947502260245),(1306,9335065917327406268468),(1307,15089914069593136472110),(1308,204819),(1309,15089819498399343575065),(1310,1108007568822427783),(1311,53332421550148),(1312,454892702778163205),(1313,88557542911920581306949641),(1314,25389877416323669033009156),(1315,4612140933121606918180),(1316,626465669077027705844537655348),(1317,1139534412125511732),(1318,123708011520052),(1319,139102516609076),(1320,262471096758649569837196713990),(1321,56631426072617),(1322,901217),(1323,8560320698774203703348),(1325,1826967),(1326,8781695141208057897161),(1327,119989577323913041765015622),(1328,55531042119757),(1330,139104060408001),(1331,3726625152843020312601),(1332,121501739794452),(1334,794683),(1335,22542136057863),(1336,4575283464424686755886),(1337,563003285440167968),(1338,68727664549933),(1339,32038895677780574549164076),(1340,120960574963733),(1341,68723839295520),(1342,68010121102126211715899494),(1343,68724644716614),(1346,8187682863),(1347,9335115471767049961634),(1348,6308634671),(1349,2150098845719447346883892655210500),(1350,876638),(1351,6510313497),(1352,8560329699926614810760),(1353,37480722203628425615786028),(1354,12684107808),(1355,14765695123),(1356,401455),(1357,1071983720276877513),(1358,70126110207819738898407560),(1359,563003285440069692),(1360,32038895664264827462058000),(1361,981897982155882520),(1362,6510092348),(1364,9076798001593969737874),(1365,32038895623730781414014992),(1366,25390246441303524251942918),(1367,770107),(1369,4501446957881608257557),(1370,1918569481602930360324),(1372,35737282281494),(1373,77380587354569825738973252),(1374,68726255427661),(1375,68725651284027),(1376,170161456337575601869779096912309474443270),(1378,463926291318824992),(1379,1035947774888738918),(1380,59380540940324),(1382,463924644064911433),(1383,463924644199129120),(1384,56631627014151),(1385,20771398479259925572409339057071931438),(1386,990910129817288852),(1387,1639378441399312433),(1388,59380540940356),(1389,55531578957860),(1390,1044948926493917320),(1391,1153049061915754607),(1392,74356870952116172952322182),(1393,8560194582591139094664),(1394,1139500321626857493),(1397,5608467797629437747233),(1400,1153027620096901265),(1401,563017029738209340),(1403,2550317075),(1404,8389042221),(1407,55528894308372),(1408,74357498236005667501834374),(1409,14942245541958624911366),(1410,8191322751508778467462),(1411,1108003719927685270),(1412,117111143178387),(1413,123709353918617),(1414,1153060609606910145),(1415,436889300592959505),(1416,436893149622231072),(1418,15089670863666976956420),(1419,119861130412236),(1421,1765472083670319150),(1422,1108007568553951303),(1423,1067478469435760772),(1424,6912622639),(1425,67076719616081),(1426,37782916814587380084842549),(1427,454917444139032612),(1428,562985690569318417),(1429,139103322226833),(1430,436895898267099168),(1431,981897982156013608),(1433,563017030878896181),(1434,66498963705999737239036052),(1435,75318694191124),(1437,9445746393866841956512),(1440,1153060609606852828),(1441,382843355748802585),(1442,1044961020786016365),(1443,98531217821736868141146180),(1444,130298906689604),(1445,549492486155345988),(1446,828750302635262087),(1447,756688860038086696),(1448,129757876101284),(1449,1108003720128938134),(1450,10810269458237556883522),(1451,120960709206212),(1453,9445795938959898312873),(1454,454914145604149268),(1455,1153045214564786336),(1457,9445746396616157946057),(1458,1040449724912705683),(1459,47830433693704),(1460,8301827550826086908040),(1462,4899151889),(1465,1153060609606779073),(1466,8265109703064537825376),(1469,1108003719121936531),(1470,1153045214564941977),(1472,4362469393),(1473,8275485592711776536339048928231490),(1474,77379554359468630516039833),(1475,589329584920792349826102902918),(1476,123709354033300),(1477,77380587498711402630520873),(1478,75319298277412),(1479,1153045214564942025),(1480,120960574890117),(1482,1139534415078629529),(1487,1237045),(1489,4362412049),(1491,120960709206169),(1493,1040449725718405270),(1494,1031441426750709908),(1495,1237042),(1496,15906349181),(1498,117112082899092),(1499,139101174309017),(1500,869295893421129864),(1502,122060220710965),(1503,8781663611061588770958),(1504,1153045214430617760),(1505,53332488609865),(1506,563000534983155748),(1507,6912647209),(1508,14905446628856040955950),(1509,67076786634805),(1510,4362469401),(1511,954875284611965093),(1512,382835107532316694),(1513,1031448024021835924),(1514,1153045214564819104),(1515,1139538264174731440),(1516,1153045214564393105),(1517,8560050449808729710601),(1518,1139538264443338916),(1519,1153045214430625887),(1520,1139541011276013700),(1521,1139534415213011092),(1523,954843394345042007),(1524,8389402711),(1525,1139528917520589001),(1526,123314344747336099095494722),(1527,139102651064473),(1529,463926291520200745),(1531,463893304023654407),(1533,9445872504003733455012),(1534,563017030140862524),(1535,1040457423105220809),(1536,207996898847158476719700115462),(1537,123709353959617),(1538,5838782483),(1539,563017029335531597),(1541,56631627382820),(1543,8301904129062719357064),(1545,87),(1547,981897982155816976),(1548,68725852823612),(1549,563017029805154349),(1550,1040455223679312073),(1551,901142),(1553,53332622811168),(1554,8412679160296561352741),(1556,2150158272886700134584118252052486),(1557,71335183682455599869984942),(1560,6912647215),(1561,454892702778335252),(1562,9445746396615688069273),(1563,8191322730618124664967),(1564,7449518127),(1565,309517049787042102961597030453),(1567,1008890439170834528),(1568,125358688600164),(1569,990909029500002437),(1570,8117526773515532419205),(1571,8389271631),(1572,1153060608667295932),(1573,905332389907341448),(1574,1958013),(1575,123709823656081),(1578,70126220901798828529885329),(1579,67077122302031),(1581,11878801440),(1582,454892702644117512),(1584,9076870068535266394247),(1585,454896551270432809),(1586,6912622633),(1587,3355615251),(1588,562979093835259945),(1589,828750302635278483),(1590,828750302635253896),(1591,36876037932891126331031596),(1592,6912548889),(1593,454899300049502253),(1594,37783433332423694330839084),(1595,56628070391816),(1596,6510313552),(1597,122106119944511073196294188),(1598,7896021699202881994838),(1599,6912548886),(1600,980486293956976729561779175490),(1601,130298906443812),(1602,68009936535594184767242373),(1604,7895967656007152246870),(1605,454910297112125460),(1609,15089819494548301324294),(1610,1368089),(1611,3726625148993857298457),(1612,292763115857379348),(1613,1013431976714576032),(1614,14905203422929881440260),(1615,563005484866117705),(1616,1139534414540709913),(1617,15436791910),(1619,37480611550193828399530053),(1620,418877101442629640),(1621,463926292661289037),(1622,68723839246353),(1624,141302344679488),(1625,67074571862063),(1629,9076843046387410395302),(1630,1139534415548121233),(1632,1139548160047980764),(1633,1139536614974103716),(1635,35738154770449),(1637,139100905013300),(1638,8187666471),(1639,144296839372810255352891677163454158020612),(1640,138552828133500),(1643,905311496300576901),(1644,3136216737647807332357),(1645,70126110248358183530209478),(1646,126455716831366),(1647,2535563671855448907461402672087084),(1648,32947139744644019507281964),(1651,77378373727307819205804185),(1652,1044936280432255139),(1653,168797668312495663247319598601769736323138),(1654,37480611406061045989883941),(1655,5354754227835731798084245444935684),(1656,463926293466570784),(1657,97309530816520),(1658,436889300593090577),(1659,486445391383273513),(1663,981897982156275784),(1664,5192923327529889717900547305373858),(1665,557140121105158536195325837472),(1666,1153060609606770876),(1667,2515288691101253948370709012561964),(1668,9298127371192272715900),(1669,139104060399804),(1670,9335183018066892357672),(1671,2150098845719558045365482201071620),(1672,391853302507315220),(1674,1153060607593136290),(1675,9445777914665784180911),(1676,328798508603834385),(1677,1139536614974365892),(1682,1153060608063275196),(1683,1013430326977274009),(1685,16980287635),(1686,1153060608667197633),(1687,328785314934104084),(1688,139103053307988),(1689,262471096758649569834780794900),(1690,1026935627428962436),(1691,32989308690452),(1692,1031444175731146949),(1693,887264655956156457),(1695,3099161103420054618116),(1696,3557154857),(1697,139103322153120),(1698,139103322153113),(1699,633901772974222060490687414333),(1700,55529364168745),(1701,56628405936150),(1703,563003284903239712),(1705,9445872497405590012092),(1706,1044948926493933704),(1707,77379960354481335419928750),(1709,9445872493553204494360),(1710,959350293513273368),(1711,1153060608197492830),(1712,262471700520470493116602925062),(1713,7674750867053080682641),(1715,454889953395261445),(1716,238713322386694149),(1717,120960574849177),(1718,1157564203729944616),(1720,119860794826885),(1721,12684894273),(1722,1153060607123529837),(1724,119860593524843),(1725,1108007568553976006),(1727,1639370194458026028),(1728,1753251),(1729,9076811512392852299977),(1730,3726571094802340061209),(1731,88512363921416),(1732,486445391383535689),(1734,22541666271249),(1736,32038969482763569973108758),(1737,1139534414541824193),(1739,981902380739707084),(1741,8781690632659889864870),(1743,8486484173537817460935),(1744,122060220711091),(1745,74357129229031411410845828),(1748,1108013067185733795),(1749,1044962120633180246),(1751,269902968640626434002379194434),(1752,1044941228771451043),(1753,2150148367250544283765036835766278),(1754,463926289976598566),(1755,139103724937380),(1756,1126035161202991267),(1757,463910896545333273),(1759,1153045213960839328),(1760,59927746158624),(1762,1108009218089869462),(1763,8560158544446459527332),(1766,532376483951850966704941203551),(1769,463910898357043207),(1770,6912417799),(1771,1012660644502629783810252873734),(1772,454915245585637449),(1773,807167736395659413864101257225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2670142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe234dc2db0d35 0x371c01c46878d0e 0x298e584803894b3 0xe2243c4870071) (w 0x119401c4a6b9a4e 0x5600a803888cb 0xe2018c2db0061 0x1ebc01c41418282)) (q (w 0x97e12f803885b7 0xe23d7cc7d0071 0x11a401c426584ca 0xade15b803888d3) (w 0xe2176c2ed0071 0x23bc52040398226 0x191c4b741138742 0x9e01380250982))) (q (q (w 0x6545e089130d19 0x6ec29f86a106ae 0x4fc22e8ac08743 0x1a54432832b0276) (w 0x1a8c160837f110a 0xc3413282cb0cca 0xe8466887ff107e 0x99652683610376)) (q (w 0x144c43285491935 0x23be0dd83a119a2 0x3441848a191039 0x285c38683e30efa) (w 0x9943dd87ff107e 0x11742a4868104e2 0x1a5430884010ec2 0x23bc49f85f50cca)))) (q (q (q (w 0xe8466888650ab2 0x89c06240d19056 0xbf40c8818d018e 0x301c221864705fe) (w 0x9943dd80d10f32 0x1844200876110ca 0x24fc2fa86650d2a 0xe84668882b11de)) (q (w 0x24bc44e8770818b 0x1a54432845d018a 0x9943dd87ff107e 0x334433288ef0d02) (w 0xfea062c82b0742 0x22b2063cc470852 0xbaa068c0fd03b6 0x20ea0c8c0fd19b2))) (q (q (w 0x1564168844115a6 0x26c434082b70abe 0x1994074890910ca 0x210c1a182810526) (w 0xdf41bf832b06ae 0x1ffc3cf883f0376 0x210a0edc2c10d46 0x7046a183bb127a)) (q (w 0xc1a113c6a3018a 0x89c3be81db01d2 0x4c460f41db8f76 0x9965a68748844f) (w 0xbda149c32b05ed 0x256215bc2d5068e 0xcbc3ea43438952 0x135428586b2868f))))) (q (q (q (q (w 0x3845cf81228743 0x1e9c254843d137a 0x15fa070cc1d0ac2 0x132c288849102f2) (w 0x12a42b080e10c96 0x11bc3088c1e81c3 0x132c06f874b00aa 0x26ec1ec8127188a)) (q (w 0x37e25484ef0902 0x29f21ddc4a91149 0x37e1dd80df01c2 0x51c6e2824d09d9) (w 0x62070cd83087a 0x9361f084ef13ee 0x83c264838b028a 0x12a40a78c430212))) (q (q (w 0x6206fc3bb01be 0x5e43138511177e 0x12445c7857f0826 0x934272804f00aa) (w 0x192c1dd84a907c2 0xa7c2ef8ce882f3 0x1d046198bcd0f16 0xe2c60182cb0622)) (q (w 0x13240bc874d0e5e 0x2e4407780070952 0x38406f810d12c6 0xeec25480df021a) (w 0x199463a4007918a 0x2d6a070c2d101bf 0x1a0bcc6a30582 0x14ec12440078a72)))) (q (q (q (w 0x24842fe43bb8a56 0x1b8c3c387310d66 0xb4453f88f70d62 0xc0c17f85b50422) (w 0x219451c88a70c2a 0x195c26b82f68803 0x2794005889b0896 0x110e1ab869f116a)) (q (w 0x282c11a8be10465 0x3a44b14235800e 0x135e32882f488df 0x1e3c1248d55141d) (w 0x81c09f830089cb 0xe6452380628a17 0x180c2ec85a48a23 0x5140b347718756))) (q (q (w 0x41421247878106 0x157c13a47d58222 0x229604e88b89137 0x1fa44d481b30fd1) (w 0x1052462c7e909c6 0xbd2477c5d91ae2 0x312442149138592 0xbca4acc32b066a)) (q (w 0x20e24d4c35d1156 0x20fc01989bd8652 0x231408d87ff0f3e 0x49c03f816a8067) (w 0x1d245d182ff0ec2 0x1eec0fc82c905ae 0x22ac4fd82f905e6 0x22ac0b748c58656)))))) (q (q (q (q (q (w 0x68c3b0809302df 0x5924fbc81d0336 0xda40cd89fb9156 0x283e2e48c89118a) (w 0x53402c836f0475 0x7cc2e48c89141e 0x2da441c4059918a 0xda43b0829f034e)) (q (w 0x1540278cc706ce 0xbd41648bae809f 0x1643dd804f0f5e 0xaf44214055918a) (w 0x20fc1b489f706ba 0xb5c179882b0ffe 0x1ebc02a81f90e92 0x1eec01988c5009e))) (q (q (w 0x23141b4403380b2 0xcc0cd8168809f 0x992019c04f1156 0x138c16b88fb03f2) (w 0xcc3f488ab064e 0xce01987e90366 0x22b460580f10fa5 0xb2c2c5896f0b36)) (q (w 0x70c271837e809f 0x16608a8bac80ab 0x99619a85391099 0x232415385d90829) (w 0x2342153c3ad064a 0x12ac15384470906 0x1641d68d6b064a 0x15d4483815e80b3)))) (q (q (q (w 0xbc0188bac854f 0x62017c3ad011e 0xe3c3b8808515ba 0x2a5c32c84ab03ee) (w 0xeb446484c91326 0x120c20740318bb2 0x12b446881f7071e 0x7de2ec83ad1192)) (q (w 0xc9600c848307b9 0x125400f81ab054d 0xe343a6875b0816 0x7dc5d680ef021a) (w 0x14e428980591192 0xc42a18531064a 0x23ba086c3ad0bb2 0xc4298810d005e))) (q (q (w 0x10aa017c5d9075a 0x1964468832514ae 0x4841d48bad1152 0xbc53185d91192) (w 0x86c65d402f875a 0x436512877c8063 0xca20fbc9990b59 0x140c00f421b907e)) (q (w 0x4545c442a78e9a 0x66c40943258952 0x29e41d4c159058a 0xeb609384a9000e) (w 0x121408e80ed0ea5 0x1dbc00387b7024e 0x238c1d640ed864a 0xc943b78a5b01da))))) (q (q (q (q (w 0x3bc09883a881db 0x1dbc25485390996 0x258208ec007064a 0x52c4be43a98376) (w 0xeb608e85490952 0x2a2413481290dd5 0x12dc5e680bb02b2 0x25dc0338c4f0f62)) (q (w 0x2abc49083f900ea 0x22bc2bd897c80cf 0x2c7c1c98067078a 0x257c4fa84c90f7e) (w 0x158447183ad01de 0x3b408e85490ac6 0x1edc192876f0952 0x1ad2033c939000e))) (q (q (w 0x29ec45240ed808a 0xdb428f851704d6 0x241459981ad1966 0x268208ec665066a) (w 0x239450b426b8a96 0x1ef2192c67b1786 0xf7603383ad90e6 0x268a207c3290f61)) (q (w 0x1eec03387bd17de 0x19e1ee87c71826 0x24ac19589ad131d 0x228c3de869d0832) (w 0x219444587c70f76 0x34321eec0670f72 0x111e660880b133a 0x24e42b184850de1)))) (q (q (q (w 0x324c06d82c48957 0x281421083830c92 0xe6c1ca83d10b62 0x25dc27983fd07f6) (w 0x11c42468497165e 0x19c3dc87b30f86 0x245c3e340db8f6e 0xb161ee87b110ca)) (q (w 0xe6e45c8cdf0859 0x160a1eec0fb1a31 0x99c494442d8d3a 0x2ffc2ab87bc895b) (w 0x115436d44b7858a 0x140e2ab82c48993 0xa042af8919114d 0x24fc2798521043a))) (q (q (w 0x180430187c7165e 0xb143d987c30bea 0x318403387b90b5e 0x163c2e185c107ca) (w 0xf41ff421d8cc2 0x19c10e85a50b4e 0x876330858f0b82 0xffe07d85ed0e6d)) (q (w 0x1062279cc4d0439 0x1ef427987c7119e 0x371424345c18a06 0xfa460f81270e42) (w 0x163c3c588ed08ce 0xb142a486110cc2 0x87428187bd096e 0x13cc3e3421d8b82))))))) (q (q (q (q (q (q (w 0x2d1a10ec5cd043a 0x198c66044678e02 0x121e45386950f8e 0x12de10e87c10c2a) (w 0x12de25b85030f79 0x13ce1ca847707e9 0x263a08fc11f06d1 0x1d4c1ee876f036a)) (q (w 0x1a7403387b91656 0x15f41f68d9e87bb 0xd721f6c65509ce 0x111c33787b107ba) (w 0x140c3de84191982 0x13221eec2c50a92 0x1ab41e883fb14fe 0x3e453d86e10dca))) (q (q (w 0x34640d48b2901e6 0x1ec450e875312ee 0x1ee42a487b30f86 0x3ce3b787c700ce) (w 0xfec22c80db090d 0x1bc4238849712ee 0x16443b780f30956 0x12dc1f782c50a92)) (q (w 0x1f1c332821d0f82 0xb142a48b7d07ba 0x1acc63d8ab481b7 0xff4250802302ae) (w 0xe5423b8c07165a 0xf44138817d142e 0x14745fe8595127e 0x3ce332854b0aa6)))) (q (q (q (w 0x12841fe83d11311 0x131425e879914fe 0x55e49f8d7f0bfa 0x55c29084f518dd) (w 0xcdc1a386e10e72 0x1ca20abc665065e 0x6a650b8ce108ba 0x3064482852114ea)) (q (w 0x1a8c3d881571212 0x199407987bd01b6 0x1f0c25b83dd0f8e 0x164403387b90f66) (w 0x36e10e87c1058a 0x157c1518b2919bd 0x66c0da8a7b0ede 0x12440f1857f0f62))) (q (q (w 0x2e43a987b30f86 0x1ee428e87bd0a92 0x36c3db82c500ce 0x15642af842081e7) (w 0x1d4c14f8b8082af 0x124430880b90c6a 0x15242ab87bd114e 0x17d42ec81e30f62)) (q (w 0x1edc16280f3127e 0x1a745c740f381b6 0x1f1c2ab87bd043b 0x1edc162854901e6) (w 0x40c2d340db81b6 0x36c2ae87ba81e7 0x1f0c15e40db858a 0x1edc03387b90f66))))) (q (q (q (q (w 0xb1606d853f0f8e 0xe7a1eec06711b1 0x2d52223c7b30f86 0xb40f4849f072a) (w 0x3ec39b84bf098a 0xc0c1068a76890f 0xcea106c1350632 0x83458186f30626)) (q (w 0x1ecc3e1848702c2 0x199434082710b22 0x1ee406d8513127e 0xb5c01c416180ce) (w 0x1dbc3d8832707ee 0x1f0447387108073 0x5f411b86e11862 0x144c2c887b30f86))) (q (q (w 0x114403387b901b6 0x124442420d8cca 0xcc41068313925e 0xcac13881610072) (w 0x304c34087bb127e 0xb143d881bb0cca 0x14b43e38b2f08a2 0x36c289853f0a7a)) (q (w 0x5861d680398f6e 0x31e2106c23702f9 0xe43de82c58a26 0xacc31b431981b6) (w 0x11c419487b11ada 0x1e2c3e186110632 0x5843e386010f66 0x16da18cc0390f7a)))) (q (q (q (w 0x1a4c31e863f07e2 0xb1403387b90aae 0xe43de85130632 0x2cbc07387c10f6e) (w 0x1f1c06d85330a8e 0x1ee40b0888b0f76 0x10dc699403980ce 0x256c17b4161898a)) (q (w 0x1ec40f18038858b 0x14b459743199146 0xc643de80db0a7a 0x111c0f187b08677) (w 0x1ef406d853f0f8e 0xeb63b780390632 0x50c39683b10179 0xcec124848109de))) (q (q (w 0xeb420d853d0a5a 0xc643de83dd0f76 0xe63c580db0072 0x78c18782931209) (w 0x2344ec840d0206 0x50c6d08b4f0e5a 0x120427785630196 0x14b43e38b2f0492)) (q (w 0x1e2c289853f0a7a 0x158411440bd836a 0x50c396800f165e 0x2d3c0da80bd02f6) (w 0x1f1c19f80de801f 0x2cbc21a8aaf0d3a 0x10142bf85490ac2 0x162c244817b0f66)))))) (q (q (q (q (q (w 0x36e3e080390f7e 0x1524432862f0f8d 0x1cb45b280db09d2 0x2d3c0078cd702ce) (w 0x25f2007c0bd036a 0x51427485490d3a 0x2f4244800f07c2 0x78c207400f836a)) (q (w 0x1ef405ec7b30f86 0x394597400f801e 0x87434e85610ac6 0x1ec4007876f0a7e) (w 0x2f605e87bd03c6 0xda434b834702ad 0xdac4538287157a 0x1dba06dc19f0cca))) (q (q (w 0x78c3d8800f088e 0xbda007c0bd0f8e 0x3ec01a40bd81de 0xe403387b901de) (w 0x5ee36f846681cb 0x44a0f1c8ab11f5 0xb8c58a411381fa 0x28fc26284210052)) (q (w 0x2f0c2fb85f900c6 0x1f1c28e893f120a 0x1efc2aa87b30f86 0x19c3dc87b70072) (w 0xff402286a6843b 0x79c53084f30d9a 0x8a601484a11526 0x2f0c031894904e2)))) (q (q (q (w 0x1682149ca3f126e 0x2fb454986d50946 0x2d2434743198a36 0x76219dc6630c7a) (w 0x1cc41a241d984e2 0xcec5a586dd0632 0x28fc33b85130a36 0x131218cc1d90656)) (q (w 0xa4e33b83190526 0x2d2a18cc3eb00c5 0x16842ce8a930c7a 0x2d2c5498598868b) (w 0xb8c260863f0c86 0xa4c18c851b068a 0xa4e51f867703b2 0x1c0431e8b23168d))) (q (q (w 0x2a4c36f8d890b32 0x8dc39a43458a36 0xfd42cc83cb0bfe 0xd145a584730c7a) (w 0x25c454943ad8a36 0x7841d689371786 0x1ecc3e18a130f6a 0xe43df8a3f09a6)) (q (w 0x25221d6c0670f72 0x24dc5e184c50452 0xcec5a54229947e 0x19dc1148513068a) (w 0x2c8c0bd4229947e 0x18f428d83459696 0x28fc6c48599101a 0x8a613782288797))))) (q (q (q (q (w 0x18c56d863d0689 0xf2c114859d1816 0x28fc14983ad06ba 0x155426987b30f86) (w 0x1ee43db80390f7e 0x3c10e867700ce 0x6d4495898e843b 0x2d0c34e82298ede)) (q (w 0x17dc22083190f8e 0x3c2aa87b70f72 0x1ef401c87bf00ce 0x71c6454345843a) (w 0x1145a386430e0e 0xfd41fe8d890b32 0x1ee43d9834514c2 0x3c2aa87b709a6))) (q (q (w 0x105c01c87bf00ce 0x2cbc22f8314868b 0x14fc1ae8a1113e2 0x1ee455e87c70d3a) (w 0x1ef401c87bf00ce 0xd8c1a28435043a 0xeb64e98954868b 0xf2e07c8b031939)) (q (w 0xf7609b8d1915a2 0x13040aa849f0fb9 0x302c56883cb102e 0x333a0aac58b0c56) (w 0xfae260815b004a 0x333c3e386d11901 0xfac07c80e503ce 0x1ecc3e183dd02aa)))) (q (q (q (w 0x18ac1a2821d0f7a 0x302c13787b70b16 0x3c2aa8ad90f72 0x39601c87bf00ce) (w 0x3ec0898ccf0981 0x1ee43d987c301ca 0xd1403385550f6e 0x3c01c87bf0b16)) (q (w 0xcd424f8a9281cb 0x2a4a0aaca130982 0xf7624f84b912ca 0x1b1432484f91525) (w 0xb8c17083dd097a 0x143a0aac26f02aa 0xff4262847f0cf6 0x1c5c45080250052))) (q (q (w 0x1bfc21086df0daa 0x55445582610f8e 0x18ac0ea80e50ede 0x1f0c2c58ad91816) (w 0x15543db87b90f66 0x1ef401c87bf00ce 0x3961a2800f043a 0x401283d7129d)) (q (w 0x1b7c36a87011142 0x190c593849f0842 0xff4229894e87bb 0x104021830087d7) (w 0x940f386cd0d4e 0x166413783dd07d6 0x191c32184a1164e 0x134c3dc87b30f86)))))))) (q (q (q (q (q (q (q (w 0x1efc03385550f6e 0x3c07283450072 0x1b1c06a80fe87bb 0x166445086d31486) (w 0xa42aa84bd0f66 0x1ef40ea82610f8e 0x1efc64580ef043a 0x1edc03387b90072)) (q (w 0x319c07f40d5801e 0x79c3698a430d8e 0x354322863d0862 0x9843e380290f66) (w 0x3bc10e87bd03aa 0xe43df83dd1916 0x3c3db80670f72 0x79c31e843081ab))) (q (q (w 0xfac21086d51142 0x9843e386ff01aa 0x1ecc3e181d50052 0xd1410e87bd0aaa) (w 0x1efc1ee8c8b01de 0x1edc03387b90072 0x4dc07f40d5801e 0x1c0c1eb80050096)) (q (w 0x1643b80b70d86 0x3fe34e835d0d21 0x2fe05f80c106d9 0x253c002800107ad) (w 0x1c5c5a3847f017e 0x1bfc43b86df0e06 0x10a462383f48003 0x3fc3e385110002)))) (q (q (q (w 0x144c06a85a10bea 0x1f0c1ee8c8b097a 0x1edc26987b90f66 0xe43df80670aaa) (w 0x3941a2821d0f7a 0xb845594001801e 0x284c4b385930cf2 0x1ee419a86ed0f6a)) (q (w 0xe43df80670aaa 0x8a2002c001001e 0x1f1c34e853f11be 0x15543dc8001000a) (w 0x1ef401c87bf00ce 0xeb2000c00f043a 0x1ef40dd86a313ae 0x19ec2624005843a))) (q (q (w 0x400287b0801f 0x14ec46940019272 0x12d444580c4800b 0x2cea033c5270073) (w 0x1a846c985790376 0x6ec5e040bf80ce 0x2fa060c5370d42 0xc3400040bf9806)) (q (w 0x19e157806681ab 0x267427f40e58182 0x30607480c101ca 0x39600883bd13d5) (w 0x21420f3c3570469 0x2dca10ec8250bd2 0x3a4551852b0cde 0x19c40580c10d42))))) (q (q (q (q (w 0x2e540f3836080cf 0x149a033c0671826 0x27bc1848a490236 0x19c15781c10072) (w 0x1a4430080348183 0x3bc1ab86a10a7e 0x206c000807902b6 0x70c49a41e78ef6)) (q (w 0x1dec0f38a350336 0x70e05f80670182 0x70a0f3c1f90779 0x70e060877b0262) (w 0x70c03386a11101 0x158c4dd83ec8387 0x22ba114c6550c96 0x74219838d028e))) (q (q (w 0x8a4303843d0026 0x2304348864b0caa 0x19c0608357017e 0x19e29f86a11256) (w 0x2fe00183a10dc5 0xe60e180670071 0xe644f18abb1395 0x30652584fe80cf)) (q (w 0x1a3432a88930d81 0x26c2060c0c10a6e 0x1a442fa85990c8a 0x51e41583990a7e) (w 0x19bc34b848f17bd 0x1d7c29f868d0cc6 0x51c4458139026e 0x304440899f1882)))) (q (q (q (w 0x3061ae869d0072 0xb3c5e4815106d1 0xc4428a390d66 0x2c2c4154137907e) (w 0x23320a3c3930732 0x20ac08a88610caa 0x20fc17380890656 0x1a7444141518bea)) (q (w 0x2b5c67741c38a6e 0x1aec1b483670346 0x71c07a87390d56 0x3bc17181c31056) (w 0x18ac2fa81e502a2 0x1df40a38ad91816 0xc2c5850501d2 0x30416582210cee))) (q (q (w 0x5463e880390ea2 0x10e021804d129d 0xc02188bd0db1 0x68c03d894e809b) (w 0x1aec20e836b07ae 0xc6438387250506 0x1340e386d90d56 0x44c07a892f0086)) (q (w 0x51c33b85670006 0x10e01c87510efa 0xcac1718c830d1d 0xa0c18986d8809b) (w 0x1ee01c80030192 0x1ea0e1c2cb18cd 0x13449481c303ca 0x14dc0a58655125e)))))) (q (q (q (q (q (w 0x88407780431056 0x2562021c77d028e 0x190c2cc85f50d3a 0xb9c6a2882b1916) (w 0xb2c3be81470086 0x1f4401c87510182 0x1a74346404382a2 0x1b5c61c86950cc6)) (q (w 0xcb429f892f0626 0x1d441658c730656 0x4da026c83f0072 0x24bc06482830626) (w 0x10c02682e701ee 0x1d44165822102a2 0x200406087d10072 0x167a021c0c10596))) (q (q (w 0x22ac01a404d8a6e 0x2b6c53880be806b 0x250443a80f5065a 0x31cc6a483190226) (w 0x41658c25145e 0x20ac01a8399107e 0x1d443e886771826 0xd66a280390086)) (q (w 0x1d443be807911f9 0x10c01c80350002 0x333449740359826 0x1ee0d486968087) (w 0x2fe386870514bd 0x1dfa060c5110f99 0x199c57940c992c6 0xfd401180ec826f)))) (q (q (q (w 0x11455a40ed87fa 0x8e1fe83f50046 0x11609581350d4d 0x65a0a3c865106d) (w 0x22d20a5c55f015a 0x1a7429b819b152a 0xe454a87e882a3 0x2b642868ca28387)) (q (w 0x192c3378393038a 0x34943468d530bea 0x17740cd81c31416 0x20ec01a881d1162) (w 0x350a0e1c69d0a6e 0xe43f481c302a2 0x70e34e8d5e82a3 0xe43f48c5b04fd))) (q (q (w 0x15240e142298c02 0x7140e1c48d085a 0x14fc5a0866f0452 0x68c3b042298d3a) (w 0x70c0e2827f056a 0x1e7c5a0866f0ce2 0x180401c87e90d3a 0x1fa46b9853f0452)) (q (w 0x14fc20c41c38072 0xd440e41c38386 0xd1a01ac8670386 0x9ac2108369123a) (w 0x6be33281af08f2 0x716439825f1085 0x53437c8a27021d 0x5a45a6814113da))))) (q (q (q (q (w 0x236c45580c5181e 0xd8c01981c51072 0x138c506410f8612 0x50608d83091392) (w 0x50418481450279 0x914000413d821e 0x45c1848bb88283 0x53427189c6829b)) (q (w 0x22cc2d0414d8612 0x144c5108a08838b 0x15245ec85810136 0x21bc35181c110ca) (w 0x8a61f782af002a 0x916399893d16bd 0x285400a86a30452 0x8a618481c1055e))) (q (q (w 0xbe212fc69f06f1 0xd5c179426189c6 0x8a450a875a84ff 0x6cc184810f029a) (w 0x8a62ec83c2829b 0x33ca141c65b05e5 0x138c17c837503aa 0x59403080810002)) (q (w 0xad60a288ab0612 0xc240a2808113f5 0xbf41648326859f 0xb3e16780010412) (w 0x172c14f862719cd 0x18402889e90462 0xd640b2828303aa 0x51400b83091156)))) (q (q (q (w 0xb3c42383e90cc2 0x20410c887e85c3 0xb3c42382e10002 0xfa41a042cf8612) (w 0x2170c1450cc2 0x72e03080810396 0x21140f9c1f30001 0x3bc1e289bf10f2)) (q (w 0x7540e5816500be 0xa64170884703c6 0x514167890f0536 0xc240fa881f056a) (w 0x4f40a681b3105a 0x2d3202fc4e3021e 0x53402f81c11156 0x83c3d3405f8612))) (q (q (w 0x17e439805e821f 0x4f608382d705e9 0x97a0a6c4fd1261 0x27bc18488ab0366) (w 0xbca02fc05f002a 0x304c02f41cb8cae 0x156c62389c480bf 0x206040800083c7)) (q (w 0x30d212fc14318d5 0x18da14cc53d091a 0x904000429b8c0a 0xad647f80008483) (w 0x5362698b650299 0xb3e1c5838d1895 0x28bc25c83190f99 0x4170c8590732))))))) (q (q (q (q (q (q (w 0x4ac09a807c8613 0x1a5203ec15902be 0x190447483199136 0x18ec1588620864f) (w 0xa469f43418c62 0xd860d3860a868b 0x1db21bacc130e91 0x68c3a74379833e)) (q (w 0x78e1e381e28743 0x23542b085631545 0xeb61ae8b2b0d3a 0xaea1e3c5491655) (w 0x1215dc4910bb2 0x35e419440058d3a 0x176c44c43d78006 0xb3e04b82ce87bb))) (q (q (w 0xca20e4c5d30391 0x1cca1f6c7270702 0xcac34543f18612 0x17d40938929115e) (w 0x2b1c1048cf71306 0xe441848cff0392 0x10ac1c68c130e92 0x1cbc0ee8425085e)) (q (w 0x3bc61941c98002 0x72439d84cd0596 0x4397838b071e 0x24c5d1801e8393) (w 0x41c6838b1372 0x24e0e4805f0e82 0x1d6a184c4951ac5 0x1d040498225844a)))) (q (q (q (w 0x7c00081c900be 0x24e1c6838b0612 0x1a7c34e82250e81 0xc2400f80010126) (w 0x2ab2049c38d0716 0x4ac09a843f01f6 0x33dc6a58bf3115a 0x273a112c04703ba)) (q (w 0x109439d8ae51b0e 0x262202c69d17d6 0x1a7424889b90ffa 0x134c1f782250eb6) (w 0x1d34000872f0e96 0x2641e288788133 0x2c0204cc0010e96 0x103e2e9866107be))) (q (q (w 0x2b944e7819b1435 0x1c34e873b0786 0x264112838b0eb6 0xfbc26980010e5e) (w 0xe44207874b0e9a 0x17640798d1a8133 0x2661c880990c02 0x3ce2b085630865)) (q (w 0x8961d5838b03d6 0x28ac37282d10a09 0x27fc38a8421135e 0x2af42c58db51406) (w 0x1c9c37f8a070e5e 0x40c1c983810722 0x13f43a5820907de 0x1c39d838b09a6))))) (q (q (q (q (w 0x1e4c4b1440f8002 0x1ccc1c5872f0782 0xecc0798b04882f 0x30c51d4419829e) (w 0x1bfc21a84210e0a 0x31dc20c873b077a 0xf1420b89f90e96 0x1e420183f908a6)) (q (w 0xe04393840f0e66 0xe2c0e783930002 0x138c18a440f8ace 0x1134112860e882f) (w 0x95404c8743081e 0x13f4087814f0e96 0x266000838b09a6 0x896211869d0681))) (q (q (w 0x1e3c11280db0e85 0xe0439385df02f2 0xf0c226872f0922 0x13f408780070e76) (w 0x26604c838b09a6 0x36e49f85f50b4d 0x37a0bcc57d0a26 0x2e453d801f1652)) (q (w 0x144c290857f0336 0x5e4351878f01b6 0xeac2ec874301e6 0x1d2c39d809903a6) (w 0x13f40038491021e 0xe2c08183810722 0x1d41fe409989a6 0x313c2be801f08e2)))) (q (q (q (w 0x144c46187410d46 0x16fc2fa867d1212 0xe2c1c980f3077a 0x1e8433280990e66) (w 0xe445ee87430716 0x18945a840db8206 0x19844fc85c306b6 0xc6c08786a30382)) (q (w 0x40c1c880db0eda 0x106206dc38b039e 0x41c98953078a 0x36c2e6810f0bb6) (w 0x3ce04c87330716 0x1bfc05b8dd70841 0x127c382417994a2 0x1eb45728d190982))) (q (q (w 0xf8c43b417982f2 0x1d0401c8743016e 0x114c1e88a5102f2 0xef421a840307f2) (w 0x1d2c03c80f30e76 0x176c2e68001021e 0xe4c1c0872701b6 0x26439985670716)) (q (w 0x1e3c46180ba81b7 0xefc1c583a90636 0x3ce04c80db0782 0x1345f1817f1b7d) (w 0xefc07987ad0d3a 0xe2c04c80db0782 0x2fcc023404d86ea 0x2a4c1e585088133)))))) (q (q (q (q (q (w 0x1e3c0d68acf0b76 0x9bc2c581cf14b2 0x2b3c54940db8002 0x13140c3851d0336) (w 0x2d0c09280fb0656 0x26400085df01b6 0x28fc6058ad904de 0x43c3a5814f0b16)) (q (w 0xe4c1c0872709fa 0x1cbc1e0838b0206 0xf0c227844b086a 0x2f9c39d804d0eb6) (w 0x6b44c0836c81b7 0x1d6c14f82c10f1e 0x153a079c38b009a 0x108c6ab41258bbe))) (q (q (w 0x3cc09283bf1a6a 0x2b642fa80db04b6 0x1cbc1c9838b0e96 0x152c55786b081e7) (w 0x4962ff8a930e62 0x2b3c092843b0bc1 0x1a7c3c781ad158a 0x162c1c0872701e6)) (q (w 0x1d2c56c8c0b04de 0x1cbc1c587ad0726 0x264000804d0eb6 0x1d6c39783930e96) (w 0x1a7c4d240f3809a 0x2394542891882f3 0x5e43c789470d2a 0xefc3318b4b086a)))) (q (q (q (w 0x198427e8db90e66 0xe0439380f30b5e 0x1d6c3a480db0726 0x3ce1c587ad009a) (w 0x254c0008bdb07f1 0x171c58783c5003e 0x73c08183930722 0x5e6026875b0716)) (q (w 0x36143ef82711541 0x1f3415f85a111f2 0x40238b0f03ba 0x13f439981790baa) (w 0x1d241c987270cc2 0x1343ad80f30e5e 0x6dc06642258716 0x108c227838b04b6))) (q (q (w 0x30644d040cd8586 0xaac37486df036f 0x6b456288c306da 0x4ac01486b484ab) (w 0x9ac0ae815f0842 0x954066874084d7 0x36c1c583810e4e 0x2b642fb8c0b04de)) (q (w 0xefc2c5862b1a6a 0xe4c3998b0f003e 0x1343ad872f0e96 0x114413540cd8002) (w 0x141400f8c2b0356 0xb2c03080950812 0x1c9c52c82c1047e 0x96c0e781030702))))) (q (q (q (q (w 0x177c026875b0e96 0x6bc12a425b8716 0x96c3c781ad159e 0x42fa85f7019a) (w 0x302c04c8ad904de 0x3cc112874b0b16 0xe2c1c983810e4e 0x36c397804d0eb6)) (q (w 0x17541868db0819b 0x3ce087831b0eda 0x3bc00f81bd030d 0x318c6198cf50656) (w 0x112c22780f30002 0x13f41658733077e 0x1db418d810f0c9e 0x1d6c1c58393019a))) (q (q (w 0x304c06d872f009a 0x131419580bc819b 0x43a05ec51d153e 0x13142fa80fb16a2) (w 0x74428e8869017a 0x6b45328740817b 0x42258ae51a5e 0x1804072810f0e66)) (q (w 0x1eb418f81d31986 0x1343ad81030722 0x2f439d838b019a 0x1d6c08183930e76) (w 0x2f61c580cd009a 0x10842c680d701d9 0x147c28b8b2305be 0x2d2c2fa893f1212)))) (q (q (q (w 0x43c3278b510cca 0x16443b6820f0636 0x19845f4874881af 0x232439985cd02f2) (w 0x1d6c066838b017a 0x374c35a40db809a 0xbdc07880f7053a 0x145c19584210e1a)) (q (w 0x315c49f89090a3e 0x7442fa80ef0cca 0x1ccc06b80db0e96 0x1d6c06680bd1192) (w 0xe4c081838b009a 0x105a072c7270702 0x40c17a82f7029e 0x1fca0bcc38b03a2))) (q (q (w 0x1ce421085170cce 0x5e407880f70d6a 0x100c1e483d108ee 0x16fc2ed800112a6) (w 0x35c06d874b01ca 0xe4c1c0872701de 0x2f446487330206 0x3342c8804d0eb6)) (q (w 0x100c00040d78716 0xc942df843b0bb6 0x264419c893f0bea 0x1ccc2c883810e4e) (w 0x3341c580bd1192 0x36e026875b0726 0x396201856d1a5d 0x1840af856d07f9))))))))) (q (q (q (q (q (q (q (q (w 0x42ed82c3047e 0x73c08180db01ca 0x23243998b0f003e 0xe4c066838b017a) (w 0x2cda06dc04d0eb6 0xb0c3c7823f035a 0x1ea400083070bb6 0x1a0a072c1cf01ca)) (q (w 0x169c3c785f51186 0x6be0e785db14b2 0x3940d7812102f1 0xe44587801f01b6) (w 0x232439981030726 0x1d6c066838b017a 0x1c0c6ed40db809a 0x1c341fe83f517d2))) (q (q (w 0x24fc28f85171646 0x43328b4b0bea 0x83c08780f316a2 0xe0439380d701b6) (w 0x232439981030726 0x1d6c066838b017a 0xca43c740d7809a 0x35c3d686010892)) (q (w 0xe2c05e83810e4e 0x136026875b019a 0x13425a8d3116ad 0xde469740bd9b02) (w 0x1ccc18d814f0f1e 0x10ca066c31b15ca 0x1a744ab892b1942 0x341a06bc78f0636)))) (q (q (q (w 0x33c43d28c99087e 0x6b402380990c5a 0x13f43a580d70eb6 0x222c5728749019a) (w 0x1c9c00080bd0e76 0x1344f5872f0702 0x26618d878f0e86 0x18411f829f128d)) (q (w 0x1e6a05ec1ad02be 0x3360778ae51356 0x1841ec84050865 0x124416c892b0816) (w 0x33405e875b0d3a 0x1340e781cd0bbe 0xb0c2fa87ca817b 0x190c00f8599092e))) (q (q (w 0xe646458d190c7e 0x8cc34e873b15ca 0x27ac39780bd0e66 0x2246c440d7809a) (w 0x36e6e081248113 0x36c2cc83f31195 0x2b14567871f0112 0x8fc2ea874b0b16)) (q (w 0x104030806f0586 0x34640ac815f003e 0x1d6c0d681cf039a 0x2f4393873301ae) (w 0x1cbc1c0878f0132 0xc6c3a1804d13d6 0x1d0c18d804d019a 0x254153406f9b02))))) (q (q (q (q (w 0x134698896c8113 0xd4a04cc79b0d3e 0x2643a140bd8a8a 0x13f41f8409980de) (w 0x53c02f810f01e6 0x1a7c02689eb0e5e 0x2b9457f8046819b 0xe641498c9681af)) (q (w 0x8fc030808881b7 0xb0406d87970bbe 0x2b9406b800105e2 0x26444580cd0e9a) (w 0x73c0e683810e4e 0xd8c02689eb0e5e 0x1d0c03780390eb6 0xe3c02680a680df))) (q (q (w 0x24a044c74300de 0x1d0c68d806f059e 0x2049c391009a 0x24c3fd40998bbe) (w 0x10ac212842f19fe 0xe0434240a780de 0x29c044873b0e4e 0x1824486829a819b)) (q (w 0xca42ab87410d3e 0x9cc03783810e4e 0x180402683910b56 0x94c31082530e86) (w 0x18042d58a2d03f6 0x1d0c026839107ba 0x1d0206bc06f0856 0x1d0c0e4869f07da)))) (q (q (q (w 0x1d0206bc0d700de 0x2a8c3a183ed176e 0x10ac212842f019a 0x1d2a066c0d700de) (w 0x198439785f51b12 0x13b44578b410d12 0x1a7444281270a7e 0xe3c1c680cd0eb6)) (q (w 0x10bc0448d970e76 0x1bc21584250e86 0x6c03740a7814e 0x2e0e9800a80df) (w 0x3fa066c91f0fb1 0x179467040d78a7e 0x39600389e681b7 0x27f2058c04d0161))) (q (q (w 0xe1c27d40f38c2a 0x40e2f3891881ff 0x2902092c5e5142d 0x147405b417981fa) (w 0x6be3328cb2816f 0x9a0dec1b10d6d 0x24f4053402781f2 0x72630b87d681f3)) (q (w 0x20e9c2b90001 0xb0400041ed83da 0x8ce2ed8000844b 0x2129c5d10001) (w 0x175c00042558baa 0x9be183800084b7 0x2139c2c30001 0x24400042938562)))))) (q (q (q (q (q (w 0x25604a80008123 0x204bc0970001 0x214000408b8116 0x7c60f88000810b) (w 0x210ac2150001 0x8640004217842e 0x7be0f780008433 0x2047c08f0001)) (q (w 0x8f4000429b8616 0x8ee11d8000847b 0x2121c2430001 0x8840fe4001847e) (w 0x7ee11081fa83fb 0x26a11fc2210629 0x884187409b8442 0x29c1ae87428443))) (q (q (w 0x15242898dd8854f 0x7c0df8bd9197a 0xa9c033829b1746 0x22439d872f0d3a) (w 0x1ccc053805f0e82 0x612033c7430126 0x17c3a0806707ae 0x1094215842f014e)) (q (w 0x28943a6406780de 0x9a46c8409380ce 0x67c0dfcbcd0176 0xe43a082a78262) (w 0xe0439380930eb6 0x19e033874d0e86 0x17c4f2864b15c1 0xe3c1c6869f06ae)))) (q (q (q (w 0x224215842f1b2e 0x29c3a1806f084a 0x4ec1688a8a8113 0x1c4034830305fa) (w 0x1c9c104822b045a 0x75468d87330702 0x8cc04487410b56 0x18042d28a2d0e96)) (q (w 0x19c3a18391009a 0x21940938dcc80cf 0x82421580670606 0x176411985cd0e96) (w 0x24e0f985a88113 0x1cea053c87300cd 0x29c3ad8963057a 0xaae03383810e4e))) (q (q (w 0x8044fc8dbb0e95 0x16a40ea838d045a 0x1e4044804d0722 0xaac3a0805f0e9a) (w 0x16a413e81fa8557 0x21cc0c2427d8b4a 0xe4413e82aa8563 0x5c2155c089009a)) (q (w 0x1340448093071a 0x5c615580670722 0x5c439986f70561 0x10941c68067009a) (w 0x226044842b085e 0x57a0b8c0970821 0x29cc39d89ab01de 0x2b8a155c067009a))))) (q (q (q (q (w 0xaaa158c099012a 0x1044205806108e2 0x1d34158801f0356 0x26437b818502e2) (w 0x10941c6804d0e66 0x1d020c2c42b085e 0xe04393805f057a 0x95411e41ab80ce)) (q (w 0x83c270810f01aa 0x83e0a781cd039e 0xaae5e2892705d5 0x53c18d8225041d) (w 0x29c585875a841f 0x19044ca40a7809a 0x17d4341867f0a26 0xaae15581d50b56))) (q (q (w 0x612049c2330125 0x29c39d8b170356 0xc6c215842f084a 0x1cca0d5c14f00be) (w 0x2e8c60b8309057a 0x1cec02687270702 0x10bc212838d00ce 0x1d040a7831b0856)) (q (w 0x6ae0d580a700be 0x43c2e68b45127d 0x304c3a48089039a 0x19c0a7804d0a3a) (w 0xac639780a70e76 0x222430186250e8d 0x39c0e086a30b5a 0x43c18d85cf0b9a)))) (q (q (q (w 0x1d2404481cd039e 0x1cbc158875b1826 0xac60a78391009a 0x1ccc060c3990181) (w 0x134033810f0e36 0x6ac0ee873b029e 0x29c1588c130e92 0x49c63f874a821f)) (q (w 0x3e46d184e90cc2 0x1d240d5810f071a 0x2274497410f9826 0x1d6c28e86af178a) (w 0x1c9c15881dd021e 0x6ac053873b00ce 0x2a7c1718b5c814f 0x1cbc1cc851d00c6))) (q (q (w 0x43e03381850112 0x10ac58b80f91779 0x83c1c68425085e 0x16b2053c1ab014e) (w 0x2242e681cd1216 0x3e63a5804d00ce 0x19c0ee83ff0f49 0x6ae053874d01f6)) (q (w 0x227c61d84551289 0xf142fa8611127e 0x36a42d688890e66 0x3e40e681cf09fa) (w 0x1cbc04485cd01ce 0x2f1c3a586610356 0xe4402687270702 0x134c03380a70e9a))))))) (q (q (q (q (q (q (w 0x2240e685a881f3 0xe4402681ab8466 0x3c5a140f981f2 0x3e07d83ff0b2e) (w 0x199449f82dd1211 0x1614007859b0b32 0x1cbc053874d00ce 0x12435e400f81f2)) (q (w 0x265c6c28c5d11f2 0x1d2a024c07903ba 0xb8c2e6822d1246 0xaac13e83390662) (w 0x261c07880490e5e 0x1c9c1c080791a5e 0x35a42548391009a 0x1d34033800f0e76))) (q (q (w 0x1c6423e4049814e 0xe8c60086fb00e6 0x287c3a58bf317ee 0x17dc33d85710a92) (w 0x1cbc3eb81c903ba 0x35a40248733005e 0x29c3a6800f0e76 0x9ac027404980ce)) (q (w 0x7c09a8479159e 0x18404a858b02ba 0x36ac39780010e96 0xbc04c81cd039e) (w 0x1c9c1c08733030a 0x1d34007873b09a6 0x1241128067014e 0x1c9c1c0812e809f)))) (q (q (q (w 0xfea039c0a70e9a 0x6dc03984731622 0x57c0ae86a505c6 0x29c3a68067009e) (w 0x93c38640f983ca 0x3c4171829d036e 0x29c3a687270702 0x13a097c04f00ce)) (q (w 0x4a43a64135849e 0x1c9c1c08933014e 0x1ca094c0a70e9a 0x56409485710a2e) (w 0x4a6053874d00ce 0x794027812f026a 0x19ec2cd40f981f2 0x4be17482eb0c8a))) (q (q (w 0x144c09780ef15a9 0x3c39d804d0aea 0x19c0278d4f01f2 0xa74039815c826b) (w 0x1c34039c0f701e2 0x1c9c1c08517025e 0x29c3a68d4f01f2 0x13c09a847300ce)) (q (w 0x29c039874c81e3 0x1ce39383810e1a 0x1cc0af88c70251 0x11cc07885710a96) (w 0x1d340338d4f026a 0x1cba027c04f014e 0x134024804f0356 0x1d343a081a10722))))) (q (q (q (q (w 0x1c9c1c0811d014e 0x126053874d00ce 0xcd405380bb0e99 0x24f42fd404f80ce) (w 0x13c3a086a300ce 0x3c39d80490eb6 0x5743a6400f86ea 0x29c3a68131014e)) (q (w 0x13e54286e68093 0x199453d8431179a 0x19c053874d0e4e 0x1341c880930e5e) (w 0x12403c8075001e 0x1ce3a080a70e9a 0x1cc351826f00a9 0x1d400f8273001e))) (q (q (w 0x29c3a6804900f2 0x1cbc2c58a5280ab 0x10541e280990bb2 0x1c6c248840d0e96) (w 0x18402680550e66 0x138c57840498092 0x29c3a6819d003e 0x7e3518049001e)) (q (w 0x5f202ac00f09c5 0x4cc289891f08a2 0xbdc31480ef0de2 0x7340e885a90b56) (w 0x8bc1038a5080e7 0x1c1437880c30a26 0x327c53383eb08e2 0x1e42b38399157a)))) (q (q (q (w 0x1cbc039808880eb 0x134393838100ea 0x19c053874d0722 0x7c007826f0092) (w 0x914033893d00aa 0x1240cd80670d46 0x1240538aea803f 0xb4414483268093)) (q (w 0x1d0202ac2ff0606 0x1cea00fc01f0092 0x7e007801f12c6 0x2c40538a8f0e99) (w 0x19c007801f0eb6 0x12444587488093 0x126024837480cf 0x199434a843100a9))) (q (q (w 0x1ce2488a9080ab 0x1d633783571a09 0x15ca044c26f06ed 0x98a049c57506f6) (w 0x104a058c1d30526 0x16b205dc0970132 0x982078c6030766 0x22c64240f78242)) (q (w 0xb9c01481e881f3 0x94419882cd11f2 0x14d455140298d9e 0x2040c9411d8a52) (w 0x4a64428221024e 0x122a097c0fd0db1 0x2722099c3ab0bb2 0xa2436b41358772)))))) (q (q (q (q (q (w 0x64e09d8d0e830b 0x676104828503d5 0x1d6416b81f305e9 0x20461f41ab8536) (w 0x9020dbc16902da 0x5920e4c14119ba 0xac45641cd8122 0xcc469b402b805a)) (q (w 0x136c22c84d8839f 0x74e1b0836a83a3 0x36a0f2c18d06d1 0x185445340db8882) (w 0x83e3328c6e83d3 0x9162fc81e10b35 0x173407382ed0eed 0x163c45a800b1316))) (q (q (w 0x19841ab86011b6e 0x89406a8900849f 0x4400b806e84a3 0x98c0f6814080df) (w 0x7fa0f6c21500a2 0x8e411d41ff84f2 0x22d4005898a842b 0xacc2e686011a02)) (q (w 0x95410b8cba8473 0x6400e801e8477 0x98629d852b0026 0x16945ee8bd7179d) (w 0x2d0419186530162 0x180433b806f116a 0x2d24319406f8466 0x187411d82930b12)))) (q (q (q (w 0xa5405a40b184aa 0x2efc5ec80cb1b36 0x1f9a05ac56307ca 0xd745fd40cb8072) (w 0x7ea135c23303e6 0x119201ec979007a 0x186c10941fb8c02 0x7041bf42798ac6)) (q (w 0x3545c2427d81aa 0x7400c800e850b 0x7b411e429d8026 0x64009804883db) (w 0x2f1c42d4013803a 0xaae6df8012803b 0x160424285290025 0xac60e089f31b7e))) (q (q (w 0xaaa159c9d30025 0x4a155c9d3131a 0x7044e989d70532 0x8f447882848533) (w 0x95411280d504fa 0x8ec2c7894c850b 0x270c1bf83510c3a 0xae6137822504aa)) (q (w 0x2e1c2e280530485 0x294326861d042e 0xdf41bf82b906a2 0x14e137822504aa) (w 0x29630681ef0b4d 0x3e040808b001d 0x3b2040c0ef0399 0x15d2076c0f50976))))) (q (q (q (q (w 0x4c40df41cd90da 0x13dc1af41bf8006 0x22e045804883df 0xadc14981ed0282) (w 0x4f411988ab06b2 0x15ba0f6c1f30536 0x1d9c42d41cd839a 0x67e0cf81be842f)) (q (w 0x7a019c29b0065 0x7e00d8011002e 0xf4409f821110e1 0x8460d98910837f) (w 0x566001828d02b1 0x6e4209852d1a05 0x7c24980950172 0xe4c32d82c4803f))) (q (q (w 0x17d405cc5ad0b4e 0x5be0da816e8373 0x6c008801700cd 0x259c1c981f680cf) (w 0x25c14d816e83ef 0x90402e81c88487 0x6e619581b880bb 0x532033c0670f35)) (q (w 0x96c04b81710762 0x5c62e7821907be 0xbd20e4c48d0025 0x8ec01d826305aa) (w 0x19c2c7846903e6 0x67c3c4406784aa 0x6c405142418fea 0x1ab42d186e08147)))) (q (q (q (w 0x88a146c0030e3a 0x24bc10188850326 0x2bda0c9c2cb0a16 0x5da15bcab510a6) (w 0xea0bbc2d505ae 0xb54339403b93aa 0xb4c25086488573 0x54c36685e2857b)) (q (w 0x1de2022c24b008a 0x4c43c141539b12 0x31a215fc7ef00be 0x9c433e42c18596) (w 0x17c3c042c38d02 0x125462a42c58fda 0xa9419b836c859f 0x4400b804885ab))) (q (q (w 0x21240cf40118036 0xc1cf8828802f 0x28e08a80a28037 0x2b52053c119014d) (w 0x46c5da41199a72 0x34ec42a419f8952 0x28c08c84d10656 0x2132051c013022a)) (q (w 0x1da216bc33517de 0x3640b942d987be 0x9420b9c19701b3 0x9463f881978d3e) (w 0xb760598a8906d5 0xdb413388e905c9 0x15cc23982dd0666 0x201216ecb2d0a9a)))))))) (q (q (q (q (q (q (w 0x21f216fc8ad19da 0x9cc06780a902e6 0x29b43ab80910362 0x43c02b82148153) (w 0x34240b280ef020a 0x24405580cf013e 0x8940d981970ed6 0x1534054801101aa)) (q (w 0xc5a02bc57308e2 0x22d42fa87810732 0x1e2434f835714ca 0x1b2c16e80570ee6) (w 0x11cc28980b70842 0x2a342b9857108f6 0xc2a68b2d0aae 0x246419832880af))) (q (q (w 0x2443f38197028d 0xc02b877b0aae 0xca43f2405781d2 0x15c428e8829032e) (w 0x20943fb87790aae 0x24c09586b4813f 0x582049c8250fee 0x20942a980930ad2)) (q (w 0x1c32049cbd101f6 0x15cc0ac807d08ea 0x9c02080931846 0x27c07d8bd102be) (w 0x206c3fb88250a9a 0x179c34a402780ae 0x69c01340418bd6 0x22b4136833c80af)))) (q (q (q (w 0x1f637a80ed100a 0xb7c049cc390d31 0x4ec09782de813f 0x30e430989730626) (w 0x2fb45578a5510fa 0x2a3403ecaaf00fa 0xc2b6856b0a3a 0x30a2054c057004e)) (q (w 0x21cc16f88e50626 0x24c067c4770157 0x3b62ab856f155e 0x204207dcbc30006) (w 0x15c05480fb04a2 0x15ac28e807c8153 0x1f63c280030ada 0x1e1403e8bc301d9))) (q (q (w 0xc01380570152 0x65c432882880af 0x1de40d387e50aae 0x27a02bc02700ae) (w 0x1f62b5851d155e 0x15e01381a100ad 0xb7c3af81270101 0x66c43281a510fa)) (q (w 0x3540498aaf1066 0x1dec0d385570fce 0x9c0d08057004e 0x15e0528a86804f) (w 0x1a62040c0030651 0x82c116409f91ee 0x245c3b9406980d2 0xca2052c7890f02))))) (q (q (q (q (w 0x116a054c0030082 0xb7c05584bb08e6 0x146c28e8a5514da 0xc4c502858c8157) (w 0x1f4336809d178e 0x147406882cb05be 0x1f66a0851b0a2a 0x217204ecd410155)) (q (w 0x27410e87f1122e 0xc289851d0152 0x33c0e6409d804e 0x2ae6a08bc314da) (w 0x2a405585e714a9 0x2760138003013a 0x1f2055c0d10325 0x2504410407d95fe))) (q (q (w 0x12ec53285f50c02 0x20a405587e500fa 0x209400185130a3a 0x88c1898d0e80fb) (w 0x115c3a240ab9a82 0x29540e686b3178e 0x1c746a082cb0a16 0x344001809d00fa)) (q (w 0x104055407d804e 0x2ae06c8198813b 0x954300858f00ad 0x4ec35640578022) (w 0x36632b868e819f 0x194c30f84450025 0x9d2076c63b0c66 0xa944b440fb850e)))) (q (q (q (w 0x7d46368048821f 0xaaa095c09713b2 0x2f8c11a869d02fe 0x24ac40c8012825f) (w 0x1fd20a3c69d0932 0x5663f387eb0a3a 0x3b65a0860101d9 0x3b20afc8d70ef5)) (q (w 0x158c1a140ed8cde 0x1a8c15541618ac2 0x5ce351829882cb 0x5fe2a185310025) (w 0x64e19883390dc1 0x19f424f83950249 0x4a0ccc4bf098a 0x98a0d0c4ef1b8a))) (q (q (w 0x441a541a58022 0x736008842a834f 0x203a0fac0110491 0x4468a420b8022) (w 0x8760088608842b 0x197a091c0110245 0x440de42498022 0x9460088442837b)) (q (w 0x1f52131c0110775 0x4443d42878022 0xa9600888be8533 0x14a0f6c01103d9) (w 0x4411c40538022 0x1a8c0dd82aa8023 0x14dc0b081468473 0x4bc34e806e82c3)))))) (q (q (q (q (w 0x7d407242dd8a7e 0x39634e892b17ae 0x3a0fac26319b5 0x186c05a42638212) (w 0x5a4082800e816b 0x12c40de42e982da 0x4fc06741bd858e 0xd5424180ea819f)) (q (w 0x8ba075c5d30846 0x2c1a102c205125a 0x13aa0e6c1cd028a 0x87c0a042c78a92) (w 0x36bc33f421f847a 0x29a176c665120a 0x21402440a78212 0x3b45a04085811e))) (q (q (w 0x3b60d787f8811f 0x1dea084c3130dad 0xe43f441af80fa 0x2abc0c5831c85e3) (w 0xb363328331059a 0x210a065c0cb106d 0xe43c442f185e2 0x20b4013882a85eb)) (q (w 0x1a744c5806e860f 0xc262b0801280df 0x211a185c07d1061 0xf144fc4217842e) (w 0xe4c11689530402 0x18046db8a2d03aa 0x226c432430d80f2 0x36bc2d1430f914e)))) (w 0x23c31043158fc2 0x18cc31d84630a8a 0x47c2330c02 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,67),(2,139103322087612),(3,123709488275657),(4,15034212557),(5,1139536613296578748),(7,689131016530862120),(8,9445872503453977837761),(9,14631420108),(10,138548733771828),(11,123151745294361),(12,119860593524871),(13,9298059791354036756505),(14,1135033558256492585),(15,70125999572398989697490984),(17,24181209923200708662960146),(19,7933054824773782511656),(20,973058653721331985961728704552),(21,4630945797),(23,15369674953),(24,9076843046387410395271),(25,8449572640197643239464),(26,1139534415145410646),(27,116561655931021),(28,16980385985),(29,4706086068665628226504392199807028),(30,42540427889220429376047691204699529257),(32,107),(33,8187715631),(34,247607957051745748504121892885),(35,8412152194057900466201),(36,9798992004),(38,108311694327940),(39,36876148469225535628967952),(41,633901470964047010479254962216),(42,563006035292856342),(43,9335092958719802458152),(44,125908377215129),(45,1108007568553951367),(46,70126183936239890450153512),(47,12953264180),(49,454914145604149284),(50,391835709717291015),(51,609136323244053498928696819752),(52,463910896545333255),(53,101715026550825),(54,382828509992763397),(55,76473081517835373067698216),(57,8560329705424642711688),(58,140754468692161),(61,2474723874614291978589660040773676),(62,7933054824773782773813),(64,7114334273),(66,110510717607976),(67,8781690628810659381398),(68,77378373754336014173110312),(69,689131016531525672),(71,77380587543791386886537256),(72,954816452954177601),(73,6308667439),(74,110510650499112),(75,110511187370024),(76,15638011944),(77,7379346223155702169641),(78,2435262980845249642500),(79,31133308248328310979248172),(81,343041184048287728553443967091925261393961),(82,8117252007751995359256),(83,117108257235078),(84,794689),(85,85232738676073068660744206),(87,1153060608197230779),(88,77380329293848260249157672),(89,262471701406026817888745537580),(90,9445773420962701238425),(91,309517049787042104611669819408),(92,584377824689692690899568074804),(93,936859236700463144),(94,9445872493556158439572),(95,144296340871759396504834106584161103396880),(96,37782658488106155097006116),(98,1013427578131193942),(99,68724778934280),(100,7933059301985063698456),(101,1013426472713093184),(102,1013431426019287174),(103,218257487486980),(104,46732801286149),(106,106115288473640),(107,139104060448820),(108,1139540462862303411),(109,4021840619162602684460),(111,4612149930974878580780),(112,4612149930974878523436),(113,8265145764850865651860),(114,9335097460120071250096),(115,127008962699471),(116,434201),(117,9076838532341147705542),(118,20771337532985030035273861553694343174),(120,1044961021927202980),(121,6913040431),(123,959372835851370548),(124,68009936535594184767217704),(125,4095636594410358448172),(127,262472003489934794403223273493),(128,1382790495990665293686189290620777462394667014),(129,33551455035463848864268334),(131,84122639949876),(132,262474118076961819944848523303),(133,684629065969598488),(134,117657945514070),(135,35737685041193),(137,55531041890309),(139,84122639835188),(140,69219120722232883017269396),(141,117108257234996),(142,8302030245798761136152),(143,4362444832),(144,14295408692),(145,8117526774614909304884),(146,32946918338680239438708780),(148,68009936531091134895677493),(149,7933005276386017091624),(150,47833453633555),(151,139103322169557),(153,125907840344200),(154,8449577176787116400692),(155,68725584339004),(158,828752501658509364),(160,8560118009300698333224),(163,1139534415682830551),(164,1013430876397371517),(165,43432856993809),(166,69823399088004176815374468),(168,1139534415145902166),(169,60451899277375257822535704),(170,148379895468862569174326649463486122729509),(171,1837526928459399234),(172,9298167936027263213632),(175,9298113859840010592280),(176,1139536614907371733),(177,56630687637529),(178,1013428127954116768),(183,1013411081496887348),(184,8523427204579470811176),(185,123709488111769),(187,122607560253492),(188,454910295165779973),(189,17614339972784909714679224528248799298),(190,32039928803546089866297350),(191,14832804046),(192,1013428127551135879),(194,274854729018971232707811794950),(196,4501275802401721557015),(200,46733271146501),(201,14610384314609596538926),(202,9445872500153832145056),(203,139101174177832),(204,20771662135726772305138711770542997524),(206,14429249577),(207,968391031631585332),(208,9076811512392449597590),(210,12483674284),(211,16980091054),(212,2211045120313011353934015521734700),(213,64382679281240604087320616),(215,64987585124577065858146328),(219,67706635020898421984460840),(220,574473395282612384192801513524),(222,4990042279903524421793342460952721),(223,6912811015),(225,1139536614907363414),(226,76473782309394411600511012),(227,15089819494550180372486),(228,123709689569486),(229,1130506872912248884),(230,74356870952121120821756036),(231,68723436593172),(232,47834259382294),(233,123154966519856),(236,55529901105197),(237,1013427576855248936),(241,66498779058381475044515913),(242,52231164887063),(243,69218825511269061469970484),(244,8389451823),(245,122060219932713),(246,125904349462568),(247,53882311630898),(248,90718635196456),(249,125905154768936),(250,5132024102819174781986969403130057),(251,70126146885093315647807548),(252,125905155432500),(253,76473339781261803480842292),(254,1026915284114505769),(255,1026924629963341877),(258,56628003282952),(261,1040453574142902404),(262,8052379083746471807875246555832326),(263,37782732297602098212061228),(264,869295893421031557),(265,1071983719807115465),(266,140754468700334),(267,126452159529056),(268,127004801294376),(269,963823652343136321),(270,139102986444974),(271,70126183868681498664402984),(272,105565531840553),(273,35738154868777),(274,12953460776),(275,901145),(276,8597137613633330126980),(281,15638241320),(282,1139534415213011132),(283,14647097636781151133702),(284,123709488275649),(285,1108012517094187048),(286,8560118009300832780328),(287,105565532651561),(288,1135012669415194730),(289,1013420427345035304),(290,563005485335617581),(292,8523427206779434082451),(293,22542538678277),(294,8302003219252859027591),(295,77380587548294986648264756),(296,9335083942172886859828),(297,128108608659496),(298,15638257704),(299,1564845),(300,139104999972916),(301,128108608430120),(302,454917444139106381),(303,968375085693083795),(304,1139534415615680718),(305,7859002108066067292200),(306,76170481055921719178928181),(309,1153060608196116520),(311,106115287646248),(313,11879456808),(314,4095636594410358423596),(315,9445872477611964604468),(316,1040455223410811081),(317,7933032307332046069895),(318,77379554359467530467352616),(319,9334921797192131969076),(321,1022420481855356980),(322,77379775864514351031590952),(323,112710210723974),(326,2535563671553217339956758638018564),(327,127008962617545),(329,11879702568),(332,123709353820313),(333,101715093651496),(334,119860593524789),(337,4362461201),(338,968384434159108228),(339,58278545989657),(340,563005484463398985),(341,1153045214095122592),(342,4501496501875354517541),(343,1139534415212847257),(344,9445746397715535241369),(345,9445746395516646293664),(346,7416460413525533196328),(347,1918632533647182315524),(348,9076816018191838306356),(349,1139541562978214089),(350,67076786659347),(351,1035883993683623959),(352,68723033874473),(353,68727664771117),(354,1026875694917255192),(355,1108003719926767669),(358,68723436593185),(359,8560329699926144655505),(362,562985690569449504),(363,554662125221656728397125492789),(364,1040449725382860996),(365,138546787024920),(366,9335083949321189130280),(367,37480611406059396386897940),(368,77380586962747860722294825),(372,6789122479188200562728),(374,309517049897745088701331423292),(375,103916265316404),(376,1013427572224737344),(377,846777896961998900),(378,1013416029232005144),(379,846774597487591476),(380,846777896022474804),(387,67707668218673696745103400),(388,1013432526134952140),(389,69521167682665951664021557),(390,76473081517829866180124697),(391,563006032407019564),(392,105565532651573),(393,434183),(394,2535563672762327766641307019599925),(396,4501464973377817395244),(400,1007638),(404,58280626372673),(413,9335043396577402855492),(415,68726255534125),(418,3099219650765100589062),(419,15089999660526313381934),(420,139100906020916),(422,106115557072948),(423,106115556352025),(430,16980090932),(439,11878801468),(440,3800484189480675614761),(441,68726725238869),(449,262470492295739760873408970758),(450,60480052338695),(452,216060880781411),(459,454916893846347846),(461,20771337580030681127386425495774412844),(462,454917443333464069),(463,563008231967301657),(464,684626312559861784),(466,170158797759864815615706548080821821030404),(467,11953940565911115702276),(470,76472860093815957097971736),(474,1013427027905249413),(475,68727664648261),(481,1026937276964839556),(483,139103321595999),(486,463918595274252313),(489,2150158273188931589491075288940550),(490,98530332314965985013850118),(499,990910129816936500),(507,833201118925619224),(512,309517050155922934641713160214),(513,360328106927792153),(515,1040453574143418518),(526,1567320846489067599),(527,123160269398222),(528,15053020595190753755202),(531,7382818857),(532,8389255239),(536,563017030409134125),(540,51132458672198),(548,139104060350657),(562,71939794170730649237487668),(564,127008962355252),(566,4027015194),(567,123709488275481),(590,1040449725516685447),(595,14757823148216879308818),(598,32988906004525),(599,477405752508727300),(601,9224371956932157210771),(611,4787215711312250152694669764755508),(615,1040453574143418566),(618,262463237744544753136515039236),(619,1112490274037334068),(622,55531914371117),(623,1013431975708008608),(625,12953559092),(626,574470072618604241376110510144),(628,122060220711062),(631,1013428127551529110),(632,8560329703775375245365),(643,9076807008792956420246),(645,3355779079),(657,262472305979671137239970709570),(658,139103590686772),(680,68726725025851),(690,17593863946245),(701,1139548160517742812),(732,7181492262),(734,50583239294995),(743,1040457422434017446),(753,88255274414892394825711620),(759,105561505751093),(760,35737282355232),(761,454899300049461268),(780,1648378493358686254),(785,1139548160719028412),(789,463924642991120452),(820,68726054076475),(821,761947),(826,8560329705424642711685),(835,9482766002593492795444),(845,60755606706019483583152181),(852,40134322102279),(854,1787965337157812228),(857,1823994134176776196),(858,1842008532686258180),(860,20771337580031890126993015319470374932),(863,720660062952030231),(864,14362542104),(868,3318043),(875,262474118076930293647676858374),(876,252559716987521837668862312452),(877,8275532635339926829490472726577196),(880,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(885,1176501089039917271056484411686916),(887,37480611406061045989883948),(894,2662693),(895,68725584339012),(897,3252551),(898,262472305868950137102397882384),(900,307041169819187842248950251586),(901,77379554427031419408810008),(902,14610298737421724516418),(903,14647120165776485146642),(905,224307217989731),(906,454917444138770437),(913,2515281263158676100723159224303636),(917,3285359),(927,274853519207743932435632537604),(936,14362869824),(938,20771337619650807530179553494445801518),(940,1026937826451808308),(942,900803498021822473),(947,139103657795686),(952,125909249663177),(954,20771337617172509157238693219583508524),(955,71335183677961896652873934),(963,7933005263191407755399),(966,68723033874452),(968,4094124070),(970,1139536614907257008),(972,68725181653069),(974,1139540462862303419),(977,68723839246368),(981,1044962120431878238),(994,130299040931876),(996,15905824860),(999,15034138720),(1000,15302574180),(1005,1044962121573064870),(1009,1040455222470844551),(1020,2150098844208105591415721020260358),(1026,4026966036),(1028,122060220211335),(1029,16980222145),(1034,55615199843208263807606836),(1036,1153045214430683343),(1043,292763115857453076),(1050,14610321264214611951655),(1056,139100570148916),(1061,30830043609106845318397956),(1065,1918569482702643314692),(1071,262463237744585285533027155974),(1072,1139548160517644476),(1073,32039670459043319678009362),(1074,1024094),(1075,139103322054809),(1077,770131),(1081,1024097),(1083,119688268305299409180672066),(1084,6912786473),(1086,770070),(1090,434198),(1091,712757),(1093,712789),(1094,563006032944046133),(1095,9335011873581047660608),(1096,1013430876196044895),(1098,4612163456067411910716),(1099,1139536064882180192),(1101,4095636603756207259692),(1103,8389509214),(1104,88255311515560969450618884),(1107,1024110),(1109,10268876852),(1110,3557064724),(1114,1153060608197492924),(1115,1153060608666992819),(1116,262470492037476332793191841836),(1117,103366442246196),(1130,140754468577468),(1133,7895931627206777421888),(1134,88520954478656),(1136,720660063086346249),(1138,794715),(1140,770099),(1141,720660062951104521),(1145,1139532214645293120),(1146,8781695137908314874032),(1147,33551491928950896100589612),(1153,141304223498304),(1154,8389361724),(1156,8389492796),(1161,828752501322186803),(1162,105562780213273),(1165,70126147164355522254413862),(1170,95668719894569),(1172,4026966052),(1173,1153060607929049303),(1175,434214),(1181,2056286),(1182,1826941),(1183,8389492828),(1185,8412616123095850721344),(1188,454914145604223049),(1189,9445602263833211363488),(1190,77380550686333686760472748),(1191,454910296508121096),(1192,6510313504),(1198,130300517498972),(1201,123709488275508),(1205,127007486189734),(1209,770086),(1210,990895282383364229),(1213,311321),(1215,127558851682329),(1218,8560320698775009263749),(1221,9335092958719869878472),(1229,56630687899673),(1231,117661972824128),(1235,1013431976244928672),(1236,1139511872741122100),(1237,118211795779732),(1240,409625),(1241,328789163828887577),(1242,5839044630),(1243,6912925737),(1246,8265105173622024585281),(1248,8523364153085175996551),(1251,846777894210412596),(1252,968391031027605556),(1254,1024087),(1256,1013427577928990736),(1257,1153045214095073440),(1258,1022420481855488052),(1261,828750302635278469),(1262,117107921231941),(1263,1139511871801598004),(1264,139102516822068),(1265,56826302378620841930293300),(1266,1153060609606852796),(1279,56631627399206),(1280,1139540462862303355),(1288,140754468692020),(1292,55615199843205515028537396),(1293,2147688468),(1295,1040453574143418569),(1297,770073),(1298,794649),(1300,37480611392548597437677612),(1302,129757876101316),(1304,465521071410221934949739954200),(1305,8264825944947502260245),(1307,15089914069593136472110),(1308,204819),(1310,1108007568822427783),(1314,25389877416323669033009156),(1319,139102516609076),(1322,901217),(1323,8560320698774203703348),(1326,8781695141208057897161),(1328,55531042119757),(1332,121501739794452),(1333,1013430326977044532),(1334,794683),(1335,22542136057863),(1338,68727664549933),(1339,32038895677780574549164076),(1341,68723839295520),(1343,68724644716614),(1346,8187682863),(1350,876638),(1356,401455),(1357,1071983720276877513),(1358,70126110207819738898407560),(1361,981897982155882520),(1362,6510092348),(1364,9076798001593969737874),(1365,32038895623730781414014992),(1367,770107),(1370,1918569481602930360324),(1372,35737282281494),(1374,68726255427661),(1375,68725651284027),(1376,170161456337575601869779096912309474443270),(1380,59380540940324),(1382,463924644064911433),(1384,56631627014151),(1388,59380540940356),(1391,1153049061915754607),(1400,1153027620096901265),(1404,8389042221),(1407,55528894308372),(1411,1108003719927685270),(1413,123709353918617),(1414,1153060609606910145),(1421,1765472083670319150),(1422,1108007568553951303),(1424,6912622639),(1426,37782916814587380084842549),(1427,454917444139032612),(1433,563017030878896181),(1434,66498963705999737239036052),(1437,9445746393866841956512),(1446,828750302635262087),(1448,129757876101284),(1449,1108003720128938134),(1455,1153045214564786336),(1457,9445746396616157946057),(1458,1040449724912705683),(1459,47830433693704),(1462,4899151889),(1466,8265109703064537825376),(1469,1108003719121936531),(1473,8275485592711776536339048928231490),(1476,123709354033300),(1477,77380587498711402630520873),(1478,75319298277412),(1479,1153045214564942025),(1487,1237045),(1489,4362412049),(1491,120960709206169),(1493,1040449725718405270),(1495,1237042),(1496,15906349181),(1503,8781663611061588770958),(1505,53332488609865),(1507,6912647209),(1508,14905446628856040955950),(1509,67076786634805),(1513,1031448024021835924),(1514,1153045214564819104),(1515,1139538264174731440),(1518,1139538264443338916),(1521,1139534415213011092),(1527,139102651064473),(1533,9445872504003733455012),(1535,1040457423105220809),(1538,5838782483),(1539,563017029335531597),(1541,56631627382820),(1545,87),(1548,68725852823612),(1549,563017029805154349),(1550,1040455223679312073),(1551,901142),(1553,53332622811168),(1560,6912647215),(1563,8191322730618124664967),(1569,990909029500002437),(1579,67077122302031),(1584,9076870068535266394247),(1586,6912622633),(1592,6912548889),(1595,56628070391816),(1610,1368089),(1615,563005484866117705),(1617,15436791910),(1619,37480611550193828399530053),(1620,418877101442629640),(1621,463926292661289037),(1622,68723839246353),(1624,141302344679488),(1629,9076843046387410395302),(1635,35738154770449),(1637,139100905013300),(1640,138552828133500),(1643,905311496300576901),(1647,2535563671855448907461402672087084),(1653,168797668312495663247319598601769736323138),(1669,139104060399804),(1672,391853302507315220),(1675,9445777914665784180911),(1682,1153060608063275196),(1685,16980287635),(1686,1153060608667197633),(1687,328785314934104084),(1692,1031444175731146949),(1696,3557154857),(1699,633901772974222060490687414333),(1700,55529364168745),(1709,9445872493553204494360),(1710,959350293513273368),(1712,262471700520470493116602925062),(1715,454889953395261445),(1721,12684894273),(1722,1153060607123529837),(1725,1108007568553976006),(1732,486445391383535689),(1734,22541666271249),(1753,2150148367250544283765036835766278),(1755,139103724937380),(1757,463910896545333273),(1762,1108009218089869462),(1770,6912417799),(1772,454915245585637449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2670142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51a18bc23317f5 0x157c18a431b8a6e 0xc561988aaf1832 0xc7e074878505bd) (w 0x14bc10087db0025 0xa0410e82fd0a82 0xc8c536831e8647 0x1dcc16582550f12)) (q (w 0x1e0c3be887301d2 0x8e43bf431f81d2 0x1df43b9831f064b 0x10c187431f81d2) (w 0x1dfc17a81cf0cca 0x1dcc1f7831f004e 0x22b2187c0e90efa 0x1e2218fc80504da))) (q (q (w 0xc3a193c1d51b6e 0xe841b5430f863e 0x1b5c11e8a9904e6 0xc4c196820103aa) (w 0x201449788ad0622 0xd8c3c182550f0a 0x1e14040431181d2 0xce63bf831f81d2)) (q (w 0xc3a19ec0031119 0xc9c3c043118622 0x3a42f982eb0f1a 0x1e0c18783110666) (w 0x14bc10e42eb81d2 0x163c300823b0eee 0xc3e330825501ce 0x3a43c2810905f9)))) (q (q (q (w 0x6bc1918a6d0596 0xfbc3c482f50efe 0x3a43c182cb04aa 0x1df43b988730623) (w 0x1df43b9832501d2 0x3f4425432381d2 0x10c191877b01ea 0xbac00183110cca)) (q (w 0x3d6074877d0ee6 0x3f634f830f0021 0x24a40ec83930179 0x1dfc3c081af03c2) (w 0x1e2417a869f01fa 0x3d407483ef15f2 0x3a43be87830ee6 0x1dfa05ec2eb01de))) (q (q (w 0xc5f180f58652 0x3bc074877d0f0a 0x1a5a0ecc0bd05d6 0xb8c0f2c88503ca) (w 0x17d42cc85a10c7a 0xe6405881a70d22 0x1bc34e853f0f02 0x7643bd80271466)) (q (w 0xbac3c1866107de 0x1be05e80e90efa 0xc037888d0f11 0xd9a037c0bd01d2) (w 0x1ba05ec333095a 0x23c3c0406f9826 0x766074806f0b5e 0x23942da8397013d))))) (q (q (q (q (w 0x29b452a8557125e 0x1a7c112800303b2 0xfbc3bf81af0f12 0x1df43b982f500de) (w 0x337c106409f81d2 0x1dec45383130c26 0xc0e786e10472 0x73e0748c310f0a)) (q (w 0x2b4453f86130db5 0x8dc44283d1070a 0x1b8437282390ef6 0x3a461887850006) (w 0x11b40c782fe83b3 0x73c0ec8aaf0662 0x1dcc3be88730efe 0x1bc165809f01d2))) (q (q (w 0x4bc0748338813f 0xda20c7c0e90f12 0x1b84557831d0316 0x18fc1fa83d1041a) (w 0x298422082810c8e 0x55419581a71956 0x2c9c2fa862b0d22 0x1e042c58d890732)) (q (w 0x1dfc34e82dd0a7e 0x1e240c7877b004e 0x1df43c2800307de 0x62e037809f01d2) (w 0x63e19a866503c9 0x2cc45c856b14f5 0x2ce3328c570a2e 0xc25a831501bd)))) (q (q (q (w 0xcd448284410f0a 0x5520e7c6651666 0x162c1cc8b27159a 0x1dec09b86970352) (w 0x2ccc22080b3039e 0x7a43328335120a 0x1e14001809f0316 0xc5a04fc0e900de)) (q (w 0x7540f0878106ae 0x1e020aac69f01d2 0x24a4138808f1592 0x27c074806f0b5e) (w 0x1a7c3bf81af02aa 0x1df41f7878905ea 0x3a43b98225013e 0x3d2047c09f15f2))) (q (q (w 0x23c3c28003025e 0x302a07ac0e90efa 0xb743c081e10732 0x3d43bd80270efe) (w 0x27c074877d07de 0x199453a406f80de 0x27c047806f0f12 0x1e02037cc1301d2)) (q (w 0x24a46a481d51b6e 0x1bba047c06f01d2 0x1bc3c28d4114da 0x3a43b982f50efe) (w 0x27e0748789011e 0x180451682610079 0x39c2c785cd1b6e 0x2e2c5f1403d8d3a)))))) (q (q (q (q (q (w 0x1e04170877b0a6e 0x1bc074869d007a 0x1e2404f8339007b 0x1e0c439809f81d2) (w 0xcd444a40f581d2 0x157c290877482ab 0x142c432828d09ea 0xc1658d4101a2)) (q (w 0x62e03780e90f0a 0x1e0c04f82390ef6 0x76607480f50efe 0x77411c80c10ef5) (w 0x1e0c04f806f03b2 0x30607480f50efe 0xc06081550ee5 0x3a43c1809f0f0a))) (q (q (w 0x3063008448813f 0x3a43be83ef035e 0x7746ba8ac881eb 0x1dfc0d780f50f02) (w 0x1bc1f782f50d3e 0x3a43c4877d013e 0x1a5c1e3874e81eb 0x1a44331832b198e)) (q (w 0x1e04300853f0af6 0x1a74097877b06e2 0x1bc04f831f0efe 0x1e2407a877301d2) (w 0x21cc07ac0e90efa 0x3a43b9877d064a 0x27c1b8818a825f 0x1df4097877b00de)))) (q (q (q (w 0x1ea097c0f501d2 0x73c3bd8371026e 0x2ccc48284410166 0xc097833503d2) (w 0x199404f806f0f0a 0x1ee074877d01ea 0x8c43ae806b15e1 0x1a7c047832b04d2)) (q (w 0xf43bf831f0ee6 0x1ec0eb877d07de 0xf6074878900de 0x151469687c50149) (w 0xbd434f877f035e 0x75c3be83ef0ee6 0x1e0c3c4806f00f6 0x1ea01ec0e9007a))) (q (q (w 0xb0401e806f021e 0xf6609806f00f6 0x20e2035c2ad05c9 0x32c416406f85e2) (w 0x23e084892e80f7 0x13c410085490f55 0x304c41f409f925e 0x1f9401c881e814b)) (q (w 0x3d616e88208167 0x1fa2084c4a70c91 0x2b62087c83903b6 0x23d2097c3b70bee) (w 0x3143f44155844a 0x3b619a80ec818b 0x1e140c5c0031129 0xb3447b41af81d2))))) (q (q (q (q (w 0xda445385210a32 0x6bc2c58245120a 0x1de4003877b0006 0xc220d7c0e9007a) (w 0x25400f81330ac6 0x32b43a7401f8132 0x1de40d78781003e 0x1c2a04ac0e9007a)) (q (w 0x1dcc35181bb1676 0x1de42488095035f 0x6ba04ac03d01d2 0x1de42488095066a) (w 0x1dfa04ac0e9007a 0x25407481af90e6 0x4a04ac0e90efa 0x14fc0d38819000a))) (q (q (w 0xa4c0d3c69d1256 0xf43bc809901ca 0x1dfa072c0e90f12 0x1df404a80e5154a) (w 0x345c00941cf81d2 0x1a7c2a28075043a 0x78441a40759016 0x24a45368a55046e)) (q (w 0x1dec4b98313100a 0xd5c005878100ea 0x73c3b982250aae 0x1de404c87850006) (w 0x3943bf8789007a 0x73e074877d012a 0x75e07480e50671 0x1b6435a86131705)))) (q (q (q (w 0x21ac472813b0512 0xc4c442811314aa 0x1d43c0877b12e6 0x75c3b982250016) (w 0x1dfc0e7832b0aae 0x26404a878901ca 0xf43bc87850006 0x1d660980e90efa)) (q (w 0x2561ef85d3013d 0x1de403a8bc70f06 0x3a4360803d01d2 0x2e1ab800a807b) (w 0xd442140758ee6 0x35414c40e58f9e 0x157c58d40e9807a 0x1a62014c8a70052))) (q (q (w 0x33430880131122 0x49c2e18dc5036a 0xfa449788850402 0x19842c780e7013e) (w 0x33425941cf807a 0x5960e08164819b 0x51400782110091 0x62a007c2e90286)) (q (w 0xa120c5c335107e 0x1a8c07c827d03fe 0x1fa406280d5044a 0x1f3c41e80e50316) (w 0x25c03940f9807a 0x29c5c4407384aa 0xf40c5c4a9093a 0x2c605881a683af))))))) (q (q (q (q (q (q (w 0x145eb832b06dd 0x6d414388e0800b 0x20a442a8837129e 0xfa46e28013000a) (w 0x27c09383c507ca 0x198419e81d7110a 0x1601e807304aa 0x21920d3c1730079)) (q (w 0x19ec03541d7858e 0x12a43f38949164a 0x1f9416581d70936 0x198433281a70fda) (w 0xaaa0ecc03d00e6 0x76e658803d11ba 0x2c20eec1a70fe9 0x77415787ed1286))) (q (q (w 0x198465881db0196 0x140ec803d00e6 0x223410b400581f2 0x5cc3f740738006) (w 0xf4002807380e6 0x55c049400581f2 0x298409d86d90d6a 0xc1c1cc83f50226)) (q (w 0xf141ef8bef103e 0x221404f8313109a 0x2124001888d125e 0x24e01e884704aa) (w 0x6cc01e8b9f036d 0xf404987eb01aa 0x1607c8005108a 0x312007c0d5001d)))) (q (q (q (w 0x39444687e901d2 0x2192049c03d0006 0x2be433280430052 0x1412981ce8053) (w 0x1cc01e40438126 0xf2021c0430126 0x262c02b400f801e 0x21341008bef1976)) (q (w 0x163c129818f125e 0x1f3c423866102e2 0x15e0218005007a 0x164407e80291099) (w 0x143e788471092 0x1602180570fd6 0x45401e40299826 0x5a4131816c8087))) (q (q (w 0xd141734057807a 0x1ce01e814f05ca 0xcb4047828914a9 0xbf4189804100e6) (w 0x16bc0148885017a 0xa2047c2cb096a 0x3a049c5af10e6 0x223c3fa40b18366)) (q (w 0x24c609808f007a 0x6cc0078842811f 0x24c609803d032e 0xa24081400f811e) (w 0x294194899e811f 0x3c2d780290006 0x96c1ef809e8127 0x16bc0148093004e))))) (q (q (q (q (w 0x2e7c174400f801e 0xf400780d50366 0xa634f8010801f 0xb2c0df807305fd) (w 0x117407f4093866a 0x219445385f700d6 0x16441d8909100a 0xf41658093103a)) (q (w 0xcd4332883f096a 0x1ae609800f107a 0x21cc46d8baf00ad 0x304c03587e901aa) (w 0x13202bc2cb007a 0xa645858d2b0252 0x33c01080811072 0xc4c039832d0dc2))) (q (q (w 0xc3f480bd110a 0x210c41f84b5007a 0x20f41658b2100ae 0xf40cb800f1826) (w 0x8660980571086 0xe6c3d181891109 0x1a0445385210c26 0x30c4165800315f2)) (q (w 0x20f441f83350cca 0x304c010882b001e 0x31443987ce809b 0x1360108c13009a) (w 0x55c1668a750dc9 0xcd4332800306d2 0x304c41f808080af 0x13401e806b81ca)))) (q (q (q (w 0x65c01e40939826 0x24c0268cd1133e 0x2fbc3fa40218042 0x2a4010803d10e6) (w 0x12a40218b88809b 0x15c43240938fd6 0xcd459989050882 0x27e5f7803c80af)) (q (w 0x27c02182650995 0xb2c442831300e6 0x24c01084a9096a 0x15a026c021009a) (w 0x66c61140578cca 0x3bc0e3869b0842 0x239430982df024e 0x295453682ff0626))) (q (q (w 0x9c01e80030aae 0x2c8402687e70fe2 0x8405487ef0596 0xa92007c873001e) (w 0x1a6c66b80bb020a 0x8401e81b50922 0x24e433803c804f 0x1cc34e892b1a8d)) (q (w 0x9e013884c81ab 0x74a074c8671059 0x264000829f04e6 0x218c0ea80930003) (w 0xf404b802701d2 0xb2c5908041009a 0x49c269800f000a 0x221409d892f0402)))))) (q (q (q (q (q (w 0x16d434a40278042 0x9426083f90c7e 0x2f2417186b30056 0x68c375402b8006) (w 0x6441b483670cda 0x218c015809383ca 0x2f402088371052 0x141658b21125e)) (q (w 0x221409d831309a6 0x6d406a40e98042 0x356165803d105a 0x4ec18980bd0125) (w 0x44c07a4093910a 0x2f2401586b3103e 0xc4c49780030126 0x104442813b10c6))) (q (q (w 0x134c00282cb1642 0x9c07480d50042 0xc4c0078885009a 0x7242c340278042) (w 0x24ac0da88f313a6 0x1fac3fa8cb10fd6 0x3c0138021007a 0x140f48056804f)) (q (w 0x169a015c02109a6 0x17d43f681d50466 0x24fc0bc88ad0c9a 0x337c067823703ae) (w 0x2f2c19881930936 0x157c09d85b31582 0xbfc4978313114e 0xb2c2f7800310ca)))) (q (q (q (w 0x1994618802115f2 0x14026802b0fce 0x9c2f784d3001e 0x2c401e40058042) (w 0x1032002c0050042 0x15cc23884130452 0xa9427485490012 0x66c0b581050222)) (q (w 0x14110803d02da 0x14110816b0086 0x118420f400f807a 0x287c1d78c43081a) (w 0x2e7c007402187be 0x2a45e387ee801f 0xf45b28027800a 0x3c04680830092))) (q (q (w 0x8dc57f400f807a 0xcb4422882d0dc2 0x211c11185cf1756 0x2f1c5cf8201040e) (w 0x212405e892f1a82 0x14001800f0fd6 0x15c44ee83f8801f 0x15241e280610336)) (q (w 0x101c5a9816b02d2 0x12a424e80a70cc2 0x2a43f28b9f007a 0x3c01380050442) (w 0x1f404887e6804f 0x3e0078003004e 0x130420e81ef194d 0x2bfc25085bd0e26))))) (q (q (q (q (w 0x1c940688237013a 0xb5c51b86e1105a 0x63c1038223065a 0x2f44978d41178e) (w 0xc3f588490596 0x3e0078005007a 0x1fe400282a106cd 0x9e00288270006)) (q (w 0x141108b9f02d1 0xae01e800f036a 0x10e0028ba30ed5 0x64021869d0329) (w 0x5b403f88090ac2 0x5140c081b50442 0x10407680270656 0x209c024803f0006))) (q (q (w 0xf40828111000a 0x66007802b01de 0x82c45685491ac1 0x1fbc0b489db01de) (w 0xbfc5e381270276 0xc11082cb0a16 0x1400c87f1007a 0xf4007856711ba)) (q (w 0x2d94024400f8032 0x19d40a64019811a 0x2f1c42340278032 0x3bc3c3402b800a) (w 0x350443982df0366 0xac007836314da 0x5142748549151a 0xfe002803d07c2)))) (q (q (q (w 0x8c2021cbc70009 0x1bbc0b3826900c2 0x217c0248929020a 0x49c09d81b319ae) (w 0x21cc6a0887d0626 0x10c42b855714da 0xd8c001802b007e 0xfe002803d001e)) (q (w 0x11ac13d8a9b0785 0x270410585070012 0xf7c330800d028a 0x3ac5cf85068013) (w 0x12401083df0cc2 0xf4004801916ca 0x192c066400d807e 0x13bc0d0824d054a))) (q (q (w 0x49c26f84e919ae 0x70443288850a92 0x341578005003a 0x3604a800f007a) (w 0xc2a00cc7e3004d 0x860068005178e 0x74157802b013e 0x76002800f007a)) (q (w 0xf443981650055 0xaa00ec01d001e 0x3c01e802102e6 0x38c203401d803a) (w 0x12740538661160e 0x8601e801d0952 0xed429a80a30135 0x704157829d02ce)))))))) (q (q (q (q (q (q (q (w 0x2c1c20380210ac2 0x29c3308005001a 0xf400e84a9093a 0x101a010cb9f001e) (w 0x2e7c010801d127a 0x4ec08080728043 0x21cc53682df110a 0xb2c01e814f0a16)) (q (w 0x20cc013c0051a82 0x34007836300fa 0x5cc426402b8042 0xabc0148844807f) (w 0x3c01f803c8053 0xa434f82e0807f 0x3c1b1803d0166 0x8400e8005001a))) (q (q (w 0xac03d803f0056 0x3600783630042 0xa342af80cf10ed 0x3442858865110a) (w 0xc41688491a82 0x7600282c10596 0x3400e81a7001d 0x9a006c0210056)) (q (w 0x1d42007c0030652 0xa643e7401d801a 0x34052803d0102 0x760028221003a) (w 0x3405284b5001d 0xd8c443806e8043 0x8600e8021001a 0xf4351893d0561)))) (q (q (q (w 0x8400688730f9e 0x1374494401d803a 0x4442f84d50fa2 0x1a7c651813b0c7a) (w 0x2f1c49788850d2e 0x29b42ab80d1133e 0xc285800f0652 0x2943e782cb000a)) (q (w 0x21cc00e800d19a2 0xf2002c00d0f9e 0x159c609800d01ca 0x63c062400f800a) (w 0x3c006801d000a 0x15240f54005910e 0x542a283e6801b 0x135c0e6400f800a))) (q (q (w 0x46c0f9829b0356 0x1409a84a900b2 0xf945bd80488023 0x1d4200ac661093a) (w 0x3c609805f00d6 0xd74430400f800a 0x1415c401d800a 0x3da013c1a50043)) (q (w 0x258c426402984de 0x3c4218789144a 0x72015cc13000a 0x18041198bdd0ca6) (w 0x76015800503e6 0xd8c01ec23f149d 0x3043f2403f800a 0xac007802f007e))))) (q (q (q (q (w 0x1a7c6ad4043803a 0x143c280810ee6 0x1dfa026c00f0056 0xac007804d02c2) (w 0x131a02bca25009b 0x279445b86910ca6 0xfc3f5890306ae 0x143008dbb03aa)) (q (w 0x3c0b0830d108e 0x74021804d00ae 0x304c086803f8056 0xf400e4043801e) (w 0xfc02188390072 0x14007802b1826 0x141a480ae801f 0xae3c28328803b))) (q (q (w 0x4c02485011479 0xf9c09a84d7027a 0x4608d829b0022 0x7cc11980f10056) (w 0x1df201ec003000a 0x42019c0050066 0x140cf800503e6 0x1dcc01e80c88023)) (q (w 0xa400280330022 0x7b2008c00503e6 0x304c0084029800a 0xf6439800e8023) (w 0x7ac01fc963108d 0x10e00288650a92 0x12412480151a71 0x4d44e484a9093a)))) (q (q (q (w 0x560078043000a 0x21942a481b5134d 0x20e45358bd30026 0x46c008800f002a) (w 0xbda00ac005007a 0xbf411582c903aa 0xcbc07d82750406 0x26dc44a8a750656)) (q (w 0x199400188a70bce 0x304c00a4043800a 0x3c43980c8802b 0x10a026c0050efa) (w 0x3c432855b1aba 0x543b98005009a 0x17c0d740158022 0x48a026c005001e))) (q (q (w 0x39c6bd805b023a 0x15240f587830cc2 0x12a4007804d10ca 0x136002805f0efa) (w 0x160c31885130f91 0x229c30888650a92 0x544e6804c80af 0x2612008c00f0022)) (q (w 0x1faa00ac00503f2 0x166008804d802e 0x9bc1128c950479 0x7cc01e823300b2) (w 0x244a01ec0050022 0x8045b3830101de 0x8940a0823d00c2 0x9bc09c81f30466)))))) (q (q (q (q (q (w 0x258c40e4059800a 0xc02082a680b7 0x16d453f80be80d7 0x25ec5b6855f0ab2) (w 0x1ce0018865044e 0x159c0358963021d 0xf60028011007a 0x26d418185b51045)) (q (w 0x4e4332869512fe 0x3c017823300fb 0xb441e7818480ff 0x26d453a83030bce) (w 0x19944cd869505fe 0x206007807f0272 0x8cc4cd897f0fdd 0xf403f80590102))) (q (q (w 0x10a46d9403d8022 0x208c43c85f114f6 0x31c13a4059904a 0x82410188a714f6) (w 0x1e4697815d008a 0xc53782d500b2 0xc644324059800a 0x1fe33285f114f6)) (q (w 0xbc02c85af05aa 0x6a02cc00f0b22 0x36c33f401b904a 0xbf432082d10d02) (w 0x31dc13382a106ca 0x20603c82091b76 0x6c040803f1079 0xfe00281ad0cee)))) (q (q (q (w 0xd9413a82031365 0x1a540638a75065e 0x1e43328041112a 0xbc01f85af0036) (w 0x3c00186770b22 0x16c40f401b80b2 0x6c01e403f800a 0x7441ea401b8022)) (q (w 0x1ab42528c05025a 0x16609c80030e06 0x164370802f1049 0x159403282d500f2) (w 0x4e40ae8ab914f6 0x17344114059801e 0x3c017816300fa 0x14e40f1804280b7))) (q (q (w 0x344407783cd108e 0x10c2e6897e8087 0x3c02d8059035a 0x6e01e80110036) (w 0xbe0178a25007d 0x1cf439583890211 0x31c45388650c32 0x824101803f8cca)) (q (w 0x574069804505f6 0x1403c80031a5e 0x16e41338aaa8087 0x8246dd8c77040a) (w 0x2124039405980f2 0x3c25a8591108e 0x1bf41d3405b805e 0x100c01683b70bc6))))) (q (q (q (q (w 0x36ec63b80590186 0x1433280790412 0xb44b1883c805b 0xbc0218a2500b6) (w 0x142c884b5001e 0x80c17d803e805b 0x34bc0ae80d3008a 0x3c00184b50b22)) (q (w 0xb42d7802f00f2 0xc4024402f800a 0x60c0108175034a 0x484271817f0232) (w 0x163c2e6801508d2 0x56002866101ce 0x5600a846f0fd5 0x4c46c689d100ad))) (q (q (w 0x543f488390d46 0x66c2e6800f144a 0xf400d802d005e 0xedc654400f8022) (w 0xedc20140118a46 0x24fc16181250876 0x304c00740158cca 0x1e40088014801f)) (q (w 0x6e449f40118cca 0xd744ea401583ee 0x8cc0f9801b97ba 0x1400a402d800a) (w 0x360068864802b 0x2d9452b80090091 0x2600285d90b1e 0x692017c4a10045)))) (q (q (q (w 0x11a430e82ef0f3a 0x3c4c581fb1b6e 0x6f2018c0050c02 0xf60d8868f0c96) (w 0x28c201fc00513bd 0x50411e832b00a2 0x57c3b98225120a 0x8cc0f982db0052)) (q (w 0x6c002800f07ee 0x1411983f703e6 0x1443982da8037 0x7545c684e48087) (w 0x342c32982f70ee2 0x332c34780d91156 0x17c30085d90a26 0x4cc2724057800a))) (q (q (w 0x342c0ea822d00c2 0x18042ec8ccb0172 0x15c002800f0fce 0x17c00487ef0412) (w 0x10c03a80050ace 0x11dc0178c0680af 0x152c0cc8125072a 0x21945e1893f0586)) (q (w 0x1f9c3f28159005f 0xb6c33285670b22 0x1de202cc005001e 0x17c3bd815f005e) (w 0x164416d866500b2 0x2cd2017c005001e 0x1dc3ab803d0362 0x7543f78209045a))))))) (q (q (q (q (q (q (w 0x19c434382f70062 0x1a3c06c88ab1a16 0x18042898ccb116a 0xf6002805f0fca) (w 0xbdc3f782c918c9 0x22ac665860116a2 0xada02cc00500be 0x1a4116817d00e2)) (q (w 0x188a02dc0050412 0xc4232898b0396 0x1640ea805b0fde 0x1f9c3008ccb1156) (w 0x17c3f887e5001e 0xf45e18005007a 0x15c017805f0fca 0xc600280030036))) (q (q (w 0x198c2898c5700b5 0x75458688b50f06 0xd5c128869f049e 0x1dec3c287790ee6) (w 0x15c01786010062 0x1400d800f0006 0x1df402f87e88037 0x2a400d802f800a)) (q (w 0x4a00dca251826 0x2a6c147861d004e 0x22ec4e38048804f 0x504028800509c6) (w 0x8cc1378225047a 0x2e2018c00503e6 0xbe201ec00512ba 0xee002800f0076)))) (q (q (q (w 0x20aa028c00509c5 0x7b416d89b7001a 0x14007877b0a4a 0x15e007801b105a) (w 0x1400781ed0ef5 0x7ec609803480b3 0x1a7400e81a50c3a 0x14234800f05b6)) (q (w 0x206c2488148806b 0x16e007882d036a 0x61c10180371235 0xcbc19b80fb04ea) (w 0x2254432845d0656 0xc02d83ef114e 0x163c02f87e71066 0x20b40da88310b9a))) (q (q (w 0x14455800f0036 0x2efc2bb8638806f 0x25ac49282950516 0x186c24287e307b6) (w 0x2d440f38a2c80b7 0x4c02d893f0bea 0xdc289853d0a5a 0x20c42e6801b105a)) (q (w 0x16401a8005001e 0x1dec41680571062 0xb201bc01b001e 0x9aa016c0050536) (w 0x6c016877f0d3a 0x14179402d800a 0x166002834c80af 0x48202dc00505ed))))) (q (q (q (q (w 0x140834065800a 0x1c6002811680d3 0xd72039c0050691 0x141fb4075800a) (w 0x206002827680fb 0x278a041c00513c1 0x143ac408d800a 0x24e0028a288123)) (q (w 0x11a04ac0051489 0x142924047800a 0x2760028a108137 0x286204fc0051569) (w 0x1442940a3800a 0x29e0028814814b 0x42a057c00504b1 0x1453b40b1800a))) (q (q (w 0x2f600288408173 0x228205fc00512c5 0x1423240c1800a 0x32600282da8187) (w 0x293a066c00508d1 0x1445540d1800a 0x356002825081a7 0x7ca06cc0051351)) (q (w 0x1402f40db800a 0x38e002829a80bf 0x8a074c00504dd 0x1413f4023800a) (w 0x35e00280d681d7 0xa0a076c0050759 0x140e540f1800a 0x3de00281f081eb)))) (q (q (q (w 0x22207cc00503f5 0x141214089800a 0x3f6002816e81f7 0x9aa029c00500a5) (w 0x1416240ff800a 0x41600282be8203 0x112033c00500cd 0x140bb4045800a)) (q (w 0xb601680c8800b 0x6341b4811f0125 0x185418182fd05a2 0x17c3f5842712e6) (w 0x6c04d88490efe 0xb601682090192 0x1b2405680ab0295 0xd1c3718cdf02ae))) (q (q (w 0xcdc19782a30346 0x1542049c5190a42 0x148428c8cdf024a 0x18543098a75002a) (w 0x19943c28591114e 0xa411980db0006 0x1dca055c037005a 0x2ae01480ab0062)) (q (w 0x1ab41db824b0985 0x12c66f86e101be 0x29d415e864705a2 0x184c2d882fd0606) (w 0x199421388790c2a 0x12e10485b90ea2 0x2ac006800300be 0x1302056c037005a)))))) (q (q (q (q (q (w 0x55c1c186b50496 0x191c1698c070ab2 0x219417e842907a2 0x41e332820910f2) (w 0x2ae055800d0059 0x2b405589cd0ef9 0x4dc0d4402d805a 0x2ae36d83471212)) (q (w 0x184434a80751401 0x3c30080f91316 0x8414081a4815b 0x1544009827501f3) (w 0x117406185f50c06 0x229c4328a750c22 0x2405680c90cca 0x17c07386610fd6))) (q (q (w 0x1dfc3e7858f019a 0xb400d800f108e 0xd601a82168013 0x334061861d0349) (w 0xd43c140ad801e 0x1a740e1801d015a 0x6c064888b0c02 0xcbc19b889a806b)) (q (w 0x42644a8865114e 0x34c11788eb0605 0x4241508203036a 0xa04492410b90ae) (w 0x179c2e18c610212 0x43600188a70c22 0x42c2c785cd0cc2 0x2401a80290006)))) (q (q (q (w 0x3712014c037005a 0x8040098303024e 0x184406185c30c06 0x17340738661114e) (w 0x3c01487ef0b1e 0xdc02f802d006a 0x75402d40298012 0xa84101832b0456)) (q (w 0x19440698109112a 0x20fc2c785cd021a 0xa4019883d0ea2 0x2401a80031826) (w 0xa602f8037005a 0x4c29080f91171 0x117449f83730aa2 0x29d443285f50c06))) (q (q (w 0x3c45386110186 0x1994066858f0006 0x19a019c66101ce 0x2492033c00f00fa) (w 0x3e62e18c611296 0x15240108bd51545 0x184430e889f034a 0x19840dd805101f2)) (q (w 0xcc3b980670d46 0x1df45ff80e70cc2 0x163c06685cd1826 0xd401487850f06) (w 0x26004802d006e 0x5a014c0cf095d 0x36ec40f402d8036 0x35400581d501b6))))) (q (q (q (q (w 0x3c00d802d0fd6 0x2124001839e8017 0x6c004800b109a 0x1fac63880308017) (w 0x2e00d80090016 0x191c16880450d71 0x4a016c2fd0606 0x19c4010868f0896)) (q (w 0x198451680ad00e6 0x213441c860101ce 0x3c00d882d1116 0x163c01340218b1e) (w 0x9e33080e7019a 0xa043c8826d0171 0x8044928909045a 0x30c63085c30bea))) (q (q (w 0x19842e6858f001e 0xd43088226806b 0xc4013881f00f2 0x8442480330fd6) (w 0x2400d800f105a 0x1f3c00d800b108e 0x1a7407f400b8036 0xd8c04d82408043)) (q (w 0x2c0048041029e 0x229c2f382a6804f 0x29d447b40338006 0x9a01ac665183e) (w 0x692013c0090066 0xaec3ca80810522 0x8f200ec69d003a 0x8940aa821f052e)))) (q (q (q (w 0x24542b2403381d2 0x191c603801f074a 0xfbc2c881311362 0x843fa86650fe2) (w 0x375400787e71472 0x843fa88a70c26 0x2ffc24880330fde 0x7e11980db0006)) (q (w 0xce00780310fcd 0xfd2018c0310fe9 0xe0c2da82c3016e 0x15644bd81bf0802) (w 0x1a5c3f2813116da 0x184c2f38a390cca 0x2ec43194037914e 0x1a8c07482250076))) (q (q (w 0x36c4538611006e 0xf201bc0330466 0xee28c81370656 0x7c0188003006d) (w 0x2400580270042 0x1174047897a803f 0xde3328697114e 0xec00a8521003e)) (q (w 0x8cc06d80030cca 0x9c01080310066 0x7200ac0090016 0x216a00ec7f5047e) (w 0x53c00e803918e2 0x15245af401d97fe 0x1fbc35188650376 0x2c00e8bff001a))))))))) (q (q (q (q (q (q (q (w 0x760048015004e 0x1cfa00fcc710011 0x28e410382030abe 0x25ec511806d183e) (w 0x1ec00f80218262 0x54013801b0006 0xb200fc00f0012 0x31c63b820504ce)) (q (w 0x8242dc80791b76 0x246388014805b 0x288c2ac80108063 0x20cc40d8079018e) (w 0x5400d80030b22 0x7c0078009003a 0x2400a80310042 0x304c06240098006))) (q (q (w 0x2c0138009001e 0x66425080228013 0x148460383b70f32 0x219453a86130156) (w 0x15a005c665114e 0x294534400f80a2 0x198c31f83210d1a 0x2cc414401180ea)) (q (w 0x6e194882c802b 0x765d385450085 0xc00e802b0ee5 0x7410d87e8803b) (w 0xf94267401d8006 0x17dc06f817f108e 0x24fc55f8c1b0a92 0x2e9c289866510ca)))) (q (q (q (w 0x32200fc009108a 0x1fac3bf801f17de 0x76001801d1072 0x1f9a00fc5d3059d) (w 0xc00e88330036 0x6c0268a250037 0x1c41528a9c8037 0x26404b816b00d2)) (q (w 0x804000401d8012 0x49c5ba830301ee 0x60718097003a 0xda453d8093009d) (w 0xd2011c66506d6 0x63417f805505a2 0x10c455e80a30046 0x8e3328865193e))) (q (q (w 0x23407a81d50389 0x3240698075007e 0x207c1cc8023004f 0x211425a80e30002) (w 0x6004877f1092 0x7e00f819d108d 0xae03f818d00a9 0x19944328431020e)) (q (w 0x194432e8b1c8063 0x7f4384805b0872 0x1a5c05085490abe 0x19ac19d8975030e) (w 0x6c403a80d30a26 0x142c04f40338012 0x18c32384a103be 0x212401984bd098a))))) (q (q (q (q (w 0xe645d187630efe 0xc400480c9108a 0x2e8c3b1801f103e 0x212442280030002) (w 0x6c05480090efe 0x405480168003 0xfc0ac89508003 0x5140a1804901ee)) (q (w 0x25c095816b0336 0x1f43b980d30fd6 0x250c0538026802f 0x12d403e80170fca) (w 0x243b987ed0fd6 0x4141008086802f 0x25cc0ce8611024e 0x1faa00fca5510fa))) (q (q (w 0xcec34b40278086 0x9c03a8dd90a26 0x1fac00f87e51286 0x155c00487ed002e) (w 0x2894000801b0fd6 0x26f2000c0010fd6 0x43f487ff107e 0x3a406880428003)) (q (w 0x6e07482b4802f 0x289402f80170ef5 0x3dc02440178002 0x9e07780ea803f) (w 0x26c41648065001d 0x20b402f877f01d2 0x20a007c001002e 0x2402380430952)))) (q (q (q (w 0x402f80470ef6 0x56a00bc009001e 0x207c03c839d012a 0x15241038847143e) (w 0x25ec51c8c710c8a 0x20b409889b11446 0x1dfc00488451006 0x3c00b800100be)) (q (w 0x184c1e989fe801f 0x297405880f0802f 0x5c3c1821904b6 0x6c1008305027e) (w 0x21ac308863d04ba 0x2954472869711d2 0xd8c080800301d2 0x1441f785570f0a))) (q (q (w 0x2f4042800900be 0xcea00bc04301d2 0xd5c34b808d0a26 0x1de443983990192) (w 0x3a402f8557002e 0x3c00483630202 0x1d5200bca250002 0x26c41688645157a)) (q (w 0xa2451185590abe 0x6e4bd8131183e 0x6c42680270e45 0xb24323855f0ab2) (w 0x200c42289b11446 0x2402f877f1092 0x5c000800f01d2 0x240238042802f)))))) (q (q (q (q (q (w 0x1c5434f8010804f 0x21f434b813f0c7a 0x241b181010aae 0x460048027008e) (w 0x200c013cc710041 0x4008805f0efe 0x20e2007c00f002e 0xd8c007802f144a)) (q (w 0x1f42000cc130002 0x198c057400f8012 0x225c0a340118002 0x159c00886970a92) (w 0x2e3a008c0090002 0x1a74248809903ea 0x20ea00bc0090636 0x2442a80090022))) (q (q (w 0x44269800e8023 0x1740a1801e801f 0x26404b801d07c2 0x38c00384910176) (w 0x2fc005882e8023 0x4441088a70c2a 0x214440385af001a 0x441d8781001e)) (q (w 0x22a005c0090202 0x34c07e825f169a 0x4600080e3036a 0x1afa00cc5d30031) (w 0x66c030830301a6 0xa84101836b045e 0x1e0400580110212 0x3c42888070202)))) (q (q (q (w 0x2005c0091076 0x201c1cf4011817e 0x24005800f10a2 0x26456f8c1e803b) (w 0x1a8c0068131044a 0x20ec248801d0fda 0x24007800b0002 0x1d941a78af0803f)) (q (w 0xb435180e916da 0x7c410801d0fda 0x3c4038011105e 0x2400580011076) (w 0x2aa42a48a228023 0x53c25480070122 0xda00fc0090002 0x4c1c984350dfe))) (q (q (w 0x124460e82d904f2 0x198400f882f100e 0x3c0008011109e 0xb6004883b0016) (w 0x201c01081bb00a5 0x1a8c427800f0cee 0x20bc01680090002 0x198400e87ed003e)) (q (w 0x2c41d8011109e 0x38c14c400b8012 0x2e609800a801f 0x54411a8d730555) (w 0xd1c17640118d3a 0x42b3855902ae 0x7645385e710ca 0x405f800f0ef9))))) (q (q (q (q (w 0x3cc097801c801f 0x2194453845d0006 0x16a00ec00b0cca 0xbf40ea80650592) (w 0xd9419582030456 0x7403f88950212 0x3c45385e70862 0x400880c90cca)) (q (w 0x3e25a800b0006 0x60a008c0e50ef9 0x34c0da8147000a 0x38c29f807501b2) (w 0x54c3b340058002 0x17d4009823b16c6 0x235410a8d250c96 0x1d405780d7013a))) (q (q (w 0xaca00ec69d0a7e 0x1dea00fc69d1256 0x2c0008005003a 0x7a00ec0c9001e) (w 0x1a7403a81b511aa 0x3b43a7401f8002 0x7400f80011746 0x42b380110192)) (q (w 0x30dc12f808a8023 0x38c06981b501fa 0x7600088650a92 0x8c40e401f8022) (w 0x38c005800101f6 0x22e2010c82b107e 0x15640848023825e 0x229c4328a8508ba)))) (q (q (q (w 0x19942188a7b06d6 0x7c010402d8016 0x7e008800f0006 0x34010c02b10c9) (w 0x2c00886650862 0x12c010402b803e 0x199421883630006 0x20ac005801f0022)) (q (w 0x382007c00f0056 0x63402a82ff025e 0x21943328431005a 0x3c3c280030016) (w 0x24ec2bd400f8022 0x4c0a386070a92 0x6743f780b504c2 0x324658892b000a))) (q (q (w 0x74002c00100be 0x2a1403b822e8023 0x5ec08187050406 0x1f9c3f289430552) (w 0x15643f7818b0032 0x219400688a70abe 0x1fc400080030ace 0x17c00880050cca)) (q (w 0x24005800f005e 0x124404c8154800b 0x253c0128b26801b 0x3742da80cf0e1e) (w 0xb4433482fd05fe 0x4bc19f820f0e1a 0x157c45386650b16 0x222008c8650ab2))))))) (q (q (q (q (w 0x1e0a009c05904ae 0x25343bc82550022 0xc4538611001a 0x4c17a86770f0a) (w 0x2400086a3044a 0x84c0ce87828013 0x2a146b380288027 0x40c38682470406)) (q (w 0x2fc3bd40198016 0x42fb893f0a42 0x4c0088778803b 0x157c2ac86110032) (w 0xc43288a70a92 0x2400e86650f0a 0x14000877305ea 0x16005800f005e))) (q (q (w 0x12004c0170481 0x34004400f80d6 0x9c51186110a92 0xc0a78001044e) (w 0x3c00280410196 0x20c2004c001000e 0x15240068213033a 0x1f9c11388650c22)) (q (w 0x6a003c001000e 0x1c00182270bce 0x2c00780050012 0x1b4c1c980c0800f) (w 0x3bc03c86b31356 0x15940ae8a390c8a 0xc09889b11436 0x1ec155819b0d52)))) (q (q (w 0x260008cb10ace 0x157c2ac8ceb1291 0x26c451186450c8e 0x2400180010ace) (w 0x42b38041002a 0x1c005800f000a 0xcfc0118274800f 0x1564144864505a2)) (q (w 0x25ec4d885e70abe 0x2c001822710ca 0x1400380038cca 0xe0018004800f) (w 0x16003800f0fd1 0x141b1800300dd 0x304c00380010ace 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2670142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,Z1848,(R u120 Z2790 120)⟩,⟨Z175,Z1129,Z2042,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z481 u14 14),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3644⟩,⟨(R u78 Z719 78),Z1659,(R Z2484 u108 108),Z3932⟩⟩,⟨⟨⟨Z35,Z4106,Z35,Z35⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127)⟩,⟨(R u78 Z287 78),Z1187,(R u57 Z2074 57),Z3306⟩,⟨(R u78 Z504 78),(R u85 Z1481 85),Z2346,Z3742⟩,⟨(R u15 Z784 15),Z1732,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4000⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4128,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨Z372,(R u120 Z1226 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u27 (R u15 Z531 15) 27),Z1527,Z2372,Z3822⟩,⟨Z822,Z1762,Z2641,Z4027⟩⟩,⟨⟨Z141,(R u85 Z1073 85),(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨(R u65 Z437 65),Z1296,Z2207,Z3521⟩,⟨Z596,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2409,Z3908⟩,⟨Z901,Z1800,(R Z2697 u124 124),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z945 27),Z1857,(R u120 Z2794 120)⟩,⟨Z180,(R u21 Z1142 21),Z2048,(R Z3205 u122 122)⟩,⟨Z489,Z1432,(R u101 Z2316 101),Z3661⟩,⟨(R u15 Z725 15),(R u37 (R u1 Z1678 1) 37),Z2488,Z3938⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4112,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u101 Z1892 101),(R u120 Z2897 120)⟩,⟨Z300,Z1199,(R u121 Z2093 121),Z3318⟩,⟨(R u15 Z513 15),(R u85 Z1493 85),Z2356,Z3767⟩,⟨Z794,Z1749,(R Z2591 u122 122),Z4007⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1048 21),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z401,Z1235,(R (R Z2164 u108 108) u122 122),Z3447⟩,⟨(R (R Z561 u79 79) u91 91),Z1533,Z2382,Z3854⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,Z2645,Z4035⟩⟩,⟨⟨Z151,(R u21 Z1078 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨(R u65 Z449 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2218 u108 108),Z3546⟩,⟨(R Z614 u108 108),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2437,Z3913⟩,⟨Z906,Z1811,(R u37 (R u21 Z2719 21) 37),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z956 27),(R Z1868 u108 108),Z2806⟩,⟨Z184,(R u85 Z1159 85),(R u120 Z2054 120),(R Z3210 u122 122)⟩,⟨(R u78 Z496 78),(R (R Z1443 u91 91) u124 124),Z2325,Z3668⟩,⟨(R u15 Z742 15),(R u101 (R u65 Z1704 65) 101),Z2541,Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u120 Z2906 120)⟩,⟨Z332,(R u120 Z1215 120),(R u121 Z2106 121),Z3323⟩,⟨(R u27 (R u15 Z518 15) 27),Z1507,(R u78 Z2362 78),Z3810⟩,⟨(R u78 Z814 78),Z1754,Z2606,Z4019⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z2938 121)⟩,⟨Z405,(R u57 (R u27 Z1248 27) 57),(R (R Z2169 u108 108) u122 122),Z3491⟩,⟨Z566,Z1539,(R u15 Z2389 15),Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),Z1775,Z2677,Z4039⟩⟩,⟨⟨Z157,(R u21 Z1085 21),Z2011,(R u121 Z3138 121)⟩,⟨Z462,(R Z1336 u122 122),Z2222,Z3599⟩,⟨Z618,Z1647,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3923⟩,⟨Z923,Z1819,(R u101 (R u85 Z2745 85) 101),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u37 Z1874 37),(R Z2829 u56 56)⟩,⟨Z188,(R u85 Z1169 85),Z2059,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z500,(R u21 Z1452 21),Z2335,Z3691⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),Z1726,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1033,(R u37 Z1907 37),(R u120 Z2910 120)⟩,⟨Z353,(R u120 Z1221 120),Z2124,Z3351⟩,⟨(R u27 Z522 27),Z1518,(R u78 Z2368 78),Z3817⟩,⟨(R u78 Z818 78),Z1758,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4023⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨(R u1 Z417 1),(R Z1282 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3505⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R u63 (R u15 Z2398 15) 63),Z3904⟩,⟨Z896,Z1796,(R u120 Z2685 120),Z4043⟩⟩,⟨⟨Z161,(R u85 Z1107 85),Z2026,Z3166⟩,⟨Z474,(R Z1340 u122 122),(R u37 Z2284 37),Z3632⟩,⟨(R u78 Z698 78),Z1655,Z2465,Z3928⟩,⟨Z929,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2771,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4085,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z941 27),Z1850,(R u120 Z2791 120)⟩,⟨Z176,(R u21 Z1130 21),(R u120 Z2043 120),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z484 u14 14),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u101 Z2310 101),Z3645⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1666 1) 37),Z2485,Z3933⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4107,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u101 Z1889 101),(R u120 Z2887 120)⟩,⟨(R u78 Z288 78),Z1190,(R u57 Z2076 57),(R u120 Z3310 120)⟩,⟨Z505,(R u85 Z1482 85),(R Z2351 u14 14),Z3746⟩,⟨(R u15 Z785 15),Z1734,Z2583,Z4001⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1040,(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨Z373,(R u120 Z1227 120),(R (R Z2142 u58 58) u170 170),Z3415⟩,⟨Z542,(R u78 Z1529 78),(R u78 Z2373 78),Z3823⟩,⟨Z823,Z1763,Z2642,Z4028⟩⟩,⟨⟨Z146,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3105⟩,⟨(R u65 Z440 65),Z1305,Z2214,Z3524⟩,⟨Z597,Z1606,Z2413,Z3909⟩,⟨Z902,Z1801,Z2700,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R Z1865 u108 108),Z2796⟩,⟨Z181,(R u85 Z1156 85),(R u120 Z2049 120),(R Z3206 u122 122)⟩,⟨(R u78 Z491 78),Z1434,(R u101 Z2317 101),Z3663⟩,⟨(R u15 Z728 15),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1894 101),(R u120 Z2902 120)⟩,⟨(R u15 Z305 15),(R Z1205 u56 56),(R u121 Z2096 121),Z3319⟩,⟨(R u27 Z515 27),Z1500,Z2358,Z3769⟩,⟨Z795,Z1750,(R Z2592 u122 122),Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1049 21),(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨Z402,(R u57 (R u27 Z1239 27) 57),(R (R Z2166 u108 108) u122 122),Z3449⟩,⟨(R (R Z563 u79 79) u91 91),(R u78 Z1536 78),(R u63 Z2385 63),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),Z1772,Z2646,Z4036⟩⟩,⟨⟨Z152,(R u21 Z1080 21),(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z450 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2219 u108 108),Z3547⟩,⟨(R Z615 u108 108),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2439,Z3916⟩,⟨Z908,Z1813,(R u37 (R u21 Z2720 21) 37),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,(R Z1869 u108 108),(R u63 Z2823 63)⟩,⟨Z185,(R u85 Z1166 85),Z2055,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R (R Z1444 u91 91) u124 124),Z2329,Z3670⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z1712,Z2548,Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u120 Z2907 120)⟩,⟨Z336,(R u120 Z1217 120),(R u121 Z2109 121),Z3325⟩,⟨(R u15 Z519 15),Z1511,(R u78 Z2365 78),Z3811⟩,⟨(R u78 Z815 78),Z1755,Z2607,Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1251 27) 57),Z2170,Z3495⟩,⟨Z567,(R u78 Z1540 78),(R u63 Z2390 63),Z3900⟩,⟨(R u85 (R u65 Z875 65) 85),Z1787,(R u120 Z2679 120),Z4040⟩⟩,⟨⟨Z158,(R u85 Z1103 85),Z2016,(R u121 Z3150 121)⟩,⟨Z463,(R Z1337 u122 122),Z2276,Z3603⟩,⟨(R (R Z643 u5 5) u14 14),Z1650,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3925⟩,⟨Z924,Z1831,(R u101 (R u85 Z2746 85) 101),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,(R u37 Z1878 37),(R u120 Z2838 120)⟩,⟨Z190,(R u85 Z1170 85),Z2064,(R (R u63 (R (R Z3237 u31 31) u59 59) 63) u191 191)⟩,⟨Z501,(R u21 Z1456 21),Z2340,Z3694⟩,⟨Z777,Z1727,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4125,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1036,(R u37 Z1908 37),(R u120 Z2911 120)⟩,⟨Z359,(R u120 Z1223 120),Z2135,Z3352⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1521 u14 14),Z2369,Z3818⟩,⟨(R u78 Z819 78),Z1759,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4024⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3506⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1544,(R u63 Z2399 63),Z3905⟩,⟨Z897,Z1797,(R u120 Z2686 120),Z4044⟩⟩,⟨⟨Z162,(R u85 Z1108 85),Z2029,Z3178⟩,⟨Z475,(R u27 Z1355 27),(R u37 Z2287 37),Z3635⟩,⟨(R u78 Z699 78),Z1656,Z2471,Z3929⟩,⟨Z930,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2774 u56 56),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4086,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,Z1851,(R u120 Z2792 120)⟩,⟨Z177,(R u21 Z1132 21),(R u120 Z2045 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z486 78),(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),(R u101 Z2311 101),Z3649⟩,⟨(R u78 Z722 78),(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3934⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨(R u78 Z291 78),Z1193,(R u57 Z2080 57),(R (R Z3313 u124 124) u127 127)⟩,⟨Z509,(R u85 Z1487 85),(R Z2353 u14 14),Z3749⟩,⟨(R u15 Z786 15),Z1735,(R Z2588 u122 122),Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4133,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨(R Z375 u136 136),(R u120 Z1228 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3417⟩,⟨Z547,Z1530,(R u78 Z2374 78),Z3824⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2643,Z4029⟩⟩,⟨⟨Z149,Z1076,(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2215,Z3525⟩,⟨Z612,Z1620,(R (R Z2432 u79 79) u127 127),Z3910⟩,⟨Z903,Z1808,(R u37 (R u21 Z2710 21) 37),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z953 27),(R Z1866 u108 108),Z2797⟩,⟨Z182,(R u85 Z1157 85),(R u120 Z2051 120),(R Z3207 u122 122)⟩,⟨(R u78 Z492 78),Z1437,(R u101 Z2320 101),Z3665⟩,⟨(R u15 Z731 15),(R u101 (R u65 Z1698 65) 101),Z2511,Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R u120 Z2903 120)⟩,⟨(R u15 Z309 15),(R Z1206 u56 56),(R u121 Z2100 121),Z3321⟩,⟨Z516,Z1501,(R u78 Z2359 78),Z3773⟩,⟨Z796,Z1752,(R Z2593 u122 122),Z4014⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨Z403,(R u57 Z1242 57),(R (R Z2167 u108 108) u122 122),Z3488⟩,⟨(R (R Z564 u79 79) u91 91),Z1537,(R u15 Z2386 15),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),Z1773,(R u120 Z2674 120),Z4037⟩⟩,⟨⟨Z155,(R u21 Z1081 21),(R u101 Z2000 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z455,Z1319,(R Z2220 u108 108),Z3548⟩,⟨(R Z616 u108 108),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2450,Z3921⟩,⟨Z920,Z1814,(R u101 (R u85 Z2736 85) 101),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R Z1870 u108 108),(R u63 Z2824 63)⟩,⟨Z186,(R u85 Z1167 85),(R u120 Z2056 120),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z498 78),(R (R Z1445 u91 91) u124 124),Z2330,Z3689⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z1723,Z2551,Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,Z1905,(R u120 Z2908 120)⟩,⟨(R (R Z347 u69 69) u79 79),(R u120 Z1218 120),Z2117,Z3327⟩,⟨(R u27 Z520 27),Z1513,Z2366,Z3813⟩,⟨(R u78 Z816 78),Z1756,Z2613,Z4021⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),(R u121 Z1268 121),Z2188,Z3496⟩,⟨Z570,Z1541,(R u15 Z2391 15),Z3901⟩,⟨Z883,Z1788,(R u120 Z2680 120),Z4041⟩⟩,⟨⟨Z159,(R u85 Z1104 85),Z2020,(R Z3155 u127 127)⟩,⟨Z469,(R Z1338 u122 122),(R u37 Z2278 37),Z3604⟩,⟨(R u78 Z651 78),Z1653,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3926⟩,⟨Z925,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z983 u91 91),(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1171 85),(R u57 Z2067 57),(R u120 Z3304 120)⟩,⟨(R u78 Z502 78),(R (R Z1470 u31 31) u157 157),Z2341,Z3701⟩,⟨(R u15 Z782 15),Z1728,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1037,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨Z363,(R u120 Z1224 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3376⟩,⟨(R u27 Z528 27),(R Z1524 u14 14),(R u78 Z2370 78),Z3820⟩,⟨Z820,Z1760,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨(R u1 Z421 1),Z1293,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R u63 (R u15 Z2401 15) 63),Z3906⟩,⟨Z898,Z1798,Z2689,Z4045⟩⟩,⟨⟨Z164,(R u85 Z1109 85),(R Z2034 u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z479,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u37 Z2290 37),Z3639⟩,⟨(R u78 Z700 78),Z1657,(R Z2482 u108 108),Z3930⟩,⟨Z932,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2776 u56 56),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4087,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z944 27),Z1854,(R u120 Z2793 120)⟩,⟨Z178,(R u21 Z1133 21),Z2046,Z3188⟩,⟨Z488,Z1431,(R u101 Z2313 101),Z3651⟩,⟨(R u78 Z723 78),(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3935⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4109,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R u101 Z1891 101),(R u120 Z2890 120)⟩,⟨(R Z296 u69 69),Z1196,Z2086,Z3317⟩,⟨Z512,(R u85 Z1490 85),(R Z2354 u14 14),Z3756⟩,⟨(R u15 Z787 15),Z1737,(R Z2589 u122 122),Z4004⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4134,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨(R Z377 u136 136),Z1229,Z2161,Z3418⟩,⟨(R (R Z559 u79 79) u91 91),(R u78 Z1532 78),(R u78 Z2375 78),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,Z2644,Z4032⟩⟩,⟨⟨Z150,(R u21 Z1077 21),(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨(R u65 Z446 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2217 u108 108),Z3545⟩,⟨(R Z613 u108 108),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2435,Z3911⟩,⟨Z904,Z1809,(R u37 (R u21 Z2716 21) 37),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z954 27),Z1867,Z2804⟩,⟨Z183,(R u85 Z1158 85),Z2052,(R Z3209 u122 122)⟩,⟨Z495,(R (R Z1442 u91 91) u124 124),(R u101 Z2322 101),Z3666⟩,⟨(R u15 Z737 15),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R u120 Z2904 120)⟩,⟨(R Z323 u5 5),Z1213,(R u121 Z2102 121),Z3322⟩,⟨(R u15 Z517 15),Z1504,Z2361,Z3774⟩,⟨Z797,Z1753,Z2594,Z4017⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1057 21),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨Z404,(R u57 Z1245 57),(R Z2168 u122 122),Z3489⟩,⟨Z565,(R u78 Z1538 78),(R u63 Z2388 63),Z3895⟩,⟨(R u85 (R u65 Z868 65) 85),Z1774,Z2676,Z4038⟩⟩,⟨⟨Z156,(R u21 Z1083 21),Z2009,(R u121 Z3137 121)⟩,⟨Z459,Z1325,(R Z2221 u108 108),Z3598⟩,⟨(R Z617 u108 108),Z1646,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3922⟩,⟨Z922,Z1818,(R u101 (R u85 Z2742 85) 101),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u37 Z1873 37),(R u63 Z2826 63)⟩,⟨Z187,(R u85 Z1168 85),(R u120 Z2057 120),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z499,Z1447,Z2332,Z3690⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z1724,Z2560,Z3994⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,(R u37 Z1906 37),(R u120 Z2909 120)⟩,⟨(R (R Z352 u69 69) u79 79),Z1219,Z2122,Z3328⟩,⟨Z521,Z1515,Z2367,Z3816⟩,⟨(R u78 Z817 78),Z1757,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4022⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨(R u1 Z415 1),(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨Z576,(R u78 Z1542 78),(R u63 (R u15 Z2392 15) 63),Z3903⟩,⟨Z894,Z1791,Z2683,Z4042⟩⟩,⟨⟨Z160,(R u85 Z1106 85),Z2022,Z3158⟩,⟨Z473,(R Z1339 u122 122),(R u37 Z2281 37),Z3613⟩,⟨(R (R Z670 u69 69) u79 79),Z1654,Z2464,Z3927⟩,⟨Z927,(R (R Z1840 u44 44) u164 164),Z2770,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z988 u91 91),(R u37 Z1882 37),(R u120 Z2842 120)⟩,⟨(R u78 Z284 78),Z1182,(R u57 Z2070 57),(R u120 Z3305 120)⟩,⟨(R u78 Z503 78),(R u85 Z1475 85),Z2343,Z3703⟩,⟨(R u15 Z783 15),Z1729,(R (R Z2566 u58 58) u178 178),Z3998⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1038,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨Z371,Z1225,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3384⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1525 u14 14),(R u78 Z2371 78),Z3821⟩,⟨Z821,Z1761,Z2626,Z4026⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z434 65),Z1294,(R (R Z2196 u59 59) u171 171),Z3519⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1546 78),(R u63 (R u15 Z2402 15) 63),Z3907⟩,⟨Z899,Z1799,(R u120 Z2692 120),Z4048⟩⟩,⟨⟨Z172,(R u85 Z1111 85),(R Z2035 u56 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z480 u14 14),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u37 Z2291 37),Z3641⟩,⟨(R u78 Z709 78),Z1658,(R Z2483 u108 108),Z3931⟩,⟨Z934,Z1845,(R Z2777 u56 56),Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
