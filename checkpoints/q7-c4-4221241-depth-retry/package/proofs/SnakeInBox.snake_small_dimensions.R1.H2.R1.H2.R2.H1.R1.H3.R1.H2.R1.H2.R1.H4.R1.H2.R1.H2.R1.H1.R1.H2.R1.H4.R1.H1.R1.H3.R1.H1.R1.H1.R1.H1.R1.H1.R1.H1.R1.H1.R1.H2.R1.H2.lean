import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 18144022437905) (lf 126457259802696) (lf 18144022437905) (lf 18144022437905)) (lf 5167947781) (lf 61029808136231)) (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (lf 3288653833) (lf 7315529805) (lf 62129856946257)) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (lf 7583703085) (lf 6107619411) (lf 17114816731)) (node (node (lf 7969822186296669536392) (lf 12080021539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 8389402653) (lf 3227925))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 10805829785) (lf 15033204832) (lf 10805829785) (lf 10805829785)) (lf 98531217821735768159698950) (lf 136904835915977)) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (lf 1532077) (lf 6375989319) (lf 811091)) (node (node (lf 99516339626117) (lf 10939990040) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 122610110882003) (lf 1720444884832075838)) (node (node (lf 837756402579759250) (lf 876579) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685058205) (lf 52232909938719) (lf 3326235))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 1477224663142137864) (lf 62129722662957)) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (lf 90673421238059478307602444) (lf 1712209) (lf 1859795)) (node (node (lf 2080563207) (lf 10469269532) (lf 2080563207) (lf 2080563207)) (lf 9002857885867424645268) (lf 123709622509721) (lf 16712081633)) (node (node (lf 6936696433977169445004) (lf 12080414772) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 17114325179) (lf 140202699612319) (lf 3375401))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 138555109113976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 876623) (lf 69826572574799)) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 123709085573321) (lf 3080313)) (node (node (lf 18143619768329) (lf 10603487262) (lf 18143619768329) (lf 18143619768329)) (lf 4228358203) (lf 745499) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 15435874371) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1597507) (lf 15101321425) (lf 3211569)))) (node (node (node (node (lf 286727) (lf 3244349) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 136352864600136) (lf 53328528777241) (lf 53328528777241)) (lf 109964384813188) (lf 1612349146650951718)) (node (node (lf 84122371432583) (lf 3391845) (lf 84122371432583) (lf 84122371432583)) (lf 162730942447624) (lf 630797) (lf 1657386792662171728)) (node (node (lf 3556974613) (lf 117657408552976) (lf 3556974613) (lf 3556974613)) (lf 11879702673) (lf 14698569875) (lf 8389615725)) (node (node (lf 17044376608787) (lf 1335363) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 8389238813) (lf 3326231))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 131956428636256) (lf 88521223381137) (lf 88521223381137)) (lf 127007083520135) (lf 1925227)) (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (lf 1925295) (lf 6375989263) (lf 2023669)) (node (node (lf 17044108140563) (lf 109961363914776) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 119311441649815) (lf 9408965512754617893054)) (node (node (lf 981886983952621714) (lf 16107462768) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 69825364418591) (lf 3178785))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 139653412798566) (lf 1368227) (lf 1368227)) (lf 128107668906183) (lf 68726792429645)) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992653) (lf 53331750412305) (lf 16980582645)) (node (node (lf 84023517438318590189256710) (lf 13087506460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228177943) (lf 136904298930377) (lf 1144052860462170336)) (node (node (lf 846764701413179532) (lf 131953475846196) (lf 846764701413179532) (lf 846764701413179532)) (lf 140200551866527) (lf 140202699514015) (lf 3506473))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (lf 385063) (lf 1679555) (lf 69826438094895)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 132505178579145) (lf 9187586568371679461560)) (node (node (lf 1261025489527685128) (lf 13087522846) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8254906427) (lf 16846119067) (lf 3178761)) (node (node (lf 105014032031887) (lf 1925315) (lf 105014032031887) (lf 105014032031887)) (lf 811075) (lf 106993846205060452603936802) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 10625756950164884652056) (lf 14362116182) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 56630151028807) (lf 9076870068535266394310)) (node (node (lf 110510650499205) (lf 3359079) (lf 110510650499205) (lf 110510650499205)) (lf 483373) (lf 15906480325) (lf 1657386792527724592)) (node (node (lf 3556941829) (lf 15771762704) (lf 3556941829) (lf 3556941829)) (lf 16174686353) (lf 565269) (lf 1711436586065690684)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11658900734476825231388) (lf 69825498701915) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 15435874404) (lf 123705863938193) (lf 123705863938193)) (lf 7896134315035445444742) (lf 1007723)) (node (node (lf 113809185431687) (lf 3342703) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 14966989007) (lf 2007219)) (node (node (lf 2080579607) (lf 126454038577176) (lf 2080579607) (lf 2080579607)) (lf 1387137825643986964) (lf 9076798002144061571270) (lf 17114734817)) (node (node (lf 4093878299) (lf 16912769148) (lf 4093878299) (lf 4093878299)) (lf 4228341791) (lf 123710025195735) (lf 3293473))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (node (lf 3557138469) (lf 16644923512) (lf 3557138469) (lf 3557138469)) (lf 8560262142083443769540) (lf 139104127393965)) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433647) (lf 62128917192781) (lf 16712130775)) (node (node (lf 118208171548823) (lf 10469802012) (lf 118208171548823) (lf 118208171548823)) (lf 170428463366166) (lf 1117015867454570696) (lf 3227907)) (node (node (lf 52229017165847) (lf 13422362691) (lf 52229017165847) (lf 52229017165847)) (lf 1564849) (lf 9371954918371161129118) (lf 3244331))) (node (node (node (lf 1677795335) (lf 3375457) (lf 1677795335) (lf 1677795335)) (lf 6912532487) (lf 1794255) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 132505178546321) (lf 8389615675)) (node (node (lf 119307817394325) (lf 10604019742) (lf 119307817394325) (lf 119307817394325)) (lf 12685107355) (lf 6510305309) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 16644595832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1859779) (lf 59930162274341) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 88521357631633) (lf 131955757547606) (lf 88521357631633) (lf 88521357631633)) (lf 56630687948871) (lf 9076870068535266164902)) (node (node (lf 9887797121271134789636) (lf 3506535) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 483363) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 139647641436176) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1540282755446358086) (lf 69827243663423)) (node (node (lf 120407194837147) (lf 819235) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 69825498701903) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 15100813465) (lf 16643981412) (lf 15100813465) (lf 15100813465)) (lf 44535120453641) (lf 2056427)) (node (node (lf 113810124955783) (lf 3457393) (lf 113810124955783) (lf 113810124955783)) (lf 4094009381) (lf 16040714439) (lf 2023603)) (node (node (lf 5838675991) (lf 136349643374616) (lf 5838675991) (lf 5838675991)) (lf 9002857885867424759972) (lf 9076798002144061472918) (lf 2072825)) (node (node (lf 33537050976269) (lf 13087703092) (lf 33537050976269) (lf 33537050976269)) (lf 8523341871) (lf 123710025162911) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 6778429477) (lf 17047576702) (lf 6778429477) (lf 6778429477)) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 3277179) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 62128917192721) (lf 2039929)) (node (node (lf 711652314142883974) (lf 131951865233436) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614280857) (lf 1794139) (lf 3326211)) (node (node (lf 86441664234464075638292494) (lf 15033172035) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1548449) (lf 6510338081) (lf 3457325))) (node (node (node (lf 1677795333) (lf 3514795) (lf 1677795333) (lf 1677795333)) (lf 127005338427527) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 29139004465171) (lf 85771570872336) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 1728595) (lf 114248139091603012690067514)) (node (node (lf 119309428007049) (lf 131951999451166) (lf 119309428007049) (lf 119309428007049)) (lf 9224227824150620029082) (lf 794701) (lf 3358995)) (node (node (lf 1318945) (lf 17047249022) (lf 1318945) (lf 1318945)) (lf 6778593349) (lf 1603340847750348836) (lf 3473719))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 53328528793625) (lf 13422649416) (lf 53328528793625) (lf 53328528793625)) (lf 6778560517) (lf 1612349146651181126)) (node (node (lf 4899086345) (lf 3309923) (lf 4899086345) (lf 4899086345)) (lf 3288637449) (lf 630853) (lf 62129856946225)) (node (node (lf 1946361877) (lf 9664225296) (lf 1946361877) (lf 1946361877)) (lf 62125695672337) (lf 5839151123) (lf 17114816699)) (node (node (lf 7969822190145161576584) (lf 12080930868) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661785629) (lf 1024077) (lf 3326229))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 118211393167559) (lf 136355549880550)) (node (node (lf 112710479093893) (lf 3260781) (lf 112710479093893) (lf 112710479093893)) (lf 1925293) (lf 7449731143) (lf 811059)) (node (node (lf 702645114753925252) (lf 98966247473176) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170899) (lf 119311441748167) (lf 1720444884831944766)) (node (node (lf 981871590655615122) (lf 1335403) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091061) (lf 69825364451359) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 119311039013063) (lf 68727060930637)) (node (node (lf 44533509529617) (lf 3539315) (lf 44533509529617) (lf 44533509529617)) (lf 11879686309) (lf 53331750412361) (lf 1859763)) (node (node (lf 47830836371463) (lf 10940022812) (lf 47830836371463) (lf 47830836371463)) (lf 4228276263) (lf 136903762043081) (lf 2040049)) (node (node (lf 720662262378037388) (lf 126455917625396) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819226783) (lf 140202699579599) (lf 3408169))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 139654620758136) (lf 99517413499013) (lf 99517413499013)) (lf 876635) (lf 69826572574767)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122137102) (lf 132505178595529) (lf 3080313)) (node (node (lf 18143619751945) (lf 10940039198) (lf 18143619751945) (lf 18143619751945)) (lf 4094124083) (lf 8255135771) (lf 3547567)) (node (node (lf 122606352326811) (lf 15436636262) (lf 122606352326811) (lf 122606352326811)) (lf 565315) (lf 1013431976446263456) (lf 3244337)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777233) (lf 138551887888456) (lf 53328528777233) (lf 53328528777233)) (lf 112163408068740) (lf 128108608413863)) (node (node (lf 110510650499207) (lf 3424613) (lf 110510650499207) (lf 110510650499207)) (lf 162730942431240) (lf 14027432133) (lf 1657386792662171696)) (node (node (lf 29139004465157) (lf 123154966773776) (lf 29139004465157) (lf 29139004465157)) (lf 16174686383) (lf 680005) (lf 68727732019261)) (node (node (lf 32437673631771) (lf 1597603) (lf 32437673631771) (lf 32437673631771)) (lf 11658617006051033448476) (lf 12839492374438240419868) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 10805813401) (lf 136354475212896) (lf 10805813401) (lf 10805813401)) (lf 127008023109831) (lf 893035)) (node (node (lf 9961593105864873598982) (lf 3244399) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532067) (lf 7449731087) (lf 2056437)) (node (node (lf 1677910035) (lf 117657945423896) (lf 1677910035) (lf 1677910035)) (lf 33538661720085) (lf 122609976631447) (lf 17114833145)) (node (node (lf 1286173) (lf 16643981347) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 69825364353055) (lf 3211553))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 16107044971) (lf 1466531) (lf 1466531)) (lf 119310502125705) (lf 68726792429613)) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 62127843434513) (lf 16712114357)) (node (node (lf 87421443301523) (lf 109961632350236) (lf 87421443301523) (lf 87421443301523)) (lf 170428463464486) (lf 123709622395033) (lf 3162371)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 140200551768223) (lf 9371954918371161194702) (lf 3522857))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6912598055) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 114912724066449) (lf 2056315)) (node (node (lf 1261025489527668744) (lf 109961766567966) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8254873627) (lf 1126021967331868826) (lf 3211529)) (node (node (lf 122606218076303) (lf 16107044931) (lf 122606218076303) (lf 122606218076303)) (lf 1614019) (lf 59930162520133) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884652048) (lf 126458199326806) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 43435608825863) (lf 9076870068535266394278)) (node (node (lf 110511187370117) (lf 3408231) (lf 110511187370117) (lf 110511187370117)) (lf 876589) (lf 13758931085) (lf 16175194345)) (node (node (lf 83417800140907063963435012) (lf 131951059927056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961229026328720) (lf 186922480205844) (lf 1139548161054703804)) (node (node (lf 10404369013426501148690) (lf 14362632278) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107381) (lf 53332690001999) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 876644) (lf 15100813469) (lf 15100813469)) (lf 8486430125394151096454) (lf 1941739)) (node (node (lf 96217938927759) (lf 3375473) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 16040730831) (lf 2056439)) (node (node (lf 47830836387863) (lf 10201423896) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136010772) (lf 8191327264458147414166) (lf 2089201)) (node (node (lf 33537319477269) (lf 17046683683) (lf 33537319477269) (lf 33537319477269)) (lf 8523341883) (lf 123710025195679) (lf 3326241))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 3020201989) (lf 16912449643) (lf 3020201989) (lf 3020201989)) (lf 7969930299079227113608) (lf 1135039063399415980)) (node (node (lf 7674638247921714299016) (lf 3539321) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719399) (lf 62128917192777) (lf 17114783975)) (node (node (lf 118207768879239) (lf 126454307012636) (lf 118207768879239) (lf 118207768879239)) (lf 1396149972701069334) (lf 1008925627905540248) (lf 3252619)) (node (node (lf 34636831121423) (lf 13423370312) (lf 34636831121423) (lf 34636831121423)) (lf 1548473) (lf 9371954918370892693662) (lf 3260715))) (node (node (node (lf 40133852209159) (lf 3440993) (lf 40133852209159) (lf 40133852209159)) (lf 3154436103) (lf 1925327) (lf 132507192058031)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 8855446076609906966728) (lf 8523833435)) (node (node (lf 119307280490633) (lf 126454441230366) (lf 119307280490633) (lf 119307280490633)) (lf 12819325083) (lf 1024091) (lf 3244303)) (node (node (lf 8191210140627843104910) (lf 16912449603) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1613893) (lf 1603340847750594628) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 10805829789) (lf 136353804124246) (lf 10805829789) (lf 10805829789)) (lf 56630687883271) (lf 9076870067985174806694)) (node (node (lf 86321394720901) (lf 3539303) (lf 86321394720901) (lf 86321394720901)) (lf 876603) (lf 5436465223) (lf 1007715)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 1540282755446358038) (lf 69827243532351)) (node (node (lf 120407060603027) (lf 1335396) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 53332689936415) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 16912449636) (lf 15100813457) (lf 15100813457)) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 927837190414786694) (lf 3482023) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234853) (lf 13893165199) (lf 2056419)) (node (node (lf 2080563219) (lf 138548666662936) (lf 2080563219) (lf 2080563219)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 16980517089)) (node (node (lf 1946329101) (lf 109963242962996) (lf 1946329101) (lf 1946329101)) (lf 8523341855) (lf 123710025097375) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 6778298373) (lf 136355548954736) (lf 6778298373) (lf 6778298373)) (lf 647245) (lf 69826572574823)) (node (node (lf 1204243) (lf 3309947) (lf 1204243) (lf 1204243)) (lf 3154436111) (lf 101553901350691461298487368) (lf 3080313)) (node (node (lf 1253401) (lf 136349911810076) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 778331) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 15033983072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1515697) (lf 53332689952801) (lf 3457327))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 40133852209157) (lf 40133852209157)) (lf 95668720124038) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 1946329107) (lf 86871082516496) (lf 1946329107) (lf 1946329107)) (lf 3288719377) (lf 712787) (lf 17114833147)) (node (node (lf 6789122479188201341064) (lf 136350046027806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 1024097) (lf 3391763)) (node (node (lf 18144022470681) (lf 117661166649416) (lf 18144022470681) (lf 18144022470681)) (lf 4899512325) (lf 1892455) (lf 3506487))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 548869) (lf 548869)) (node (lf 53328528793617) (lf 15772221512) (lf 53328528793617) (lf 53328528793617)) (lf 97926681079912863791333380) (lf 1612349146651181094)) (node (node (lf 4899151881) (lf 3342691) (lf 4899151881) (lf 4899151881)) (lf 162730942447652) (lf 7315497029) (lf 62129856716849)) (node (node (lf 29138736029701) (lf 13087408144) (lf 29138736029701) (lf 29138736029701)) (lf 7583703057) (lf 14698602707) (lf 9372081034554964132026)) (node (node (lf 7969822190145161560200) (lf 548899) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810925) (lf 630813) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 10805829777) (lf 15033262176) (lf 10805829777) (lf 10805829777)) (lf 127008023060679) (lf 131957033582792)) (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (lf 1433763) (lf 5302181903) (lf 679987)) (node (node (lf 810731505810817156) (lf 10201096216) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550824083) (lf 122610110881991) (lf 1720444884026638398)) (node (node (lf 981886983952629915) (lf 1925283) (lf 981886983952629915) (lf 981886983952629915)) (lf 12684992669) (lf 69825364418639) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 811043) (lf 136354877866086) (lf 811043) (lf 811043)) (lf 128107132035271) (lf 68727060930605)) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12684992677) (lf 62127843434569) (lf 1728691)) (node (node (lf 5838725143) (lf 98966515908636) (lf 5838725143) (lf 5838725143)) (lf 4228276247) (lf 119311441666201) (lf 2040033)) (node (node (lf 846764701413228692) (lf 12080472116) (lf 846764701413228692) (lf 846764701413228692)) (lf 17114325167) (lf 122609976598687) (lf 3424553))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (node (lf 94569074278532) (lf 139654889193596) (lf 94569074278532) (lf 94569074278532)) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 114912858284177) (lf 16712114393)) (node (node (lf 1261025489527685140) (lf 98966650126366) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8254890043) (lf 14967070931) (lf 3358983)) (node (node (lf 87421577519247) (lf 1925187) (lf 87421577519247) (lf 87421577519247)) (lf 581699) (lf 1859683) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 53328528744465) (lf 139651399532616) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 127008828350631)) (node (node (lf 110511187370119) (lf 3457381) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 1946329093) (lf 9664495632) (lf 1946329093) (lf 1946329093)) (lf 11879686289) (lf 679957) (lf 8389615677)) (node (node (lf 10404368998033204142098) (lf 13422362659) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658900734477227950108) (lf 1826911) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 138553498501216) (lf 123705863938201) (lf 123705863938201)) (lf 127007486173319) (lf 909419)) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 100949364644900102929432590) (lf 2007267)) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 118211661586583) (lf 2089213)) (node (node (lf 2214830107) (lf 16644333688) (lf 2214830107) (lf 2214830107)) (lf 139100905906333) (lf 105784551419033653416149022) (lf 3244321))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 1859747) (lf 16108052592) (lf 1859747) (lf 1859747)) (lf 128106595147913) (lf 110016824881924623630434348)) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (lf 15906218125) (lf 53331750395977) (lf 16980549813)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 170428463464470) (lf 136904298930329) (lf 3187075)) (node (node (lf 18144022421519) (lf 138550545711156) (lf 18144022421519) (lf 18144022421519)) (lf 1144019321196232862) (lf 8265145767599913156766) (lf 3162411))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 319495) (lf 1925325) (lf 110621361578709332567638062)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 132506252353737) (lf 8523849851)) (node (node (lf 101715094462613) (lf 117658348077086) (lf 101715094462613) (lf 101715094462613)) (lf 94905178124558541550665754) (lf 794715) (lf 3178765)) (node (node (lf 122608365592727) (lf 16107724912) (lf 122608365592727) (lf 122608365592727)) (lf 1630403) (lf 59930162520101) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884619280) (lf 14362173526) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 110511187435657) (lf 3424615) (lf 110511187435657) (lf 110511187435657)) (lf 385059) (lf 15906480269) (lf 16175145169)) (node (node (lf 86321931657363) (lf 136349106503696) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 1761367) (lf 2089087)) (node (node (lf 87421711769747) (lf 15033172003) (lf 87421711769747) (lf 87421711769747)) (lf 12685107357) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 10805780625) (lf 1925220) (lf 10805780625) (lf 10805780625)) (lf 1646665) (lf 1958123)) (node (node (lf 113810124972175) (lf 3408241) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 14027448463) (lf 2023651)) (node (node (lf 1677910023) (lf 15771828248) (lf 1677910023) (lf 1677910023)) (lf 101716973740181) (lf 9076798002144061571222) (lf 2089185)) (node (node (lf 2214830101) (lf 17046986878) (lf 2214830101) (lf 2214830101)) (lf 69823216705567) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 79187223900077411688054791) (lf 3359063) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6778363941) (lf 16913358972) (lf 6778363941) (lf 6778363941)) (lf 8560226109437932765320) (lf 1080994218401956012)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 53331750363153) (lf 17114783959)) (node (node (lf 118208171532435) (lf 10469859356) (lf 118208171532435) (lf 118208171532435)) (lf 12416622745) (lf 1117012018962432152) (lf 3260675)) (node (node (lf 52231030448159) (lf 14362001475) (lf 52231030448159) (lf 52231030448159)) (lf 12685025441) (lf 1843297) (lf 3309867))) (node (node (node (lf 4899020807) (lf 3473761) (lf 4899020807) (lf 4899020807)) (lf 6912598055) (lf 1794243) (lf 140203773452495)) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 8855378520966094717072) (lf 8523833403)) (node (node (lf 119309428007061) (lf 10604077086) (lf 119309428007061) (lf 119309428007061)) (lf 12550824091) (lf 745501) (lf 3490065)) (node (node (lf 8191210140627843072142) (lf 16913031292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5167980613) (lf 1603340847750594596) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 138552827412566) (lf 123705863954589) (lf 123705863954589)) (lf 98530627489893313900199942) (lf 136905372803303)) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 6376005711) (lf 1007699)) (node (node (lf 99516339658901) (lf 86871619387416) (lf 99516339658901) (lf 99516339658901)) (lf 483379) (lf 1540278906820018198) (lf 69826438225983)) (node (node (lf 102815008776339) (lf 15435874339) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 69825498701855) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 17046683748) (lf 1335331) (lf 1335331)) (lf 1477220814650114056) (lf 68727060930661)) (node (node (lf 927837191354318991) (lf 3539313) (lf 927837191354318991) (lf 927837191354318991)) (lf 4094009357) (lf 16040845519) (lf 2056403)) (node (node (lf 47830836371475) (lf 139648178307096) (lf 47830836371475) (lf 47830836371475)) (lf 9002839869819446395028) (lf 123709622509769) (lf 2072817)) (node (node (lf 85835946946058649289785356) (lf 117659824472116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11732696719070832476190) (lf 140202699612375) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 55528894341157) (lf 138554572243056) (lf 55528894341157) (lf 55528894341157)) (lf 745549) (lf 62129856897103)) (node (node (lf 1543675923) (lf 3342715) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 101553310987325458780586000) (lf 3080313)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 136351858458776) (lf 745555) (lf 3416479)) (node (node (lf 86441664369572614550798350) (lf 819267) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1515681) (lf 6510223393) (lf 3522863))) (node (node (node (lf 4899020805) (lf 3162467) (lf 4899020805) (lf 4899020805)) (lf 3288653861) (lf 5436448837) (lf 9372026984762365821102)) (node (node (lf 3556941843) (lf 9663963152) (lf 3556941843) (lf 3556941843)) (lf 7583703087) (lf 745555) (lf 16980599003)) (node (node (lf 7969714099905612644488) (lf 138549069316126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504349) (lf 794653) (lf 3490067)) (node (node (lf 18144022470673) (lf 123158724870216) (lf 18144022470673) (lf 18144022470673)) (lf 55530236715013) (lf 61029808365639) (lf 3522871))))) (node (node (node (node (node (lf 155655) (lf 3195197) (lf 155655) (lf 155655)) (node (lf 18143888220177) (lf 131954818023496) (lf 18143888220177) (lf 18143888220177)) (lf 112713432342661) (lf 1612345298024710182)) (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 162730271342600) (lf 893005) (lf 62129722499121)) (node (node (lf 1677893637) (lf 109960827043856) (lf 1677893637) (lf 1677893637)) (lf 11216124826914795126800) (lf 14430134419) (lf 2072701)) (node (node (lf 1269787) (lf 1597475) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 1024029) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 15100813471) (lf 15772418144) (lf 15100813471) (lf 15100813471)) (lf 118210990497927) (lf 136355549880520)) (node (node (lf 918828892453707908) (lf 3342701) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532079) (lf 7449862223) (lf 1666398938913718322)) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 135804653084887) (lf 14093884496544365527102)) (node (node (lf 981886983818403986) (lf 16107044899) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091037) (lf 52232641437727) (lf 3522847))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 138553901154406) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 62129722466349)) (node (node (lf 82209907429028706310520840) (lf 3375481) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11611185293) (lf 62128917192783) (lf 9224480056518695862450)) (node (node (lf 5838659591) (lf 10469531676) (lf 5838659591) (lf 5838659591)) (lf 3422871575) (lf 136903762043033) (lf 1974497)) (node (node (lf 846764701413228684) (lf 15772057652) (lf 846764701413228684) (lf 846764701413228684)) (lf 17114325151) (lf 140202699579551) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1695949) (lf 69826438291503)) (node (node (lf 82814444134824463330082835) (lf 3473789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 123709085556937) (lf 16712114361)) (node (node (lf 1261021641035644936) (lf 10603749406) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228341787) (lf 14967070875) (lf 3383707)) (node (node (lf 122606218076311) (lf 1597547) (lf 122606218076311) (lf 122606218076311)) (lf 680003) (lf 6913040483) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 123159664394326) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 47834058006599) (lf 135805189808295)) (node (node (lf 84122371432581) (lf 3539301) (lf 84122371432581) (lf 84122371432581)) (lf 368675) (lf 14027432077) (lf 1657386792661942320)) (node (node (lf 3557007381) (lf 126453501706256) (lf 3557007381) (lf 3557007381)) (lf 16174686381) (lf 5570600981) (lf 8389500989)) (node (node (lf 10404369013426501156891) (lf 13423108168) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11658900734477227884572) (lf 53332690034775) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 10805813393) (lf 139653010145376) (lf 10805813393) (lf 10805813393)) (lf 127008023044231) (lf 876643)) (node (node (lf 96216999387271) (lf 3309935) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064430754) (lf 14027448519) (lf 2007251)) (node (node (lf 17044108140551) (lf 10201366552) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136125460) (lf 122609976533143) (lf 2089209)) (node (node (lf 1946378253) (lf 16912449571) (lf 1946378253) (lf 1946378253)) (lf 1564735) (lf 105785658228184424664121374) (lf 3277089))) (node (node (node (lf 2617434119) (lf 3473749) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 16643981419) (lf 1351717) (lf 1351717)) (lf 128107668971721) (lf 110016824868412175078228012)) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 62127843418185) (lf 16712130791)) (node (node (lf 87421443301511) (lf 123155772080156) (lf 87421443301511) (lf 87421443301511)) (lf 170427658059798) (lf 136903761928345) (lf 3195139)) (node (node (lf 34636831121431) (lf 139650057355316) (lf 34636831121431) (lf 34636831121431)) (lf 1564857) (lf 9371954918371161194654) (lf 3195179))) (node (node (node (lf 13745036271623) (lf 3342687) (lf 13745036271623) (lf 13745036271623)) (lf 843815) (lf 1695939) (lf 110621361574202983892762670)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 11745419407) (lf 123709085524113) (lf 8389615707)) (node (node (lf 119309428007063) (lf 123155906297886) (lf 119309428007063) (lf 119309428007063)) (lf 12819341499) (lf 8389402715) (lf 3244301)) (node (node (lf 8191075032088930599054) (lf 16643981379) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1728707) (lf 55531981545509) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 15772336214) (lf 88521357631641) (lf 88521357631641)) (lf 47833655336967) (lf 9076843046387410583718)) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (lf 483375) (lf 1062963875027648652) (lf 16175145137)) (node (node (lf 99516071190675) (lf 138548129792016) (lf 99516071190675) (lf 99516071190675)) (lf 434227) (lf 52232641372183) (lf 69827243663455)) (node (node (lf 102815008792731) (lf 15033720928) (lf 102815008792731) (lf 102815008792731)) (lf 16980091067) (lf 53332690001951) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 16107044964) (lf 123705863905425) (lf 123705863905425)) (lf 40136939708425) (lf 1925347)) (node (node (lf 96217938911367) (lf 3441009) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 14966972615) (lf 2023635)) (node (node (lf 47830433718279) (lf 131951596797976) (lf 47830433718279) (lf 47830433718279)) (lf 6936804533563976614036) (lf 9076770979996205891734) (lf 16980582641)) (node (node (lf 4093911069) (lf 12080144436) (lf 4093911069) (lf 4093911069)) (lf 4228243487) (lf 140202833862871) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 3557072901) (lf 17046683755) (lf 3557072901) (lf 3557072901)) (lf 8560262138234951729288) (lf 1135037413930401964)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 62127843385361) (lf 16577781975)) (node (node (lf 118208171532423) (lf 15771861020) (lf 118208171532423) (lf 118208171532423)) (lf 16711622837) (lf 1117015867454455960) (lf 3293443)) (node (node (lf 52231030431767) (lf 14362894422) (lf 52231030431767) (lf 52231030431767)) (lf 1548465) (lf 6510338129) (lf 3326251))) (node (node (node (lf 1140924421) (lf 3490145) (lf 1140924421) (lf 1140924421)) (lf 6912532487) (lf 1925339) (lf 140203773452463)) (node (node (lf 1677893651) (lf 83572547584016) (lf 1677893651) (lf 1677893651)) (lf 16040452239) (lf 8855446076609906966672) (lf 8255135803)) (node (node (lf 119307817394313) (lf 15771877406) (lf 119307817394313) (lf 119307817394313)) (lf 16845856923) (lf 8389353501) (lf 3522833)) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55530505183301) (lf 1603336999258325028) (lf 3424567)))) (node (node (node (node (lf 873787397950718084) (lf 3260741) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357598865) (lf 139652339056726) (lf 88521357598865) (lf 88521357598865)) (lf 98531217785703672605851654) (lf 132506789404873)) (node (node (lf 112710479126669) (lf 3195245) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 7449747535) (lf 1007667)) (node (node (lf 99516071190661) (lf 10200834072) (lf 99516071190661) (lf 99516071190661)) (lf 417811) (lf 1540282755446259734) (lf 1720444884832075870)) (node (node (lf 120407194820755) (lf 15436374118) (lf 120407194820755) (lf 120407194820755)) (lf 12685058221) (lf 69825364451415) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 1477224663142154248) (lf 62129722662989)) (node (node (lf 927837191354310790) (lf 3359091) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315365933) (lf 16040714383) (lf 2056371)) (node (node (lf 5838659603) (lf 86871887822876) (lf 5838659603) (lf 5838659603)) (lf 9002857884217955877012) (lf 136904298930391) (lf 2072801)) (node (node (lf 88521223348365) (lf 123157382692916) (lf 88521223348365) (lf 88521223348365)) (lf 12819325087) (lf 122610245099679) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 55528894275589) (lf 139654083887216) (lf 55528894275589) (lf 55528894275589)) (lf 745551) (lf 62129856897071)) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (lf 4228243471) (lf 101553901350691461298487312) (lf 3080313)) (node (node (lf 13745439023113) (lf 139648446742556) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 1007707) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 1597540) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 855787295642878112) (lf 1585320401457250336) (lf 3178801))) (node (node (node (lf 1677860873) (lf 3195235) (lf 1677860873) (lf 1677860873)) (lf 2617548809) (lf 663629) (lf 1974385)) (node (node (lf 15944596496389) (lf 10939924496) (lf 15944596496389) (lf 15944596496389)) (lf 3288702993) (lf 679955) (lf 16980598971)) (node (node (lf 7969822190145161576596) (lf 139648580960286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860085) (lf 8389402701) (lf 3178773)) (node (node (lf 53328528793629) (lf 13422592072) (lf 53328528793629) (lf 53328528793629)) (lf 6778626117) (lf 61029808365607) (lf 3359035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146237cc6310df1 0x164c28c4a67882a 0x23344394a698832 0x1ac41a04a6b8f1e) (w 0x98c1d48337866e 0x1bb439143418242 0x146a537c3bb14db 0xf141574a7189f6)) (q (w 0x1a743914a738782 0x2226471888894eb 0xc5c53bc109065d 0xe841aa833a94f3) (w 0x29f6476885494f7 0x1a8c1a74a7f905a 0x23b43f94a818c0e 0x5941a6878b1507))) (q (q (w 0x29ba542c109062e 0x238c4704a878b3a 0x2a26134834a91c3 0x1d4c3e8829d0772) (w 0x184a545c00b0ea2 0x592546c6b90d86 0x196c3904a8f8272 0x7241b881a89523)) (q (w 0x29f43c543718386 0x1c8c34f834c9527 0x1d8447887fb152b 0x1d7e42c885d0ebe) (w 0xd3254bc6a50a35 0x2a6e0a28a99862e 0x54454ec6d50a69 0x14d436b8432953f)))) (q (q (q (w 0x23b44754aa18a66 0x52c0a7801e9547 0x13ec0a2851c954b 0x16a43af851a954f) (w 0x14e2554c4fb028a 0x108c299c5330d6e 0x1b3453045398b6a 0x1d1451646b78d96)) (q (w 0x25f2556c7391557 0xaba557ca2d044e 0x60a558c3bf0786 0x15344fe4ab38442) (w 0x152c5044ab58a9e 0x24b255bcab51456 0x2adc49c89290a92 0x23ac47688c6956f))) (q (q (w 0x1ce45324ab98dbe 0x235c41d4abb8e5e 0x2ac2328771157b 0x228a002c0050002) (w 0x8844b748a3915a 0x22fc3534abf8472 0x151450748bf8ece 0x152c4fd4ac193fa)) (q (w 0x1aa560cac10a82 0x1cb45314ac3884e 0x2b1e55d8a61158b 0x2b2644b88bb10b5) (w 0x2132565c6a10bed 0x21e443b4acd91c6 0x158c1b5819290ef 0xdae21285368327))))) (q (q (q (q (w 0x1c7a2b1c5b90a69 0x2012567c5190d3a 0x152c5174ad191aa 0x109c2994ad3941a) (w 0x1e6646b879895ab 0xd2a56bc22b127d 0x7ba16dc2df05b6 0x1fcc1a542df842e)) (q (w 0x2b6e18b833095b3 0x22ca56ec63b0e25 0x1b244e64adf91da 0x21b44204ae18d96) (w 0x2b8e14e84650faa 0x2b3a572c3230675 0x7a255c4a50956 0x1d6c3eb4acf884e))) (q (q (w 0x238c46447d7853a 0x2ba636f8ae78fd6 0x1a8c2fb4aeb95b6 0x2a7e2e38a9e95db) (w 0x11623c2c8c50f09 0x1e22245c4570916 0x238c3f547898eb6 0x26b44f8801e95df)) (q (w 0x214443c87ee93e3 0x2bce289833115e3 0x2bd62a2854f1435 0x2bd4504854713f5) (w 0x223445d884e93f7 0x14da57ac5f70a26 0x21e44284af7884e 0x2be62bd893a90a3)))) (q (q (q (w 0x2b3a57dc239137d 0x23344654acf87da 0x144c56688c895fb 0x2c0627d8aff8dbe) (w 0x2242581c5b90a65 0x2c1e4438b0591da 0x144a584c6f30e45 0x1f5414e4b0b8d4a)) (q (w 0x2c3608a817c8fab 0x15aa475cadf11d5 0x146a284c5090336 0x4740c24adf94ea) (w 0x25a400f4b0f8456 0x54c0a6896992c6 0x2a944b64b1182a2 0x2a96588899313ae))) (q (q (w 0xd5c13d82a7064d 0x23344724b118492 0x2c5604a817c9627 0x2c5e0fc806d0309) (w 0xf7a58cc3170659 0x7a58dc2ed05ca 0x1f0a58ec11b022a 0xa1458fc7eb11c6)) (q (w 0x2c8e08d81849643 0x2c962328abd1151 0x233442c4b278cd6 0x2ca628c885991e2) (w 0x21cc595c8cd1061 0x23c446687f6965b 0x2cbe391834b0fef 0x1f44598c8c50ea1)))))) (q (q (q (q (q (w 0x23343e24b338016 0x20f259ac8b70f8b 0x2cc6232800b1662 0x17d259bc8c51079) (w 0x165428c4b398d36 0x2134471882e9677 0x2cfe0cc856a967b 0xaba5a0c3170695)) (q (w 0x17da1cec39d075a 0x1d6c3ac43ad84b2 0x1d6e35085f28eb3 0x2c4436385690e09) (w 0x3b4294852d0dd2 0x15a603481f303ea 0x1fec382c87910b9 0x2b9608c8ae49623))) (q (q (w 0x24ea5a1c2590509 0x1a842894b458e72 0x2d262bd8b44968f 0x1bb42ce83bb165d) (w 0x2d362be891a9697 0x9ea5a7c2590bf1 0x92413d42e585ca 0x14625a9c06916a3)) (q (w 0x1c0c1574b5589f6 0x2c46588834e96af 0x1f245acc8791069 0x1e563b1879496b7) (w 0x25125aec4d90bbd 0x1d440054b5f8206 0x1d9c56c47518ea6 0x28341fc8a3c8ea7)))) (q (q (q (w 0x2d8631e8a1095b3 0x7c25b1c2591421 0x1fc0b44b65832e 0x2da6042843c96cf) (w 0x2dae4dd83f91381 0x1ff23e5c7630f95 0x134c21f4b6d8ec6 0x2dc60cb81c696df)) (q (w 0x1fc25b9c10915b5 0x2c6c13d47638ec6 0xee42cc8b2e8fe3 0x1f3441c829d08ca) (w 0x2cce599829c965f 0xa725bac4d30875 0x1a8c1a547d18fa2 0x2de634d85f296ef))) (q (q (w 0xaba41ec83d08c9 0xe6415743938726 0x22ec45c43998752 0x2dee1fc843a9173) (w 0x20b25bec6bf067d 0x2c2c1984b7f8ea6 0x10ea5c0c7eb109a 0x22243e14b8396b2)) (q (w 0x2e1e4718b80970b 0xcc2162c2c50675 0xeec5424b898212 0x22ec4194a858262) (w 0x2d7e0848b5e9067 0x241a59ecb3d0a25 0x7225c5c4d309b2 0x15f44a54b8d8136))))) (q (q (q (q (w 0x2e3e09883509297 0x1c8a5c8c2571515 0x15b45984b938d3e 0x2e5e566878c972b) (w 0x1d2e3a6874b0015 0x29722b4c2250ad1 0xeec5c7474d8e86 0x245c2b4897d1733)) (q (w 0x1fcc3e48289060a 0x20b441a87670ec2 0x2dbc15382ef05da 0x1ba4292827b010a) (w 0x99c12486cf081a 0x1c54306860b00d2 0x29542128a0b1576 0xae45c845698e9a))) (q (q (w 0x2dcc1d9812b026a 0x1fac1a5834f14f2 0x20bc3b3875d0fe6 0x2145b78317105a) (w 0x10342b48357139a 0x294c2128a0b04ce 0x2aec3a689f3135e 0xe3c5688b2e8ad3)) (q (w 0x1a7427e857d0af2 0x2e0453c851304ba 0x1d741d987eb109a 0xfe45bd882f16fe) (w 0x2b8451d8109062e 0x294c133840d0ad2 0x134c55d89f3135e 0x9762128a0b0e9a)))) (q (q (q (w 0x2b842b4c2591475 0x15ec39c825c8c1b 0x15f44ae425d9692 0x25741d087f08ebb) (w 0x1fae12481f90412 0xcec3f8c3a112b9 0x1fac0b280f30206 0x1fec1a7831506ae)) (q (w 0x21743b387610f16 0x103409c851d10aa 0x2d2427d806904ce 0x1fa23b0c25d143a) (w 0x2dcc28e876794fa 0x1f1a3f5c4fb0272 0x10343f547c79176 0x273412e8a1d0ad2))) (q (q (w 0x14723b0cb490ec2 0x4e418b87eb9622 0x287427d876115c2 0x9745a48267081a) (w 0x1d8631c8b5684bb 0x213611f82431711 0x5a212ec57b04b9 0x8941ef4ad1826a)) (q (w 0x97639c825c965f 0xb923c7c8cd0f1d 0x13ec59d42e58492 0x2d5e1d783509693) (w 0xd3a5b7c57d1289 0xeec4bc4b7f862e 0x2e6e352851c9723 0xa1a5cec10502d5))))))) (q (q (q (q (q (q (w 0x6540e24b9f84b2 0x2e8e04e80d49743 0x2e7a3cbc8d50f2d 0xf243944ba5810a) (w 0x35c04f84f2974f 0x9725d4c229019e 0x2dec51d4bab86b6 0x2d2442a88ed105a)) (q (w 0x103450584d31576 0x153c39c8a1d0e9a 0x1b3c5d586e90a8e 0x2b84305c25d0c16) (w 0x2e7c0798b1695c3 0x21cc3e48b810bbe 0x20bc466887911c6 0xfe421d8831106a))) (q (q (w 0x1fcc47687c0906b 0x2aa61dd8aa88fe7 0x257258bc1990389 0x25f25c0c57d0456) (w 0x16342ce8aa102a2 0x20d4269874c9543 0x28ec20682670c1a 0x1b2450586e50dce)) (q (w 0x1abc03483ed1542 0x10ac55d86c90dca 0x182c570825d084a 0x5fc093834e8c1b) (w 0x1fec2be895d163a 0x2d245c0885d10f2 0x183450e872f14ca 0x1b2418b86e70dca)))) (q (q (q (w 0x9241338ae10c16 0x97403483ed081a 0xddc1ba86c684bb 0xdde18b8b4a86eb) (w 0x182e32283850e21 0x18362328abd10d5 0x2ea363c703174d 0x1b2c37446c985de)) (q (w 0xe7c1c946e586b2 0x9762bd825c8727 0x1b9e38f88eb0d15 0x178a3a6c07f1215) (w 0x1d1451748358b72 0x2a863e5828490bb 0x17d255ec8ed110d 0x2c761988ae18d46))) (q (q (w 0x17e435185110661 0x9643f488870bea 0xbbc05f4b4b8c7a 0x2e06042828885df) (w 0x1a3a5d3c65b0e3d 0x2eae38f88eb91d6 0x7225d6c8cd11e1 0x19dc1574baf813a)) (q (w 0x14142d885309763 0xfe456585129767 0x2ed611981c89597 0x2ede1d18a550725) (w 0xe561ca83a5055d 0xa8419082650671 0x2ee6081895a874b 0x19f25ddc24f066d))))) (q (q (q (q (w 0x199c57144b98972 0x1a843034bbd8cca 0x2f0631086e8977f 0x1a2c5e1c8cd116d) (w 0x167c5714bc5912a 0x120432283b30772 0x1a2c390871f093a 0x233445988f10d1e)) (q (w 0x1824448889511da 0x224632d86ed04de 0x60a5e2cbc50c09 0x18f45e24bc780b6) (w 0x29ba5e2c5e70cb6 0x1a7c1a94bc98b52 0x22ec47887f90e4e 0x2f2e44a8897119a))) (q (q (w 0x206435187fd06a5 0x2f245e588f50c0a 0x1ff61dd81450b52 0x1a3a445c8cd1115) (w 0x2eb444a44398872 0x2eae3768baa975b 0x181a44bc8bb112d 0x24c5914bcb84de)) (q (w 0x2f3631e87109647 0x25f25e7c40d0c35 0x2f4650e8a650b52 0x5fa446c8bb1119) (w 0xcda5e9c183006a 0x2f0c4184bd5823a 0x135c22086911063 0x2c4c4654bd78106)))) (q (q (q (w 0x2f665df851c9627 0x146c5edca7d118d 0xde25eec4fb0db6 0x21645384bdf832e) (w 0x2f8655c8a6c90b3 0x2f8e01a8037066d 0x7125f2c0f31775 0x19413d4be7832e)) (q (w 0x2af442a427b85da 0x10541fc851d0bee 0x21645e442ed8bce 0x256a42ac1450b52) (w 0x17430b48598b0e 0x2fa605b81f4957b 0x2fae35686c30671 0x186a5f6c4d70881))) (q (q (w 0x1d640054bef8dae 0x2fc62d885328eb3 0x24625f9c0830881 0x1ff25faca5f060a) (w 0x2b406b47fd8cb6 0x1a3c418843e97ef 0x1812418c4d70cb6 0xb1419e4bf98bce)) (q (w 0x232e5e188ca858b 0x7225ddc37b1775 0x179c3034bc3807a 0x1c4a5fec41517f7) (w 0x24da5ffc63b0dd6 0x2972600c8f7060a 0x1162601c917060a 0x33a602c4ed0c3e)))))) (q (q (q (q (q (w 0x241a603c05b00c2 0x2252604ca07060a 0x196430d4895919a 0x1e9e40c87a6919b) (w 0x2072605c6ed0e41 0x20762028465166e 0x2cde4ac858714b9 0x303650583f91475)) (q (w 0x992607c5a914d9 0xbba608c03d058e 0x18436442ef80c2 0x9ee124827a8d93) (w 0xc9a608c2471821 0x18d433d43278496 0x10ce1f684328cf7 0x102a218c3ed0861))) (q (q (w 0xfac204440b87d6 0x14e629e85388813 0x195233ec6350cf9 0x18cc32946558c66) (w 0x195e31986568ca7 0x12e2132c24704c9 0x47453d44b98c6a 0x193e315864e94f7)) (q (w 0x1012326c62b0c99 0xf9420e440587c6 0x10861f28420883b 0x19b220fc3e5083d) (w 0x18b4337466d8c5a 0x19ae316866a8cdf 0x9822f4c62f0bd1 0xd545874261847e)))) (q (q (q (w 0xaae15583a4961f 0x2f5a1d2c5a50955 0x18b45de44ab860a 0x2a2e11f8a8a977b) (w 0x2a3abc7570015 0x1d54005474f8e9e 0x1563b280548017 0x39a3aac77901cd)) (q (w 0x1df407347658ef6 0x1de63e6829c81cf 0xa723bdc7cf0539 0x1f64160429d8fa6) (w 0x1df63ed82e28583 0xdb2171c7dd05c5 0x20041b647cd8ffe 0xdb6401836c8f9f))) (q (q (w 0x11923e9c83908c9 0x20fc23247d99076 0x1f7642084648fb7 0x12b2232c84308c9) (w 0x22042f444ad908a 0x200644285e88fff 0x17a2401c87f0bd1 0x21f42f448399106)) (q (w 0x20ee46086a68bd3 0x1be2353c8c30d4d 0x237437c483f91b2 0x1be646d86f89083) (w 0x1d5202ac8ed00a9 0x23b43e6475591da 0x12b647684ac8f9b 0x1f3a3b2c8e30ec9))))) (q (q (q (q (w 0x238c41d47cf91c6 0xb0645d82c09077 0x1dd23bec8bb0ef9 0x21e43c9477590f2) (w 0x39e43c80e68f27 0x1dda3d1c8190f45 0x206417147779032 0xdb640c836c85c7)) (q (w 0x1de2408c8d51021 0x23543e9477991aa 0x17a646a85e88fa7 0x201a3dbc8d70f6d) (w 0x235c44f480791ae 0x1d3e46b874e9033 0x1f623bdc8d70ef5 0x235c40147d991ae))) (q (q (w 0x1e0646287809007 0x209a3dcc8c50f71 0x23143ff4827918a 0x1eee45687ba8fff) (w 0x1f9240fc8ad103d 0x22b400547e5915a 0xa76456829c8017 0x1e7a3edc8ad0fb5)) (q (w 0x21b43d8479f90da 0x208643688208f63 0x219a414c86d1051 0x21b43ab484390da) (w 0x1f7643687dc8eaf 0x1e823dfc8170f7d 0x205c3c147a1902e 0x203e40b880e8f07)))) (q (q (q (w 0x1f9a3d9c8170f65 0x27a400f47e7902e 0x11be237801e902f 0x7a1f7c3ef003d) (w 0x261c00f43eb87d6 0x219e4f3801e908b 0x7a1f0c3e1003d 0xfc400f43ed87da)) (q (w 0x11a6234801e87e3 0x7a23ac475003d 0x274c00f486d93be 0x21f64fa801e90f3) (w 0x7a43fc9f9003d 0x275c00f488193da 0x22164f1801e9107 0x7a44fc927003d))) (q (q (w 0x26e400f48ad93b6 0x2306482801e9177 0x11e200fc949003d 0x262c23c401d803a) (w 0x4e00984789187 0x230a00cc01908f1 0x269440b4479934a 0x8f611e8844902f)) (q (w 0xf82422c9a310cd 0x9341f843e19312 0x2006122880087e3 0x17a241cc2451071) (w 0x91440145e9848a 0x1ffe12287fe9007 0x21e2433c99b10d9 0x26c443e486d931e)))))))) (q (q (q (q (q (q (q (w 0x21f64da887e90f3 0x220a43fc9a91101 0x267c44248819326 0x2216490889e9107) (w 0x22ea44fc9971159 0x23fc46048ad9306 0x7e4a1801e9177 0xcb2460c2591639)) (q (w 0x2cca461c25915da 0x992462c31b0632 0x222446148d5806e 0x744f848c395de) (w 0x235e52880130032 0x1d8c4458ae10659 0x18f438888e911ca 0x5141a648d984b2))) (q (q (w 0x23765b6834c91b7 0x6c45e648e391ea 0x23bc3d388e103b6 0x16a41dd8bc911ea) (w 0xeec54d48e98dda 0x1b74573832e91db 0x121457148ff862e 0x17d42fb862b056e)) (q (w 0x169c2d087dc920b 0x272432d89c2924f 0x261e3af8a709293 0x135c36d88cb0d21) (w 0x26e659a86909317 0x1a6c3f6888d0be9 0x18f412c88d9065a 0xd3246cc8d90d3e)))) (q (q (q (w 0x130406c49d3862a 0xb9c17980ce93af 0x106020833885cf 0x722155c2ab0642) (w 0x2cc24edc3371822 0x11024efc4ff09fa 0x282c04289e389a6 0x163429d49e7981a)) (q (w 0x2b34585832e93d3 0x9c459949ed95de 0xaac19d49f584d6 0xc2415742ab8642) (w 0x1b406c49f9861a 0x2b9e1278c110516 0xf7a576c12b0ea1 0x2740914b1d875e))) (q (q (w 0xbcc01d8323055e 0x2b9c06b83370672 0x14ea01dc2ab01b2 0x9bc3024b35884a) (w 0x189a5ebc5e70cb6 0x1f52609c61b084a 0xd241d9828504aa 0x16445844c158772)) (q (w 0x131c2688464982f 0x166431f84649833 0x305c60c85df0d22 0x4ac3ac8757182a) (w 0x5ac0b2807900e2 0x17b438c883a9837 0x3842ee86910d1e 0xd341d987d50eae))))) (q (q (q (q (w 0x9b4134833f062a 0xa24127825504b6 0x3cc0b1815d0516 0xa241a4816681c3) (w 0x158418f8754983b 0x58423287570aba 0x1f5c3ea807900e2 0x6322b0c3b3183a)) (q (w 0x307e1a680e381c6 0x1c4a610c6f30e3d 0x27c19f86550d7e 0x1b340e48c11013a) (w 0x309631f86889847 0x14da613c0f31845 0xa041a84c298d7a 0x16446104c2b82ce))) (q (q (w 0x1f5a610c6851832 0x1a1460c87210dea 0x9bc5fc4c2d982e 0x30c656e8690985f) (w 0xa22619c32117bd 0x2cc261ac1690692 0x4c454a4c378256 0x304c3094c398776)) (q (w 0x99c13e85f50bca 0x30ee18e8b329827 0x19fc32c86831825 0x1c742ef4c138dae) (w 0x19842b04c3d8d1e 0x1a4434786410c7e 0x3861dc80e10bba 0x10bc157827900d5)))) (q (q (q (w 0xac403680ad02ae 0x4643eb8c1d10ce 0x119437f80f30242 0x15e42b687131846) (w 0x18ec32d86611462 0x24342ee86910d1e 0x266c51a895112e2 0x7e4366867f01c2)) (q (w 0xee410682030412 0x18b434542798766 0x8fc14245618c56 0x309c2894c3f8482) (w 0xf9c1f18903128e 0x22e42b08c3f04f2 0x2db43ca87cb159a 0x234c46488c7119e))) (q (q (w 0x8240fc867f0dbe 0x3dc5994279841a 0x307412a825b04da 0x1192620c28b0512) (w 0x19843eb8c438ada 0x1a4434786410c7e 0xde2623c5dd188b 0xabc0ca83230dfa)) (q (w 0x2d405989f111ae 0x26c04f809d015a 0x29444d680d901ae 0xecc1dc8c469893) (w 0x311e4f78a4f1356 0x1bf42df8505167d 0x139427588d69897 0x2146248a09189b)))))) (q (q (q (q (q (w 0x1e5445e4c4f80da 0xecc1dc8c471882 0x311e4f78a4f1356 0x3146283815501e1) (w 0x314e08c81950646 0x24462ac08b13e1 0x13042698c491412 0x22dc6298c451893)) (q (w 0x312c6278c470f8a 0x28e44ad897b122a 0x9e44d58a4f13de 0x7e41d783b90766) (w 0xf6c10682030412 0x29444fc8914988b 0xf7c13c8c47935a 0x7e41068c450556))) (q (q (w 0x2e5213cc3af0d9a 0x310408380f700e2 0x1e541d983b91836 0x1f2c61f88c71546) (w 0x1344263856111a6 0x21dc46788b9187a 0x1e5461a4b9591a2 0x314c4334c1b8f96)) (q (w 0x15f44a84c358136 0x35c0568c351883 0x2e544b8890d01b2 0x30f426c84c10776) (w 0x234443b88cf1172 0x30d64698c1b00da 0x3cc0818c23128d 0xf9c1f189030a26)))) (q (q (q (w 0xf6c15589f8988b 0x266c51a890d18af 0x19fc6228b95186a 0x13644648acd0d9a) (w 0x21dc46788b9187a 0x8944864c3591a2 0x894481490d92e2 0x30d44868b9512ce)) (q (w 0x21dc45c8c3d09b2 0xeec37188d1119e 0x30d66298c48921b 0x1c409587571829) (w 0x1e5460d816500f2 0x31262be895a982b 0xeec4bd83af186a 0x21ec45e8c3c98b3))) (q (q (w 0x313e6258c4e987b 0x313c3e58bb91829 0xebc62c8c3d1836 0x25ec4f78a4f1356) (w 0xaac6234bb98776 0x1b340608bb907b6 0x306c61e4bb99472 0x2ee261ec07f09b2)) (q (w 0x25ec61e8915044a 0x9e613c83bb121a 0x2834486c4250c35 0x110452486b90d86) (w 0x17c4133826f067e 0xa2c14480f3049e 0x22bc3374bb9983a 0x15b414287dd04de))))) (q (q (q (q (w 0x30764ef85130be2 0x6404f89f9180d 0x1aec37f887d0c36 0x109461187130242) (w 0x126432e8a490dae 0x1c40b18a0d183a 0xb845dc808500f2 0x1a3c31d863f0cb2)) (q (w 0x312c62985dd0d22 0x8344af897f1232 0x19fc0fc82090406 0x29644da8a3d0d9a) (w 0x1cb44fb8a571366 0x2bc43e4bb996b2 0x26d41908323055e 0x2c400c4c3d94b2))) (q (q (w 0x464389887d0dfa 0x27432a8c3d067e 0x36406b809b013e 0x30f652c86cd15ce) (w 0x30f462cc57d12bd 0x307261ec67f0982 0x129c170895f184e 0x1a4434785790afa)) (q (w 0x28f433f8c3d0bbe 0x30764fb8a571366 0x257c098810302c9 0x3074112822f12fe) (w 0x1c403f891918ae 0x2ee460d806d00f2 0x1cb452c89b50d9a 0x22e443b87cb0f2a)))) (q (q (q (w 0x232446888cf159a 0x9e453186e311a6 0x274c19f42798e5a 0x2cc24e9c0f302ba) (w 0x193a5dcc25b0c7e 0x15e4452c7dd114a 0x274c0b3812b1772 0xa2412782bb04da)) (q (w 0x30fc36687070516 0x30762ec87229773 0x2ee40b0834d0d3e 0x1774348868f0cc2) (w 0x22e46228c170ac2 0x1e543e58acd1546 0x232446388cf16da 0x7e433f86e311a6))) (q (q (w 0xd0462a4bb9841a 0x28241e78ab10076 0x315c26084d3186a 0x314c36689ad14a2) (w 0xdb42b6818c8077 0x1f543ce83910dea 0xd1c3ab800b101a 0x9a44e981670256)) (q (w 0x93c12a825b04da 0x1c1c194828b0512 0x2db410182090d9a 0xac45994c278f2a) (w 0x2ac418e831f04d2 0x584627834d06a2 0x26b40fc807900e2 0x27bc5288a4f1356))))))) (q (q (q (q (q (q (w 0x293c4d58b6d184e 0x25ec104895b13de 0x309e10689150406 0x11943eb86f51839) (w 0x190431f86610cc6 0x23d4348868f182e 0x56c01d8c27117a 0x27bc52789ab03f2)) (q (w 0x80c4bd820912b6 0x83448a8a5118ae 0x2ee451c86cd135a 0xc7460f87ce8077) (w 0x203c3eb83910dea 0x198433184650f42 0x1a4434786410c7e 0x2a8c45b8c170bba))) (q (q (w 0x1f0c3e087c51506 0x293c4f78a390076 0x8241018bb91356 0x1d6201dc7070652) (w 0x5a408380f7026a 0x3dc0b247c582d6 0x1c43ac4c1d8256 0x30743e28c1f80f2)) (q (w 0x15e42cc84648f8b 0x1f14613cc190bbe 0x30f65be8712986b 0x144c127863b01e6) (w 0xfa44ee85f70be6 0x158461a83e707c6 0x21dc45c8c3f182e 0x1f2c56688891546)))) (q (q (q (w 0x231c46888cf0f2a 0x1b3437188d31192 0x18fc3308464989f 0x21d445c86910d1e) (w 0x21d63e28c351832 0x1d6418e812b0699 0x95413682690fae 0x3156145828904b6)) (q (w 0x4ac62dc31f0699 0x317460f8c5498bb 0x21cc61387c7183f 0x1e2c3c8878f1506) (w 0x27bc51c856d10ea 0xec62789ab149e 0x1e3e3e388ce8077 0x26ac61f87918dc6))) (q (q (w 0x232e46586e290eb 0x144a62aca4f0ac2 0x9e401d4c5f81e6 0xe440c687ce8077) (w 0x1e7422f86a50d3a 0x19bc289880d0faa 0x9a44e987570016 0x96c2f8826f04da)) (q (w 0xca41458289049e 0x317456686cd0e0e 0x1f424e9cc1f1162 0xd341a8831d04d2) (w 0x1e403881610ea2 0x1a44347864113a6 0x27dc10482030bba 0x274e62e872d147a))))) (q (q (q (q (w 0x27dc630c56d1831 0x129c2324c638e5a 0x177c34785790ada 0x28f460f89d318c6) (w 0x1f2c5b6872d13ee 0x234443b88c911a6 0x298c37188cf1172 0x21d439682790076)) (q (w 0x3845ca403b98aa 0x1e545b688c71192 0x233c45c88d30f96 0x9e650889d501c3) (w 0x1b8c13c8bb9189d 0x315401d8a1b143e 0xee39686cd10ea 0x59213cc7c518c1))) (q (q (w 0x22fa094c0f70252 0x2f942fb48758bd6 0xf8c1f489dd0a26 0x277c28949d387ce) (w 0x1a3c31f85f10cc2 0x1c40b185dd0d22 0x2e561428289004a 0x30625dcc56d184d)) (q (w 0xb0c1324c1f8ae2 0x313e2f38bca984f 0x31561dd859d0e49 0x318e2e285bf11ad) (w 0x1c7a01dc3a30075 0x31963448bff97fe 0x15b42ec84650cc2 0x17741d987d70af2)))) (q (q (q (w 0x220c04d80d898cf 0x109c221844b121e 0x1a7c1a54443884a 0x1bd42bc8ae2921f) (w 0x305c39287230cc2 0x1b3463385d918d3 0x2a8c633c30105fa 0x2b3462288cf1172)) (q (w 0x19fc0fc83051192 0xa1a635c6e3118e 0x90c11f834f02c2 0x31b63e58b6d0482) (w 0x18b434485db0e3d 0x11022edc62b0c62 0x319a637c08507f2 0xc144648acd188a))) (q (q (w 0x234c636867f03f2 0x2a8c46788b90bb6 0xd3a2edc6e3118e 0x9b461d4c7184da) (w 0x30ac1a8834d020e 0x6443e4c2b98ba 0x36261dca590026 0x21f4639c09b0122)) (q (w 0x25fa63ac2f917ea 0x1cb44af4c778e5a 0x30ea63dc20918f3 0x30ee5fa84e509d6) (w 0x31d45fbc08b17ed 0x30ee17c8bf51876 0x31dc6258c530e5a 0x2b45614c758cfe)))))) (q (q (q (q (q (w 0x7e463a4c778116 0x31d43968a0c98eb 0x23445ac85dd18de 0x31d663d86e30406) (w 0x28f263dc72d14ad 0x176c63a8c7d8e5a 0x179c32d86028bb7 0x4c27280d898eb)) (q (w 0x308a63fc09b0122 0x2740674c818242 0x31ac3968a1e9907 0xec2ed8991142a) (w 0xed439145db8746 0x1c40978168876b 0x257c1178bf4825f 0x20ea635c57d0e5a))) (q (q (w 0xd2c2fb871b0a16 0x90c11f82451332 0x22244698b6d0482 0x18b43444c859192) (w 0x321461a8c878c56 0x22e446987950bbe 0x234443b856d119e 0x17d44cc4c858dc6)) (q (w 0x20ea644c23f048a 0x5a40b583450a1e 0x1c842fa85f30506 0x30d4318862f1466) (w 0x321434286871912 0x222446987950ada 0x21dc4638aa31192 0x30ea287c6e311a2)))) (q (q (q (w 0x11942cd897f1896 0x31bc3e28119141a 0x295c51e89b31846 0x15b4396895f17ea) (w 0x2fd62ef85790afa 0x1a1c6448c7b04f1 0x2224469879517ea 0x143c468887716b2)) (q (w 0x1b8c4648acd188a 0x1a2213cc67f060a 0x1c4c232863b094e 0x2fd62ef85790ada) (w 0x31aa4e9c3dd13a5 0x22244e9850f0cfe 0x9e437188c9159a 0x2fd213cc5db0076))) (q (q (w 0x143c50f86fb18c2 0x234c3ca86cd0f8a 0x233c45c88d110ee 0x28544ea89910dc6) (w 0x1bee2be894c8a1f 0x176c01d82790a1d 0x4d457642798746 0x176e04281688a1f)) (q (w 0x308461683b30fad 0x8bc10d88fa93a7 0x2fd6098834c95db 0x22c0568c4d01ad) (w 0x2b1a610cc8113e2 0x2cac55188b718ce 0x28242698c6f105a 0x25ec6258c531842))))) (q (q (q (q (w 0x7e4104820312b6 0x26ac17c87070cfe 0x245451c89ef149e 0x71a616c3a3060a) (w 0x304c5224c3b8352 0x2a8c1a58bd70e42 0xecc4448a83160a 0x1e343c586f5063a)) (q (w 0x15b45dc8c350fae 0x293c4d5830105fa 0x30825dcca3913de 0x30aa609cc4b18a6) (w 0x256a610c1310776 0x25ec2be82251826 0x274c6378a091842 0x2db43ca8aa31656))) (q (q (w 0x2ee443d887110e6 0xc0417e82f90cfe 0x28e44f78a4f1356 0x30b41d18305122a) (w 0x55c56a4873958a 0x9e44398a1a90f7 0x18f42f9403b8076 0x15ec51d427993e6)) (q (w 0x19fc38a874890e7 0x9e44ee49d38baa 0x294a13cc3e307d2 0x2b1631586310e22) (w 0x25725dcc6ed1799 0x20141c54c138af6 0x300c117895c9843 0x31162bd89ae985b)))) (q (q (q (w 0x702626c57b14a5 0x48404d80cf03ca 0x314c0ab88790122 0x4c2758c7283cb) (w 0x2b405a819910f2 0x314c0f281f503e2 0x29944be85c7078e 0x29544f38c0312ba)) (q (w 0x8240fc82f90cfe 0x23445ac857b0406 0x2b443c4c618dc6 0x26c13182ce98cf) (w 0x2cc0cb8879055e 0x18ec0fa81f1015a 0x1a241e38c5303ca 0x16342cd84a712fa))) (q (q (w 0x30b44ae8c190bbe 0x15e42be856d08ca 0x29544f38c0314ca 0x2d6433f89b114a6) (w 0x233c45c88d110ee 0x232417c888904f2 0x31843e2857b0dc6 0x222413c88d30f2a)) (q (w 0xb3e37188c9188a 0xe84616c57d1825 0xb3e01d89d3059e 0x176435680e118d1) (w 0x1a3c32086590c36 0x1b5c21285dd0d22 0x2f5c1338269148e 0x2c144648acd172a))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c61f88c71546 0x233c45c856111a6 0x1034627844281c3 0x1af40f285350a76) (w 0x1964363872913f2 0x171c1e385dd0d1e 0x314c0708a650daa 0x245c4ae897d0742)) (q (w 0x26c451d8a5513ce 0x23445ac88c7160a 0x222413c88cf1172 0x8240fc86e31192) (w 0x2052070c20d0406 0x7961b083bd053a 0x177a070c57b01c1 0x3064232868f094e))) (q (q (w 0x15e43e2856d0ac2 0x9e446888770f2a 0x1f2c61f88c91112 0x1b8c46788b911a6) (w 0x386167803b01c2 0x14ca167c15715ed 0x1b5439444438b8a 0x3842bd8a1c8d8f)) (q (w 0x2fdc4f840e18076 0xf04619481598e6 0x5540ab89f08783 0x2bde2bd8a6093a7) (w 0x1dea01dc03b01c2 0xc1c61587e10766 0xadc315879516da 0xb5416b872081c3)))) (q (q (q (w 0xb5416b8724972b 0x31cc5fb88789857 0x1192619cc5309e2 0x318652587c58f8a) (w 0x1c40b4804f050d 0x245a635c7cb0f2a 0x8344ae897d1866 0x30ce0fc82090406)) (q (w 0xc1c32688190fc1 0x320615b84811033 0x32163e9889d0c99 0x3212645c079050d) (w 0x323615b8c858c56 0xb54169890f1729 0x179c335871e921f 0x1de43ef4c8f8d36))) (q (q (w 0xbc2fc47df860e 0x324e3e988469923 0x14c264ac3b30695 0x193264bc6d7084a) (w 0xc7464a4c99856e 0x326e140834e992b 0x32763ca8b6d02d2 0x2da264fc02f02d5)) (q (w 0x17d2650c3e507c6 0x1a8c3034ca38c5e 0xb541698350994b 0x32a616a834a994f) (w 0x32ae120823f050d 0x2fe2656c0510c0d 0x5aa657c2d705a6 0x233a658c079020e))))) (q (q (q (q (w 0x1b842fa8cb3911a 0x3dc5984cb58bce 0x128425386029663 0x327e03c8c9e996f) (w 0x5ac0b480dd0eb1 0x1fc265cc28304b6 0x13c65647f18746 0x32ee3ca88d2995b)) (q (w 0x17d265ec6e102d2 0x329c14186a31902 0x1e545b68169193a 0x33062e3897c997f) (w 0x2992240c4811931 0x32046444cc19982 0xebc1a54cc3852a 0x331e2f385f2998b))) (q (q (w 0x3242664c085050d 0x32e46454c9184b6 0x322e44e88a70e96 0x17e2665c4c31079) (w 0x27aa666c483090e 0x2062667c9f30e7a 0x4ac3a74819856e 0x5a43f08cd1826a)) (q (w 0xacc141825b060e 0x30dc64e4cd3847e 0x17e4351862f193e 0x33346468c890bea) (w 0x26261bc79518d6 0x2ac06284890376 0x1d3c3a587710eda 0x5a40b581350256)))) (q (q (q (w 0xacc141825b19a6 0x16742cc8c37047e 0x1e542ec85d70ab6 0x3842f94c8d8eee) (w 0x59c1a786a30a22 0x9f4141879516da 0x96c18387e119a2 0x14440b340e18566)) (q (w 0xa1a3f0c34f0502 0x1c8c3f081610692 0x17d42fc86a30d36 0x31b40708ccd1032) (w 0x22243e58795041a 0x231c551890f1192 0x38637188d316da 0x1c7c455849f0cd5))) (q (q (w 0x4ac34d8c9f0ea2 0x32d42fa85f918d6 0x32046618cd3197e 0x243c46488890f2a) (w 0x234c5b688c71546 0x14442f947e18dc6 0x322c4588481191e 0x1f2c3ca827d1972)) (q (w 0x2a8c464888911a6 0x305a40cc6e3118e 0x20641438c370692 0x5ac65581350256) (w 0x1f8403f84c902d2 0x243c64680e10bbe 0x1e545b6803b199e 0x232444488d30f96)))))) (q (q (q (q (q (w 0x234443b88c71546 0x1f5c45340e18dc6 0x1c7a264c62b1932 0x294a3f0c6310c5a) (w 0x1cf452f481998f6 0x1ccc5324c378e5a 0x17ca61bcc3714ba 0x15e42324c6b890e)) (q (w 0x32ec3714c6d8ada 0xec0708c3698f7 0x27cc39689f681c3 0x322e21286109903) (w 0x10fa646c6710c3e 0x192c2fc4c8f810a 0x177c24f871e993b 0x18ac6514c9f8b32))) (q (q (w 0x192c15a87109947 0x2de65bc8710996b 0x17e265cc04507d5 0x179c45f4cbb8e1e) (w 0x192c59c8cb4997f 0x3862bd80e09673 0x28ea568c07115a1 0x330e51b857b0e7a)) (q (w 0xa1a070c03b01c2 0x644334cd1805a 0xa2a669c013003a 0x234266ac25b00f2) (w 0x26c45db4cd796b2 0x1cf45034bb78746 0x1e441454cd99416 0xabc057887899b7)))) (q (q (q (w 0x29544d883210646 0x4c4056897c99bb 0x3cc08c816510f2 0x36404e8cdd067e) (w 0xc446398ae701ae 0x257448b822f09e2 0x1fc03687f114ba 0x244c1178c2295cf)) (q (w 0x127c3924cdd8e7a 0x318460a85990bbe 0x3cc39e8a4b14be 0x2b9c396807f19ba) (w 0x30fc468887719b2 0x1f2c4638aa3010a 0x1fc437088d30f2a 0x318639e8958982b))) (q (q (w 0x1e5466c8ae7182a 0x21437088d30f96 0x30566298c6695cf 0x7640ef83670321) (w 0x30544be81310b36 0xc4463980d70152 0x245c41e822f09e2 0x2974529895d1416)) (q (w 0x21403f8ae70d9a 0x1e743a887a700da 0x1f2c61f8c1d0016 0x234c3ca8ad11962) (w 0x1f343e841918dc2 0x19342f9869b0c5e 0x9a41a3818d0722 0xa24098851104aa))))) (q (q (q (q (w 0x306c0b4816b0516 0x1e7440588a10322 0x30fc667800b0ea2 0x22245688cb1183a) (w 0x232446387950f96 0x15f42b686e111a6 0xec194857b0af2 0xc44619419181c2)) (q (w 0x7661068a5d122e 0xc7418f83b91665 0xa141a7835104aa 0x55c0568ac304ce) (w 0x244c52f887f12f2 0x1c40b0873d1496 0x336466a8c3f00da 0x1fc466e81190242))) (q (q (w 0x21fc63b897883bf 0x99c093873d1226 0x4640ef828902ce 0x2db466e80f30242) (w 0x333c46987cb0f2a 0x31843f88cd90dc6 0x82466c81d90e5a 0x15ec6378203041a)) (q (w 0x177437188d116b2 0x386070803b0322 0x14ca0c8c2471971 0x77e09381d98b1a) (w 0xd9e093840d03b1 0x17ca561c3610699 0x1c82573c62b0c5e 0x4c41a74c158dea)))) (q (q (q (w 0x30762f285f69837 0x1b84619c897119d 0x319e00e83ec98c3 0x20f263bc8b10cd5) (w 0x33662108cb9904e 0x38601d80e11985 0x7400980191101 0x1cf450e4cc3942e)) (q (w 0xec2bd8cdd9432 0x2cb422040e181c2 0x86440a4b2d8bbe 0x337e35d8728902b) (w 0x1c4a670cb6d06a1 0xfe421e4ce38dfe 0x17dc5c2828699cb 0x2982673c5e704de))) (q (q (w 0x38452d857b0e7a 0x2a8c391403b8076 0x33a6137828681c3 0x179c61784a30c0d) (w 0x109422c4ceb84de 0x16745324ced8c3e 0x32c43a84cef92fa 0x226a097c12f0252)) (q (w 0x16443ee4cf196da 0x164441e4cf38b32 0x1d4c3e04cf58b32 0x32ac5c285f68ea7) (w 0x1a2a5c2c23f048a 0x18f43484cf78cde 0x33ee2bd8a0a99f3 0xc3e187830b055d))))))) (q (q (q (q (q (q (w 0x33f612582470671 0x291a67fc57b14a9 0x1d0c01d4d018af6 0x34162bd8aba9a07) (w 0x14ea683c8250841 0xea684c127081a 0x29ac2ef4d0b9a0a 0x16643ca87c49a1b)) (q (w 0x134c4f38b2d106e 0x15e452989f314ba 0xfe45c2856d0af6 0x1ce467d8873010a) (w 0x1f166858d030076 0x297241bc57d12b1 0xe8419b4cfb8af6 0xac43318c689a07))) (q (q (w 0xf7c1d78ab10e4a 0x245c4168c571546 0x294c4f989af12fa 0x15ec52e89e714aa) (w 0x80c1068d050bb2 0x33f43a1873903f2 0x1b2c3e283570742 0xec39c8c130076)) (q (w 0x24423e2c7c50412 0xe8467e49e78622 0x109c6334d0b9286 0x6443f4c678846) (w 0x14ca687ca4d003a 0x102c22b4d11884a 0xbc45a84d138916 0x114268ac6170c22)))) (q (q (q (w 0x114268bc4590072 0x15ec5324d198816 0x106020833a9a37 0x24420384eb08a5) (w 0x2fe413e868a9a3b 0x225468fc8b90bea 0x23bc47888f31112 0x348e28383ee9a43)) (q (w 0x30d2692c6ed0e3d 0x31142b68279189a 0x22643ca888910ee 0x34045eb889b1126) (w 0x188468d8cfb10e6 0x1ba43a187390e5e 0x150c36886cb06ae 0x1c8244dc03b0f8a))) (q (q (w 0x315c1ef83af1a42 0x196c2f386ed0c7a 0x25cc4be88fb0742 0x25c449f897712f2) (w 0xf7a47dcd0b12fe 0x14c429b89f903da 0x2e320f6c3ed102e 0x7b261ac3a10242)) (q (w 0xb0c06741ed859e 0x2b40458c1104ca 0x7b436283ef0672 0xe841558c53186a) (w 0xb3e2bd891683db 0x7e416781ed1825 0x23ec1048d0b041a 0x1d0c39c872f0c42))))) (q (q (q (q (w 0x80c10683570dd2 0x150c44d81f90412 0xec36586d10f8a 0xb3e04f81c883db) (w 0x10823e2c4b30cf9 0x1ce450e489b9056 0x7b601d81ed0af6 0x130c21d84a10bbd)) (q (w 0x304e65b85de91f7 0xfba61ac0530839 0x9dc1a74c4d884e 0x1f443ab850f18af) (w 0x126c3014cb78faa 0x177a609cc13093e 0x16f4298459b8b36 0x323636a8c8c9a43))) (q (q (w 0x6a2693cafd0dbd 0x21dc46841a981da 0x34ae41d88ee9a53 0x1b9e32d86ed0dcd) (w 0x612474c14511d1 0x20c2696c093023e 0x1742194831882a 0x15040a885629a5f)) (q (w 0x2af602d8abc8ac7 0x1c92698c05b0c35 0x34a42ef4d33919a 0x612694c4d30db6) (w 0x13643484d35811e 0x34e604683ee9a6f 0x14dc29a84b70865 0x60a69dc6d10a0e)))) (q (q (q (w 0x10443014d3d829e 0x196c3924d3f8cba 0x2240a981829a83 0x35160a28a709a87) (w 0x351e0bf80590309 0x1140c283d9066d 0x130422a40398072 0x1d2c40d8404808b)) (q (w 0xcf416282649a93 0x198c37a8ae2858b 0x146439287230946 0x1c8a6a5ca7d1546) (w 0x2efc5334d4d8dea 0x353e26080d6977f 0x184a4f4c4f913d1 0x1c7a12ec61104ba))) (q (q (w 0xe942564d518cc2 0x2a8c53e8661081e 0x354e5648602874b 0x2f02564cac90c0d) (w 0x27e41ef4bc18a86 0x2045f64d55844a 0x355e416843e8103 0x144a5d6cbad0e41)) (q (w 0x179c2fa4d598eb6 0x1bb455c87209ab7 0x904121834a9abb 0x358609c851c9abf) (w 0x35846b1cbdb0dbd 0x359e1f383e51acb 0x9e46b4ccb30db5 0xf9c0848afe9ad7)))))) (q (q (q (q (q (w 0x1d1c4ec4d6d87c6 0x27ac39e89f30af6 0x35c654188c69adf 0x251a6b9c6ed1075) (w 0x6644b34d758afa 0x4040b24d77928e 0x8246bb4d798412 0xf9421e4d778406)) (q (w 0x1ce44f94d7b87c6 0x35f63a289d90af6 0x35d26bfc57b13e5 0x8145ae4d81874e) (w 0x26c2ce89031b07 0x66c0e4896707c2 0x251c079822b0332 0x2b3443b857d0a26))) (q (q (w 0x27dc36f88c911a2 0xf9c6c0872d199e 0x66e2bd89f307c6 0x27aa6c0c8c70dbd) (w 0x1d1c39f8d859ad6 0x27bc0cd89d91b0f 0x2324370419b9afa 0x35f46c389ee9b13)) (q (w 0xf8c1f28b749b0f 0x36366b689249b17 0x4c41dd859d03b5 0x15f44a3819912ce) (w 0x27dc36f88d30f4e 0x61c2bd89f30e5a 0x24946c389d91aee 0x66e6be89ef0336)))) (q (q (q (w 0x17ca6bbc6d70c25 0xdc26c7c6dd1966 0x13842f143718146 0x1b5c6454d918b6a) (w 0xf94036843c9917 0xc5c6b94d9387c6 0x35ce4db89f313ee 0x68a6caccd70879)) (q (w 0x1b820d1c22b0442 0x1b5c29b4cd799ae 0xfa41f183ac9b2f 0x1cd439f8d729b33) (w 0x1474093817b06aa 0xfa41f289d50aa2 0x3cc4638a7d0db2 0x232456683e30a26))) (q (q (w 0x362c6674d7387ce 0x35cc2a089d90af6 0x1b40418903046a 0xf8c1f28435087a) (w 0x32026b9c8d116b2 0x27644ea857b1676 0x35cc4e8854b0a8a 0x231c53e83e707ca)) (q (w 0x35ce110817e9903 0xf840d180930309 0x8ac6ba89d89b37 0x364c4e84d9d8472) (w 0x5fc0c280ed1b36 0xdae36b836a9b27 0x366e1f483e51795 0xd544db8d9913b9))))) (q (q (q (q (w 0x23445ac88891b26 0x23240cd8d9d1902 0xf9c4648acd18be 0x35ea0cdc6e107c6) (w 0x7b262fc08519ae 0xf9439f89d91aca 0x32060cd892507ce 0x14f421284ed1a2d)) (q (w 0x27844e8861f13b2 0x32844f589d503da 0x2d6413c8d611b36 0x23444448a7d160a) (w 0xf8437088c9118e 0x366a13cc3e707ca 0x328637088c7160a 0x14f46b2c57b13b1))) (q (q (w 0x27cc65089e106d6 0x32846b389d49943 0x3bc0768c5f13a2 0x66c4928c8104f2) (w 0x9e60798afe81df 0x363257fcd171a31 0x3be07789b70336 0x223a0cdc8dd10bd)) (q (w 0xcc0be48dd9542 0x102019c11b0392 0x1d8c4474c8186ae 0x3bc39c89ee9943) (w 0x14d425b85369a2f 0x346611c817e896f 0xcea58ac21f1629 0xd5c19d4d7b86b2)))) (q (q (q (w 0x364e18b8bf49b1b 0x27ca640c6cb1901 0x5fa68bcd171aca 0x122a6cdc35b0456) (w 0x35ea6cec4250c42 0x1d144f74d7b8d96 0x20ea077cd1701de 0xeec6c94d17862e)) (q (w 0x14c403385349b27 0x12c428280189b3f 0x116424585370a66 0x16c03286d10a86) (w 0x36860ab853a8917 0x29fe21e8a7f1ac1 0x1b2c6c64da3810a 0xf946b18b3a9b1b))) (q (q (w 0x1cb46c24d6387ce 0x27bc6b189f70e66 0x8345ae4d639afa 0x72404f89031b0b) (w 0x15f40798947074e 0x78c2e280190a26 0xf9c4f2858d0ace 0x29400c41e387c6)) (q (w 0x7d405b80b9055e 0x86c0cb81990392 0x15f40798947074e 0x259c0ab81e30a26) (w 0x262439689f70776 0xebc1f183e713ca 0x234443b88c9159a 0x35bc4f78d6b0dbe)))))))) (q (q (q (q (q (q (q (w 0x76c69387a483c7 0x1b7a0edc2030b3a 0x36961a687a59ae2 0x99c6704da78d3e) (w 0x1b0436f861b11a6 0x196c4f086d70a76 0x1c8c390858d0cb2 0x2ae46d38157084e)) (q (w 0x1cb44fb81db12ce 0x27442bd89f3199e 0x3bc0c381e318be 0x27bc4928d6313aa) (w 0x27c48141db9afa 0x17142ef801909b2 0xaba0f1c9e50b1a 0x27944c48ab117d2))) (q (q (w 0xb341638c3c9207 0x1b340e481e31206 0xe9c10d81970332 0x251c4db80f302ba) (w 0x15f46b6851313e6 0xf8c1f3857b1ade 0x2324566813112ce 0x49c36f88d110ee)) (q (w 0x27bc077892503b6 0x76e6b189d51afa 0x5f20f1ccd71b15 0x68c1f183e704f2) (w 0x151404685330ace 0x540f189d1084e 0x68e3838ccf02a6 0x78e0be83dd0301)))) (q (q (q (w 0x35fa13ccab107bd 0x76c4ea89ef0346 0x3be6be80ef1ac6 0x7b20d1c23501ad) (w 0x76e6b689b71ace 0x3be077873f13b1 0xcba163c5b910f5 0xeec5f04903862e)) (q (w 0x259e27385e2928f 0x27bc0778d6b1add 0x141c07840ef9afa 0x3c60a681170646) (w 0x178a4e8c09308a5 0x14146cf49e1843a 0x27cc6c38d6493ef 0x30f6283836a97d3))) (q (q (w 0x1b4468a848b0c2d 0x5fa245c621084a 0xd5c3744c5f823a 0x361c0ed89d88dd3) (w 0x114a0edcd7d13de 0x14cc0468ccf8962 0x4740e24cd782a6 0x22246cc4ce18456)) (q (w 0x35f436e89ee9ac7 0x33826b1cd631192 0x76c49280ef0756 0x35d46b189b717d2) (w 0x3be6c389d913ba 0x60a0edc5050a69 0x2f6c28e4925811a 0xf9c1f289dd8dc2))))) (q (q (q (q (w 0x12e639784b897b7 0xde25f4c46b0ba1 0xeac19f4ce1833a 0x35960848a8e9ac7) (w 0x348a6b3ca97069d 0x1b5c2998535085e 0x35ae175867c9a47 0x10c24eec4fb13b9)) (q (w 0x35b630986150dae 0x2ff420a827f0879 0x35be2ad846497fb 0x1b4c30c4d75890e) (w 0xee45714d7d8ce2 0x18f46c74d7f8766 0xa74405838e9b0f 0x338a6c5c2e106c2))) (q (q (w 0x1d62671c2af073a 0x22126ccc0fd0222 0x24d40098019003a 0xdce1b981a69b53) (w 0x343a1b7c36f055d 0xc9a687ca4d0026 0x35d2075c0eb066a 0xcbc388802d0eb2)) (q (w 0x23141974327865a 0x1b542828d20866b 0xdce1b981ee918b 0xecc24f87d718ed) (w 0x3486391871f0772 0x15426d5c2050bbd 0x36b60bd817f012a 0x1d5c638c14718e1)))) (q (q (q (w 0x12fc33d4daf8faa 0x14c28e467b85ee 0x231c5b68a7d069e 0x107a6d8c14711a6) (w 0x31144ca4db38936 0x5926dac7450e72 0x13ec1764db798f6 0x36e6206851e85db)) (q (w 0x34e06b81bf01a5 0x17da0dfc63d0be9 0x9046644dbb87f2 0x36ea664c791047e) (w 0x30fa6dec245047e 0x30cc3024dbf860a 0x1bb44d94c338dba 0x370e03f816a9b83))) (q (q (w 0x37163708d71069d 0x26526e3c2430482 0x26aa6e4c73f03da 0x4e46e34dcb8dc2) (w 0xd5c48f8dcd9356 0xd5448f8dc906aa 0x23f417c8b2e9b93 0xeec4b08dbf187e)) (q (w 0xe8c3e58d5f075e 0x234c5b6873d134e 0x372439c89ab0db6 0x1c824d9c72d1366) (w 0x1af429d4b2f8fee 0x1af429a4c3f8e52 0x31164d98c449b93 0x311662287451329)))))) (q (q (q (q (q (w 0x90c6e7c4fb1075 0x165438f4dd1848a 0x1e3c1434dd38dda 0x5ec11a88fc9bab) (w 0x32ac093806d0106 0x9045b687cb069e 0x372a47ec3550486 0x161c4a04dd7988a)) (q (w 0x23f46edc11d1bb3 0x26bc6eb88fd91a6 0x15f44ca4ddd9366 0x34b458782391282) (w 0x54c0a6823d0126 0x37744c6854506d6 0x29ec6ec423d86aa 0x26bc11e86af0d8a))) (q (q (w 0x332448f423d9366 0x332662289ab047a 0x18f436e8cb31911 0x26ac4d989af1332) (w 0x2e12659c9a7188a 0x114460283f300da 0xec4ca853d09da 0x1094659861f1332)) (q (w 0x8f448f8cc9131a 0x373201dcc450a2a 0x161c4d7423d988a 0x247c53d89411366) (w 0x1ab401d8991047a 0x23f448f4b858d86 0x31144d5823d0dc2 0xec4c889b3135e)))) (q (q (q (w 0x26cc6ed89ae847b 0x37443698dc091fb 0x5ec225808d1a2a 0x8841aa88fd02fe) (w 0x51409c8961123e 0x23245b6834f024e 0x26bc121824111a6 0x2e1401d89911366)) (q (w 0x375c11e898d0c3e 0x88413c403b9966 0x1bbc27e883a847b 0xfe420e88250fb2) (w 0x261400482430a2a 0x17dc64486491342 0x26bc11f88c91112 0x181c30284a31366))) (q (q (w 0x9146eb88c7160a 0x90401d899d1332 0x1bbc592866c8013 0x26844c282950dda) (w 0x2224644863d0c92 0x128c4d989af1192 0x231c58286070c0a 0x26744cc82451bae)) (q (w 0x26446e882410076 0x266eb88c90012 0xee3a2857b1329 0x374413cc70d0659) (w 0x1b8446988c90ec6 0x244c0823f0486 0x213201dc03b1356 0x244c0844b95d2))))) (q (q (q (q (w 0x21366b48dbc8cdb 0x23f624a82cd0ca9 0x1cfc4d749618392 0x83c2ef499d8076) (w 0x1cf44d38c191b7e 0x1ec41de85950de6 0x2014406880f1022 0x357c1a78145071e)) (q (w 0xa6414a828f0482 0xec4d789a1130a 0x21dc3e58245117e 0x234c3b1832d11a2) (w 0x26542be823f0dbe 0x267427d80091302 0x90c54189ab0cda 0x26bc39c89ab1b02))) (q (q (w 0x1e44655403b8076 0x36d44d5817d00da 0x9040938dc68483 0x25041158db51356) (w 0x90c19880f3021e 0x8fe0048981047e 0x2bbc4648db51b95 0x53461e423f847e)) (q (w 0x90e03682868483 0x36d44d5884d1331 0x264411f8545131a 0x19e4308403b8076) (w 0x112c4d5423f8856 0x247c00489811b6a 0x15141b540098076 0x9161f488388077)))) (q (q (q (w 0x2002147c3e90ffd 0xfa42f4429587d2 0xfa61f488028533 0xb1a225c6870901) (w 0x151412042c78a7a 0x976367825c8483 0x3672240c6cf1781 0x14f46c845e98a86)) (q (w 0x19e63158d748cdb 0x22923c8c0151a75 0x10c01c47ff8c56 0x10e1598b388073) (w 0x174a1d2c5a50749 0x18622e7c5cf08e2 0xe22e9c6150d6a 0x13141d2403986aa))) (q (q (w 0x185612c8aea874b 0x130c03a8d991885 0x2421d843d099a 0x20062f383ac8c33) (w 0x32b459948039ad2 0xcb416a836101ba 0x2d041a782850662 0xc5c5b687cb0ec6)) (q (w 0xcb2408c00904de 0x1d8c4088285056a 0x204613783170f96 0x32bc17087530509) (w 0x1d5a3a9cc2f04de 0xd3c0178cad01ba 0x222454183310bee 0xc5c3e187c115de))))))) (q (q (q (q (q (q (w 0x9bc12c85e701de 0x8c19848398012 0x3bc18b87631022 0x1bbc27f86a6909b) (w 0x12143418c990eae 0x17dc2fa8905004e 0xa14026884d111e 0x1de444e8839050e)) (q (w 0x181c67580ef0faa 0xc5c3a985e704de 0x24617862d04b2 0x1bc44ef86a68ddf) (w 0x1d4e0048485190a 0x1d4c37b84fd0d4d 0x17d434182b70dde 0x3bc426888f0bee))) (q (q (w 0xa14617862d19d6 0x9bc3038287009a 0xa5445f46f78bce 0x4fc1a287590ea7) (w 0x146c5368417082a 0x3bc53e8aa30a32 0x97c19848398012 0x24160048d48914b)) (q (w 0x17da48fc26f069d 0x29f46b3494197fa 0x366463649819506 0x14724c2c0090a26) (w 0x17da4c6c503025a 0x29c24c8c3311942 0xd2a4cac1651526 0x18124ccc36106c6)))) (q (q (q (w 0xb5c16a899d96ee 0x269e20a86029343 0x59a4d5cc2f1445 0x28d466949af8272) (w 0x1f6443585ae9367 0x2c9620a851c9527 0x1a841fb863f0be5 0x1b54282853a87ef)) (q (w 0x7dc10b81a69667 0x196c34541f783ea 0x2dde2b984649673 0xd3a5c2c0090eb2) (w 0x19ba5e0c13f063e 0x1dfc0894bfd85ba 0x982602c0090e96 0xbfc26f4c3d8566))) (q (q (w 0x47c69a4c438602 0x53408b817e988b 0x1b844c088c69913 0x19dc3944cab8272) (w 0x16a41dd8ade8cef 0x18d45d84adf828a 0x241a5d8c6d30c36 0x134c26c8a0513f2)) (q (w 0x136426a8a06995f 0x4c00e88ba9967 0x3012664c9110032 0x334e09c813f028e) (w 0x230269ac69d1aa1 0x23243b18d3b9112 0x4246a4c6e111a6 0x23042888b4e9abf))))) (q (q (q (q (w 0x234c46487631112 0x1ffa6b3c63d0dc2 0x1ffe344868f056e 0x71417982c906dd) (w 0x70e0f882df0386 0xd341a5804f0291 0x16402e85328593 0xdbe475872485bf)) (q (w 0x17d4242864115c5 0x2eca242c0090bee 0x1c7a475c6d7084a 0x146a5d9c6f30b3e) (w 0x1c826bac1330b42 0x20ac20f4d819b4e 0x41c6cec7591b23 0x4a40b48165009a))) (q (q (w 0x10042894db58012 0x20943ec874f020e 0xd4462e8053083e 0x29f46b08db503aa) (w 0x16845b68795159a 0x2f7446988c9118e 0x2409984fb0dc2 0xc0417e829c83ab)) (q (w 0x84c144831d0f5e 0x14c56880711b62 0x358446987cb0f2a 0x367400488c714fa) (w 0x358408380f70206 0x2427d88c714fa 0x167c2d28ae28803 0x2e0c4684d9d8012)))) (q (q (q (w 0xc6453b4b838dbe 0x36d623f85de94ef 0x2ef2448c0091121 0x246344bbd8012) (w 0x27d600489f498d3 0x2a3a5c0090e95 0x243a7400b8012 0x277e00489de8e9f)) (q (w 0x1d423acc0090eb1 0x243ab47518012 0x1f5600487d48eaf 0x1f423ebc0090fad) (w 0x243bc47d18012 0x1dee004877a8ef3 0x2b8a14ec0090539 0x243ef4ae38012))) (q (q (w 0x4be004812e8fbf 0x1322598c0091661 0x240f244c98012 0x143e004850e83cb) (w 0x352a65bc009196d 0x246904d4b8012 0x362e0048d8a9a43 0xcd26bfc0091afd)) (q (w 0x2419343358012 0x36660048d98864f 0x2b8a004c0091b5d 0x46c4f84daf8986) (w 0x1d5c3ea4dbd822a 0x19ac3a888aa9b7f 0x299c59d84a3082e 0x282c26a89169b83)))))) (q (q (q (q (q (w 0x372e6cc84649b8f 0x1c923b4c74b0ed1 0x134c3474dcd8b4a 0x375e09c89949ba3) (w 0x740098019113d 0x1d642324dd9944e 0x130c207843a9bb7 0xd3c35186049bbb)) (q (w 0x234c4638b6d160a 0x3786370826f1bbf 0x199c1dc8b2f1681 0x9641984b2f84ea) (w 0x7226f2c3171bc7 0x5f2165c2cd0596 0x14ca6f3c15305be 0x34b26f4cd230866))) (q (q (w 0xb745a04deb86aa 0x15cc6bf8ae31aba 0x37b61c2837f0b06 0x1c7c6f7c49d0d11) (w 0x22e44638aa30cc2 0x103c28c4df1919e 0x366414a4df38b4a 0x30126fac415082e)) (q (w 0x163c41e4df781ba 0xb5c3354df98b26 0x37f61fa8dda9bf7 0x255a5e7c267179d) (w 0x37626ffc11d0b0e 0x4e41a64e0183da 0x28d2702c3171c07 0x2d4430d4e0787f2)))) (q (q (q (w 0x323c5e78b809c13 0x29325e7c6370c6a 0x28d2705c9110622 0x383e1428e0d84b2) (w 0x3cc56d4e1184ce 0x2d04093827f02f6 0x384e0368317069a 0x184270ac2590515)) (q (w 0x18dc31a861300d2 0x385e1c5871080d3 0x386641e8827083d 0x5ec0c285291c11) (w 0x18dc1548635023e 0x2a84469452997c6 0x1e3c1444aa18dc2 0x3826137878f8dc2))) (q (q (w 0x61270dc2591365 0xcc2074c18301d2 0x96418b826f1642 0x38761378b409643) (w 0x2e3a70fc6af0a75 0x1bb45484b8f84de 0x234c5b68b8e9523 0x2bbc69d4e218dc2)) (q (w 0x388e10081689a77 0x205a712c10902cd 0x3a6074818302a6 0x59a713cc9309b9) (w 0x19145714e298f2a 0xcf46ff8bb69c57 0x9644e383550672 0xaa417c8aa1049e))))) (q (q (q (w 0x96419c89c6867b 0x1ae41378aa1049e 0x9bc6554e2d8d52 0x16346ff8da91957) (w 0x11b42398e2d0e52 0x271c19b82f908ee 0x356c12783d704b2 0x18f436d88c91112)) (q (w 0x1cbc528872d14aa 0x28d431c863507a2 0x38b61ed8733149a 0x1b4206854508b1) (w 0x7b41448607126a 0x271c7168cc304de 0x1a4412c84c1195e 0x222458288b91ab6))) (q (w 0x232446388cf0f96 0xab44d286db11a6 0x18f42fd86230bce 0x1ccc526872d14aa) (w 0x11b423987351bb2 0x28d43978a5108ee 0xe2d85f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262470492037476321796196261893),(4,51509734987504993403814789031726825476),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,65288930955623952536486021),(28,972885833555320965),(29,8523364151435908554902),(32,9002857885867424759941),(33,14021128846212858257453),(34,8560194582591139020881),(42,124824173590529663033212935),(52,1108014716520554631),(64,12101573059248096747537),(105,62870636581021727692275848),(112,1860056473280430142),(113,10404368998033204142103),(115,129660319644891343849947155),(116,581897108391316621175764877444),(117,102266997989525),(119,67),(120,968373436022988947),(148,1261025489930362899),(151,14647975838707079176217),(200,108312969494662),(201,1270082716897075218),(205,188570405322774),(209,7674638252319962153096),(212,981886983952621719),(223,13134644792563807830052),(225,38884421972781735581290032291088875668),(234,2454434036160999106878123219869721),(236,972895730300797023),(237,9076798003793396162710),(239,972895730300346391),(241,972861642219094152),(242,38085074311364760144543774),(246,99512312578073),(251,4503234731298638596562915014361230),(286,579412764688274403452406456473),(287,74357498236005668643004591),(288,1040449724912705683),(289,162736915136548),(290,222108194734179),(302,9187550532977523703905),(304,10773348927599370608644),(306,11544076420),(316,11363757366982027395108),(317,12819161239),(327,218259904036963),(330,224307217989731),(332,213861857525859),(334,1806001728584532012),(341,1098981675722277045),(352,128452353101016640017170444),(354,9002839869819446263940),(355,1013428127148531847),(356,767606847874518218509843103762),(357,1067448230181314708),(359,7564011834922329342097),(365,170427658133519),(367,999917878961578119),(369,130870278536229392593764366),(370,11879637126),(371,7047444454062500708488),(374,3800484190580187103254),(375,113260906135695),(391,1085496165540438178),(403,34714098371530974360876913147404806476809793323014),(410,51177427936563469212387987540404125700),(411,846777897163456660),(414,604185770131006045110192087078),(416,828761848849604741),(435,972895723387936791),(437,8523368657784919367830),(438,130870721258093759498174490),(439,38387564232372776082063408),(440,539803820480350808250998997125),(441,4503234731599910820776388678795406),(442,9076897086833086128283),(443,4686035998005518450719),(457,1053946228801650850),(458,1053946228331790493),(460,8633927506343123763357),(462,9335106447525364908189),(466,15237582624165011775561),(470,1603336999258325045),(474,14093884496543291498527),(480,77078245219249011094184093),(496,80273342496835),(500,216060880781411),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(507,13134590742770001485897),(512,34437892466009790169132733918916308126877706526736),(514,11953940561512800755716),(516,13423386756),(517,13691822212),(526,12027664488512367419398),(527,12027736546106405347334),(528,12027736550504854511622),(536,963883583378350214),(537,1035941177416278150),(540,111225344864142638381924361),(545,7969961827575153287318),(549,1639378441399312433),(562,15053020595190753755202),(564,923326993851793540),(567,932334193106534532),(570,986377388634980484),(572,119860593524899),(576,9187577554024458166456),(578,484580867991042345405566264820243863289892),(581,9187532518028922773705),(597,508966136420270097),(598,124825649582289029129879566),(603,9076770979996205965462),(604,1121528264651235502),(612,307042983687456031321362907180),(644,1126021967331434643),(647,1787965337627713540),(660,334876899808348619438458483441477404901509),(665,999917878962077846),(668,1013428127551529110),(688,202317723689008),(689,9076811512392851906713),(692,138546787033125),(717,12986944721041146249247),(743,1144037465621446814),(745,1071984270166769830),(749,1261048029985841174),(756,9187518998432538239112),(773,14020088513050473570349),(774,12950091770787864870978),(778,66527231909908),(780,6652892822605221065251857858207765),(806,13429788193594314162220),(807,13429788191944442740780),(809,138554573168812),(810,131957301805228),(811,138554371571884),(821,13503521126143398363182),(822,1013428127551529120),(823,13503584176538181550126),(827,77078245480481981489201327),(828,1837528577726857282),(829,131957436235919),(830,1144046262788145326),(851,1945622115810689074),(859,134702322122872),(867,9408965508355497582782),(868,113260906021007),(882,9187586561773535666329),(883,38388006967749042118574128),(884,9187586568371679461557),(887,13208332683066888069164),(891,886454532439467931273647128580),(892,14905536733288342437946),(893,117658213949526),(898,3514711),(933,1751936540138848260),(934,1008885487810846729),(935,1769950938648330244),(936,1787965337157812228),(937,124836643967869845626306610),(938,124824616366432827151122451),(939,1823994134176776196),(940,1842008532686258180),(941,1603340847750471748),(942,138548935098465),(943,1544804497485185046),(944,1148555905367113890),(945,3547445),(946,126033542186047456325828627),(947,2810165),(948,1193490186344906756),(954,3514641),(955,3547409),(956,1751958533056086060),(957,1769972931565568044),(958,128452426897000134244352014),(960,3252501),(961,3350805),(962,3252503),(964,3350807),(967,66523675017224),(968,75264118746180302954217619),(969,3514649),(970,3547417),(971,3186971),(972,3219739),(975,3318043),(976,3350811),(977,3547421),(978,2547833),(979,3547423),(984,3318049),(985,3350817),(987,3219749),(988,3252517),(989,3285285),(991,3350821),(994,1144046262788169902),(995,3481897),(997,3547433),(998,124826092160020613624643610),(999,126035017979635242799349786),(1000,1783483730447679532),(1001,14352044320389790793794),(1002,1819512527466643500),(1003,1842030525603495980),(1004,14499618272979467206722),(1005,14794766178158820032578),(1006,14942340130748496445506),(1007,33853833920188962826453008),(1008,210015244607582),(1010,3285297),(1011,3350833),(1013,3210102802481169088534),(1016,103915996545052),(1017,2548009),(1019,3137847),(1022,38388006967746292265304095),(1023,61147003104704680988997221355635703874),(1024,1603338098971279413),(1025,544992186539212853),(1027,3219773),(1031,3350845),(1032,8783169755489636316301895800225796),(1034,5030552625516973389041000359534712),(1035,129202415255684),(1036,8456732779),(1038,2150183033198643116711202311913476),(1039,3285317),(1040,3318085),(1043,3252551),(1044,3318087),(1048,314470925933311835585707646984),(1049,3481929),(1050,8302007728900270194847),(1051,131951865233505),(1052,68623971457937831449418396643638190084),(1053,1878068121400131634),(1054,14610298737421724516418),(1055,14757962780698666025018),(1056,15053110685878018850874),(1057,3318109),(1058,80273342496875),(1062,1072164276793168495641448710153),(1064,3514709),(1066,69827377684511),(1068,136349911851128),(1070,139654687866976),(1075,80273342496868),(1078,900800198816596040),(1081,16912253025),(1082,124826092371712337643085874),(1083,3514721),(1084,1134987379439861884),(1085,8191327264457543114887),(1086,1143994578694602878),(1087,1080944183911415920),(1088,963850593599782998),(1089,1035908187637710950),(1090,684627416702812184),(1092,3416421),(1093,3449189),(1094,3481957),(1096,2576175538829649066685521377902640),(1098,3449191),(1099,3481959),(1101,15053002578593220976646),(1103,1008886589873487968),(1105,3285357),(1106,11363649242107861958661),(1110,810728206269186100),(1116,3481969),(1117,657604719426961424),(1119,1860053722890649650),(1120,13135468948546837192724),(1121,1878056574514593845),(1122,1148538315999994054),(1125,3022969),(1126,9076838540037124833391),(1130,11544076425),(1131,1117012568181407864),(1132,563012082606768181),(1133,1396163717401821215),(1134,196266047094820),(1136,3416445),(1137,210560637878294),(1140,314474553079768619037713752093),(1141,8523409192380991725769),(1142,1396185709312122911),(1149,106397573627092320303743008),(1150,16108069005),(1151,66524480446484),(1153,169328817643540),(1154,247610980104290664207699984388),(1158,74357719596934553157574822),(1159,1720545490481061935),(1167,170431214927894),(1170,65289410679057909309161607),(1171,122407650373614628820762655),(1184,7261984150550986895125064903630916),(1187,572025880273731615),(1188,8855473082259450224692),(1189,109961632555080),(1200,8855504611857103298708),(1203,8302034751047589240992),(1204,711649014467035166),(1216,1860038328989302806),(1218,6896281737849373187761348664532998),(1219,572008835561537558),(1221,4464621031974131597329),(1222,1540278906014343187),(1224,30528992813381748808515604),(1226,3468379716618840883220),(1228,170428396429350),(1230,13209264933140576059430),(1232,13209264929288661360678),(1235,13208364209366475923529),(1237,13208904707843019284576),(1239,1261055726097432584),(1241,119860593524836),(1244,1337631218984419376),(1256,65289669010057028514816133),(1257,9150553421901131186296),(1259,6493974569610130817105),(1261,6936804533562768597140),(1262,66526292525078),(1263,32039596730626465721270276),(1264,8302034751047790223517),(1265,12101573072442572177416),(1267,132506923180048),(1268,9076766467046702309459),(1270,1878038432035807252),(1272,1116972980930379896),(1274,262474420603587145679784525828),(1275,9076798003793396162695),(1276,1053944579265675409),(1277,977365239832690760),(1331,12618036868861838114889),(1332,12618036870511105556559),(1333,2892057),(1334,1720444885033271358),(1335,1720444885033271327),(1336,188022797295638),(1337,1148546560659128482),(1338,1720444882952806462),(1339,1387141674538803225),(1340,169328817643545),(1341,1098977826827378841),(1342,3383639),(1343,26297162171447533184950280),(1344,13209264929290070573078),(1345,3383607),(1346,571986291881926681),(1347,1720444885033295903),(1348,170428463464495),(1349,421971238626495623837598853285389619216388),(1350,1071984270166614182),(1351,1261055726567235604),(1352,14093884498193834369086),(1353,2555846082366163931527589801771038),(1354,14094708658023879393302),(1355,1540282755446104086),(1356,170428463489046),(1357,1396163717401845791),(1358,9408839395470833500310),(1359,9408812373322977501337),(1360,66523675017252),(1361,3383679),(1362,689133764974657566),(1363,188022327394335),(1364,8523538463),(1365,138555176222816),(1366,16711123040),(1367,1134995625105686558),(1368,1053947327709200543),(1369,7969822189595405762696),(1370,1121515614495309896),(1371,977347096280104984),(1372,3137657),(1373,16711139452),(1374,9076843046387410083975),(1375,88520954478622),(1376,977365238222078024),(1377,1396149423549333526),(1378,208924121587772),(1379,8456732792),(1380,1544791303614152742),(1381,13135613059884743163924),(1382,3416405),(1383,7933005284632488460420),(1384,153933775577095),(1385,9371923354684687646792),(1386,8191327264457543041159),(1387,725166411693146140),(1388,139651399532613),(1389,169328347742228),(1390,1139548161054310509),(1391,1720563082667417631),(1392,1603340847750209572),(1393,262470492037476332793191841836),(1394,9002857885867424587923),(1395,195720251220036),(1396,2531449),(1397,66524010545172),(1398,88521222373392),(1399,3416373),(1400,2793781),(1401,3025572302003441532948),(1402,3726683700737352171540),(1403,138555109081185),(1404,138548666441752),(1405,810736453881167924),(1406,3449209),(1407,8560262142083645120710),(1408,66526292508692),(1409,8302007728899599098006),(1410,3383655),(1411,2941285),(1412,1720444882952871998),(1413,186921540542484),(1414,65287897924442826694877320),(1415,972877035851686024),(1416,188569599918102),(1417,3121529),(1418,65289410566464070132859025),(1419,8080520668986331078804),(1420,169328817643556),(1421,846777896760828064),(1422,846777896827879487),(1423,2531625),(1424,463926290513526804),(1425,65289410679057909577621637),(1426,12618036865013211799574),(1427,2271904730338006202848682145497134),(1428,1724930340168548422),(1429,3449161),(1430,29319919473868721810046984),(1431,572024229797994543),(1432,2150158270771006118223683948429316),(1433,9408839397120100843670),(1434,74357461301979076928020630),(1435,138554572505200),(1436,13577375657532561612848),(1437,12618144956902162448454),(1438,180875166253076),(1439,9224371956382669463709),(1440,170428463489062),(1441,1333121018596032550),(1442,136899399221272),(1443,186923621056532),(1444,1540300898059345990),(1445,1855551773537509429),(1446,85772108308504),(1447,1603340847750348853),(1448,11678310534),(1449,13356089511),(1450,188022797295686),(1451,170437120409622),(1452,3514697),(1453,2695465),(1454,12987016787982039646225),(1455,98966515687445),(1456,963839047318216790),(1457,117653515968549),(1458,67102393593621030745907350),(1459,1261025489527685137),(1460,1477220814650114073),(1461,109963242938420),(1462,3547447),(1463,98966516277300),(1464,6936818032816711508108),(1465,169328347742233),(1466,12101573072442572193860),(1467,15053106172379766816834),(1468,114861087508179586625601596),(1469,1477236208484032582),(1470,9261364506677514371220),(1471,170427859386390),(1472,1333105625097617433),(1473,544979540276461636),(1474,309517049233599241753372704772),(1475,1878038431565905940),(1476,1387137825643986969),(1477,900799097895395409),(1478,6936696433976766767237),(1479,1396172513494687769),(1480,1080950780511256639),(1481,1720444882952634419),(1482,1720444884831576111),(1483,2793753),(1484,1396185706023608345),(1485,1540278906014556182),(1486,10330415389651463372805),(1487,1333121018595950600),(1488,6936696435076882399379),(1489,62870636653085369849487502),(1490,10920927395334150471705),(1491,14093884496544566927454),(1492,39881383643390443131807643919503704200),(1493,38388006967750141026107440),(1494,1616862093402554430),(1495,6936754982421794029713),(1496,631419243840446821342454792354),(1497,1720444884026613847),(1498,1013413280788676748),(1499,103915996954748),(1500,14020097521898996146236),(1501,828761847171096613),(1502,314470321470415540720478142508),(1503,886468435086361993005006110758),(1504,170430141087763),(1505,6936718953624775065733),(1506,38388006967746293204910118),(1507,65288783413198209519108231),(1508,1720444885033213983),(1509,196819494387782),(1510,14020088513050473963580),(1511,6653363284858613760567275724079129),(1512,9372081014208897974367),(1513,7969822190145161576581),(1514,6936804533563037032601),(1515,1612358493171146853),(1516,108211478892374323542409238),(1517,66526292500502),(1518,66526762426390),(1519,75564874335441879278280861),(1520,572025880273731646),(1521,846777897163235461),(1522,846777897162416149),(1523,6936818032816711508116),(1524,9371954918370355814558),(1525,1022420481855627428),(1526,12101573059248096681992),(1527,8781690634858913120422),(1528,8302021240249378193558),(1529,1477224663142137873),(1530,1396149972701011993),(1531,62871559003799854343397511),(1532,1612349146651205670),(1533,1612345298226036774),(1534,13503584176538181550119),(1535,945862663574979009844809146462),(1536,1080947483116707864),(1537,1135039057157390385),(1538,163423802254450952530827460612),(1539,6494006103054195196039),(1540,1080973871395962929),(1541,1720444885033402430),(1542,138551887888453),(1543,14093884498192089202719),(1544,1351821),(1545,108211847827261846859669536),(1546,1720444884026376251),(1547,1720444883154198590),(1548,123314603042287727034376258),(1549,1396143374825938969),(1550,1603406268692201508),(1551,123314603042287726430273565),(1552,14314948152665208881180),(1553,626470202364370308068252221585),(1554,13577312605488041033805),(1555,11879620740),(1556,9261373529272213880982),(1557,1720444882952527919),(1558,16912711777),(1559,196819964190821),(1560,911200342696601526146586771504),(1561,544996034964373542),(1562,12027664488512367419431),(1563,8456732784),(1564,14094708658023879139353),(1565,539798683504857145659517714572),(1566,10773348927599706152964),(1567,631423777755100336306609701014),(1568,10469802081),(1569,101553310987325458780397613),(1570,65288783476248604302254213),(1571,1116994974048518160),(1572,136349911810145),(1573,1139531116677685405),(1574,64987548235618360952504452),(1575,196819494412358),(1576,7932901679850289528979),(1577,968373436358566035),(1578,1720444884026662943),(1579,1396172512689307655),(1580,139648446742625),(1581,170428463235091),(1582,170428463259667),(1583,65288783476248604570755222),(1584,2941049),(1585,9150589481488032718968),(1586,63478101351935288035819502192730816592),(1587,579421832775745762476176982148),(1588,63473212944555885685108083182302249004),(1589,1603336999258398788),(1590,1837526928593633346),(1591,1477236208484032537),(1592,170430141186055),(1593,62871559003799854209179781),(1594,13208440776058035019846),(1595,15053047628335000698926),(1596,139098690928668),(1597,2302073),(1598,16979574884),(1599,4746623650774252489188737853563013),(1600,1121499673456427141),(1601,53199119357155448965939336),(1602,307042983687519092713074475052),(1603,202317723689040),(1604,65289927187903518518485139),(1605,8781695141208057897161),(1606,9408924972110828986569),(1607,1477224663142154265),(1608,1603340847749963781),(1609,12433582936723997425730),(1610,170432825614374),(1611,8523395679932775022793),(1612,13429788193594314162225),(1613,1396143375564062729),(1614,13134644785964523036708),(1615,115465402853049207104331808),(1616,2924853),(1617,195720251220004),(1618,1612345296145506342),(1619,170427591024662),(1620,1396143375564267558),(1621,544992186069606425),(1622,1612345298024325127),(1623,60453153966753080759033937),(1624,153933775577093),(1625,1080973868241920017),(1626,14020088513049668231213),(1627,421967749342159459622477478531062644752388),(1628,12064648055249806393410),(1629,13134644785964523167780),(1630,544953148775776264),(1631,15237560100670256332850),(1632,9298163434072474353694),(1633,981902380337037398),(1634,170437120507942),(1635,1603340847884836932),(1636,981897982155816976),(1637,980480551227314684194674253890),(1638,195719848370212),(1639,67405584369311056089612424),(1640,1333086381831946245),(1641,26296571781038489540403204),(1642,1333121018260299781),(1643,534855084371945943980223701127),(1644,2150187984959095415146879673450502),(1645,66523675000840),(1646,117656066588758),(1647,9408947493957323702462),(1648,75564874335441879278280851),(1649,626471413061316052251382661277),(1650,1477236208014245896),(1651,463926291520061448),(1652,162734633418760),(1653,196819494412367),(1654,72846304000439192561197192),(1655,9372080983420290474079),(1656,2941239),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,7464832944337904382840132078010414),(1660,13577366650332836921392),(1661,138554572144737),(1662,1098981675520925859),(1663,16913358945),(1664,138553900974177),(1665,828761848245624980),(1666,16711139425),(1667,14462706768234515324934),(1668,9076798001593969074199),(1669,1098979476296196124),(1670,1265564827913945120),(1671,1080983771162443888),(1672,8523395679932774949014),(1673,8560262138234951237764),(1674,9076843046387410583686),(1675,1878068121400131637),(1676,8302007711854148894868),(1677,139654889193569),(1678,7969916788280344584325),(1679,8620910554218655667772404028711010),(1680,7748194942241286634894017040097324),(1681,69823657410009289765077124),(1682,1720444885033402462),(1683,3448953),(1684,4464621025928227135520),(1685,1724945734069534770),(1686,65289410679069454651039877),(1687,1035941177416278153),(1688,74357719596934552016199815),(1689,7748489604918071411913246125047870),(1690,14093884491595489370191),(1691,13577312604388260708369),(1692,63778253305456582278062212),(1693,1878060425019826196),(1694,65288783381672462371586183),(1695,13208377720165357969481),(1696,14093884491596093440062),(1697,65289927187891973176565895),(1698,188022797295647),(1699,7969822190145161560199),(1700,544994935318159380),(1701,4605276765716465124106420426129301742576713772),(1702,1720444882952634427),(1703,6493974569610265034833),(1704,14093884496544566853711),(1705,1544795152240623686),(1706,579413369298803205950013694097),(1707,1855527031841275912),(1708,13135613063734913171476),(1709,1603340847884836900),(1710,572025880273862718),(1711,544994935318159385),(1712,1540278906820018201),(1713,76473560916982665657426068),(1714,1261055727976579097),(1715,563016481458921525),(1716,2924665),(1717,1144046262788145329),(1718,589329584920792348176835461254),(1719,15053020597939532824642),(1720,3088695),(1721,7969822189595405762708),(1722,12617982821817683009561),(1723,8781695141208057897126),(1724,10330613559580208341014),(1725,9187325324955051303060),(1726,9408924972660920205478),(1727,314468809833471633322033012780),(1728,14093884495994609451030),(1729,12987016787982039638033),(1730,12987016787982039588881),(1731,4612231016111485501508),(1732,3407993),(1733,37480796062654067147898908),(1734,1121499673456427156),(1735,544994935318528068),(1736,15053002574194771812358),(1737,1396185707030241305),(1738,1697897196391268360),(1739,8523368657784919343254),(1740,1842008535035191302),(1741,9187451412548800397460),(1742,2576128491667288936085707345477676),(1743,9076798002144061571207),(1744,74357129229057803179778183),(1745,3210102804131778953241),(1746,66524614639638),(1747,67628085788694),(1748,981897982155882520),(1749,12986944728737794744337),(1750,5030592243527534587363922174705809),(1751,17614238560735380151456110419145769004),(1752,1697904893777821703),(1753,12027736547755672788998),(1754,1585320401457225760),(1755,544953148775776276),(1756,1540340480276619286),(1757,1603336999258365988),(1758,9150292209824074612856),(1759,262463237744553761983627837444),(1760,31241013747733101957821688735509081228391831715844),(1761,1261025489527668753),(1762,66523809234966),(1763,9298059812248247607377),(1764,9261373532570816012438),(1765,262470492037476332792856092678),(1766,14093884489945752133694),(1767,1878068121400172594),(1768,13577312605487772540976),(1769,14093884498193632993367),(1770,207260492267528),(1771,423386195876323348),(1772,1008926177124515936),(1773,262470492037476332790507159556),(1774,12101501009351378804804),(1775,1697917539570728982),(1776,66527836299286),(1777,1387164214124494868),(1778,169331569106964),(1779,67103352950413652806238343),(1780,4503229787095005882048728666259588),(1781,7969898762884168753285),(1782,6287861451685392770460917581717557),(1783,13577312605488510918735),(1784,13909417055807471452239),(1785,12618144951404268740681),(1786,247617931981173787687251255317),(1787,163423802254450953630540414980),(1788,119687567288493311217205314),(1789,13503521126143398363185),(1790,2150158270770895451292580360273924),(1791,1058445428503257213),(1792,67707889606689056719814681),(1793,1396163717401821209),(1794,1396163717401845785),(1795,15771181125),(1796,66527366086664),(1797,129204495450128),(1798,15771017253),(1799,1333194685875093542),(1800,1333194693525545008),(1801,767615918434168576066204377097),(1802,1333121018596032520),(1803,7708098065275896476365487658598428),(1804,2150187984958800258232302042628102),(1805,981897982155071525),(1806,170431215026229),(1807,9076901588234025877654),(1808,544992183921664025),(1809,10330316306611169271816),(1810,1261037034399776776),(1811,2150173129678439523142843855552528),(1812,1950072384023330824),(1813,20771479616327491572077834781940203566),(1814,140203504574567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25dc13783bb06a1 0xa22717c12702a2 0x38ce0368e3184de 0x8ac71ac57d12ad) (w 0xbe471981831c6f 0x234c5b68e2f0f96 0x38be7168a590db6 0x38c4526808313cd)) (q (w 0x38bc2a28a0517ae 0x234c46387cb160a 0x296451a82f90db6 0x335440849e79c5a) (w 0x271c3e58b0504b2 0x1b740f688d3118e 0x18a417c89e71b52 0x11dc66185e713ca))) (q (q (w 0x204651a846d08e6 0x188c22c840d18e9 0x281418884ef149a 0x1b403f80851222) (w 0x38b452c8a350bf6 0x214502853d18c2 0x2c844e344598db2 0x61407480f3023e)) (q (w 0x116449a85410472 0x382451a82f900da 0x330c17c8811144e 0x2046236847308ee) (w 0x116617c84591c11 0x31d4347840d0089 0xc4452686230cb6 0x1fc0428911140a)))) (q (q (q (w 0x22e41f9828b00da 0x96440187cb160a 0x271c46988c7119e 0x11646ec81ed0dba) (w 0x38b452c85fb05f2 0x11b423984771986 0x2a82022ca350db2 0xd544e3826f04b2)) (q (w 0xbe44088045126a 0xafc3774045946a 0xc5c70e832d0766 0x1f045828a8315de) (w 0x9643e188890bea 0x23742fa44598bce 0x29345e28a549007 0xbe413787430e72))) (q (q (w 0x20467168a59146a 0x373a022c04514a2 0x1f4437a88dd863a 0x181c333841b0ea2) (w 0x2db45828bc117f2 0x2324463825b04aa 0x9bc3708aa111a6 0xbe42f389e50c52)) (q (w 0x1147168a59146a 0xa12022c81114a2 0x204612c826f08b2 0x2f3a4f3c72d14a9) (w 0x22f445b87cb1656 0x1d146ec8caf0d22 0xbe439c8a550c7a 0x293436782ad134a))))) (q (q (q (q (w 0x11b423b89b30c3a 0x28140228a4108e6 0xa2c58f832c8c3b 0xb9245bc259062e) (w 0x18d430e861300d2 0x11452086cf0c6e 0x9743a28a2685cb 0x18dc31a82e50c42)) (q (w 0x2772172c0451482 0x1fc144461d8272 0x2f3e3ac8d909643 0x269465784d51c15) (w 0x2f72657ca05055a 0x15ec7134d918272 0x373e4f286290ae6 0x1a443458e09893e))) (q (q (w 0x382e52a863d0b06 0x18e43894e2d8d9a 0x11fc7044e2f8c66 0x38b47178e0a9c13) (w 0x11cc23684771366 0x271c37188cf1172 0x26cc21a82591c17 0x38b6239846d08ee)) (q (w 0x10d47168b731c15 0x1d8c52683d705f2 0xb9452886e311a6 0x11b423984771b52) (w 0xaa415183130182 0xb9434b86270d2e 0x11b423984771b52 0xce470d89c69c17)))) (q (q (q (w 0x93c3098a8d0d52 0x214144828b04ce 0xbe437188d30f96 0xf6c1eb86370c6a) (w 0x11dc6d482e514a2 0x114520846d08e6 0x103430e4e1b9c16 0x28146458a170ba6)) (q (w 0x18d431b8e0b1c36 0xb9452880451482 0x11b423984771b52 0x2a8412c89c68c3b) (w 0xbe44d982650672 0x36a41728a510546 0xf5c236847308ee 0x1ae4354826707b6))) (q (q (w 0x18741548b51001a 0x1a60348b5085cb 0x382c154861d05ca 0x3582172c0451482) (w 0x376230ec34f0d4a 0x1a4212ec74504ba 0x29546ec863d195e 0x11b417c87390e8a)) (q (w 0x29526d4c47708e6 0x3764705c57b0e72 0x11b43708a510e8a 0x385270dc47708e6) (w 0x187c50289b30106 0x38b623b847308da 0x20c719ce0d0515 0x11dc1888cc905f2)))))) (q (q (q (q (q (w 0x147a71cc46d08e6 0x384c6ec83490b2a 0x11cc23683db0e8e 0x1d8c5b682e508ee) (w 0x285c4638a7d11a6 0x1f2c71c8a051916 0x290431a863711a6 0x26cc19e840d008a)) (q (w 0x296456f89770442 0x2a342e986a90da6 0x231c5518a7d0c26 0x38e45028c8b142e) (w 0xb9412e8a511c66 0x11b423984770c6e 0x386c46987cb0c6a 0x384417c80451482))) (q (q (w 0x386c46987cb05f2 0x384c1a489dc9917 0x1b5c50b85d3081a 0xf6c31a86370c26) (w 0x2a3435489b3067a 0x8d47198e110c26 0x9745288c8b0626 0xaa431a82a305f2)) (q (w 0x18dc23b847308da 0x2db417280451482 0x386c46987630f96 0x1dac07e874e84bb) (w 0x38b4664433d810e 0x11cc23682f90622 0x27760228a4108ee 0x383a645ce0d0659)))) (q (q (q (w 0x189a664c8d30f96 0x1f2c12e89dd086a 0x8c19e8e1b11a6 0x56c4f2827f15b6) (w 0x332413680c10ec6 0x277415482a30626 0x386c12e88d30f96 0x7c2060c2f905ca)) (q (w 0x25dc3b2858d030e 0x2b7c09f85030a36 0xbe40608e328627 0x30670d88d30f96) (w 0x11b43108da91365 0x114520847708e6 0x30470d88cf1172 0x234c3e589dd149a))) (q (q (w 0x1732060c25d1c36 0x296436987290e6a 0x18d431c81cb15be 0x97628a847708e6) (w 0x1b4c034c0690c25 0xcf631b82a90c6a 0x18d431b82a900d1 0x205a034c0451482)) (q (w 0x7da2e6c117023e 0x19e00a806700c6 0x277608b814b02fd 0x10c42a58deb102e) (w 0x11dc23982ad00ce 0x7da664c22106aa 0x2d4400a806500c2 0xf4423b82ad0552))))) (q (q (q (q (w 0x2d246ec406185ca 0x1842e9840d1992 0x11dc12e89770a2a 0x2a8c31a846d08e6) (w 0x3044e3833d14b2 0xb9470d88c714fa 0x1861e880451482 0xcf669689dd07d9)) (q (w 0xcf42a585cb00c1 0x35b436986d7142e 0x11cc4d286350c26 0x114520863708ee) (w 0x18617283550442 0x2904030860f00d1 0x45c0d34061808a 0x2ec066817b023a))) (q (q (w 0xab415481f103ea 0x8841e8847708e6 0xfb2034c2e506aa 0x1a42928bd31912) (w 0xd5411089a502a2 0x112419e406985ca 0xd5403080690862 0xb941108473134a)) (q (w 0x18406089c680c3 0x29f4551825c80c3 0xf4450b8e1b118e 0x1844bb80451482) (w 0xfb41eb852880c3 0x26942a082391912 0x11452080610dae 0xb9406089c706aa)))) (q (q (q (w 0x32bc703843a80d3 0x2d642068069144e 0x10945028e1b11a2 0x1860228a4100c2) (w 0x2a9c2c6806712ed 0x386c4638a7d16aa 0xb941e88477055a 0x1842178a17081a)) (q (w 0x2d42030c0451482 0x161c5db406980ca 0x161c3898a54819b 0x1ae453d8957019a) (w 0x18cc15486390d52 0x29543668712834f 0x161c12ec6330c72 0x3044e3811d12ae))) (q (q (w 0x4744ab80cd05ca 0xb9406089c70552 0x5ec1ea8336867b 0x16c142824f067a) (w 0x186c1338b5100ca 0x234c1aa87cb034e 0x18d40608e1b138e 0xb9417c86370552)) (q (w 0x11603080451482 0xfb2030c065178d 0x8a40be811b022a 0x2a8c5c9834a8183) (w 0xb9646988c716da 0xcf65fd851706a1 0xf5615c82bf0be9 0xf5e20e87591055))))))) (q (q (q (q (q (q (w 0x2efa224c3f91001 0x1da40434525882a 0x106c0a38bd88a53 0x1da608a88168c1f) (w 0x2db45828ca50695 0x9bc19e8caa93bb 0x231c58288d316da 0x29ee0a88532867b)) (q (w 0x1492553c0850515 0x2b8a292ca7d160a 0x2c1c3774b498cbe 0xe141bf82591ab6) (w 0x1c42583c63d11b2 0x382c5134b558dda 0x14542a94b938e8a 0x205c04480e8977f))) (q (q (w 0x3a611a8c89188a 0x22546ad827d0c09 0x1b9c47788f11112 0x2f1e1d089568dcf) (w 0x239c582888b1a3d 0x222e2f388df11ca 0x2b8a473c58112ad 0x18fc5714bd986c2)) (q (w 0x2c145eb4ca58c82 0x1d7c54b88e29957 0x2ca65948ba68ebf 0x88c0a88bd31a45) (w 0x1a8444a89a68447 0x196c5d38b2911e2 0x2240c149a7882a 0x33262bd8a26995f)))) (q (q (q (w 0x10ca68fc2590659 0x9640df406380c6 0x143c3e841bf8bce 0x36a609581649adb) (w 0x1cf452a87471991 0x2b440b4cc9949a 0xe844734e0b81b6 0x383e18c832c91cf)) (q (w 0x38462cc86650e3d 0xa1a70dc7791139 0x324c26f4e2d8c02 0x35c705875889bf) (w 0x2794036807900e2 0x4241994c93808a 0x3dc0b34e0b84b2 0x17da71cc12d1c67))) (q (q (w 0x2fea71dc25b0806 0x1d42138c2710836 0x2e2441e816501ca 0x18a4658856d0212) (w 0x234c3b1879513ca 0x133424184409c7b 0x38fe2878164899b 0x84a41ac53d1069)) (q (w 0x9541458a6f00fe 0x15cc2328ae30f66 0xd8449a89e50c52 0x231c55187cb17c2) (w 0x1bb45e681b71be2 0x1a4423f868b0cc6 0x295431e88cf1172 0x238451388d30e7e))))) (q (q (q (q (w 0x294466486e31192 0x1fc7044e419726 0x9b43ac4e09810a 0x14f450b8e391c87) (w 0x155271cc9e5140a 0x38e421a86271aee 0x1194704828904ce 0x39042c6855b0bc6)) (q (w 0x1a2c34884c108fe 0x18dc314863519aa 0x1f2c3ca867f13ca 0x37c40fc88cf1172) (w 0x1cfc52a86ed0c7a 0x332451386e311a6 0x35de5c98a51126a 0x1f543d88a6f0425))) (q (q (w 0x2a8c3148be106c2 0x23845e681b7118e 0x232439f8a550dda 0x2e4c5288a270dc6) (w 0x35dc18082fd060a 0x14f42f14e099992 0x281460784ef142e 0x11943d98c6f0426)) (q (w 0x7e451389e50c52 0x1a2438e85831222 0x23445ac88c71546 0x6dc6f888cf1172) (w 0x156c2c68305179a 0x295437688e10c7a 0x289c37188c90e7e 0x2e4c52889351992)))) (q (q (q (w 0x2b8c1b08d5c836f 0x156c0db847f0d0a 0x35dc17e83011c12 0x37c45e689e50c52) (w 0x295437688e10c7a 0x289c37188c90e7e 0x6de5c98a511992 0x2ce45fc827d1ab5)) (q (w 0x6dc5208c0f8cb6 0x231c58288890c7a 0x1cfc52a88cf1172 0x332451386e31192) (w 0x35fa0dbcb9314a2 0x35de4f286290ae6 0x373a704ccc90cc2 0xae4145808500fe))) (q (q (w 0x2794314857315c6 0x6dc51a4dcf88fe 0x15cc2c18bd8836f 0x1c7c33086830e22) (w 0x29444f2862917c2 0x10725ecc6ed1726 0x38245f04e39810a 0x1cfc52a86ed0e3e)) (q (w 0x294437188c71546 0x1cfc52a86451726 0xd846e74e099992 0x332449a87110d22) (w 0x39043218e089c83 0x2f8438f86630cc2 0x231c55188e10f96 0x295437688cf1172)))))) (q (q (q (q (q (w 0x1b8c46988c90e7e 0x38266648b9314a2 0x4bc43588dd0b59 0x20f43ec8ae3048a) (w 0x2794314855b0fba 0x289c39f8a550dda 0x18a42ad8ae291bb 0x13ec2d64e4193ca)) (q (w 0x914097886b117e 0x156c3ee883d0fb2 0x27943148e4106c6 0x198c46e4e418dda) (w 0x1a3c31e86450cb6 0x233c45c87950d22 0x234c464873f14aa 0x294449a8cc90dc6))) (q (q (w 0x23765138e091726 0x1a046ae86451aed 0x3324513873f14aa 0x16b2722cb9314a2) (w 0x4bc43583631c06 0x1c7441e87d91b9e 0x1c44345855b0cc6 0x279431488dd1c8a)) (q (w 0x22e447087cb16da 0x1cfc52a86ed119e 0x1b8c46987951192 0x2e4c52889351992) (w 0x1a3a46eca271c12 0x380e24e8dcf8cc2 0x3824701858311b9 0x1cfc52a88cf1172)))) (q (q (q (w 0x2e4c5288a270dc6 0x28d246ec1b71992 0x332439f8a550c7a 0x31bc2008a8e9c07) (w 0x35742d68e410d0a 0x35dc097886b1522 0x156c2c1883d0fb2 0x2f647018df10e22)) (q (w 0x23843ca89e50c52 0x23445ac88c71546 0x232439f8a550dda 0x2e4c52886e311a6) (w 0xc1418082fd126a 0x1102200ca271992 0x13bc2f14a8f810a 0x6dc20088dc97b3))) (q (q (w 0x1b3453b89c6836f 0x198c2b6871315c6 0x279431986290c72 0x332431f8641126a) (w 0x17762ee868e8803 0x1d8c2ee86610801 0x1b8c46788b911a6 0xe9c5c98a511992)) (q (w 0x28d449a820912ae 0x324c16c82888803 0x1bd4639897715c6 0x1c7c392822f025e) (w 0x30644888957107a 0x281426084c70d02 0x34a42ef8b5d0afa 0x1e5402289e50c52))))) (q (q (q (q (w 0x231c55188d30f96 0x1b8c46888770ada 0x19045c98a51126a 0x271a46eccc90c7e) (w 0x23742ca81ed1c16 0x24d437188d30ec6 0x100451a8b9314a2 0x362c634440194aa)) (q (w 0x279431485dd0cc6 0x233c45c88c71546 0x2e4c5288cc90dc6 0x24d41048401057e) (w 0x1c471e44018bb2 0x271c084825902d6 0x23742cc859503da 0x234c3ca863f0802))) (q (q (w 0x294466489350dc6 0xd72200ca351726 0xebc1ef87130d9a 0x18cc314863918d2) (w 0x231c551804513ca 0x2e4c5288cc90dc6 0x8244ab83a703f2 0x29da2eec935036e)) (q (w 0x7b460a89c706c2 0x16442cc859515c6 0x177a46ec9e50c52 0x1b8c46888770bba) (w 0x17765c98a51036e 0x234c3b1863f11b9 0x24d437188c71546 0x23765c98a511992)))) (q (q (q (w 0x29de3e8826d0ea1 0x166446e84870ffd 0x1a0c34385dd0b22 0x279420082fd0602) (w 0x6dc37188cf1172 0x29545c98a511992 0x271c3668e2e8803 0xe9c5c98a511abe)) (q (w 0x28d452a820912ae 0x324c28781688bbb 0x4bc4bb821918e6 0x15f460c883d12ae) (w 0x18a42ee856d1962 0x234c3ca804513ca 0x1344260868b0cc2 0x136448884d3140a))) (q (q (w 0x1b8c46788b90d22 0x33245c98a51126a 0x7b46af89c68d07 0x1bcc37a8ae291bb) (w 0x134426386850e3e 0x177a634c9e50c52 0x231c5518c690bba 0x24d437188d110ee)) (q (w 0xc0417e8b9314a2 0x29422eeccc90d06 0x165451a8b9311ba 0x6dc20089350bba) (w 0x29620dbc1b70af6 0x100651381b70e6a 0x33fc0db872d14b1 0x4dc3ac41b78802)))))))) (q (q (q (q (q (q (q (w 0xdfc3884401825a 0x198c3e845dd8de2 0x237615a8ae28d07 0x1a2249ac6ed174d) (w 0x324e3478c69856e 0x1872664c4170ea1 0x187609c804d0096 0x22e4321847f0d11)) (q (w 0x1cfc52a4d5f919e 0x51c01287509aef 0xd445e082850512 0x22a43358dfb05ba) (w 0x2794314883d0fb2 0x35426c5c7cb16da 0x190c3228d7f1b3a 0x293438889570aee))) (q (q (w 0xf7c3a3837b0742 0x18a41d783b30772 0x8e4376804513ca 0x186a6a8c1b706aa) (w 0x5fc2a58431034e 0xaa431a85cd16a2 0xd5411c863708e6 0x1746984431836e)) (q (w 0x18d46ff81a702f6 0x6dc1aa82390c6e 0x2d466ff81b6834f 0x69e28a81a70861) (w 0x51c09f83fb0eb1 0x290420a8b25087a 0x13ec2c18465034e 0x5ec2a5806d140a)))) (q (q (q (w 0x8e44f2862902fe 0x69e5a881b706aa 0x18a42428bbb1799 0x1d1c526443193ca) (w 0xc7416e8a350862 0x49c1a683510d46 0x129c2cf8b51034e 0x1bb46a88be10e42)) (q (w 0x29f444488d316da 0x6dc1aa88d116b2 0x232447088c71546 0x35dc5c98a510dba) (w 0x16e45378976834f 0xb7c40b44318b1a 0x2d460db818317a6 0x37ac3a384f50bc5))) (q (q (w 0x10c45a88153102e 0x285c2a080e91912 0x2a8c11c8355034e 0x11b46bb86dd118e) (w 0x2e4c52881b708e6 0x234c3b18c8a81d3 0x29440d3c3170dba 0x2eee4e38b519726)) (q (w 0x37cc6f64c8b81d2 0x18a42a58a0509f6 0x234c5b681b713ca 0x294436e88c714fa) (w 0x34c607489c71726 0x1b43ea890f0515 0x3f4088817d0eae 0x279431480f30656))))) (q (q (q (q (w 0x234c3e58b6d036e 0x294436e88c71546 0x4fc5ee4d519726 0xc46f68a8b0b4a) (w 0x27943148adb1602 0xe14469876316da 0x1b7427d8db106fe 0x2c0618b8b9314a2)) (q (w 0x1f541a682d9069d 0x4446a88757024e 0x13ec6d88b0101fa 0x234c5b689e50c52) (w 0xc5c5c98a510dba 0x322c698837f070a 0x1cfc52a81b70472 0x25da580c0e9138e))) (q (q (w 0x49c0a8834d0776 0x23c6f44c8b836e 0x1d1c0be844709ea 0x23fc07985e31bce) (w 0x2944239846d134a 0x150429982391726 0x9b4121446d836e 0x3cc1958d5102fa)) (q (w 0x1b7446987cb036e 0x383456d8b9314a2 0x322c0db85410ec6 0x1b744698b6d062e) (w 0x2e4c52880e9138e 0x322c236838506fe 0xc5c5808a170862 0x234c4638b6d1546)))) (q (q (q (w 0x8e439f8a550dba 0x289c0db80e9138e 0x289a074cb9314a2 0x3a60748a590e6a) (w 0xebc1e38a9b12ed 0x17545c987488487 0xe8c389443181d2 0x18e433f84310d9a)) (q (w 0x239c58e44318c66 0x2e4c528804517c2 0x11b60db835501d2 0x11b427ac73d14a9) (w 0x293456f89770442 0x29f42ca81b70862 0x296437188c71546 0x10c65c98a5101d2))) (q (q (w 0x1812236c3f91185 0x196c5d38a278d36 0xc4c12b80089537 0x20141c781b315d6) (w 0x29444f286290ef2 0xecc1d783171726 0xd245ee41b38772 0x29441288301050a)) (q (w 0x307c1c743139726 0x1de40d988050bbe 0x1d2438383130fae 0x16542ea89e50c52) (w 0x234c3e58b6d1192 0x21dc4638aa314fa 0x294407486e311a2 0xecc21889c71726)))))) (q (q (q (q (q (w 0x6ce33f8a590772 0x9b428180211b7d 0xd3c28d88170626 0x6cc093814b029e) (w 0x2db42ca89e50c52 0x231c53e88d30f96 0x2e4c52880e90dc6 0x271c18b81b70442)) (q (w 0x29641dc83b30862 0x1b2403385d28367 0x187c34c84f10176 0x11cc15682a90c6a) (w 0x6dc022863308ee 0x2c143778a3480cf 0x2e4c52886e3118e 0x7d4093851e8627))) (q (q (w 0x290433580670946 0x11cc2ea85cb0626 0x29f42ca851508ee 0x1b8c4638aa31ba6) (w 0x22c45c98a5101d2 0x1cf452a83850fae 0x6dc11081b3149a 0x10c44e38b51075e)) (q (w 0x29641d983b90c52 0x83c041843e80cf 0x348433585df081e 0x16540db815b0c52) (w 0x9bc292431381d2 0x22c40338a050626 0xe143ea87d70f62 0x29543768dd30b02)))) (q (q (q (w 0x2d440d98a4d0e7a 0x165431483b30772 0x21dc5ac88c71546 0x3a452c86e311a2) (w 0x10c44e38b9314a2 0x96424240678396 0x18a430f8a4d146a 0x6d44ab41b393ca)) (q (w 0x1c4c1bd83a711fe 0x165431986391a52 0xc4e5c98a5101d2 0x370412b8ccd1469) (w 0x6cc50283131b16 0x128c2e9861b0d52 0x1bd4520813f081a 0x99c1348b3b0d36))) (q (q (w 0x1c8c70e834d14aa 0x2d0453a8725182e 0x18d418b806717c2 0x2db42ca89e50c6e) (w 0x29f4464888911a6 0x296437188c71546 0x294421889c701d2 0x23b44bb40679726)) (q (w 0x1b8c4698b6d00ce 0x271c5c98a5114b2 0x36e45d840678862 0x269415182670692) (w 0xf7a0d9c637055a 0x1141e3822111ce 0x19c4f381b706aa 0x2902189c0e9138e))))) (q (q (q (q (w 0xd340d9c26f0366 0x165c0a28981152e 0x29f44698b6d01d2 0xc4c4bb4431918e) (w 0x294403386db0862 0x51c3a843139726 0x165e5e089810a4b 0x1a3c319c4d90a51)) (q (w 0x6dc0ad89e51ba2 0x236451a46c981d2 0x95c36448e78626 0xb840a38289050a) (w 0x7945e0898105fa 0x2db438a86290366 0x231c53e88d30f96 0x1b8421888cf1172))) (q (q (w 0x19c5c98a510626 0xc1403b828a8367 0x1eac3ab820f04ae 0x4fc134877b0faa) (w 0x6cc1a6834b028e 0x239c1bf8385070e 0x6dc0ad89e50c52 0x234c3e58b6d062e)) (q (w 0x294418986e10862 0xc9a03bc0671726 0x176403b432783ca 0x2a243eb407781d2) (w 0x11941bf83850366 0x36d4473856f098e 0xc5c4f286290bbe 0x234443b88d316da)))) (q (q (q (w 0x2e4c52883130dc2 0x182c19341b381d2 0x181c304869b05c2 0x183c5e0834f0a2e) (w 0x1b4c5208e1d04de 0x6cc2c685930e52 0x90c3968a5500ee 0x18a431a8639149a)) (q (w 0x2db418b871513ca 0x232447088d30ec6 0x10c44638b0514fa 0x294407483130dc2) (w 0x19a03bc0671726 0x1812033c0770e66 0xcb203bc2d905c2 0x1e1a0d9cb4104fa))) (q (q (w 0xf7a121c2c90016 0x1140fc820b178e 0xc4e0db835501d2 0x1364526857b09e9) (w 0xc4e07483130bbe 0x8d41ef83a11c69 0x234443b83131222 0x2e4c52880450dc6)) (q (w 0x1160db835501d2 0x1ca4520852f0c35 0xd3c52c826f0daa 0x18e409380691916) (w 0x1a631b82a90c6a 0x294402281a7138d 0x3c20d3c3af1726 0x8841158817034a))))))) (q (q (q (q (q (q (w 0x6040bf808d0126 0x15141aa8477055a 0x47471a40f1836e 0x6dc07480f1034b) (w 0x1034703843c81e3 0x9bc52086d70c36 0x285c31b863504ce 0x15ec4f3431380ce)) (q (w 0xb94218ca59064f 0x17340bd447781d2 0x186c488842f046a 0x290403680830dae) (w 0x11dc133826f0626 0xd540d386370c6a 0x3c45028b59036e 0x2e4c52886e311a2))) (q (q (w 0x1f52078c067142e 0x1d5c3888a350c96 0x9a413689e70042 0xf3440b831d063e) (w 0x23841a68da706a2 0x5440a9814d16da 0x3c446988c9024e 0x18a415682a90dc6)) (q (w 0x69c0338a1713ca 0x2e4c5288045036e 0x3a471b81b681e3 0x3c60788bba834f) (w 0x9bc52086d71219 0x11de31b863504ce 0x69607481a5036d 0xa8c0d388d502f5)))) (q (q (q (w 0xdec0db8355066e 0xf320d2c1a501e2 0x6940a88045064e 0x3a40db82ad0552) (w 0x1de2022c067142e 0x1cb44028a590772 0x6963148a55071e 0xc5c0798e0d0661)) (q (w 0x294437088d30ec6 0xab602289c71726 0xad42be857b0349 0x2d044cc806d0512) (w 0x6dc2a2847702fa 0x2db40788067142e 0x69c15688d30f96 0x2e4c52880e90dc2))) (q (q (w 0x1a420d3c045138e 0x694156c301057e 0x1cf452684d30afa 0xd8446788b914aa) (w 0x294407486e101e2 0x3c6074857b1726 0x2bac20685110c31 0x290413f86d70c36)) (q (w 0x2d0470e82670626 0x18d40d38a0501e2 0x285c4f286370c52 0x2d644698b6d00ce) (w 0x294407486e111a2 0x3c602289c71726 0x9642f3884d050d 0xd341d78068834b))))) (q (q (q (q (w 0x3c418b87a5024e 0x1144e38067142e 0x2902022cb9314a2 0x103421286a30c0e) (w 0x151423b85330696 0x16340338a17036e 0x46c58a4069808a 0x151443d88170176)) (q (w 0x285c0db84730552 0x3c6022858d00ce 0x69e0db811b0ed1 0x5ec19b8be304c9) (w 0xa8c11583a1023a 0x1b1a151c1b706aa 0x19c50b86350c72 0x972193c0450b1a))) (q (q (w 0x255c06680e90af6 0x2ea066c2a90546 0xaa40d38817171a 0x2ee0db822b08e6) (w 0x20c1898b9f1469 0x281405d80ad1222 0x7c40fa819501e2 0xc9c52c859d12ee)) (q (w 0x2d6446987cb0b1a 0x3a402286e111a2 0x3344e38b9314a2 0x384a05dc1b70456) (w 0x2d045028313079e 0x2db40db83af00d2 0x231c58288d30ec6 0x294437088d116b2)))) (q (q (q (w 0xe9c67f40699726 0x6dc11580690176 0x1a606689c701d2 0x255c0878e0d15b5) (w 0x1b84469876300d2 0x2e4c52880cd138e 0x25dc2ce843080d3 0x1a402280e902a2)) (q (w 0x1160338a17036e 0x1a3a033c1110ea1 0x4dc0b340698946 0x14c14440bb80e2) (w 0x3a620f804d019b 0x3c6253849d0d1d 0x2f7428c80511bed 0x1b844638a7d09f6))) (q (q (w 0x96c14541a781de 0x36cc03441b78046 0x1443ac882b01d2 0x1f2c27d8bdd0a32) (w 0x22e44638a7d11a6 0x2f7409f86e1119e 0x51c3ac406981de 0x1d6420d851c84bb)) (q (w 0x19e42f942a38802 0xc4e1ff8c6a8553 0x3492193c55f117d 0x21942c544318946) (w 0x117c2c544738fb6 0x147403880cc88ef 0x1c82066c4010eb2 0x11946fd83130d36)))))) (q (q (q (q (q (w 0x2a8c46488891162 0xc4c3ec44f5918e 0x19ac3e788a90d46 0x1f5c0c68c150dea) (w 0x232444484f50f42 0x13d654988c71546 0x11fc573855b1661 0x222463783f9082e)) (q (w 0x41c4688b591192 0x192c38845cd8942 0x2f043168dda8c33 0x1f62314c26f185e) (w 0x2f04412827f1946 0x18743148bcf083e 0x156c24183f90806 0x1e545b68513135e))) (q (q (w 0x23244448acd11a6 0x358425080ef160a 0x29f409c8a7109f6 0x2f3a30ec6e1118e) (w 0x3dc08384a10b9a 0x18d603f828a8b9b 0x31b231bc4a10fa5 0x17642c98db70802)) (q (w 0x1b2603881668c73 0x14743b4c053050d 0xef209bc13700e2 0x119418e88131aea) (w 0xd3c3a782e10e3a 0xcf461782a30626 0x2db42f3826f04e2 0x2c14464888911a6)))) (q (q (q (w 0x29c427d8d610942 0x1b844638a7d0272 0x9c630e80f7020e 0x1dec6ce88130779) (w 0x9540ea82d50626 0xd44351831d0512 0x36c40388137082e 0x2db413885cd04da)) (q (w 0x232444488d30f96 0x13ec6b084a10c3a 0x231c53e813914e2 0x144457341d58dc2) (w 0x2224077861d03aa 0x1862138c6e11192 0xa8e2cf8d7f07aa 0x292a19ec5ff117d))) (q (q (w 0x28cc40e43bd8d12 0x59c250808500f2 0xf8c24181390a3a 0x9c427d85130ab6) (w 0x232456688d30f2a 0x364437088c714fa 0x86c119896e8b9b 0x1d6461e81368bff)) (q (w 0x22fa066c7bf019a 0x30f407446198df2 0x1d2c3dd841b026e 0x33441588051016) (w 0x38c461e8286826f 0x1cfc51d46f984de 0x385a3dfca210f77 0x162c318829b0526))))) (q (q (q (q (w 0x1efa149c86908ca 0x238409b82930b06 0x12842ad86791192 0x29f45ed80cd0a3a) (w 0x1b8446987cb118e 0xa4a09bc4fb0652 0x2a3c3ab847f101a 0x156c33c8137082e)) (q (w 0x2d6446488e10a22 0x1474250810311a2 0x41c07b8bdb019a 0x234c3e588c714fa) (w 0x4de27d83290dc2 0xa22149c5e31449 0x206214dc287187a 0x4dc2ca8c6d0af6))) (q (q (w 0x2f6c28e84a1019a 0x173408380f70272 0x231c3e58a7d1b22 0xca427d86e111a6) (w 0x10dc482413784e2 0x10dc40e4271804e 0x14740b384a1004e 0x1764013816a886f)) (q (w 0x144c46987950c72 0x1b844648acd09f6 0x29c42ad84368b9b 0x18e627d85130906) (w 0x202a33cc70f0665 0x1efe1c7829d853a 0x29f44e28139086d 0xc6c45f443787c6)))) (q (q (q (w 0x18e413886310c5e 0x1192405c51d02ce 0x130424e81f90526 0x214647855502d6) (w 0x145c2008905086a 0x16340ad8515025a 0x10dc40583e30176 0xf8c2ad80bb14fa)) (q (w 0x187427d85130906 0x232456688d30f2a 0x1b844688b59118e 0x2ee6c886d9026e) (w 0x4b64e289b703a9 0x160c23241d58212 0x10062cf85a50527 0x2ec08481d51381))) (q (q (w 0x1e44d740bb826e 0x234c3ca80bb020e 0x33463640bb8dc2 0x173408380f7025a) (w 0x1f2c27d89b7138a 0x1b844638a7d11a6 0x2ec09b8d910b26 0x3342ec8d64819b)) (q (w 0x234c3ca80bb1b22 0x32fc20f40bb8dc2 0x20f43ac882701ca 0x349437684a308ca) (w 0x24ea066c0511546 0x4de496812d8e7e 0x75630f84ed08a1 0x21e221bc31d0fa9))))))))) (q (q (q (q (q (q (q (q (w 0x60c08b85cd811a 0x30342a58deb02fe 0x18761aa82390e7e 0x202e2fd865b1355) (w 0x1f5422f83b31a95 0x1d5c5e78c2b0602 0x28a4405813f00d2 0x28b43968a2f0e7a)) (q (w 0x2c1409380ef0c3a 0x29f428c80511546 0x2f7427d86e1118e 0x2732034c3f90806) (w 0x20364df880b8e7e 0x1a605d813700d2 0x24b409bc7351279 0x4741d089da9027))) (q (q (w 0x257a426c355102f 0x21ee11c884d0e6a 0x21ec4a7822b102d 0x1cd44e7481786aa) (w 0x205e40b887b937e 0x15cc06688139026 0x2ec07780690b0e 0x231c53e851917ba)) (q (w 0x144c1fc84030906 0x13ec37088c9159a 0x3943148bce80d3 0x1184231862f117e) (w 0x100c1fc80690c62 0x2c144698b6d01de 0x232456685130906 0x231c53e851900a2)))) (q (q (q (w 0x1a65ee84fb0dc2 0x33637688391039 0x157c45f83470535 0x912230c2950f7a) (w 0x157c20f88bf1052 0xc4143446388be 0x105413789051073 0x103c6ed48d584e2)) (q (w 0xc1426e48e787f6 0x38642518dcc91db 0xa1c1a4834708c6 0x9c455189050062) (w 0x120c028813f11aa 0x1d643ab846088c7 0x9c427d83fb11ce 0x120c028813f11aa))) (q (q (w 0x234c3e5846308c3 0x1b844638a7d0a32 0x2992231cbdd09f6 0x244639f890d8e6a) (w 0x2444516872d145d 0x118e077846312af 0xfec0188e2d083d 0x128c41e80cd104e)) (q (w 0x2a8c46987cb1a4a 0x231c53e851900a2 0x3365ee84fb0dc2 0x1cd45698c5f12bd) (w 0x205a4bbc3550472 0x15cc24180ef019a 0x4fc13840cd88c6 0x24bc2318587019a))))) (q (q (q (q (w 0x144c24180bb01de 0x146402888c9159a 0x13ec37088c714fa 0x1a4519806917ba) (w 0x3361b288be80d3 0x128c14383491b99 0x9c44828e190062 0x118e028813f11aa)) (q (w 0x1f4412a82ff1541 0x83c1d983b90692 0x126c25185df1b9a 0x1d643a88c6d0f5a) (w 0x2ec0778d45027e 0x14446888771546 0x1b844638a7d0a32 0x205e2be8bdd09f6))) (q (q (w 0x24ec4d2c72d1279 0x2136115884c9357 0x31e44ae49c792ba 0x1cb44e749e5909a) (w 0x26ac4f289cd13cf 0x2ec2018817140b 0x118a40bc57d0af6 0x29f428c8aa301de)) (q (w 0x193c45187ae88c7 0x2792451c689041e 0x26ac4e0857d0af6 0x3bc40b846108c6) (w 0x234c3e58bdd0176 0x1b844638a7d0a32 0x15ec2b6848309f6 0x328c138828688c3)))) (q (q (q (w 0x39419f8347049e 0x1b3408e83ab062a 0x27145298955117e 0x1184318862f1266) (w 0x144034857b0afa 0x29f428985190906 0x231c3e58acd1112 0x1b845ee88d31192)) (q (w 0x1a605d80ef09f6 0x376a230c84d12a1 0x118e08685750b0a 0xa2a40bc02319a1) (w 0x22fa4a8c023005a 0x35f2318c6310c5e 0x1cfc49649e58c3e 0x1c944668a22942f))) (q (q (w 0xcec39f86b90d86 0xd241378a1706aa 0x146420686cd0746 0x2f82466c26709f6) (w 0x28d6143893b0692 0x28d41a48be1138d 0x8c0168287119a 0x1a407980bb034e)) (q (w 0x234c3e5832917ba 0x1b844638a7d1546 0x126c2518688919b 0x28a4231863b146b) (w 0x1cfc39e86310e26 0xd5419d83150d7e 0x3bc36683a3142e 0x13ec53e851901e6)))))) (q (q (q (q (q (w 0x103c2a58a0a942f 0x8e41aa846302fe 0x285c516893b14a6 0x146402888cd0b0e) (w 0x49c06e8a7d1172 0x1b845ee88c7119e 0x3cc05d80ef09f6 0x1f42466c32900d2)) (q (w 0x23444f42fb85f6 0x5fc0bd82630aa2 0x1cfc4b78221047a 0xcec191833719fa) (w 0x11436683a306aa 0xed637a83b4847b 0x128c50bc6f308c9 0xa2a520c7250e46))) (q (q (w 0xecc5844a4d856e 0x9444828a8b11ce 0xc5c09f8adb04b2 0x2a8c469876316da) (w 0x231c53e851900a2 0x13ec289848317ba 0x294637088c9159a 0x17e446182bf071d)) (q (w 0x1bcc45f4a559112 0xfe41fa88e71bea 0x1a252cc0fd09f6 0x1cfc4df4a898a22) (w 0x2942569c8cd152f 0x3bc528cadb04ae 0x2b7e37088d30ec6 0x14a2580c6630e49)))) (q (q (q (w 0x2d461458b158192 0xaf607782b5057a 0x1c9e1d986f50e4d 0x128c25282bd071e) (w 0x1d444048db3179e 0xaf41964b9381de 0xecc3e880ab04a2 0x11f45e78e1d0772)) (q (w 0x208c52c840508b6 0x4443a887731b32 0xc5c31880ef01fa 0xecc6a64a5989f6) (w 0xc5c1288a8a9777 0x2b7e5128ade978f 0x5f45c984350aa1 0xa2c142806d04de))) (q (q (w 0x2f1c196838f056a 0x351418b8bbb0422 0x20ac11587ad1012 0x3f46cc894f0ea2) (w 0x2b7c079810f0222 0x2b4c39f8a25125a 0x3bc28a86d90e0e 0x1f2c5b681270176)) (q (w 0x2a8c46987770ec6 0x231c53e851900a2 0x2b4e5ee84fb0dc2 0x128c1a488171709) (w 0x3745f08d250b06 0x3bc03489c5139a 0x2a8c46987cb119a 0x231c53e851900a2))))) (q (q (q (q (w 0x2b4c5ee84fb0dc2 0x18b46928a52919b 0x234c3b18a5095bf 0xee43e84a518dc2) (w 0x1aa5c2cbe1070a 0x65404d8879015a 0x20c48b81c50392 0x1b4133826f1726)) (q (w 0xe3c15a828b050a 0x25f44ae82390422 0xdec5c28a2d1276 0x20245dd8bc7065a) (w 0x36643a8882b0f5a 0x2944079810f0222 0x2b7c6a28317027e 0x10340288ad3119a))) (q (q (w 0x1ddc53e8aa30a32 0x49c5b687cb0ec6 0x1b845ee88d3118e 0x233605d80ef09f6) (w 0x144077857d1bed 0x1b6c4638a7d0a32 0x37ea569cbdd09f6 0x1f5c3ee8301115e)) (q (w 0x1c8c52084a30dea 0xd2413785790e4a 0x2544143856d1856 0x1a45698023005a) (w 0x1f2c5ee80bb01de 0x13ec53e851911a6 0x1b6c4638aa30fc2 0x299c40e4ad3919a)))) (q (q (q (w 0xd843914adf94d2 0xad41424b938dea 0x307e1a4838f17b7 0x2e1460f85791481) (w 0x20245dd8bc7065a 0x29440888d990ea2 0x2b4c2be8317027e 0x1d8c3e58b6d01de)) (q (w 0x14455187e111a6 0x1b6c4638a7d0a32 0x23364668bdd09f6 0x1f4c40f840f0809) (w 0x120c2c5886110ca 0x21963ee8244903f 0xa62520c40f082a 0x101440e881b0832))) (q (q (w 0x207c38688bf1482 0x136c06442998906 0x21e144868b010e 0x103c52087dd0c31) (w 0x186612288be8193 0x206e510873b146d 0x294618082fd0fa1 0x20f2569c4870c9d)) (q (w 0xbea5c2c5830ae6 0x14a414342fb85fe 0x1d443e882fb05a6 0xdfc7074c1f81de) (w 0x11de22d84769857 0x136c617c0c5060d 0x136c476868889b7 0x23b658a828889b7))))))) (q (q (q (q (q (q (w 0x3bc4fa8c1f0509 0x2f3c387847693eb 0x14445a788011186 0x21a4088810f1112) (w 0x3bc47648019b32 0x314344830691db 0x239c1228326962b 0x2b6c28982590906)) (q (w 0x105427d83170c62 0x317e13f8440987b 0x9a43e84c6b9682 0x144c241890498f3) (w 0x157c1b288409917 0x44412b8ada997f 0x185461e8c8a99a3 0x33fe668875709f6))) (q (q (w 0x210423f836918d5 0x21a4288855f0b16 0x32fc196455f821e 0x22fc5c283170abe) (w 0x13ec18b86311bea 0x10e4145455f881e 0xa0422584408873 0xa5c4cc866f0872)) (q (w 0x333415f8a550c9a 0xfe42368b4f170a 0x103c20a855f04b2 0x2d6444487cb16da) (w 0x18c446788b911a2 0x22c445384fb062e 0x33443a888090eb2 0x23245668cff021e)))) (q (q (q (w 0x4fc0a388d30ec6 0x11da21cc6e1118e 0x21a225c75910d2 0x11fc47640878132) (w 0xb84043846d8912 0x1dbc3ac884b05b6 0x3bc3a7876b0ea2 0x22fc2fe808694ab)) (q (w 0x24055836908da 0x1d64425863114aa 0x1dac3a887730ede 0x3bc5e7826f0e9e) (w 0x11b604c84da810f 0x11b4244847f1629 0x2ac1b488bf0bfa 0x21c4d082830012))) (q (q (w 0x212c3188b0515a6 0x1dcc3b78759114e 0x8445e7826f0fc6 0x94407787510f5a) (w 0x112c5e78e1d062e 0x21e07784fb021e 0xcb415a8999183d 0x2f3c1378087050a)) (q (w 0xc5c31880ef0896 0x2d42043c10f09f6 0xa04617446d81de 0x200404344db88da) (w 0x31e4476408781de 0x129445f80990de2 0x2f3c6d9824508b6 0x1d6441587570c62))))) (q (q (q (q (w 0x116e07787510ede 0x1f422fec7511709 0x9f43788b4105aa 0x1064122845b117e) (w 0xc5c31882510bfa 0x3bc3ab875109f6 0x27d422d476b821e 0xcb41bf8385183e)) (q (w 0xc5c31882110ed6 0x3bc3a887ad09f6 0x10e40438801021e 0x2ec0778cd119fe) (w 0x2db40a38145027e 0x234c3bb87630f96 0x22e446388c9159a 0x2892043c6e1119e))) (q (q (w 0xb8c3e844399222 0xb8e18e8345068e 0xd161a58369117d 0x24b44df823d1459) (w 0x103c21c8462847b 0x14640438069034e 0x13ec37088c714fa 0x2ec077813f119a)) (q (w 0x210221ccbdd028e 0xd1c13088bf0522 0x1064476846d048a 0x2064231849b094a) (w 0x1f2c0dd8575036a 0x29f428c88d30eee 0x69c27d86e1118e 0x4fc3ab87bd0eb2)))) (q (q (q (w 0x6d65ee814701de 0x6ee17c89110479 0x145436c8439036a 0x2ec0798145024e) (w 0x29f428c808700d2 0x2f7427d86e1118e 0x1a40d38587119a 0x231c53e8519010e)) (q (w 0x2ec46684fb0dc2 0x21c54441b597ba 0x1b844638a7d0a32 0x8f64668bdd09f6) (w 0x126c251868f186d 0x22e411e8ae708c6 0x1a40d381b5119e 0x29f428c88cd010e))) (q (q (w 0x232444484fb118e 0x2f7409f81470dc2 0x1b640dd80bb01de 0x3cc0a281270a2a) (w 0x1464466808700d2 0x1b8427d88c714fa 0x69c2c380bb17ba 0x146404380690176)) (q (w 0x13ec37088c714fa 0x204a0dac8cd17ba 0x1a40da810d0176 0x231c53e8519010e) (w 0x13ec37088cd17ba 0x4361c887cc810f 0x239a0dac735137d 0x13ec18b813f0c62)))))) (q (q (q (q (q (w 0x15b41fa805101de 0x231c53e8bdd0a32 0x31b20ddc4fb0dc2 0x6ec2898d991466) (w 0x1444648acd01de 0x29f428c840f17ba 0x6ee27d86e1118e 0xc6c06480cd065d)) (q (w 0x32627d8a4111ce 0x18c445f8adf0489 0x944407838f06ca 0xcbc19888231042) (w 0x29f4001831b080a 0x8f46688904847b 0x234c3b180ef0a22 0x29f428c80510afa))) (q (q (w 0x2f7427d86e1118e 0x8f62bc856d0376 0x28dc4ff89e51461 0x2b4c133868d147a) (w 0x21041b482911682 0x128c1228317117e 0x10345b68a690936 0x14406e88a70eae)) (q (w 0x9860778a7d0a32 0x210465f83690365 0x9841228317117e 0x1d5c5198c6d14d2) (w 0x144c06e81111b32 0x2db4077856d047a 0x233c45c88d30ec6 0x146402888c9159a)))) (q (q (q (w 0x13ec37088c714fa 0x233404381bb17ba 0x177a0d9c0870af6 0x386424d84a31146) (w 0x30dc180830513c6 0xa1c28c814504de 0x2d6443b88b90516 0x8c01687cb14fa)) (q (w 0x231c46888cf0002 0x1b845ee81a711a6 0x15b405d80ef09f6 0x6cc03485110af2) (w 0x21c2be857b1466 0x20241c741b3919a 0xafc18d83190ea2 0xcc4199857b0806))) (q (q (w 0x15f407785131182 0x51410741bb84b2 0x19342ef868f060a 0x230c24d84a3057e) (w 0x15e42888c6d169e 0x229c2be88d110ee 0x3bc3a887ad1b32 0x1440dd811101fa)) (q (w 0x231c53e851917ba 0x1d8c56688cf1172 0x222465184fb11a6 0x6cc12c86e11192) (w 0x21c2bd80bb010e 0x8f6071810c8377 0x1e5c40781450692 0x3264264889d114e))))) (q (q (q (q (w 0x1dea130c2b705a6 0x1eac3cc8807047a 0x177c0a28349041e 0x1a6c13083050d0e) (w 0xa1c16982b70d46 0xb40db8e3b1922 0x14440d38ae70046 0x2ec2b685790afa)) (q (w 0x6ec03481b3010e 0x222446987cb17ba 0x231c46888771192 0xd5419b40698dc2) (w 0x21c2bd8068834f 0x21e20b80c880d3 0x3261fa841711cd 0x119428e81431b31))) (q (q (w 0x3f427d83f50192 0x1da2064c5a70b42 0x1241434143809a 0x50e0a1851d009e) (w 0x1cb40d9c73f145d 0x147409f874a8377 0x120c2c5881f10c2 0x98609f80e6847b)) (q (w 0x22fc25386090489 0x20fc61e846504d2 0x322c3ac8bc70012 0x6c4130800b0eae) (w 0x2c145b688d106fa 0x36c4463863119a2 0x120c18b832f0ab6 0x232456684fb0a26)))) (q (q (q (w 0x234c3b18adb04a2 0x4fc28e41b18dc2 0x37e440e8751010e 0x6c411e85930b2a) (w 0x2b34289855b0906 0x1d8c6688a7d1192 0x36c4463863111a6 0x21e27d86e1062e)) (q (w 0xd3c0d8c26f179d 0x5142d380c90a3a 0x32607e831709f6 0x8f6437844b0b5d) (w 0x8f422f845d1add 0x32407e8d99021e 0x29f427d83170c62 0xecc37a87cc84c3))) (q (q (w 0xc5c128832b1516 0x387438e86088523 0x2ac15e443984de 0x22fc1b2838f051a) (w 0xcb4055c439052a 0x11941fa847d0522 0x29642cf85a5031a 0x29f4064821104c2)) (q (w 0x13ec18b8631160a 0x20143d48d99021e 0x1dc4005879d0e96 0x32607780fd0e9e) (w 0x14741a7855f0361 0x29f427d823d028a 0x1d446cc810f062e 0x1c6c3a941b181fa)))))))) (q (q (q (w 0x8f61a7834d04de 0x8f428b843b0155 0x8440c68291065a 0x11dc23f81b10b52) (w 0x2db4064855b0b16 0x2d6458287770f96 0x43c463863111a2 0x20143d48d9910d2)) (q (w 0x1dc4005879d0e96 0x1a404380fd0e9e 0x36c4469876319a2 0x3bc27d86e1062e) (w 0xc1410740ab8176 0x6c62c98c6c8193 0x3bc0438d990156 0x36c4463863100d2))) (q (w 0x21e27d86e1062e 0x964666855b0b15 0x3bc6cc8869021e 0x96456d8d990362) (w 0xc5c3188db1010e 0x231c03480ef09f6 0x232444488d30ec6 0x878dc2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262470492037476321796196261893),(4,51509734987504993403814789031726825476),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,65288930955623952536486021),(28,972885833555320965),(29,8523364151435908554902),(32,9002857885867424759941),(33,14021128846212858257453),(34,235),(42,124824173590529663033212935),(48,7969822193993922060423),(49,1035941177416278159),(51,14647012061239258005510),(52,8120942679),(59,1612345298024652847),(64,12101573059248096747537),(67,68177841807413),(93,8120885273),(96,4381493223491685054086858595696774),(100,87046828197108484634017816),(102,15237452002731642806322),(105,62870636581021727692275848),(112,1860056473280430142),(113,10404368998033204142103),(115,129660319644891343849947155),(116,98538375230493961570803760),(117,102266997989525),(119,67),(120,1657386791655301168),(134,562198977174544712781394471254818006728730),(148,1261025489930362899),(150,123705259687960),(151,14647975838707079176217),(155,123705259704344),(161,12618906059741294002183),(200,108312969494662),(201,1270082716897075218),(205,188570405322774),(209,7674638252319962153096),(210,1072164283802944757201960869926),(211,846776246755074196),(212,981886983952621719),(217,139654956302432),(218,140199812923444),(219,1333121018260267013),(221,16979574880),(223,13134644792563942072373),(225,38884421972781735581290032291088875668),(234,72846304040972138493558980),(236,972895730300797023),(237,9076798003793396162710),(239,972895730300346391),(241,972861642219094152),(242,38085074311364760144543774),(246,99512312578073),(251,4503234731298638596562915014361230),(273,4685793758564567239482367202812057),(286,8377645419076633698935210775035926),(287,74357498236005668643004591),(288,1040449724912705683),(289,51509329287318229499362734643490111492),(290,222108194734179),(302,15089828501747421822980),(306,11544076420),(312,247610980067397176060280905734),(316,11363757366982027395108),(317,12819161239),(327,218259904036963),(329,15053106172380572139586),(330,224307217989731),(332,309052973786958668014520002105075624604232842760912900),(333,89471284000410157895974916),(334,1427699359885410348),(337,284382278386798565918671112991522021566932500561281087),(340,1010266670181499714199083319362),(341,1098981675722277045),(342,1657386790648520749),(350,27040813300871025855516202121872981016698750550020),(352,128452353101016640017170444),(354,9002839869819446263940),(355,1013428127148531847),(356,767606847874518218509843103762),(357,1067448230181314708),(359,7564011834922329342097),(365,170427658133519),(367,999917878961578119),(369,8783263840141658293602780870533134),(370,1697926884815781926),(371,7047444454062500708488),(374,3800484190580187103254),(375,113260906135695),(381,1783483730447704081),(391,1085496165540438178),(393,195719848542285),(403,1860040528281354290),(410,51177427936563469212387987540404125700),(411,846777897163456660),(414,124826092380720636409298983),(416,828761848849604741),(418,124833028297934009629294630),(435,972895723387936791),(437,8523368657784919367830),(438,130870721258093759498174490),(439,38387564232372776082063408),(440,539803820480350808250998997125),(441,4503234731599910820776388678795406),(442,9076897086833086128283),(443,4686035998005518450719),(457,1053946228801650850),(458,1053946228331790493),(460,8633927506343123763357),(462,9335106447525364908189),(466,15237582624165011775561),(470,1603336999258325045),(474,1720444882952609823),(478,13577884562641187070032),(480,77078245219249011094184093),(490,1603336999258267693),(491,212949263467218831024366600196),(496,80273342496835),(500,216060880781411),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(507,13134590742770001485897),(512,123315119636695131959779394),(514,11953940561512800755716),(516,13423386756),(517,13691822212),(526,12027664488512367419398),(527,12027736546106405347334),(528,12027736550504854511622),(536,14093884498192559104071),(537,1035941177416278150),(539,1819512526996881452),(545,7969961827575153287318),(548,1603338098971320373),(556,1337638915230441525),(560,99516070789148),(561,32039412209116691554254854),(562,15053020595190753755202),(564,923326993851793540),(567,932334193106534532),(569,307041169819174324852864073756),(570,986377388634980484),(572,119860593524899),(576,9187577554024458166456),(578,484580867991042345405566264820243863289892),(581,9187532518028922773705),(597,508966136420270097),(598,124825649582289029129879566),(603,9076770979996205965462),(604,1121528264651235502),(614,1477234009259450376),(621,125073212200760018984115678315464583759474592013416639548167864324),(623,2271892347914856037619194541916176),(634,10408210973824503803636815744101744682970014534577123897065859070036246546),(644,1126021967331434643),(647,1787965337627713540),(658,14647106643978392584196),(660,178283313818643190094904737796),(665,999917878962077846),(668,1013428127551529110),(688,202317723689008),(689,9076811512392851906713),(692,138546787033125),(715,1022658469774725570910346330116),(717,12986944721041146249247),(742,76169742915970285777748092),(743,1144037465621446814),(745,1071984270166769830),(749,1261048029985841174),(750,1711436585125765173),(756,9187518998432538239112),(766,37782842924017844161134596),(767,88521222914078),(773,14020088513050473570349),(774,12950091770787864870978),(775,13209409044479287279623),(778,66527231909908),(780,124836496393917255949893682),(782,8301850068824559157317),(788,487335859104958825437726186968513146568708),(792,227056332455986),(793,18777313034761540380860379485563830276),(794,1333091880396857361),(795,117571947095157761389420610),(796,56831393532348857358355299704114429972),(806,13429788193594314162220),(807,13429788191944442740780),(809,138554573168812),(810,131957301805228),(811,138554371571884),(821,13503521126143398363182),(822,1013428127551529120),(823,13503584176538181550126),(827,77078245480481981489201327),(828,11363757359285445885972),(829,131957436235919),(830,1144046262788145326),(833,119688342123810798424244268),(851,1945622115810689074),(859,134702322122872),(867,9408965508355497582782),(868,1261021641035644935),(882,9187586561773535666329),(883,63639366473741677211932927918286323806),(884,9187586568371679461557),(887,13208332683066888069164),(891,886454532439467931273647128580),(892,89471284013947345996677124),(893,117658213949526),(898,3514711),(915,1720444884026638395),(933,1751936540138848260),(934,1008885487810846729),(935,1769950938648330244),(936,1787965337157812228),(938,124824616366432827151122451),(939,1823994134176776196),(940,1842008532686258180),(941,1603340847750471748),(942,138548935098465),(943,14130777969297078075414),(944,1148555905367113890),(945,3547445),(946,126033542186047456325828627),(947,2810165),(954,3514641),(955,3547409),(956,1751958533056086060),(958,128452426897000134244352014),(960,3252501),(961,3350805),(962,3252503),(964,3350807),(967,66523675017224),(968,75264118746180302954217619),(969,3514649),(970,3547417),(971,3186971),(975,3318043),(976,3350811),(977,3547421),(978,2547833),(979,3547423),(984,3318049),(985,3350817),(987,3219749),(988,3252517),(989,15100510308),(991,37480611392548597035008028),(994,1144046262788169902),(995,3481897),(997,3547433),(998,124826092160020613624643610),(999,126035017979635242799349786),(1000,1783483730447679532),(1001,14352044320389790793794),(1002,1819512527466643500),(1003,1842030525603495980),(1004,14499618272979467206722),(1005,14794766178158820032578),(1006,14942340130748496445506),(1007,33853833920188962826453008),(1008,210015244607582),(1010,3285297),(1011,3350833),(1013,3210102802481169088534),(1016,103915996545052),(1017,2548009),(1019,3137847),(1022,38388006967746292265304095),(1023,61147003104704680988997221355635703874),(1025,3984951637362918866980),(1029,123707138736180),(1030,98964368785460),(1031,3350845),(1032,572013784303312944),(1034,5030552625516973389041000359534712),(1035,162730271219717),(1036,8456732779),(1037,139095737925728),(1038,2150183033198643116711202311913476),(1040,3318085),(1043,3252551),(1044,3318087),(1048,314470925933311835585707646984),(1049,3481929),(1050,8302003221451882365087),(1051,131951865233505),(1052,1333103425403027461),(1053,1878068121400131634),(1054,14610298737421724516418),(1057,3318109),(1058,80273342496875),(1062,12147990681),(1064,3514709),(1066,69827377684511),(1068,136349911851128),(1070,139654687866976),(1074,262474119626695511910847709250),(1075,80273342496868),(1078,900800198816596040),(1081,16912253025),(1082,124826092371712337643085874),(1083,3514721),(1084,1134987379439861884),(1085,98964503003188),(1086,1143994578694602878),(1087,1080944183911415920),(1088,963850593599782998),(1089,1035908187637710950),(1090,684627416702812184),(1092,3416421),(1093,14056927951404959326309),(1094,3481957),(1096,2576175538829649066685521377902640),(1098,3449191),(1099,3481959),(1101,15053002578593220976646),(1103,1008886589873487968),(1106,11363649242107861958661),(1110,810728206269186100),(1115,454896551270416392),(1116,3481969),(1117,657604719426961424),(1119,1860053722890649650),(1120,13135468948546837192724),(1121,1878056574514593845),(1122,1148538315999994054),(1125,3022969),(1130,49183525179845368217372093676605554694),(1131,1117012568181407864),(1132,563012082606768181),(1133,1396163717401821215),(1134,2150158270771006118243477641109550),(1136,3416445),(1137,210560637878294),(1140,314474553079768619037713752093),(1141,8523409192380991725769),(1142,27040813300871025591827544904630275637930446864388),(1149,106397573627092320303743008),(1150,16108069005),(1151,66524480446484),(1153,169328817643540),(1154,247610980104290664207699984388),(1158,138553565626492),(1159,1720545490481061935),(1167,170431214927894),(1170,65289410679057909309161607),(1171,122407650373614628820762655),(1178,14093884498193834369118),(1184,7261984150550986895125064903630916),(1187,572025880273731615),(1188,8855473082259450224692),(1189,109961632555080),(1192,162730942308357),(1195,8456732768),(1200,8855504611857103298708),(1203,8302034751047589240992),(1204,711649014467035166),(1211,557127727217137981449665314844),(1216,1860038328989302806),(1218,6896281737849373187761348664532998),(1219,572008835561537558),(1221,4464621031974131597329),(1222,1540278906014343187),(1224,30528992813381748808515604),(1226,3468379716618840883220),(1228,170428396429350),(1230,13209264933140576059430),(1232,13209264929288661360678),(1234,139098422493208),(1235,38387896287281850478157897),(1237,83571340443672),(1239,1261055726097432584),(1241,119860593524836),(1244,1337631218984419376),(1251,1135006622168350748),(1256,65289669010057028514816133),(1257,9150553421901131186296),(1259,6493974569610130817105),(1261,6936804533562768597140),(1262,15976740411108122673190),(1263,32039596730626465721270276),(1264,8302034751047790223517),(1265,12101573072442572177416),(1267,139100301541428),(1268,9076766467046702309459),(1270,1878038432035807252),(1272,1116972980930379896),(1275,9076798003793396162695),(1276,1053944579265675409),(1277,977365239832690760),(1282,567521726259494936),(1291,123315119627687931564097602),(1299,1612356293946564646),(1306,1657386792527716423),(1318,1333125416105574408),(1320,1783487581959700529),(1331,12618036868861838114889),(1333,2892057),(1334,1720444885033271358),(1335,1720444885033271327),(1336,188022797295638),(1337,1148546560659128482),(1338,1720444882952806462),(1339,262463237744553761985037221892),(1340,169328817643545),(1341,8191327264457341788313),(1342,3383639),(1343,26297162171447533184950280),(1344,13209264929290070573078),(1345,3383607),(1346,571986291881926681),(1347,1720444885033295903),(1349,421971238626495623837598853285389619216388),(1350,1071984270166614182),(1351,1477224663142137881),(1352,14093884498193834369086),(1353,2555846082366163931527589801771038),(1354,14094708658023879393302),(1355,139100301295668),(1356,170428463489046),(1357,115465624213973144219402278),(1358,9408839395470833500310),(1359,9408812373322977501337),(1360,66523675017252),(1361,3383679),(1362,689133764974657566),(1363,1333105625097601049),(1364,8523538463),(1365,138555176222816),(1366,16711123040),(1367,1134995625105686558),(1368,1053947327709200543),(1369,7969822189595405762696),(1370,1121515614495309896),(1371,977347096280104984),(1372,3137657),(1373,16711139452),(1374,9076843046387410083975),(1375,88520954478622),(1376,977365238222078024),(1377,1396149423549333526),(1378,208924121587772),(1379,8456732792),(1380,1544791303614152742),(1381,13135613059884743163924),(1382,3416405),(1383,7933005284632488460420),(1384,153933775577095),(1386,8191327264457543041159),(1387,725166411693146140),(1388,139651399532613),(1389,169328347742228),(1390,1139548161054310509),(1392,1603340847750209572),(1393,262470492037476332793191841836),(1394,9002857885867424587923),(1395,195720251220036),(1396,2531449),(1397,66524010545172),(1398,88521222373392),(1399,3416373),(1400,2793781),(1401,3025572302003441532948),(1402,3726683700737352171540),(1403,138555109081185),(1404,138548666441752),(1405,810736453881167924),(1406,3449209),(1407,8560262142083645120710),(1408,14093884491595489198127),(1409,8302007728899599098006),(1410,3383655),(1411,563012082741321781),(1412,1720444882952871998),(1413,186921540542484),(1414,65287897924442826694877320),(1415,972877035851686024),(1416,188569599918102),(1417,3121529),(1419,8080520668986331078804),(1420,169328817643556),(1421,846777896760828064),(1422,846777896827879487),(1423,2531625),(1424,1333091880531075089),(1425,65289410679057909577621637),(1426,12618036865013211799574),(1427,2271904730338006202848682145497134),(1428,314473646385412919117069566022),(1429,3449161),(1430,29319919473868721810046984),(1431,572024229797994543),(1432,2150158270771006118223683948429316),(1433,9408839397120100843670),(1434,74357461301979076928020630),(1435,138554572505200),(1436,13577375657532561612848),(1437,12618144956902162448454),(1438,180875166253076),(1439,9224371956382669463709),(1440,170428463489062),(1441,1333121018596032550),(1442,136899399221272),(1443,186923621056532),(1444,18777597050402363529304283675741339692),(1445,1855551773537509429),(1446,85772108308504),(1447,1603340847750348853),(1449,13356089511),(1450,1711437685778645052),(1451,170437120409622),(1452,3514697),(1453,2695465),(1454,12987016787982039646225),(1455,98966515687445),(1456,963839047318216790),(1457,117653515968549),(1458,67102393593621030745907350),(1459,1261025489527685137),(1460,1477220814650114073),(1461,109963242938420),(1462,3547447),(1463,98966516277300),(1464,6936818032816711508108),(1465,169328347742233),(1466,12101573072442572193860),(1467,15053106172379766816834),(1468,114861087508179586625601596),(1469,1477236208484032582),(1470,9261364506677514371220),(1471,170427859386390),(1472,1333105625097617433),(1473,544979540276461636),(1474,1783494179029631042),(1475,1878038431565905940),(1476,1387137825643986969),(1477,900799097895395409),(1478,6936696433976766767237),(1479,1396172513494687769),(1480,1080950780511256639),(1481,1720444882952626235),(1482,1720444884831576111),(1483,2793753),(1484,1396185706023608345),(1485,1540278906014556182),(1486,10330415389651463372805),(1487,1333121018595950600),(1488,6936696435076882399379),(1489,62870636653085369849487502),(1490,10920927395334150471705),(1491,14093884496544566927454),(1492,39881383643390443131807643919503704200),(1493,38388006967750141026107440),(1494,1616862093402554430),(1495,6936754982421794029713),(1496,631419243840446821342454792354),(1497,1720444884026613847),(1498,1013413280788676748),(1499,103915996954748),(1500,14020097521898996146236),(1501,210015244501051),(1502,314470321470415540720478142508),(1503,1008925626965622871),(1504,170430141087763),(1505,6936718953624775065733),(1506,38388006967746293204910118),(1507,51510160965148391581751648219505410052),(1508,1720444885033213983),(1509,196819494387782),(1510,14020088513050473963580),(1511,252563344724350999821138575364),(1512,9372081014208897974367),(1513,7969822190145161576581),(1514,6936804533563037032601),(1515,1612358493171146853),(1516,8302034751047320469649),(1517,1333099027826524196),(1519,75564874335441879278280861),(1520,572025880273731646),(1521,846777897163235461),(1522,846777897162416149),(1523,6936818032816711508116),(1524,9371954918370355814558),(1525,1022420481855627428),(1526,12101573059248096681992),(1527,8781690634858913120422),(1528,8302021240249378193558),(1529,1477224663142137873),(1530,1396149972701011993),(1531,62871559003799854343397511),(1532,1612349146651205670),(1533,1612345298226036774),(1534,13503584176538181550119),(1535,945862663574979009844809146462),(1536,1080947483116707864),(1537,1135039057157390385),(1538,163423802254450952530827460612),(1539,6494006103054195196039),(1540,1080973871395962929),(1541,1720444885033402430),(1542,138551887888453),(1543,911232080909549191400424005733),(1544,1351821),(1545,108211847827261846859669536),(1546,1720444884026376251),(1547,1720444883154198590),(1548,123314603042287727034376258),(1549,1396143374825938969),(1550,1603406268692201508),(1551,402911936165812398194393651179328431505412),(1552,14314948152665208881180),(1553,626470202364370308068252221585),(1554,13577312605488041033805),(1555,11879620740),(1556,9261373529272213880982),(1557,1387177408666705956),(1558,16912711777),(1560,911200342696601526146586771504),(1561,544996034964373542),(1562,12027664488512367419431),(1563,8456732784),(1564,14094708658023879139353),(1565,539798683504857145659517714572),(1567,631423777755100336306609701014),(1568,10469802081),(1569,101553310987325458780397613),(1570,65288783476248604302254213),(1571,1116994974048518160),(1572,136349911810145),(1573,1139531116677685405),(1574,64987548235618360952504452),(1575,196819494412358),(1576,7932901679850289528979),(1577,968373436358566035),(1578,1720444884026662943),(1579,1396172512689307655),(1580,139648446742625),(1581,170428463235091),(1582,170428463259667),(1583,12101424440460393635877),(1584,2941049),(1585,9150589481488032718968),(1586,63478101351935288035819502192730816592),(1587,579421832775745762476176982148),(1588,13577312605486631493677),(1590,1837526928593633346),(1591,1477236208484032537),(1592,170430141186055),(1593,62871559003799854209179781),(1594,13208440776058035019846),(1595,15053047628335000698926),(1597,2302073),(1598,16979574884),(1599,4746623650774252489188737853563013),(1600,1121499673456427141),(1601,53199119357155448965939336),(1602,307042983687519092713074475052),(1603,202317723689040),(1604,65289927187903518518485139),(1606,9408924972110828986569),(1607,1477224663142154265),(1608,1603340847749963781),(1609,1657386792661942317),(1610,170432825614374),(1611,8523395679932775022793),(1613,1396143375564062729),(1614,13134644785964523036708),(1615,115465402853049207104331808),(1616,2924853),(1617,195720251220004),(1618,2292182188181463838263381710028846),(1619,170427591024662),(1620,1396143375564267558),(1621,1860056472676524133),(1622,1612345298024325127),(1623,65288783381669163635449991),(1624,153933775577093),(1625,1080973868241920017),(1626,14020088513049668231213),(1627,421967749342159459622477478531062644752388),(1628,12064648055249806393410),(1629,13134644785964523167780),(1630,544953148775776264),(1632,9298163434072474353694),(1633,981902380337037398),(1634,170437120507942),(1635,1603340847884836932),(1636,119989097659022580941733892),(1637,980480551227314684194674253890),(1638,195719848370212),(1639,67405584369311056089612424),(1640,20669964293),(1641,26296571781038489540403204),(1642,1333121018260299781),(1643,534855084371945943980223701127),(1644,2150187984959095415146879673450502),(1645,66523675000840),(1646,117656066588758),(1647,9408947493957323702462),(1648,75564874335441879278280851),(1649,626471413061316052251382661277),(1650,1477236208014245896),(1651,463926291520061448),(1652,162734633418760),(1653,196819494412367),(1654,72846304000439192561197192),(1655,9372080983420290474079),(1656,2941239),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,7464832944337904382840132078010414),(1660,13577366650332836921392),(1661,138554572144737),(1662,1098981675520925859),(1664,138553900974177),(1665,828761848245624980),(1666,16711139425),(1667,14462706768234515324934),(1668,9076798001593969074199),(1669,1098979476296196124),(1670,1265564827913945120),(1671,1080983771162443888),(1672,8523395679932774949014),(1673,8560262138234951237764),(1674,9076843046387410583686),(1675,1878068121400131637),(1676,8302007711854148894868),(1677,139654889193569),(1678,7969916788280344584325),(1679,1387164214594281522),(1681,69823657410009289765077124),(1682,1720444885033402462),(1683,3448953),(1684,4464621025928227135520),(1685,1724945734069534770),(1686,65289410679069454651039877),(1687,1035941177416278153),(1689,7748489604918071411913246125047870),(1690,14093884491595489370191),(1691,13577312604388260708369),(1692,63778253305456582278062212),(1693,1878060425019826196),(1694,65288783381672462371586183),(1695,13208377720165357969481),(1696,14093884491596093440062),(1697,65289927187891973176565895),(1699,7969822190145161560199),(1700,544994935318159380),(1703,6493974569610265034833),(1705,1544795152240623686),(1706,579413369298803205950013694097),(1707,1855527031841275912),(1708,13135613063734913171476),(1709,1603340847884836900),(1710,572025880273862718),(1711,1697925786579615821),(1712,1540278906820018201),(1713,76473560916982665657426068),(1715,563016481458921525),(1716,2924665),(1717,1144046262788145329),(1718,262463237744553761984097738756),(1720,3088695),(1721,7969822189595405762708),(1724,10330613559580208341014),(1725,9187325324955051303060),(1727,314468809833471633322033012780),(1728,14093884495994609451030),(1729,12987016787982039638033),(1730,12987016787982039588881),(1731,4612231016111485501508),(1732,3407993),(1734,1121499673456427156),(1735,544994935318528068),(1737,1396185707030241305),(1738,1697897196391268360),(1739,8523368657784919343254),(1740,1842008535035191302),(1741,9187451412548800397460),(1742,2576128491667288936085707345477676),(1743,9076798002144061571207),(1744,74357129229057803179778183),(1745,3210102804131778953241),(1746,66524614639638),(1747,67628085788694),(1748,1261025489527668755),(1749,12986944728737794744337),(1750,5030592243527534587363922174705809),(1751,17614238560735380151456110419145769004),(1752,1697904893777821703),(1754,1585320401457225760),(1755,544953148775776276),(1757,1603336999258365988),(1758,9150292209824074612856),(1759,262463237744553761983627837444),(1761,1261025489527668753),(1762,66523809234966),(1763,9298059812248247607377),(1764,9261373532570816012438),(1765,262470492037476332792856092678),(1766,14093884489945752133694),(1767,13577375657530682368048),(1768,13577312605487772540976),(1770,207260492267528),(1771,423386195876323348),(1772,1008926177124515936),(1773,262470492037476332790507159556),(1774,12101501009351378804804),(1775,1697917539570728982),(1776,66527836299286),(1777,1387164214124494868),(1778,169331569106964),(1779,67103352950413652806238343),(1781,7969898762884168753285),(1782,6287861451685392770460917581717557),(1783,13577312605488510918735),(1784,13909417055807471452239),(1787,163423802254450953630540414980),(1789,13503521126143398363185),(1790,2150158270770895451292580360273924),(1792,67707889606689056719814681),(1794,1396163717401845785),(1800,14093884496543895789647),(1802,1333121018596032520),(1804,2150187984958800258232302042628102),(1805,1643872141999194156),(1806,170431215026229),(1807,9076901588234025877654),(1808,544992183921664025),(1809,10330316306611169271816),(1810,1261037034399776776),(1811,2150173129678439523142843855552528),(1812,1950072384023330824),(1813,20771479616327491572077834781940203566),(1816,162734633517064),(1817,1261021641035636744),(1820,98530627489892761056911366),(1821,195719848542213),(1823,119996218070688392208875524),(1825,1842008534095642628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac2d78bbd0c11 0x1d64147886b027a 0x119441e87d915c6 0x182413f843e8157) (w 0x2c144118295080a 0x6c64688b59118e 0x98620b80750879 0x127425387590361)) (q (w 0x22fc28e80ab027e 0x9441bf870d0532 0x156c197857b0b06 0x2c1453e851315b6) (w 0x33444648acd0b0e 0x231c31888d30ec6 0x13ec37083171b62 0x6c613786088157))) (q (q (w 0x9a45a082d511d9 0xc5c12880990012 0x9e4077874b0eda 0x6c414a88bf0de2) (w 0x129c2d3843b0422 0x2e14250849d0952 0x2db42bd85110b06 0x2d6458287770f96)) (q (w 0x231c318858711a2 0x1d2c3d487511b32 0xc5c6d880ab01fa 0x1d8c66880ef09f6) (w 0x1a405d86e111a6 0xb545a04009810e 0x1d5c3ea82691686 0xcb407e837f070a)))) (q (q (q (w 0x36c4004825915b6 0x21c18b8cd10c62 0x231c5b687cb0ec6 0x3bc27d86e111a6) (w 0x62409e80e68013 0x1c5c32d8618810f 0x101441087bc8157 0x124027843f0536)) (q (w 0x4250849d0a3a 0xa6c027851c81cf 0x20743de841700ea 0x39e00080e70fba) (w 0x4f62d085a71bb6 0x21a0c4c0fb08c5 0x21e5ac813d063e 0x107a09ec71b117d))) (q (q (w 0x209400183fb11aa 0x39c23987d9010e 0x16a42d3851d1032 0x29f446987cb028a) (w 0x156c4688b59118e 0x2b3427d85130906 0x316a001c6e11192 0xc7c09e8087827e)) (q (w 0x107c1a3851c827b 0xc41fd8027050e 0x91409e88bf0eb2 0x9ae2d28a7d09f6) (w 0x1d640188027050d 0x1cfc51442799782 0xa2c18082918e7a 0x1d646ce8031004e))))) (q (q (q (q (w 0x914135813d0dea 0x209413c826904de 0x39c3ee87d908ca 0x169453e80ef09f6) (w 0xfd639f8a248533 0x1f2c5b68c7d0532 0x23445ac88c711a6 0x13ec28984830ab6)) (q (w 0xa6637088c9159a 0x6f2202c90d1459 0xa2c15a82ff042a 0x367401880270056) (w 0x4f437a81930eb2 0x9a4137824504d6 0x1eac412879d04f2 0x1f743ec87db08ca))) (q (q (w 0x39c20285a508e6 0x120c001829914a6 0x3bc27d85130ab6 0x234c3d187cb16da) (w 0x231c53e88c9159a 0xe37088d116b2 0x6ea015c0230881 0xa6a0c9ca3b0b52)) (q (w 0x85613681bd809a 0x51c13681bd0a39 0x107a0dec7b70e9e 0x114539429984de) (w 0xabe02282ae85ff 0xe7221cc0451561 0x1141cc439d808a 0xe4e02283928733)))) (q (q (q (w 0x4a1cac0450729 0x1144fc4013808a 0x6602280188897 0x31fa00ec0450039) (w 0x114187445b808a 0x11760228c66861f 0x122a236c0451aa9 0x1146714477808a)) (q (w 0x11602281c28917 0x3a418e87b914a1 0x3a64128db1042a 0x1f5a015c47f0055) (w 0xa54071880f021a 0x1c5c05588bf0f3e 0xd1c40d86890602 0x254414382690692))) (q (q (w 0x121c23f8023005a 0xfd4231847319a6 0x3bc28e80dd028e 0x231c53e88d30f96) (w 0xc0c988cf1172 0x16942cf80bb0012 0x1c1c37080690376 0xc7445f40ab89f6)) (q (w 0x1f541f486f5021b 0x329c18088251052 0x60008951083e 0x40de80e9179d) (w 0x29f446987cb16da 0xac6024001918e 0x3bc130818908e6 0xac000881a8057)))))) (q (q (q (q (q (w 0x167c4688b5901de 0x13ec37081bb0b4a 0xc1fa80ab0a2e 0x2ec03480090e0e) (w 0xa0413f82c08003 0x20a41c6841f0882 0x121c23f880f0fae 0x9a41d982450912)) (q (w 0x21c09e8473047a 0x1c07d80df1782 0x231c07783f50002 0x2d644698b6d119e) (w 0x2ec004800311a2 0x1b840dd85a50b3e 0x2ac28b84fb0e0e 0x325417d400180d2))) (q (q (w 0x3bc3a885290502 0xc28880008057 0x1a438380bb0012 0x30141fa81888003) (w 0x9bc5e0860f102e 0xc0dd85a50002 0x2ec077800900d2 0x29f446987cb16da)) (q (w 0x1c1c37088c7160a 0x2ae18e83448003 0x1a2434882d70cdd 0x2f0440b811281d3) (w 0x42ca8c7c81f7 0xc74066400180d2 0x6f60008872819b 0x28820e1c41f0a39)))) (q (q (q (w 0x1d1c52f42158e6a 0x101210ac215145e 0x156c0778a930b06 0x1c841808dfa84c3) (w 0xc741a189511b3a 0x22bc09e88bf180a 0x1f74147826d04d2 0x160c5c2878301f6)) (q (w 0x13ec20086ed0b0e 0x2db405d80ef0012 0x231c55188d30f96 0x28ec034855b0dc2) (w 0x6f4000806904c2 0x24bc4bb8a20827b 0x2ec00485871382 0x144421d85a5037a))) (q (q (w 0x49c4688b59093a 0x1a409e84a10a3a 0x13ec37088c714fa 0x409e85a5080a) (w 0x1a2a09ec069037a 0x1c243ea80e91886 0x37c04388bf0762 0x1bc408640df915e)) (q (w 0x2544621844081d3 0x37c10a410d8046 0x3a43ea810d0226 0x2ff413682691c32) (w 0xa3c457884701f6 0x2e1449387d30f02 0x64c28e85870b06 0x4f40a285a90b4e))))) (q (q (q (q (w 0x6f405d80ef0012 0x29f446987cb16da 0x22e44688b59118e 0x1b84288855b119e) (w 0x37e519806909f6 0x183c40b84631809 0x15ec529826f1782 0x2db43e58a7d160a)) (q (w 0x164c37088d3118e 0x2ec077800900d2 0x247207dc0df0002 0x43655f892d044e) (w 0x4f61158239129d 0x183c40b85871809 0x3bc004826f1782 0x1f2c5b680df0176))) (q (q (w 0x231c5828a7d11a6 0x2c9450541bd8dc2 0x6140bd854b024e 0x1d2c3da829b00da) (w 0x2c145e088170c1e 0x231c5b687cb14fa 0x9bc1aa86e111a6 0x24ec5168193155e)) (q (w 0x37c07d81bd139a 0x2403484fb01e6 0x37e00080bb01de 0x9e4413826f04d5) (w 0x24bc2c3846081f7 0x4c45641938176 0x15ec0c9887a837b 0x1ffc61b41938012)))) (q (q (q (w 0x9e4457826f17fa 0x15e463680e70fba 0x2d6445c85130bae 0x2db43e58acd14fa) (w 0x232446388d1119e 0x1b842c9858f11a6 0x13ec0c98a530006 0x2ec077800900d2)) (q (w 0x3ea000c0df0002 0x10045c287dd01ce 0x167c077800909f6 0x160c37680690b4a) (w 0x29f446987cb16da 0x1b6c4688b59118e 0x232456685131466 0x406f84fb0db6))) (q (q (w 0x37c00085950006 0x600480690176 0x253a001c3d50715 0x37e49689bf109a) (w 0x3082073c70910e9 0x35a465140fb8ef2 0x4741d08337049e 0x2b8c1d88a928327)) (q (w 0x95464e42159afe 0x128470c83f9042a 0x21c28e826904de 0x13ec003813f1782) (w 0x22244698b6d01de 0x231c53e88c90b06 0x156c2bd80010dc2 0x307c171408780d2))))))) (q (q (q (q (q (q (w 0x17ac32580e701d2 0x39e07787510f96 0x26414b84db1331 0x1a2438882bd0716) (w 0x1d4440487e30ede 0x39c2fa869b01de 0x129c2d3851d0422 0x2e14250849d0952)) (q (w 0x13ec0a187510f5a 0x1f2c5b6806901de 0x238444488d30eee 0x231c53e88c90b06) (w 0x15ec37088cf1172 0x100c04380bb0012 0x1c42073c00107f2 0xb541a582618d3e))) (q (q (w 0x169c134821111da 0x264001849d0952 0x1eb44048b850fa2 0x1a407787510ede) (w 0x234c3bb87cb16da 0x23242c188e11112 0x21c05d80090af6 0x17c412a83f90806)) (q (w 0x231c07385ef01d2 0xe27d80010dc2 0xa8c10a83b71525 0x147434f83510942) (w 0xc0a38db104da 0x13ec07382550bde 0x22244698b6d01de 0x29f4464858311c2)))) (q (q (q (w 0x15ec00086e1118e 0x13d2001c0690ab6 0x3bc034821511b6 0x1b842c188d316da) (w 0x84406240998002 0x1f543ef87b101cf 0x1ea407383068423 0x38c3ce87970fca)) (q (w 0x14741a482110f9a 0x128424e84a90b4e 0x6dc40b82690132 0x179c60280230052) (w 0x192c31e870f0d46 0x17e42fb81430e12 0x1f2c05d80ef0012 0x29f444488d30eee))) (q (q (w 0x1a42ad857b118e 0x13ec0018513010e 0x437088c9159a 0x147431b877e8053) (w 0xa40168cd30226 0x156c04380030a26 0x3bc004806909f6 0x23242c18acd0176)) (q (w 0x161c37088c714fa 0x64c2c389548007 0xc49989c506aa 0xe00080090176) (w 0x1c09f86290385 0x9541dc8d9c800f 0x9b40a1831d06a2 0x37aa014c1471b62))))) (q (q (q (q (w 0x2812043c8790a96 0x2ec00485950afa 0x255c04cc0690006 0x53c04340e78006) (w 0x21e30e8c0d0296 0x21c28980290311 0x2f44426895d0b0a 0x13ec28a893b145a)) (q (w 0x1f2c5b6800301de 0x29f44648acd11a6 0x1c5400086e1118e 0x39c2d4810d0b4a) (w 0xa605d809900d2 0x50c18a824f0671 0x29f446987cb1b62 0x1c3a84087918e))) (q (q (w 0x624289840307f2 0x161441e8827010e 0x13ec49680df06aa 0x156c05d80ef0012) (w 0x232456688d316da 0x1b844638b0514fa 0x39c2d280990002 0xa436683a300d2)) (q (w 0x2440680290e7e 0x1952000c0990006 0x1e38984950596 0x722004c01d10f1) (w 0x644414007800e 0xfd2014c013003a 0x452980e70b2a 0x23e2000c0690006)))) (q (q (q (w 0x28a2001c2250436 0x10ea034c7350e66 0x24fa043c4a1093a 0x2662ff894f044e) (w 0x2ee00e80190379 0x7d2073c22115ad 0x2e60a780b906e6 0x220a1c7d70529)) (q (w 0x26fa004c0130032 0x17da0c4c92d0212 0x4244e441938bce 0x43c49141b7926e) (w 0x19520decb5f1236 0x724389809d013e 0x1b4c1e586768387 0x9ae31e85f88423))) (q (q (w 0x9e608a811b113d 0x71404e8197055d 0x144a140c39d0392 0x1ac45ef42978906) (w 0xaf608a817e8547 0x4c00e8019003d 0x1160ca80448583 0x112165c1151875)) (q (w 0xfec6fe40458296 0x3dc083875885ab 0xd16331872085c7 0xc4a022c01b0089) (w 0x1a2a1b9c8890bce 0x4446df438b8cc6 0x13042ef438d81fa 0x256c0818938873b)))))) (q (q (q (q (q (w 0x253c081892c87d3 0x10062f2861687eb 0x10160a5814f13e1 0xf0615787610781) (w 0x235a20fcac91ac1 0x1c1431c44618b76 0x1fd43fd8acd0f26 0xe942078d5688c7)) (q (w 0x12261d58bd4881f 0x12a608e8399066d 0xe2a264c6590c25 0xb8c232438b972a) (w 0x13d60298bce89b7 0x1a2a28bce2910bd 0x34ac60a455f8566 0x1c822c7c6f5063a))) (q (q (w 0x9d430245938d3e 0x190c71545a18cbe 0x16be34d84848b4f 0xe961d2882d1bb9) (w 0x1c822f5c3a71289 0xb7433545ef85ba 0x1a4424f868a8be3 0x59c01385128c13)) (q (w 0x18662c3894e8c1f 0x14742d2804d1c31 0x1e3442b816714e2 0x1b40b3461d89f6) (w 0x19642e946298f26 0x7d433d87288c6f 0x1e4c42886388cbf 0x18e63f487ef14fa)))) (q (q (q (w 0x13d233bc03113d9 0x1474538834f0942 0x2eb45fc44f589f6 0x160c2b98ae28cf7) (w 0x1a3616c81e48d0f 0x1a6c6a946b1869e 0x1bc64d3841514ce 0x28821e4c3c916c9)) (q (w 0x10646ed47098e8a 0x9dc6df47538836 0x18de20686368ec3 0x1a3a3b4cb3d13c5) (w 0x66c538476b89b2 0x1cfc2ca8a2a8337 0xa723b6c707158e 0xa7615c838f0772))) (q (q (w 0x106e13b841b0fd5 0x7223b7cd9918d9 0xae43df477186f6 0x10ea3bcc3610ee7) (w 0x133c239477b882e 0x1bc632d86f08eff 0x2b34419877b1309 0xfe427d885710b6)) (q (w 0x1e0e58286f68ef7 0xcc44c887e90806 0xc5c12c85e708b2 0x1e6612b8bc68f2f) (w 0xaa3cecb110a35 0x116414386f719e2 0x9bc18b82591022 0x106e0a3841a8057))))) (q (q (q (q (w 0x1e8e12c83f915e5 0x1dba3d4c2f90515 0xe943bd8b3b082e 0x105e1fc84fb09a6) (w 0x2fca3dbc08317d9 0x1f2c3c147bd89aa 0x9642fa888f110e 0x1e8a3c1c3170bce)) (q (w 0x2aa3f1caf50d46 0x9bc1a940ab9506 0x2cec5d9875286a7 0x20cc44b89408ea7) (w 0x179c42b885b1112 0x1fee09f8a708fcb 0x196c27d85950ea6 0xdcc38288f31c76))) (q (q (w 0x224c44c88971112 0x2d9a1b9c5e717ae 0x80c4ca4705841a 0x9fc5b941338266) (w 0x217c3ca876302ce 0xc5c3a9ca710f3a 0x200608484fb0272 0x29ac403c20d1b85)) (q (w 0x2bd2406c20d16ba 0xffc28948138d46 0x1fbc57788510c3a 0x9645b9461d96e6) (w 0x38143fa846315de 0x187240cc1090272 0x42427d82590f46 0x59a30ec3170272)))) (q (q (q (w 0x217c5b9879504fe 0xc5c53886390f3a 0x1e8e08484fb0272 0x1e2a28bc51714e1) (w 0x9fc3eb8167047a 0xee41a78b7304a2 0x206423186390766 0x42427d8139062e)) (q (w 0x9641fc87e2847b 0x8f611e87a28c73 0x187608487970c39 0x66a16ac3e305a9) (w 0x18720cdc5a90776 0x2df211ec23d0ada 0x131c598461d9822 0x177c2bc856d00e2))) (q (q (w 0x217c3ca810702d2 0x16545388a7d10e2 0x115620584548f47 0x190434886330515) (w 0x1d5c3a887d514a2 0x22e4198811101fa 0x216c13687cb0ec6 0x1e741d983b910be)) (q (w 0x3bc27d89870a36 0x1dba319c259062e 0x100c5e7476f81de 0x29f44288b3b0a26) (w 0x1dbc19887e90fde 0x13ec12c831701de 0x2de05b82ae8edf 0x294051846903ee)))))))) (q (q (q (q (q (q (q (w 0x6540cc88d70b96 0x26b40e281c9032e 0x100c2cb87d08b97 0xd241d983b90602) (w 0x21446e6868f0a26 0x1fbc5418aa31172 0x3cc19887e90fda 0x126433084c70b96)) (q (w 0x49c0a3813f0ede 0x24e407785150c66 0x15f44ad8aa912f6 0x13ec12c83171456) (w 0x18e22cbc7390002 0x296c5158597082e 0xf3c1ee83d30eda 0x1cf439f8ac70e5a))) (q (q (w 0x272c077870709f6 0x1ce4000893906aa 0x66e0a2819a8b97 0x1ce400085cb1471) (w 0x51c136879c8b97 0x18e61158c48828f 0x66a3cec1270a35 0x3cc6d647e3862e)) (q (w 0xc143b189150662 0xebc6e6836f11ea 0x198426383a70b2e 0x4fc2be876f12b6) (w 0x14543198259024e 0x1cf452d872d0b96 0xc5c0a3873f1456 0x25ec11084fb0eda)))) (q (q (q (w 0x24e43838ac70fc6 0x1ce451c87390002 0x19842d745978002 0xed439287230cc6) (w 0x15f4426895a8b5f 0x1dbe046817a8c67 0x272c00086331455 0x1ce439f89390b2e)) (q (w 0x1e740c145978002 0x1da41d2806d0ef6 0x134c27d841707f2 0x24e407786391472) (w 0x1cf452d876d0b96 0x1c1c0008ac71456 0x1cfc2cb84350aa2 0x272a20bc7390a2a))) (q (q (w 0x28ac20b85518c66 0x1ce400089390e7e 0x165e04689f0882f 0x105c39c8001149d) (w 0x225c71d86f6882f 0x1fd43fc88890f8e 0x172e18b82590bce 0x293c07783731471)) (q (w 0x1cf452d873f1456 0x2c145518a9a86e7 0x1c1c1b98ac68c67 0xdce00084170e72) (w 0x261a20bc32906b9 0x56c1ae46398b2a 0x308c1f447698e72 0x1c1448a815b01e6))))) (q (q (q (q (w 0x13ec28d885f0f2a 0x27432a871287d3 0x2b446b80cf0dfa 0x20544f884e509d6) (w 0x1b3461181210232 0x145c104806d12b6 0x1c1448a83e91bae 0x146c4bd885f0f2a)) (q (w 0xf743b481391552 0x28241b984fb07b6 0x1cfc515873d0eda 0xf763838ac70e72) (w 0x293c1b9823d1395 0x1ce439f8a2b13de 0x245211ec707158e 0x25ec1d7820d08da))) (q (q (w 0x4e455489870f46 0x293c079833b0642 0xfa636689ad13de 0x11b41d781390c71) (w 0x48a31cc915135a 0x10419d8197033a 0x1bfc1df832106f2 0x4cc406897b0c72)) (q (w 0x8f41f486cd02b6 0x1cf452d876d07ba 0x1ce41b9873f1456 0x3122020c707158e) (w 0x1cfc5158041074e 0x2a3a020c0010e72 0x145c42d88330a22 0x134c042813914e2)))) (q (q (q (w 0x1cfc3b68a5b1456 0x1041b987390e7a 0x24c2cb40418002 0x6762e58e1c8267) (w 0x18da11ec6fd0e25 0x1394068437384ce 0xfa645a868a87bb 0x165e70e87f71a81)) (q (w 0x2d2231bcb5b13c5 0x94419646398cba 0x1da608d8b8c8dfb 0x2cca3b6c53d11d5) (w 0x6ac073477b8b7a 0x1e8e1f389de8f3b 0x14a21f1c3e31209 0x3bc6fb452981de))) (q (q (w 0x9c61f282709033 0x360a1e0c3990781 0x16e4111481b8b3a 0x20761f28e188447) (w 0x169a05cc0150171 0x18ac65245a78c56 0x18e63168638903f 0x103a410c2751341)) (q (w 0xecc2c7440f898a 0x1bde12c86f68b1f 0x13d2242cca30909 0x13413844f581de) (w 0x88e2a0822284e3 0x11205cc4710171 0x2144d74045822a 0x208e1fc851288e3)))))) (q (q (q (q (q (w 0x11461f9840d08a1 0x20a6267807d1bb5 0x20fe58287c70ded 0x1a2a230c5b308c1) (w 0x33c43034841857e 0x10ec414843c9097 0x215e0cc81f09053 0x1faa42dc2570661)) (q (w 0x107e09c841f0d46 0x217e49081031285 0xe6e366839b0555 0xf7231bc6370515) (w 0xb5441443dd816a 0x72430e87129053 0x1cec1d586cd12c2 0xfa669d83e88c3b))) (q (q (w 0x21439dcc7b02d5 0x27244608a3690c3 0x21ce22580d490df 0x1a4243ac0b503e9) (w 0x1f5243dc2bb0566 0xcba1c1c37d0706 0x142400e48998632 0x167c280851a8a13)) (q (w 0x1a3c32386828a03 0x20f452884cf0d22 0xa0610c82808c8f 0x36d42ef85711995) (w 0xee41348b408ae3 0x186c25f806a8d07 0x2b4068442d885a 0x22be12c85f49147)))) (q (q (q (w 0x1d5a460c7d718ed 0x3e61c180f90216 0x3712085c3171a3d 0x1b821c1c31704de) (w 0xa841e648cd9bbe 0x205c6f148d5853e 0x356c44787cb0ec6 0x9bc18b82590f06)) (q (w 0xd3c350884a8f07 0x4e420f86a50fd6 0x242a20fc26f082a 0x11e41f747eb8106) (w 0x1f2c13781a49097 0x236e1d987d4834b 0x239e12c8ca30349 0x2c144648889181d))) (q (q (w 0x23ae46788b9118e 0x14661f283e70a31 0x1bc22f5c3a30bd5 0x18ca378c9a70d3a) (w 0x33f44c148ed84de 0x243632d8de0920b 0x35a22dc4eb08b5 0x2240bd491187b6)) (q (w 0x1f41fe89e2924f 0x14643fd825c80fb 0xff63f08a5684bb 0x146638f82e10cd5) (w 0x14924a0c26716ad 0x18b41de413f827e 0x1aec30d43bd8c56 0x254617286dc8a4b))))) (q (q (q (q (w 0x4a4abcc610361 0x2f624bbc4e309d2 0xc1431a49858462 0x38607088c68c6b) (w 0x16ba4cac47b1079 0x14f429845af9612 0x22bc51949a18b6e 0x292c26983bc915f)) (q (w 0x26443528af4934f 0x1b724efc25907f2 0x18b461949e59626 0xfe457349ed8c5e) (w 0x27e6357853093eb 0x1842502c10902c9 0x9a453b4a418c42 0x62e0c587ce94ab))) (q (q (w 0xd3a52cc63d0d15 0x3d40828a550a1e 0x9d433d4a67862e 0x1aac151467b8772) (w 0x184c5a986108547 0x10442a8a6094d3 0x342421f4a6b92f6 0x23443ca8b5902d2)) (q (w 0x35644e04a7391a6 0x81c39d4a7796d6 0x2a2602089bc840f 0xa2a549c4230a61) (w 0x9640428b9f05a6 0x2ac61fc8cc685a7 0x2a4e2da853d1525 0x752564c07f1c45)))) (q (q (q (w 0x343c01483eb08ba 0x14f400c801d0026 0x2b4e0208cc28053 0x14c456bc6c10c35) (w 0x35c45a04adf8dae 0xeec3d2835095cf 0x27e635489f89613 0x562588c1271219)) (q (w 0x1b5c1b585310b72 0x1acc6144b138a7a 0x2cce0068158962b 0x14cc29b85650ba1) (w 0x166433087248acb 0x8ee11d80d69677 0x179c49a865b0dcd 0x2544dd46e78c7a))) (q (q (w 0xe5c6704b3d9202 0xe1437e43978dfe 0x2d262b784648dfb 0x1ae635c86c50a61) (w 0x2d461f683ef0a61 0x349c4728d6916f1 0x2d4e2e281f091cb 0x1bc2268c4d11849)) (q (w 0x2a3c4dd4b578b2a 0x1a844114b5b96d6 0x93430b4b5f93be 0x264c36b84250492) (w 0x356c15b828496cb 0x222446987cb04aa 0x3941eb4b679192 0x38c41a8834b009a))))))) (q (q (q (q (q (q (w 0x2db4137882100ee 0x9245f740778f96 0x18342d643d7849a 0x208621283d68c1b) (w 0xc5c07e81110485 0x12ec25f8c3e8487 0x19a5bec1f50daa 0x203c1c7406781fa)) (q (w 0xae42be857b18da 0x2624481833106c2 0x234c3b183171346 0x6944cd4bad8dc2) (w 0x1b8446988c7160a 0x15ec4d84bb39346 0x26b45e3c739177b 0x2f462bd8996979f))) (q (q (w 0x21fa5eac0411779 0x219c3c1863d0e86 0x4400d87391362 0x2ecc4f84bd9802e) (w 0x5c00d801117b2 0x10ce25784329767 0x21fa257c0011325 0x2a1c54889970e8e)) (q (w 0x24840008aa50776 0x264e00d80170022 0x47400fc587003d 0x265c2a0823902fe) (w 0x220455c89930af6 0x24844c183550002 0x264e00d80170022 0x21f44d8873517a1)))) (q (q (q (w 0x445d989b11326 0x24124c9c0170036 0x2f464c183a30d9a 0x1b2c4d885871a15) (w 0xd545e88993135a 0x264e4908bb31306 0x21f25d9caa50a65 0x21c5714bd98e6a)) (q (w 0x2fb61c388d897bb 0x267a5f7c00113e1 0x319432d865907ae 0x2d025fec72d136a) (w 0x220c6cc8601175a 0x1964251861b08ca 0x92400b80110036 0x10344d18989049a))) (q (q (w 0x2eb634d83ac8c03 0x180439689b50e3e 0x2ff435486cd115a 0x10344a1804d074e) (w 0x15f42b689e31362 0xfe42bd8b7b0af2 0x234c5b68bd51102 0x231c55188c91112)) (q (w 0x234446788b916b2 0x4400d88670dc6 0x18065e784d3002e 0x207a5e7c3b31829) (w 0x1c8434483b30772 0x2d7e0848b5e97ab 0x264c03d8b311c7d 0x15e441e88270842))))) (q (q (q (q (w 0x21c220804d0bb2 0x1e545ac856d16f6 0x437188d311a2 0x219c1fc8bc713e2) (w 0x262400b80110036 0x21e30084d31346 0x1b3c30b84b90c25 0x9244c9899f0c42)) (q (w 0x231a124c2a5049a 0x266c25cc6db1956 0x358c4c14601936a 0x92c079810910be) (w 0x107242fc15b048e 0x10764d189891972 0x180e3028c350c05 0x42442f86cd1305))) (q (q (w 0x1806396860090bf 0x217c0f686151159 0x4400d804110ce 0xd545e8485f802e) (w 0x12f45d94bc79306 0x1cb44da867d18aa 0x151437088c71546 0x208432c885f1242)) (q (w 0x2204300899f084a 0x263c152867f0082 0x6c00889f1010e 0x3632300cbbd002e) (w 0x3fc4c189430742 0x217e12580f3020a 0x250e36585811a15 0x4e44cf84771101)))) (q (q (q (w 0xe141bf81670dde 0x34ec46c878d1126 0x263c3008867049a 0x6c00b8011010e) (w 0x260c1ab89428ddf 0x180403c885f0dde 0x222457088a48ddf 0x220a42fc25f15de)) (q (w 0x4e4440847717ae 0x1e40b3872b136a 0x6c42f878d1126 0x263c12680170022) (w 0x1bbc4d88601010e 0x2f42395c99b020a 0x1cac4c1885f86ae 0x1bbe30086ef1362))) (q (q (w 0x1804395c32910bd 0x217c31e89b090bf 0x5c008801b10ce 0x2d944cf46ef8dde) (w 0xa1c0b3826f0272 0x1fb43f787c70f26 0x97c0828317114a 0x2c7c143479380f2)) (q (w 0x220c18b826f114a 0x97c03c87930c42 0x1bbc456810510ce 0x263c00b80110036) (w 0x1fb2377c601010e 0x1e4e18b87e9107e 0x20fe310804116c9 0x266c12c879316e5)))))) (q (q (q (q (q (w 0x1cac456883f1106 0x2ef400b80110036 0x1bbc3008087131e 0x263c300867f0492) (w 0x1d144cb4087810e 0x15cc26d4249810e 0x180615c8d7e89b7 0x9645af8af116e5)) (q (w 0x165e1dd85968ddf 0x2edc5e38123067d 0xca415282470496 0x6c00886cd0e0e) (w 0x10944d0867c8247 0x1aa454982a51042 0x7c4d8424b8d5e 0x5c00d80110246))) (q (q (w 0x26d432d8956803f 0x103421287351106 0x258c29e85b90a66 0x21840938131131e) (w 0x27c404389971b6e 0x5c00d80110492 0x1cae2128b128247 0x1bb4410c7351369)) (q (w 0x266c0438997179a 0x27c437188c911c2 0x5c00d80110492 0x1a8c2888d86907f) (w 0x220c5eb89b490bf 0x263c29e836b0e6a 0x5640988167010a 0x56c043899712d2)))) (q (q (q (w 0x250e00d80170022 0x92c350882310d9 0x24d46bf899f07aa 0x1f6443585ad17c2) (w 0x72c39a89b51be2 0x3cc38685731286 0x19fc48283370d5e 0xca44d18989048e)) (q (w 0x1e5431e837b0a2a 0x160c4448acd11a6 0x2a8c58288671192 0x9244f886e3118e) (w 0x265c00b801b0022 0x18045f0424b810e 0x21ac10985ad0c6a 0x26246f887d90f56))) (q (q (w 0x234c3e580871346 0x4412489f10dc6 0x20842d6c0170036 0x145404389970396) (w 0x15cc38681230b06 0x2fc48841238c7a 0x2144c7866d09de 0x2b240b388bb00da)) (q (w 0xa9409189690262 0x234c3ca8087132e 0x4412489f10dc6 0x2082091c0170036) (w 0x1d42152cbf50776 0x37c42d68b8515a2 0x1cd43868573136a 0x41c07b885f054a))))) (q (q (q (q (w 0x160c119824b0246 0x1b8c4698b6d0f2a 0x21c4cb89a31312 0x27c428a801f0356) (w 0x6c433863d0492 0x48e41f80170022 0x265c091873f1361 0x4746814123810e)) (q (w 0x48c123892106aa 0x9244f884af003e 0x7e00b801b0022 0x25a2091cd6710cd) (w 0x91e2c685b9128e 0x265c39f81231361 0x27c400f88ad010e 0x5c00d80110492))) (q (q (w 0x1b4429f8530803f 0x99c30d8882810f 0x36041a886590cb6 0xfb41f8853b024e) (w 0x2c0a091c01f07de 0xe72124c54102a2 0x92e29884530b1a 0x196c6a081df1b01)) (q (w 0xadc69f8ae283bf 0x1a2416c869b06d2 0x196c319868f174e 0x22ea152caa3160a) (w 0x71418281eb1752 0xbe41ef817902ea 0x88400f846f0cfe 0x184433f862682eb)))) (q (q (q (w 0x220c0ba868f0cb2 0x21e416083a7054a 0x15ec2bc856d0afa 0x1b6c46388cf1172) (w 0x17444f8886d09a6 0x15042a385451bb2 0xfb41f0884507e2 0x7c234847508de)) (q (w 0x5d62c683af0e2a 0xa9628a83bb1549 0x220c37188ed118d 0x14dc36886d713e2) (w 0xa9400f83ef07da 0xb0429381748583 0x34fc63641758b1a 0x26ca160cba70d36))) (q (q (w 0x1c6c2c8859917aa 0x1a2415b87d70582 0x2c1455188b91ba2 0xee432d88c7119e) (w 0x220c36d84d30766 0x1b5c6ec89f110da 0x14ec2a085470a8a 0x211415281750a66)) (q (w 0x11bc1f783ed07c2 0x5d600f846908ea 0x1a2434782b715c5 0x16442cc85d70af2) (w 0xee41d983e1108a 0x1b8c46788b90cb6 0x1b444f886d71106 0x8542508c8e854b))))))))) (q (q (q (q (q (q (q (q (w 0x1a243478487056e 0x23445ac865b0772 0x156c37188cf1172 0x133c262860c8583) (w 0xb061dd855b0582 0xda607b81070ead 0x376429e82c110d9 0x14541f08845054a)) (q (w 0x7c234847508de 0x1b444f88175110a 0x14ca152c6d71106 0x163400f83ed1622) (w 0x220c36889f1054a 0x23b444142a58dae 0x1b7446382a50dae 0x143a152c6d113e2))) (q (q (w 0x9bc0428a8f1072 0x1a2415b87d1121a 0x234c3e584d31ba2 0x233c45c88d116b2) (w 0x14ea160c65b0db6 0x37642dc839d9622 0xfb41f088450582 0x11a423a846f07de)) (q (w 0x5d444282a5003e 0xeec4b483b90766 0x1844178867c8583 0x21c31345278c2e) (w 0x21b2043cb130b72 0x16b61f884770dde 0xc045288b6d14cd 0x1b8430a8aa111a6)))) (q (q (q (w 0x22b412c85ad13e2 0x25a40438dd903da 0xf8442283b30776 0x14541f7846908ea) (w 0x149c4338175110a 0xfb42378715054a 0x99c33f83f1003e 0xdec00183de810f)) (q (w 0x185468f86350202 0x1f2c3b1835d04b2 0xebc4f886dd11a6 0xca4043861b1ad6) (w 0x11bc38a82a510ce 0x19fc1f8801f07da 0x25a40ba8885062e 0x5d444285ad0776))) (q (q (w 0x1d14700408790ce 0x14540f645ad8a2a 0x221404388ad0c03 0x1cac313471b82ea) (w 0x22b42d6871b1bb2 0xfc433f8527010e 0x11d423783ef07da 0x221438a801f08d2)) (q (w 0x3492043c2a502ea 0x21e42988aa30b1a 0x1b7439f853d118e 0x16b4160886c8b5b) (w 0xa9400f83ef07da 0xb0604388830cb6 0x11bc160874511ad 0xb0600f846908ea))))) (q (q (q (q (w 0x37640ba86011109 0x11d4234846f0582 0x209c30142c1803e 0x15ec43c45ad907a) (w 0xfbc1f6839c8e37 0x21c441801f054a 0x18cc1a4890c873b 0x1b74463839d0b1a)) (q (w 0x21e21cec0871106 0x220c2c689350e72 0x11bc1ce88d7010e 0x2a8c00f846908ea) (w 0x14ec093891e8e57 0xfbc1f68a830e56 0x7c0438883054a 0x1cae16088ad062e))) (q (q (w 0x2db444b88f51535 0x1e645c447ab8ff2 0x21141a781350256 0x3892410c31707c2) (w 0x150c4368839810a 0xfb429d8b51024e 0x16343d5483f87de 0x1fa41378821107e)) (q (w 0x22141d9872b0f16 0x21c44182a502ea 0xe7446b82c1115a 0x7c234847508de) (w 0x376439c871a810f 0x11d4234846f0e8a 0x1e940914175803e 0x163432d88830dae)))) (q (q (q (w 0x27c404387230e42 0x9bc44142a582ea 0x163409186d70696 0x234c5b6869f010e) (w 0x5d44f882a50dbe 0x186c13382e48247 0x1c9444186590dae 0xfc436f81231a82)) (q (w 0x5d44f8808707da 0x1b6c4f84087803e 0x21c4788afd02ea 0x48e1018a04810f) (w 0x37642bd872d10f1 0x5a4036824a82eb 0x2344093879510ee 0x2f62125c53711a6))) (q (q (w 0x11d42378175010e 0x21c43e801f08d2 0x5d65698878810f 0xa9626c83050d21) (w 0x11bc2bd87451bb1 0x2fbc00f847508d2 0x11bc23a80871986 0x21c0ba801f08d2)) (q (w 0x7c234846f08ea 0x11c45cb8822810f 0x9a410a417589f6 0x17e41958b788583) (w 0x2b3444488e11046 0xe2c571439d87f2 0x16242bb83810712 0x33d433087268703)))))) (q (q (q (q (q (w 0x1d5c3a88c6d0faa 0x34921f8c5790eb2 0x1f52234c0f10cc2 0xe045e6446f9602) (w 0x238431e86ed1be2 0x22e44638aa31192 0x13466c4381919e 0x134c5bd89e3146a)) (q (w 0x11c61fc85790ada 0x228a23ac0f50e9d 0x10468d45778116 0x1c6e1378b7e8d3f) (w 0x12d606c84b5019d 0x14ca393c5bf03b5 0x214539472b999e 0x20fe2f389909043))) (q (q (w 0x21ae03981351979 0x2072451c37f14a9 0x85c02248d78942 0x1ac6358834c808b) (w 0x1dfa41fc259107d 0x16c40ed477f898a 0x1b962a386e483b7 0x13da0eac42503a9)) (q (w 0x108c00944f78962 0x11ac1b8445d88ba 0x244608d817c920b 0x259248fc2f7017d) (w 0x198434349218776 0x54c0a688ac926b 0x250e39c89cc915b 0x1f6467a86f3174d)))) (q (q (q (w 0x16b24c4c825104e 0x12122d6c5791826 0x5545a8448584aa 0x10824cbcd2302ae) (w 0x134c5bd89e300ea 0x2db444a899c9343 0x267631e88ea912b 0x356a4d1c0831c61)) (q (w 0x26ce3208b390566 0x270a4dac57b1285 0x2816206842518ea 0x272a539c57b137d) (w 0x136468649b5936a 0x2e12382c20d0e0a 0xc7452a4a939992 0x2a961828b209537))) (q (q (w 0x2b4e1d983b901f5 0x10944dd8b6b16d1 0x22544784ae1881a 0x180a44ac72111ea) (w 0x1d7c53646039312 0x262610689008ebf 0x272c4da8745137d 0x2732578c001136b)) (q (w 0x12fc48f4afd94e6 0x247e00089bc897f 0x151453d4b018a82 0x834102892312ca) (w 0x13843b680ba94f7 0xd761ae83de9607 0x3824a8c26f12a1 0xeec09886df1b4e))))) (q (q (q (q (w 0x19343348e1a81c3 0x9545714669990a 0x198440f85f307fe 0x27144db85af0cc6) (w 0x1bcc34d87251776 0x232444483bb0e46 0x29bc4a189cb0db6 0x25442f882e487ff)) (q (w 0x26dc24f87d91152 0x302172c9cb138a 0x13c422988ad084e 0x17ac4808b3d0ed2) (w 0x15f40fc8205128a 0x248c2a282e50bbe 0x1bcc392898301c2 0x273454483bb0e46))) (q (q (w 0x272c36d88d110ee 0x3064e48a6f1286 0x14f40ea89511385 0x2dac1fc80c1137e) (w 0x272c4e68a890776 0xffc4e48a6f1286 0xaec33440c187e6 0x26dc06085f30bee)) (q (w 0x1a6c3928bbb138a 0x22241dd87230de6 0x250c4e586db1192 0x1a6c18983ff14de) (w 0x232444483bb0e46 0x29bc4a189cb0db6 0xb966568c568183 0xffe2df85c50175)))) (q (q (q (w 0x231c09381d90c65 0x2a2413786e1119a 0x76638389431396 0x34e22f8c08d08a5) (w 0x12341ff46338126 0x28144b2853308a6 0x1cb438989cf0182 0x15f42ec83f30bd6)) (q (w 0x2b345828aa30a26 0x3cc37188c9118e 0x27044c1863302fa 0x141c27c86af0d7a) (w 0x1c1c4a189cb1512 0x15dc1f7466983f2 0xffc04f84eb1a3a 0x231c5828a050a66))) (q (q (w 0x240439689cf0dc6 0x80c106894512ca 0x260c33489230412 0x272c54485071382) (w 0x19a60fc87071286 0x65c092844b18e5 0x27c27581c70386 0x10e42258ba28387)) (q (w 0x2d40f781f5032e 0x25940e180bb09ca 0x80c48089450bd6 0x14844918a7b0412) (w 0x260c33485450a46 0x141c35786bd0cfe 0x7be0fc8a890a0a 0x2ec048809b07b9))))))) (q (q (q (q (q (q (w 0x25940ab81c3010e 0x82410189450bd6 0x1af433f89831246 0x7e428285070d5e) (w 0x14b42958a7b1202 0x1da21eeca8903de 0x25940ff89450bd6 0x24041ee8151115a)) (q (w 0x7bc296852b14f6 0x1a0f7ca8903f2 0x1caa003c6af0d7a 0x1c08d840b115a) (w 0x141433f80bb08ba 0x2a2428386330a8a 0x1e11583a71306 0x123408d8c4d08a5))) (q (q (w 0x1c38989610922 0x1af433f83a70456 0x141c31985450d5e 0x1e5b789831512) (w 0x1c5c3ea831d0f99 0x30c4344818d05ae 0x1c4c31d85d70b3a 0x11ba16bc6af0d7a)) (q (w 0x31741c882d71776 0x1f746bf87a1101e 0x195424c82b118da 0x19fc4e289b70176) (w 0x234c5b681ab0a0a 0x233c45c88c71546 0x2a242b686e30af2 0x273c1d386bd0e26)))) (q (q (q (w 0x272c3578b6f0e5a 0x1c49187071286 0x2bb40e1896485af 0x260c5ae80e11202) (w 0x248c28386bd0cfe 0x1b8c4688877074e 0x2dbc39689cf1512 0x250c4e581ef000e)) (q (w 0x7be16b86af0e0e 0xbe410d843906b9 0x175c2ce8c3112ca 0x260c16b865103de) (w 0x273c37188cf1172 0xe9c35e87130e5a 0x250c4e5800716de 0x1e54b86af0e0e))) (q (q (w 0x16b2070c59d01c1 0x262412541ef8ada 0x302125c4071a3a 0x270437188c71546) (w 0x167438389431396 0x1cfc4df872d139e 0x2a246308a048183 0x272c39689cf1382)) (q (w 0x76216bc7071286 0x5441b589c31292 0x273c003867f1512 0xb5c06089650e5a) (w 0x131c1d38c6483b3 0x11ec2f3860316de 0xffc35489c31292 0x14cc29b836b0b1a))))) (q (q (q (q (w 0x2a2428a89c5136e 0x2594003867f086a 0x2a8c58282d70182 0x1b8c46788b9118e) (w 0x273c4e0873f137e 0x1c1c4a189cb0e5a 0xda40c7875486bb 0x117c2cc8d350f3e)) (q (w 0x180c3ea8209196e 0x7bc2d080530686 0x23340ef84d1179e 0x25242f38c751366) (w 0x14544e289b71386 0x2db416b867f086a 0x2c14464888911a6 0x234443b88c71546))) (q (q (w 0x26fc37188cf1172 0x1cb44e789c10e7e 0x840ec8923024e 0xd740ab8155010e) (w 0x272c54480c112ca 0xffa0c7c7071286 0x63c36b85310496 0xd740ab8155010e)) (q (w 0x3044b280071512 0x76449186e305ae 0x250c4e5873f137e 0x166447640c18e0e) (w 0x273c4a484d10c06 0x14544e289b70e5a 0x179c544867f086a 0x22e44638aa3160a)))) (q (q (q (w 0x26fc4e186e3119e 0x250c4e589c10e7e 0x119c5f4418f8e0e 0x26fc07089e683b3) (w 0x3042a289230e7e 0x1c1c4a189cb1512 0x7ac0cb887283bf 0x25142f5809f038e)) (q (w 0x13ac11289830afa 0x21dc2c68d851202 0x151449186e311a2 0xffc39f89bf0182) (w 0x1c1c4a189cb1512 0x70c05a80ba83d7 0x1bfc0cb82a303e6 0x260c186844b0872))) (q (q (w 0x7ac29d81550cfe 0x7e4003818f0dae 0x312c10689010bd6 0x1cfc4df8209128a) (w 0x2a2406085451246 0x31ca05dc1df12ca 0x240462580bb08b6 0x7e4104820d128a)) (q (w 0x1514491873f137e 0x55c0aa80870182 0x63c36b81eb0a76 0x2a240ef8965000e) (w 0x1bc2cc8b308177 0x86c5c6890116ba 0x3cc08181bd0bd6 0x15e42b68cbd1b6e)))))) (q (q (q (q (q (w 0x55404380210176 0x7ac29d812702ae 0x273c37188d110ee 0x26dc0ef89650e5a) (w 0x1cfc4df8007138a 0x1b5c06085451246 0x250c4e58a89031e 0x2a240c784250e0e)) (q (w 0x1c39e89c8800f 0x1be28c8722800f 0x1c7c05dc4a30875 0x1082060c5990986) (w 0x55621d8441009a 0x17e20c7c42f1b2d 0x33d42b841c38572 0x67e0cf8c5083bf))) (q (q (w 0xc24225839516e1 0x7be261859a83d7 0x83644488e116f1 0x8b4007811b1209) (w 0x270431e8a768497 0x208a151c889159a 0x2b341fc863d0eb6 0x41423a42d79112)) (q (w 0xf760a88ab286bb 0x12dc29b844d1a5d 0x4140128aea87ff 0x13ac2bb4407973a) (w 0x1a2c13384c8889b 0x120c1f1445b8512 0x1a844c843e38a26 0x11be043887e88bf)))) (q (q (q (w 0x11d60428d950dc1 0x2a9a264c01f1351 0x1c0c5d845198f96 0x464090846e8a43) (w 0x14ae2c389588a47 0x272a296cb011395 0x53c4934571923e 0x22ec18881a28aef)) (q (w 0x10ec03680830982 0x1b844688b5919ca 0x10ac4c780bf07f2 0x19c41eb8c8d081a) (w 0x22144c9899f1336 0x93400b80110036 0x11d20d1c01f1352 0xf5c4cd840d07f2))) (q (q (w 0xf5e00f89a90ce2 0xf5c2d0ce21133d 0x21b464685a087af 0xf141d781a307ae) (w 0x93400b80110036 0x7c4d483c712c6 0x36ba00fc2ff095e 0x68e6da85df0ade)) (q (w 0x1f6417184fd0a25 0x7ca126c8251056 0x1b4437242ff832e 0xf5e1148768878b) (w 0xe5a257c6cf1481 0x14f40ea4397877e 0x14b63a2852c83ab 0x265a2d0c5c916f9))))) (q (q (q (q (w 0x139c58145ad8dae 0x148635d85208b93 0x1bda2f5c62d1181 0x11e40144603862e) (w 0x7ae11781ea8053 0x16ba121c0ef0485 0xba405f44799946 0x273205fc0d901a2)) (q (w 0xd3a174c93b0212 0x11ba231c31708c6 0x219441d45af8026 0x167c03746518c62) (w 0x195650b88b108ca 0xe145aa82bb1631 0x232447088d30ec6 0x19c60208a108cd3))) (q (q (w 0x5ac0b4813505c5 0x1d641718da882d7 0x1ce0b5807b00e6 0xa1203dc8e91461) (w 0x1634691416b9952 0x10442a8a2c8d53 0x4360ad810d0472 0x1b960a68153113d)) (q (w 0x69a1b1c3631585 0x27c22646f7823e 0x9c0118990889b 0x116458c82870f26) (w 0x9642f3831704de 0x146c25082c08e2f 0x29f46b08e05069e 0xb0609c83171506)))) (q (q (q (w 0x4e46b088d70a35 0x1e408381668e57 0x10c625084308eab 0x1d6e24f849d1a49) (w 0x215a334c6690dbd 0x450e4769842e 0x1d543ac479f8a82 0x28ec3cb8a468f9b)) (q (w 0x21ce049891090cb 0x28ea43fc5d51559 0x196c44a48b18dde 0x1fcc1a848bb84de) (w 0x41430147f39702 0x1f1c3fa8aef1bc6 0x2b2a3fac7f9112e 0x2bca460cacd1112))) (q (q (w 0x2c1454048139026 0x233646988c716da 0x117246bc26f0dc2 0x151468848e992ce) (w 0x24460008a60920b 0x45c43c491f90fe 0x9bc2314927823e 0x1d9c6f144638272)) (q (w 0x36641d28c6c8ecf 0x294c5058c0d15e6 0x247c51684fb13e6 0x177c064868e874b) (w 0x200a064c8711166 0x29441a4869b0c82 0x2eec59d871f07e2 0x29f4551868309ea)))))))) (q (q (q (q (q (q (w 0x1d443d680c91506 0x51c3f1811101fa 0x96418b84fb0b2a 0x19842b68c190afa) (w 0x4fc52840c998da 0x22e45388bbb0d1e 0x1fb42018a7d1546 0x3246f18af30fd2)) (q (w 0x13ec60c8c6d0cc2 0x15b412c8595062e 0x29f412e8a708193 0x378c57987e90806) (w 0xc5c27d81471b32 0xe9421a80c904b2 0x294c0ad8a3b04b2 0x28b42ca814713e6))) (q (q (w 0x32618b84fb123e 0x24ec17481390ea5 0x28b427d85950192 0x3264e68317123e) (w 0x299209fcabb1221 0x32409f41478e5e 0x44401581468193 0x100c3c9402b94a6)) (q (w 0xac5798331027f 0x172c5e0834f0272 0xc5c20d826f1222 0x9c1f1402b89f6) (w 0x1f1c4288bc1050e 0x1fa43f687ef1506 0x106c1378af30662 0x366a013c4fb062e)))) (q (q (q (w 0x51e488854f024e 0xa1c14283050a51 0x2a0c0a3834e84bb 0x3f44ae825d0f82) (w 0xba4084810f0222 0x282c015802701e6 0xc5c064841b04de 0x2b1a013c4fb139a)) (q (w 0x244436c802716ae 0x15a448f8a2d0192 0x1d0c4884027939a 0x9e0138a5d0057) (w 0x25f2064c57d138d 0x2aa448b83af08da 0xaac09c8705130e 0x15f406487f11276))) (q (q (w 0x26c456383570b2a 0x9c35b891f145a 0xac52e89110db2 0xae0648a2c804f) (w 0x1732064c11d0eb9 0x95c3ac41478126 0xe963cf8d1884bb 0x3e658c80f915b5)) (q (w 0xfc6047808910f1 0x106e0a9814d10f1 0x1ef227ac21f0aed 0x15144924569981a) (w 0x15f4516457782a6 0x4742a085cd92ba 0x9c50e817b0306 0x1ade37c84208bbf))))) (q (q (q (q (w 0x1b6c4688b590ad1 0x1ada2b4c9171416 0x2fcc21f83f907f6 0x1ade3a38a5c87f7) (w 0x209c1fd46f989ae 0x7721fdc83d0f72 0xfec25280c5035e 0x15d40fe86f9087e)) (q (w 0x16341dd895d0b0a 0x5fc16f897d023a 0x1f2c3d3877716b2 0x234c46885410492) (w 0x245c2b486e1145a 0x177c03683f100ba 0x27cc52985771416 0x11c00a8a650652))) (q (q (w 0xd540138a1d02a6 0x61401b841a802b 0x21e202ec541074a 0x544629817b006e) (w 0x69c02e8a2d19de 0x9c50e895d0fe2 0x15f41aa8015124e 0x1d641548a3a80bb)) (q (w 0x1a8c18f826d05aa 0x16ac2d1834d06a2 0x25f40108a0b0776 0x49c0a8841b028e) (w 0x15041d281851912 0x27cc529805d145a 0x544938027143a 0x232444488d316da)))) (q (q (q (w 0x1761aa8a650dba 0x25f4062c3bb1529 0xaa0a3c12702a2 0xd5402e8147074a) (w 0x234c4638b6d1546 0x29940138a1d0dba 0xaa00ac015124e 0x5fa00ac0150e6a)) (q (w 0xd6443f8a2d0192 0x287400a8a610a8e 0x3034596405d804e 0x21fc5168ac70b3a) (w 0x1b41028a0b14c2 0x31140c289171b8e 0x106c4be89271a5a 0x28b402e815102a6))) (q (q (w 0x298443f83590a8e 0x560138a1d002a 0xae530887f0055 0x5411c822b0b99) (w 0x1762f38d8e802b 0x1e8a064c3bb17e9 0x154a0a3c823090e 0x10d40ad85550e8a)) (q (w 0x30c42f8306835f 0xa1c1a782b3194e 0x1f9c039826d0512 0x20f423287510a1e) (w 0x15cc6378b690936 0x1e543e5858316b2 0x1b8446988d116da 0x187450e87451436)))))) (q (q (q (q (w 0x27540f68a0f0466 0x3cc04283f9142a 0x4244de80f7020e 0x28720eec103129a) (w 0x1cfc50741fd8e7e 0x287437789bd03da 0x286c3a08a188553 0x234c2f986e10c7a)) (q (w 0x283c15483f9111e 0xace37789bd03da 0x163421086e71431 0x178c1268747143e) (w 0x130424d80510e6a 0x28544ea8c6f16d2 0x2862126c2a907f2 0x20bc16b83078e8e))) (q (q (w 0xacc3ca8167049a 0x161c2c1894d0466 0xaa404288230d42 0x1bbc4de81ed141e) (w 0x4ac3a741af835e 0x2ac412d8421104a 0x1d1c50c863d0bf2 0x31bc5b4849b00a2)) (q (w 0x1e54419888d02ce 0x27540d78853109e 0x283c154808507f2 0x6be37789bd03da) (w 0x6ba126c2e31135 0x1e2416441af83ba 0x13f427f84651afe 0x2a8c23c41dd8d4a)))) (q (q (q (w 0xb3424a86568553 0x192c1ea8b548567 0x279a166c8e11112 0x208c0a3869d0182) (w 0x1c4dd83f9138a 0x17dc36b8400828f 0x99c137827f1386 0x15f440c834e86b3)) (q (w 0x22241fc85f70d46 0x2ac31c89a0874b 0x128c41e87a3104e 0xe9414185ed1ba2) (w 0x271431f8641028e 0x234c5b68515136e 0x233c45c88c71546 0x31bc03e8acd0ada))) (q (w 0x2e0c206835900ea 0x202c4df89e309a6 0x232444488d116b2 0x2a244dd83f90dc2) (w 0x273400386271396 0x3ec9430cfe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,88521356574736),(2,262470492037476321796196261893),(3,139101711269940),(4,1135026966690889852),(5,1805979735667294212),(9,119860593524869),(10,138550613057660),(12,119860593524871),(14,119860593524883),(15,140200551743609),(19,16912449623),(20,557138912068617926376648736870),(21,1135006622168350840),(25,65288930955623952536486021),(28,972885833555320965),(29,8523364151435908554902),(32,2072663),(33,14021128846212858257453),(34,999886538988003475),(42,124824173590529663033212935),(46,544994935452770372),(48,7969822193993922060423),(49,1035941177416278159),(51,1787965339506745350),(52,17113677920),(55,945896811412547764048678862926),(57,15090697700326680821785),(59,589428544549207645122482391726453407735812),(61,4665268683392963970630505136906269),(62,6641386375018955186228),(64,12101573059248096747537),(67,80273342496881),(76,88517128732700),(91,6862963503626974257287),(92,67103020661321796974485639),(93,12101564055897871294532),(95,515045321926098099812703469702),(96,945885326617261416823638270020),(98,14094708658023879139350),(100,1396185706828914713),(102,1860040527677202491),(105,62870636581021727692275848),(111,1008859096579014680),(112,572023679639347225),(113,10404368998033204142103),(115,88520953937948),(116,1860055372158091323),(117,102266997989525),(119,67),(120,1657386791655301168),(124,762603103169222970812085280774),(125,32038784983802034472189980),(133,169331569164341),(134,725163661169786967),(145,10330613559580342558742),(148,1261025489930362899),(150,123705259687960),(151,14647975838707079176217),(153,9150490368207477612664),(155,123705259704344),(158,88520954478620),(159,1391668916484874293),(161,32040297805993102333558828),(170,812187196989031197201966637124),(181,11438314418680568791076),(186,454911396019380244),(196,1008905282778824725),(197,1032478867289171909012273487901),(199,8523368657784918950023),(200,108312969494662),(201,1603338098971279396),(205,69824827244575),(206,56631627333685),(207,8080642276071874658451),(209,479138343962291102634094280808997119688736),(210,15976492714780099649589),(211,846776246755074196),(212,981886983952621719),(215,963825851366449177),(216,196819964190790),(217,139654956302432),(218,140199812923444),(219,1080962876816883733),(221,16979574880),(222,98966516727829),(223,13134644792563942072373),(225,13134568224770857869357),(234,8892371098751414640836),(236,1144037465621373086),(237,9076811514592278274198),(238,421971238626545148995989802887078400475160),(239,65803925514002631188444720421774032925),(241,972861642219094152),(242,38085074311364760144543774),(245,6530877072654526980236),(246,99512312578073),(247,12986944720490987782175),(251,4503234731298638596562915014361230),(254,123709420437590),(259,4464242683972142899208),(262,15385147566807593812028),(264,9408965504507206557855),(266,17614218290707897049534109230584676396),(273,69823768085953089964859545),(285,8301971678658546483336),(286,1139544861982810300),(287,74357498236005668643004591),(288,1040449724912705683),(289,767548818549692457379233439750),(290,222108194734179),(291,4564094347064296982101504237215865),(292,1013428126947205273),(293,8301958157964865118341),(294,252565762797351157964472492038),(302,15089733919009360986118),(304,1711436585125773363),(306,11544076420),(309,13134644792563807584292),(312,3689691127350883926025),(316,8264848494286016135264),(317,12819161239),(320,76470978287233507569860753),(327,218259904036963),(328,16979460192),(329,15053106172380572139586),(330,224307217989731),(331,186922480279572),(332,12027628456416746201094),(333,89471284000410157895974916),(334,314474250589888147270739992604),(337,126037896203171235270918164),(338,1657386792527863825),(340,68628616134686107792886345349340626975),(341,1098981675722277045),(342,1657386790648520749),(343,102266259734690),(345,16913375373),(350,65288783381671362860073107),(352,562164084371668669231604741025379803037721),(354,9002839869819446263940),(355,1013428127148531847),(356,767606847874518218509843103762),(357,4422030815271789737242769587609740),(358,15385156583352697634861),(359,7564011834922329342097),(361,10920927395334150545433),(362,32039854985041848588976134),(363,15385147569556372922388),(365,170427658133519),(367,999917878961578119),(369,1842008533156143110),(370,13209264929291949719559),(371,7047444454062500708488),(372,1135006072345427989),(374,3800484190580187103254),(375,113260906135695),(381,1783483730447704081),(383,67102393593621030745907342),(387,123709420339286),(391,132503634845858),(393,195719848542285),(403,1860040528281354290),(410,51177427936563469212387987540404125700),(411,846777897163456660),(414,124826092380720636409298983),(416,828761848849604741),(418,14093884496544566591535),(425,1396172513494843414),(430,14499438108649850052614),(433,170428396429334),(435,972895723387936791),(436,1823994134646661126),(437,8523368657784919367830),(438,130870721258093759498174490),(439,38387564232372776082063408),(440,539803820480350808250998997125),(441,1044962114592628775),(442,9076897086833086128283),(443,4686035998005518450719),(448,933445177628144475216412164125),(449,66527366127638),(453,115465993148859566883962927),(454,262463237744585288282276012038),(457,103915996954786),(458,103915527094429),(459,1139513522008613011),(460,851279847053607069),(461,139100771778741),(462,126035128867287809447764021),(470,1603336999258325045),(474,1720444882952609823),(478,202326246514768),(480,77075699505508196780597405),(482,1121523864993964185),(484,77077212197062438848536726),(490,1603336999258267693),(491,846763051877277829),(494,7969961814928152273032),(496,80273342496835),(497,841829452885139250918633553924),(500,34156213174253778937184276),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,9297848144166682435708),(506,1008892088639291413),(507,13134590742770001485897),(510,210023767433310),(511,609136927743874817037295599753),(512,9076843046385531273315),(514,9150301217023463555192),(515,10330721645971466559493),(516,13423386756),(517,13691822212),(519,4685981949314176983048),(523,136351858229301),(525,9298127371192272715900),(526,403595656811166602008797437958),(527,56630687899673),(528,12027736550504854511622),(534,609136323133350497794323972231),(536,1720444885033148487),(537,1035942826683719814),(539,1819512526996881452),(540,105014904504479),(545,7969961827575153287318),(548,1603338098971320373),(549,102266460979345),(550,61964864567030738534408327),(552,8560262142083442729029),(554,70125372302027993497272452),(556,1337638915230441525),(557,61150492008485436597378994601032286216),(558,8043748802220925706402),(559,30528439411059537521967124),(560,9150598493085333971064),(561,262474421858096359176795267092),(562,15053020595190753755202),(564,115465993148861216151167024),(566,57430913245237297223557265),(567,131951194325124),(568,500950144747628312070298688770056236113986),(569,307041169819174324852864073756),(570,544975691784421401),(571,1121523315976626377),(572,63477857651019558785384092990754291743),(576,9187577554024458166456),(578,59152937974807478921969944492704645165),(580,9334881263145278742681),(581,76473561164678446676459677),(596,55617266207344130883035289),(597,508966136420270097),(598,124825649582289029129879566),(599,9187550532427432140998),(602,7637744768020833730696),(603,9076770979996205965462),(604,572023680713678949),(607,131402243891334),(612,1966243),(614,1477234009259450376),(616,13577312605488041173069),(621,309517049233599241753842589702),(623,2271892347914856037619194541916176),(634,6789117975588439728263),(635,8855446084306689687696),(640,1540300897656692758),(644,9224371949235441213587),(647,1787965337627713540),(651,3468379712770348843016),(652,1950098774047359001),(656,77078282306397989200248994),(657,1080963426908545158),(658,9261373541367915528358),(659,628947897750361596845895565510),(660,21761550277852453192908804),(661,131951865340016),(662,1013429225250824244),(665,999917878962077846),(668,1013428127551529110),(680,1116976828281266228),(687,13577312605488510509093),(688,202317723689008),(689,9076811512392851906713),(690,5152341173534668555024111376777366),(696,136353804615732),(699,7933005276386017091719),(711,572017632392921147),(713,1720444884026376243),(715,4685981958111276474399),(717,12986944721041146249247),(720,77076954032733892203765910),(723,309519165997544756919495245870),(726,69823657410009289765150852),(727,8855419053362740609158),(740,69823768085966836477624372),(741,170980971159605),(742,138553498763388),(743,1144037465621446814),(745,1071984270166769830),(749,1261048029985841174),(750,1711436585125765173),(756,9187518998432538239112),(757,33854018585804027250196524),(759,14093884496541143916583),(760,65289669010057028514816135),(766,37782842924017844161134596),(767,88521222914078),(768,118209647484953),(769,13209201878897367883780),(772,1657386792527716400),(773,14020088513050473570349),(774,2150173131189928875084353894891550),(775,102769025213233672015216645),(778,66527231909908),(780,123155772317792),(788,1932119558366347284),(792,227056332455986),(793,7785431311701242953865),(794,1333127614524760081),(795,34155733401263733253373960),(796,279808000370424893023302664236),(803,65804250032558405567460275649654571066),(806,13429788193594314162220),(807,13429788191944442740780),(808,567659611894114294978831787170373013356594),(809,138554573168812),(810,67798375979969928268801065987965812802),(815,42374213577184149730500987348122329238),(820,572025880273395757),(821,13503521126143398363182),(822,1013428127551529120),(823,13503584176538181550126),(824,16980295780),(827,15384854802590949605381),(828,11363757359285445885972),(829,4686022494356817879087),(830,1144046262788145326),(833,170432825565231),(835,37782842924017846845816876),(838,38085074311364760010285086),(847,139646433239127),(851,1945622115810689074),(852,69823436044547667759497311),(856,767560909431238121950898536470),(859,138553565610096),(860,999917878962077875),(867,9408965508355497582782),(868,1261021641035644935),(882,8265109703064537825376),(883,4686036006804967432286),(884,9187586568371679461557),(887,55530236583961),(888,4685981958111276752969),(891,846776246755074181),(893,117658213949526),(894,1387177408264028205),(900,16710926432),(907,572013784303370293),(909,170431214952470),(915,9076784491345179041942),(917,56826647007790112698964401252653539334),(925,544953148775759880),(933,1751936540138848260),(934,1008885487810846729),(935,1769950938648330244),(936,1787965337157812228),(938,153933305790469),(939,1823994134176776196),(940,1842008532686258180),(941,1720444885033164879),(943,4686035996358532907030),(944,2150190453584585906418744278794244),(945,3547445),(946,126033542186047456325828627),(947,1544790201082462228),(948,67103463518287554891948182),(949,13577312605487772336145),(950,1040455223679312073),(951,60755311558114304230326407),(952,720662261975318589),(953,37480611392548597034950684),(954,3514641),(956,37480611401557445557133340),(957,1148538315932745878),(958,128452426897000134244352014),(959,2515298597341762028529913308921884),(960,3252501),(961,59380540940341),(962,3252503),(967,66523675017224),(968,75264118746180302954217619),(969,1391668916484743172),(970,3547417),(971,572013784303312916),(972,6287861445940965769256792995545094),(974,88521223381022),(976,3350811),(977,3911083585281550499844),(978,2547833),(979,3547423),(980,162739599474696),(981,11474446833129337110566),(984,3318049),(985,3350817),(987,1477242805083996177),(989,15100510308),(990,1477234008990973969),(991,37480611392548597035008028),(994,1144046262788169902),(997,3547433),(998,123622995529528431240953862),(999,126035017979635242799349786),(1000,1783483730447679532),(1001,14352044320389790793794),(1002,1819512527466643500),(1003,1842030525603495980),(1004,14499618272979467206722),(1005,14794766178158820032578),(1006,14942340130748496445506),(1007,33853833920188962826453008),(1008,210015244607582),(1010,12654930360857547841604),(1013,1008885487811239945),(1017,2693503884329320914966),(1018,11474338740137854648345),(1019,3137847),(1021,188022797295635),(1022,38388006967746292265304095),(1023,61147003104704680988997221355635703874),(1024,51682885410841),(1027,1261061223655571473),(1029,123707138736180),(1030,4169401061500937994257),(1031,3350845),(1032,572013784303312944),(1033,3726611635445726216212),(1034,5030552625516973389041000359534712),(1035,162730271219717),(1037,12987079847173117173777),(1038,262474119257666047147497807878),(1039,279807395833728110513388732462),(1040,7647077554179324191286885519458329),(1041,1531279404146696212),(1043,3252551),(1044,54500640001937255465276819704759074822),(1048,314470925933311835585707646984),(1049,3481929),(1050,8302003221451882365087),(1051,131951865233505),(1052,1261048031395127318),(1053,1878068121400131634),(1054,14610298737421724516418),(1055,3800484180133484576788),(1056,13577312605485356417069),(1057,3318109),(1058,80273342496875),(1061,65894242622850078675615876),(1062,12147990681),(1066,69827377684511),(1067,67103463518288104782012566),(1068,136349911851128),(1069,1387137825643855877),(1070,139654687866976),(1072,544975689233932308),(1074,9298194910891219525652),(1075,80273342496868),(1077,544975689233932295),(1078,900800198816596040),(1079,107605762221014275765141524),(1081,65289410570969868984828037),(1082,67103020796430335752716433),(1083,3514721),(1084,1134987379439861884),(1085,1657386790648389669),(1086,1143994578694602878),(1088,963850593599782998),(1089,1035908187637710950),(1090,684627416702812184),(1092,3416421),(1093,14056927951404959326309),(1094,3481957),(1096,2576175538829649066685521377902640),(1098,4686022494356817559590),(1099,3481959),(1100,1387141674538803220),(1103,1008886589873487968),(1105,2535563663694314068745031096877060),(1106,11363649242107861958661),(1110,7932910683750807928884),(1111,1603340848153247797),(1112,1134975280717668377),(1115,454896551270416392),(1116,3481969),(1117,572024230469492798),(1119,1860053722890649650),(1120,1878056574849941524),(1121,1878056574514593845),(1122,1148538315999994054),(1125,3022969),(1126,1697913689065439254),(1130,139650795937950),(1131,66527366266902),(1132,563012082606768181),(1133,14905541226988338266156),(1134,2150158270771006118243477641109550),(1136,3416445),(1137,210560637878294),(1138,4612231013362706186300),(1139,15976492852219053121589),(1140,4564091872093495685051753457533088),(1141,13909417050859333541989),(1142,1860056472676524126),(1149,106397573627092320303743008),(1150,16108069005),(1151,66524480446484),(1153,169328817643540),(1154,8523395679382079217814),(1158,572023680713678870),(1159,1720545490481061935),(1168,810734802868625460),(1178,2576175538829833547625511677968428),(1184,170437121466390),(1185,136901278269492),(1187,572025880273731615),(1189,109961632555080),(1195,66527836299334),(1200,8855504611857103298708),(1203,8302034751047589240992),(1204,711649014467035166),(1211,1085487370991116421),(1216,1860038328989302806),(1218,8302034751047320445073),(1221,4464621031974131597329),(1222,1540278906014343187),(1224,30528992813381748808515604),(1225,10939588632),(1226,14610744602581732540482),(1228,170428396429350),(1230,13909417057456738852965),(1233,1333122119449837585),(1234,139098422493208),(1235,1657456611449118793),(1237,83571340443672),(1239,1261055726097432584),(1242,12080578612),(1244,1337631218984419376),(1256,65289669010057028514816133),(1257,9150553421901131186296),(1259,6493974569610130817105),(1261,6936804533562768597140),(1262,15976740411108122673190),(1263,454917443333562388),(1264,8302034751047790223517),(1265,12101573072442572177416),(1266,3121273),(1268,9076766467046702309459),(1270,66527634972710),(1272,1116972980930379896),(1274,195720251220041),(1275,9076798003793396162695),(1276,1103503968993730758),(1277,977365239832690760),(1299,1612356293946564646),(1306,1657386792527716423),(1318,1333125416105574408),(1320,1783487581959700529),(1322,32038969451238373051219972),(1324,13577366650333441073200),(1331,8052884167513039545320817406713877),(1332,9076870068535266394286),(1333,1116979577530286167),(1334,1720444885033271358),(1335,1720444885033271327),(1337,123157382930484),(1338,1720444882952806462),(1340,169328817643545),(1342,3383639),(1343,26297162171447533184950280),(1345,3383607),(1346,571986291881926681),(1347,1720444885033295903),(1348,139102583685172),(1349,421971238626495623837598853285389619216388),(1350,1071984270166614182),(1351,1477224663142137881),(1352,14093884498193834369086),(1353,2535563670041801901107178155163652),(1356,170428463489046),(1357,32038969419713175659626500),(1358,9408839395470833500310),(1359,9408812373322977501337),(1360,66523675017252),(1361,3383679),(1362,1333127614658977809),(1363,1333105625097601049),(1364,8523538463),(1365,138555176222816),(1366,16711123040),(1367,1134995625105686558),(1368,1603340847884836937),(1370,1121515614495309896),(1371,977347096280104984),(1372,3137657),(1373,16711139452),(1374,9076843046387410083975),(1375,88520954478622),(1376,977365238222078024),(1378,208924121587772),(1379,8456732792),(1380,1261024939771871249),(1382,3416405),(1383,7933005284632488460420),(1384,153933775577095),(1385,38387305766268417840873500),(1386,8191327264457543041159),(1387,9076870067984168173734),(1388,139651399532613),(1389,169328347742228),(1390,1139548161054310509),(1391,71939609662750368669941926),(1392,99140440572544979510394905),(1393,262470492037476332793191841836),(1394,9002857885867424587923),(1395,207262103019558),(1396,2531449),(1397,66524010545172),(1399,3416373),(1400,12080308276),(1401,3025572302003441532948),(1402,3726683700737352171540),(1403,138555109081185),(1404,138548666441752),(1405,810736453881167924),(1406,138553498959924),(1407,8560262142083645120710),(1410,3383655),(1411,563012082741321781),(1412,572023675679924246),(1413,186921540542484),(1414,65287897924442826694877320),(1415,972877035851686024),(1418,1130522268155822230),(1419,8080520668986331078804),(1420,169328817643556),(1421,846777896760828064),(1422,846777896827879487),(1425,65289410679057909577621637),(1426,12618036865013211799574),(1427,2271904730338006202848682145497134),(1428,314473646385412919117069566022),(1429,3449161),(1431,572024229797994543),(1433,711652314142883973),(1434,74357461301979076928020630),(1435,138554572505200),(1437,14093884491595690663998),(1439,9224371956382669463709),(1440,170428463489062),(1441,1333121018596032550),(1442,136899399221272),(1443,186923621056532),(1444,123315045764145495258267714),(1445,1855551773537509429),(1446,85772108308504),(1447,1603340847750348853),(1448,609133602681357510002217107588),(1449,64987400612104734697013398),(1450,1711437685778645052),(1452,3514697),(1453,12101964931240355594265),(1456,963839047318216790),(1457,117653515968549),(1458,1044962120633180246),(1459,1697913691145871398),(1460,1477220814650114073),(1461,109963242938420),(1462,3547447),(1465,169328347742233),(1466,12101573072442572193860),(1467,15053106172379766816834),(1468,114861087508179586625601596),(1469,1477236208484032582),(1471,170427859386390),(1472,1333105625097617433),(1474,1783494179029631042),(1475,1878038431565905940),(1476,1387137825643986969),(1477,900799097895395409),(1479,1396172513494687769),(1480,1080950780511256639),(1481,1720444882952626235),(1482,1720444884831576111),(1484,1396185706023608345),(1485,1540278906014556182),(1487,1333121018595950600),(1488,6936696435076882399379),(1490,10920927395334150471705),(1492,39881383643390443131807643919503704200),(1493,38388006967750141026107440),(1494,1603349094087557173),(1495,6936754982421794029713),(1496,631419243840446821342454792354),(1498,1013413280788676748),(1500,14020097521898996146236),(1501,210015244501051),(1503,1008925626965622871),(1504,170430141087763),(1505,6936718953624775065733),(1506,38388006967746293204910118),(1507,139099160911924),(1508,1720444885033213983),(1509,196819494387782),(1511,210015244632123),(1513,7969822190145161576581),(1515,1612358493171146853),(1517,1333099027826524196),(1518,446468079598267178725527622712277674082348),(1519,75564874335441879278280861),(1520,572025880273731646),(1521,846777897163235461),(1522,846777897162416149),(1523,6936818032816711508116),(1525,1022420481855627428),(1526,563012082606710813),(1528,8302021240249378193558),(1530,1396149972701011993),(1531,62871559003799854343397511),(1532,1612349146651205670),(1533,1612345298226036774),(1535,945862663574979009844809146462),(1536,1080947483116707864),(1537,1135039057157390385),(1539,6494006103054195196039),(1540,1080973871395962929),(1541,1720444885033402430),(1542,138551887888453),(1544,1351821),(1547,1720444883154198590),(1548,123314603042287727034376258),(1549,1396143374825938969),(1550,1603406268692201508),(1555,11879620740),(1557,1387177408666705956),(1558,16912711777),(1563,8456732784),(1564,14094708658023879139353),(1568,10469802081),(1570,65288783476248604302254213),(1571,1116994974048518160),(1573,1139531116677685405),(1575,196819494412358),(1577,968373436358566035),(1578,1720444884026662943),(1580,139648446742625),(1582,170428463259667),(1583,12101424440460393635877),(1585,9150589481488032718968),(1588,13577312605486631493677),(1590,1837526928593633346),(1591,1477236208484032537),(1592,170430141186055),(1593,62871559003799854209179781),(1597,2302073),(1598,16979574884),(1600,1121499673456427141),(1601,53199119357155448965939336),(1602,307042983687519092713074475052),(1603,202317723689040),(1604,65289927187903518518485139),(1607,1477224663142154265),(1608,1603340847749963781),(1609,1657386792661942317),(1611,8523395679932775022793),(1613,1396143375564062729),(1615,115465402853049207104331808),(1616,2924853),(1623,65288783381669163635449991),(1624,153933775577093),(1625,1080973868241920017),(1626,14020088513049668231213),(1629,13134644785964523167780),(1630,544953148775776264),(1632,9298163434072474353694),(1634,170437120507942),(1635,1603340847884836932),(1638,195719848370212),(1642,1333121018260299781),(1643,534855084371945943980223701127),(1645,66523675000840),(1646,117656066588758),(1647,9408947493957323702462),(1650,1477236208014245896),(1651,463926291520061448),(1652,162734633418760),(1653,196819494412367),(1654,72846304000439192561197192),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,7464832944337904382840132078010414),(1660,13577366650332836921392),(1661,138554572144737),(1664,138553900974177),(1666,16711139425),(1667,14462706768234515324934),(1668,9076798001593969074199),(1671,1080983771162443888),(1673,8560262138234951237764),(1674,9076843046387410583686),(1675,1878068121400131637),(1679,1387164214594281522),(1681,69823657410009289765077124),(1682,1720444885033402462),(1684,4464621025928227135520),(1686,65289410679069454651039877),(1689,7748489604918071411913246125047870),(1690,14093884491595489370191),(1691,13577312604388260708369),(1694,65288783381672462371586183),(1696,14093884491596093440062),(1697,65289927187891973176565895),(1699,7969822190145161560199),(1700,544994935318159380),(1703,6493974569610265034833),(1710,572025880273862718),(1711,1697925786579615821),(1716,2924665),(1718,262463237744553761984097738756),(1721,7969822189595405762708),(1724,10330613559580208341014),(1725,9187325324955051303060),(1727,314468809833471633322033012780),(1728,14093884495994609451030),(1729,12987016787982039638033),(1731,4612231016111485501508),(1732,3407993),(1734,1121499673456427156),(1737,1396185707030241305),(1740,1842008535035191302),(1741,9187451412548800397460),(1742,2576128491667288936085707345477676),(1743,9076798002144061571207),(1744,74357129229057803179778183),(1745,3210102804131778953241),(1746,66524614639638),(1747,67628085788694),(1749,12986944728737794744337),(1755,544953148775776276),(1757,1603336999258365988),(1758,9150292209824074612856),(1759,262463237744553761983627837444),(1764,9261373532570816012438),(1765,262470492037476332792856092678),(1767,13577375657530682368048),(1768,13577312605487772540976),(1770,207260492267528),(1772,1008926177124515936),(1776,66527836299286),(1777,1387164214124494868),(1778,169331569106964),(1779,67103352950413652806238343),(1782,6287861451685392770460917581717557),(1783,13577312605488510918735),(1784,13909417055807471452239),(1800,14093884496543895789647),(1802,1333121018596032520),(1806,170431215026229),(1807,9076901588234025877654),(1811,2150173129678439523142843855552528),(1816,162734633517064),(1817,1261021641035636744),(1820,98530627489892761056911366),(1821,195719848542213),(1823,119996218070688392208875524),(1825,1842008534095642628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fc03e8ab108e1 0x14544db89c51016 0x2d6446488891512 0x1b8446788b911a2) (w 0x272c4e680071376 0x31ec56440079286 0x8c449189651202 0x178c093822d043a)) (q (w 0x16dc2e4853d0a66 0x15c4212857b137e 0x8044b2407d8db2 0x15ec4df84dd106a) (w 0x211c260843503f2 0x2964348849f0fa6 0x1b642b889b7138a 0x15cc46788b90b06))) (q (q (w 0x1c4da863d0dc6 0x25942c683b48157 0x172441a85e301f6 0x1f429e89cf1772) (w 0x161c2bd8945137e 0x271405582fd0602 0x238436c85711386 0x1b8c4638aa31192)) (q (w 0x2ae0fc8007136a 0x9342f280471a29 0xa8c5b485f3098a 0x26ec3138b6b16b6) (w 0x18f433f89b70156 0x232444486d70002 0x1b8c4688b5915c2 0x26d436c8571000e)))) (q (q (q (w 0x14412640ab9386 0x2145b484c502d2 0x26ec5b58b5b0546 0x1e544648001136e) (w 0x1b8c4688b5911a6 0x1460558007136a 0x1bb40978df11079 0x172441a89cf12ca)) (q (w 0x25144df823300fa 0x26dc4e285870af6 0x234c3ca86d90ae2 0x1444da86e30ae6) (w 0x270c31e85830156 0x2482028c923000e 0x273c2f18be10b72 0x4f44df81b50a5a))) (q (q (w 0x26f44da85870af6 0x1304003805115e2 0x2bec29685e280fb 0x1f42c6857b137e) (w 0x18f446586910982 0x1f60288007136a 0xf5c5c988ad0d51 0x25145dc868706f6)) (q (w 0x37c41c088e11546 0x1bb437088c9118e 0x260c2968735139e 0x270c31e89b7138a) (w 0x240418082fd000e 0x15c4028807d060a 0x1c53989b50db2 0x273c39a8a7280a3))))) (q (q (q (q (w 0x1444da86e1133a 0x2e6c1a64007800e 0x2fda028ca8314fa 0x2bf203ec31109e2) (w 0x342430340ab8e7a 0x1a9427c86a1069e 0x272400389c0828f 0x9bc5b340ab8156)) (q (w 0x8c66bf8b27036b 0x2aa0eec1dd0679 0x14f447440ab8e8e 0x2ac00389c88507) (w 0x12ec03140079382 0x2564081893680c7 0xa8e37d8a0e8157 0x123c27984b10171))) (q (q (w 0x2b404480d7019e 0xc8c08b8d8c8173 0x35c24780a6867b 0x29e14f830905ce) (w 0x9a45b687cb02d5 0xd661c9800682d7 0x36da1d2cae70dc1 0x8cc4a681f90206)) (q (w 0x24ac113896d0262 0xe8c00343fb8472 0x21dc26681de8747 0x77e37188d116b2) (w 0x1f3a238c7510c8d 0x121e37a831d0766 0x3fc3ca850f0bb5 0x77c370886111a6)))) (q (q (q (w 0x29e207fc0850412 0x34d46bf41df95d2 0x10e417f449594ea 0x349217fc44b061a) (w 0x18f45a744a59546 0x63e0a9818e8977 0x9a279c31f1535 0x28a2296c0410af6)) (q (w 0x1ce452e87450af6 0x23469e45558e86 0x15a40a5846e8ad3 0x28a42c089588297) (w 0x16060138a1c8ae3 0x1a7c51745c98af6 0x17b62968a188bbf 0xc5c6f1813f107d))) (q (q (w 0x17de03f87de827f 0x17da303cb6316e5 0x18ac15b86831332 0x11643fa8717050e) (w 0xc5c12c87831022 0x42409f42b784de 0x1c2c0b586a68bef 0x1e4c0a28d1f03ca)) (q (w 0x6743258111069e 0x179c3c1813f0b96 0xc5c27d825904de 0x192e35684768c3b) (w 0x1a232bc1ed141d 0x1a9e3968a5d0af6 0x1e6456d815f050d 0x4d45b687cb0ec6)))))) (q (q (q (q (q (w 0xe0c46983b30256 0x1aa613786e1074a 0x1a9c52f82b7146d 0x16cc59f42b79486) (w 0x101e203850e8df3 0x199c13a890f0ef9 0x36da13ac3b905b6 0x450c46fb83f6)) (q (w 0x1c2e3d28d928e0b 0x1c5e6c987f714dd 0x2a8c32a84310a3d 0xecc46387d714fa) (w 0x11ec36f86690772 0x286468781390ebe 0x25e42dc85bb0b66 0x292c39f8a5d0e2e))) (q (q (w 0x1c1228fc58d13d6 0x12646f645b38a7a 0x8cc5b689670052 0x77c36f895911a6) (w 0x27ac525876d0b0e 0x297438285b30bf6 0x297c2fd873f0a3e 0xd8c16c87728053)) (q (w 0xe3a28fc34f069a 0x143c4048cf51776 0x144c24180310a3e 0xae419583170afa) (w 0x594104851e8b77 0x15f414e8a748413 0x13e429d858d1776 0x109410481270b76)))) (q (q (q (w 0x29e450c832b0dae 0x292c383804116e6 0x1e545b6831713d6 0x232456688d30ec6) (w 0x33ec36f88c71546 0x297c0148a2914b6 0x296c50382b70d4e 0x149439440298aaa)) (q (w 0x10942f8846e8413 0x28da14ec5450482 0x28c14e8a43034a 0xe9c0e48493091e) (w 0x3cc08789590456 0x16740ee40a39496 0x26645c98bcf1c22 0x2a8c13a877306ca))) (q (q (w 0x18ec43741dd8572 0x7743968a5e856f 0x10438389eb1496 0x1c4a0eec1ab08f6) (w 0xdac58a86af056e 0x49c0ee8a43084a 0x1c1c52581ab0a3e 0x24dc0208a190a8a)) (q (w 0xb643b041dd86f6 0xade18b8a99069e 0x2bac48181dd106d 0x286418b83290146) (w 0x2db446789370082 0x232444488d30ec6 0x28e36f88c7160a 0x9d43b983611c39))))) (q (q (q (q (w 0x77652583171546 0x16345c986830ee5 0x21cc0ee8a431a46 0x292c264851f024e) (w 0x24dc50c8545062e 0x11ba0eec9591546 0x9d6439817d011a 0x49c0a88b911531)) (q (w 0x6545a98d0e85b3 0xebc1dd89791896 0x9d41208a431c3a 0x774481432b8a8a) (w 0xb6419580f315d6 0x231c0208a190e0e 0x234c3b18b6d119e 0x24dc2be89590dbe))) (q (q (w 0x15f44ac822b186e 0x33ec38389370146 0xa4503855514b6 0x77639a8a288147) (w 0x78c439811508dd 0x9bc36e88cd024e 0x111c2958a43081a 0x152c11c85b10bc6)) (q (w 0x1cfc52e8427084a 0x16e44a3897883c7 0x78c22e89670b1a 0x1cfc52e81dd14be) (w 0x28a42a582390992 0x1e9416c41dd8e0a 0xb662c6894683c7 0x152c52f81e30a66)))) (q (q (q (w 0x1a4124897914ba 0x7740008a190e7e 0xa40518a29126e 0xa6503855514b6) (w 0x34b4644857708dd 0x7766a3846e8147 0x8e42a580a30e09 0x296a0f1c00706aa)) (q (w 0xd962aa832b8002 0xa4a223c26f1611 0x9dc2d5816505c6 0x4c45cc8a6f0402) (w 0x5940cf897882cb 0x2db43ca8aa31226 0x178c46988c709de 0x1b7c52f8a5d1486))) (q (q (w 0x1cfc2ac876d0b62 0x292c3368d0f0e6a 0x59649b832313d6 0x2a8c391858d12cd) (w 0x297c46383bb0dda 0x67e52e87350dbe 0x67c0b285230a55 0x14aa0b2c73f14ba)) (q (w 0x29740b2897918a6 0xdc22941658e7e 0x1ae4270833f0322 0x132422e8d0f13f2) (w 0x148c4b38b1708de 0x1cfc2dc8b370742 0x103446b419182ca 0x4c3b68bf11486))))))) (q (q (q (q (q (q (w 0x564098819f0a72 0x594237819112f2 0x1c1b28a190e7e 0x281c01481e3126e) (w 0x1d620b2c55514b6 0x160c23282e30c1e 0x29bc35285ab0b46 0x2b345518c5d069a)) (q (w 0x231c1dd8b6d0f2a 0x1b7c52f88d31192 0x29744f58a4b0e6a 0x25e449b81310e7e) (w 0x1c1402381e3058e 0x296c503802902ca 0x2ac6db41658aaa 0x8cc11389790262))) (q (q (w 0x78c49b816503f2 0x155452d8a070052 0x281c2aa8a5b0b66 0x15543828a5a8157) (w 0xd542a280a282cb 0x28c0f689368147 0x28a40148007140e 0x6460b285150156)) (q (w 0x180449b822b106d 0x2ac51481650322 0x2d52014c029000e 0x5961c380ab93ca) (w 0x287a0c8c0011255 0x44a6419f8002 0x9de30f8b6483c7 0xcca149c5dd15c5)))) (q (q (q (w 0xe545f342bb8576 0xb1e10d830b061e 0x1bda185c0151275 0x104507426384c6) (w 0x1d0c397867c861f 0xe562e0885686cb 0x149618289b90c69 0x245a240c64b0901)) (q (w 0x1b404181850452 0x277c35088128a57 0xdae360836a8ab3 0x15661fc82590ab1) (w 0x28ba2d8c58315c5 0x9aa2d9c7451a0a 0x16ee12c8de31942 0x16b201cc039000d))) (q (q (w 0x182c14945ad8b8e 0xd2c02782428527 0xe722e0c317069a 0xe7631e82d70a1a) (w 0x242a2f8c15308dd 0x61425586e5011e 0xc5c2dd80f31b36 0x253c06f83f90c7a)) (q (w 0x1d1451089fd1452 0x12043a18587027a 0x19c528460f86b6 0x29545cf8b4300ea) (w 0x1f2c3b186fd1856 0x17e407e8111111e 0xc5c077863d0b76 0x24b2325c25907f2))))) (q (q (q (q (w 0x24b2307c60f0e8a 0x14fe30785470a7e 0x192c06fc58701bd 0x28943a18a290c1f) (w 0x195651086d9156e 0x183e5108a250c1d 0x2c8c13c814b1b35 0x27f42b48587129e)) (q (w 0x43442a896f0c1e 0x1d0c514853f141e 0x16cc496835b0caa 0x14fe55687450e5e) (w 0x3bc1a684f306a1 0x18f41fc820c89e7 0xe36136838c841b 0x348a307cd4308dd))) (q (q (w 0x30ac1c645f18be2 0x1a0c5a08de30dfa 0xc5c0778b6d0ec6 0xe14451438d84b2) (w 0x19f6196865581de 0x17c62f8814d1a45 0x772221c1510885 0x4741d08c8917c6)) (q (w 0x14fa0eec22b161e 0xfc460146a78af6 0x8ac0a68637030a 0x3cc4ae8d9b0a56) (w 0x282c2ac8c0d0afa 0x28ec12c874314ba 0xac003835b0a8e 0x120435386d90e72)))) (q (q (q (w 0x1602015c35b0a7e 0xae353802b0e72 0xae01586a71689 0x11da1f8cd7b000d) (w 0x7ca1b5c54306d6 0xf020f9c0b30796 0x7060f981c1013a 0x1ba21e0c0131095)) (q (w 0x1c36586cf0c42 0x27f46d18a0e8797 0x14ae00c85ae8903 0x14aa0d7c1af1421) (w 0x3cc4ed452b803a 0x14fe10682d706f6 0x20bc2628a350875 0x11c68345af916a))) (q (q (w 0x16bc2918b690fb2 0x8bc29f89db105e 0x242c2b985830742 0x161c31e84ab129e) (w 0x28845128a2907f2 0x145430089fd1556 0x1ce401580ef0bf6 0x120229fc3570e8a)) (q (w 0x103c08380f71526 0x2140ba83f909f6 0x27f45108a251452 0x160432b857b01de) (w 0x1cbc2d987450a7e 0xf2c003802b0e72 0xdec5f243cb8e86 0x222410682d704d6)))))) (q (q (q (q (q (w 0x2c6c534448187f2 0x3204132453f8c26 0xbac3098a8d17d6 0x2641d083df1636) (w 0xa7c1ab8587129e 0x16cc42a896f0786 0x188418780270e5e 0xf2c015815b0aa6)) (q (w 0xa7e00386cf0a2a 0x149c3e2846708a9 0xbae214853f157a 0x223c1d78b6d09e5) (w 0x2bd42fa83df0806 0xb1412782c301e6 0xbac36185e517d6 0xabc158834108de))) (q (q (w 0xe4c5728a250556 0x161c4a780990992 0x215414f8a210c7a 0x13ec310872f0b66) (w 0x4e42a9830f004e 0xac0ad86cf0a2a 0x28a41ab83cb0d96 0x108214fc0070e86)) (q (w 0x276c5b48523008e 0x2e144858827045e 0x120441785af0102 0x3bc2fd8aad0c7a) (w 0xfe451283570056 0xa7c507854313fa 0xe843a18a290796 0x161c5564081800e)))) (q (q (q (w 0x1d145108081129e 0x2040f6802a8103 0x56c5df829f800e 0x2042ea83cb0056) (w 0x32cc48942ab886a 0xb1600c83c08587 0xbae2c085431415 0x169a040c57b0101)) (q (w 0xb8c71f430f8cc2 0xd060778ad11962 0x2041758041053d 0x2a12040c3cb0556) (w 0x1bbc51042038406 0xaae22f8af2853f 0xd5e51086ef13f9 0x13ec5a585830581))) (q (q (w 0xb0646c838501de 0x1b3c30b82f106c9 0x2bfc25984af0c42 0x1472178c621095e) (w 0x4e408484fb0ece 0x15ec18b8a0f1442 0xbc420684250b02 0xbc639c802b0102)) (q (w 0x16041b2c57b141d 0x167c40043938e72 0x15ec5128a210582 0x2042aa872f0b66) (w 0xe4c39c85810056 0x16cc38b896e8583 0x2aac6ec88c50b7e 0x163439c80810056))))) (q (q (q (q (w 0x16cc101897c8727 0x15ec00488c50b7e 0x14c457f84b10726 0x20436782c1084a) (w 0x1b0431087390056 0x49c31442f185e2 0x2dcc1b585e90fde 0xac04085810212)) (q (w 0x28ec04082590e72 0xb02178c2f10e72 0x22342fa85e508ee 0x155431e8b730fda) (w 0xbc40158a2104b2 0xb06178857b0102 0xb02178c4e70a55 0x120c39542c18e8a))) (q (q (w 0x31c42ad8a2515e6 0xc5c400857b09f6 0x1fa453e8a830212 0xac2fd836516e6) (w 0xb0417585430a92 0x20412c84350e72 0x2d3c23e869086d7 0xf062bd8a208727)) (q (w 0x1ce416082eb0a92 0xd3a160c36b086a 0xc5c5b687630cfa 0xb044588a0a85d7) (w 0x15ec04087390056 0xb043a2835686d7 0xae1b580810056 0x1bf44818a670fa1)))) (q (q (q (w 0x1832040c31701de 0x23d454842c18942 0xd5e6c983bb16da 0xdae0208587004d) (w 0x2f7a1e5c3a1000d 0xe861d08321077e 0x97e201825f1321 0x12b21dfc1511ae5)) (q (w 0x108c66b44118822 0x19042af85f48847 0x1f64454806e8853 0x1a22ac4c30bae) (w 0xc8c003411d823a 0xd561aa80068647 0x1a16dc2db0ef9 0xce400343a98752))) (q (q (w 0xcee19d80068673 0x1a1cfc39f000d 0xcdc003433f867e 0x4961948124866f) (w 0x1a090c121000d 0x45c00341198232 0x47e08f8006822f 0x1a22fc6cd000d)) (q (w 0xeac00343218642 0xe661cc80068757 0x1a23bcbe3000d 0x314c003447d97d6) (w 0x7b60f68006895b 0x1a257c9db000d 0x363400344b19a5a 0x139e64080068967)))))))) (q (q (q (q (q (q (q (w 0x1a293cc89000d 0x2134003453f988a 0x62619481888a87 0x6da0dec3290379) (w 0x12a400341b78652 0x122624480068953 0x1a1cdc39b000d 0xf1400341a7834e)) (q (w 0xba619482e8878b 0x1a194c523000d 0x1bdc0034015802a 0x28e05180068a47) (w 0x1a185c30b000d 0xcf4003426384c6 0x7760ee8006867b 0x1a0e0c1c1000d))) (q (q (w 0xe8400344818902 0x100c58588a4800f 0x286c5358a628743 0x4ec12b86548a93) (w 0x2a645a0890315d6 0x157e09a86c88aa7 0x1b7c46987630c0d 0x15cc1c582928bd3)) (q (w 0x2384376863d1be2 0x22e44638aa31192 0xe2e2c18293919e 0x1c8453684a70c19) (w 0x2a8c23445f58dda 0x11a646788b9118e 0x18061a086350425 0x1804303c5431255)))) (q (q (q (w 0x11943d787110572 0x35fc5c287db0b4e 0xf7c50c82f908d2 0x275450a85d50e8e) (w 0x234c3e5879507f6 0x1bb436f88c911c2 0xee41d785830ae6 0x78c1e583bb0766)) (q (w 0xfee39f85810b0e 0x1ebc38882b90c01 0x2e143ed85a708ca 0x15cc2c386ed1afe) (w 0xecc1dc83bb0b06 0x11a45b08df088d3 0x1f2c3ca89d5142a 0x1b7c46488e111a6))) (q (q (w 0xd5449583070dda 0x1cfc2c085d507f6 0x240c2868d1687f7 0x37c44ab870f052a) (w 0x1d1c50c82930cc2 0x19a434387d70862 0x28541dc83b307f6 0x234c3b188c913aa)) (q (w 0x1bb436f88c71546 0xfee39f85810b06 0xe342a9850d0ca1 0x1d8c5b688c9062e) (w 0x160c2b986ed11a6 0x231c5518a6d0b56 0x2fd4495438d8dbe 0x18f42f985430d46))))) (q (q (q (q (w 0x234c5b685111422 0x11a636f88c91112 0x3174098855f0f99 0x2a441c684690c0e) (w 0x78c469879516da 0x29b42d584650b0e 0x231c55183fb0bea 0x27542c185d50dbe)) (q (w 0x285439f85810ae6 0x10c421f4307860e 0x143c0b3438d8eb6 0xec41db87d487f7) (w 0x2c3ab87870292 0x44412b8aea8017 0xc1c39a819e8293 0x44433b8332833f))) (q (q (w 0x11a646987631192 0xcca2a9c55b0c19 0x40c37d433384a2 0xd3c3418d6c8c03) (w 0xecc3cc4607862e 0x18a6082885a8c43 0x9445a083b30c0d 0x2e5446e460784ae)) (q (w 0x37c4345855b06c2 0x357446788b90156 0x357c4638aa31a4a 0xbc231bc6ed0dba) (w 0x212426e42f189c2 0x23845dc8a3889bb 0xa72270ca6d11de 0x1ca214ec42513a2)))) (q (q (q (w 0x14cc33a8adf04f6 0x109436b85310d7a 0x7040f9839884f7 0x7ce07981668383) (w 0x231a1ccc3bb1ab9 0x357232bc8d313ba 0x10401346779afe 0x22542c18214804f)) (q (w 0x2244137830105fa 0x167c2d2865b0dda 0x195e13786568b3f 0x256a0f1c1e312b5) (w 0x320a33ec5870a86 0xa861508915188e 0x1a9e1368141069d 0x32ea364c2511499))) (q (q (w 0x6a2365c3f91112 0xdd61ba853b02a2 0x2342a2815302f9 0x15ec0cf8a0e8d9b) (w 0xc2411a83de8d9f 0x1ba63a28a1a8613 0x1fe444a8897144d 0x1bee1278dba8def)) (q (w 0x1c1650e87391435 0x1ba638286e906c9 0xeae1d5811d0675 0x1bde13786f71c39) (w 0x2872367c6cf0dd1 0xe92367c6cf0e5a 0x1a3c382c2dd05c2 0x1b3c50f471185fa)))))) (q (q (q (q (q (w 0x1ca63998a188e2f 0x1d6235ac6b519bd 0x16741da404d809a 0x1d0627c85128e57) (w 0x1d4e5aa86450d0d 0x26c3aec1210391 0x1d8626986888ebf 0x16ac1dd8b271ab9)) (q (w 0x1d8c08486788ecf 0x54c0bd467991a6 0x4242e047778112 0x1df641281548b83) (w 0x1e1e2d185ab08c9 0x1e2624e8c6901e1 0x1116222849708b9 0xd8c1a8827301f5))) (q (q (w 0x13c54c40fb826a 0x1bfc003404f9682 0x9ce3ec877c800f 0xe8222ec4d30efd) (w 0xafc0e143a18222 0x1a6c22a81548387 0x1f6455885f3104a 0x22820aac579190a)) (q (w 0x17cc209864d00ce 0x304261869b0876 0x33920aac57902aa 0x2cca15fc4410936) (w 0x27d45194455801e 0x40c10345f39406 0x12c0298ce4840f 0x14c40b7853a8097)))) (q (q (q (w 0x28244fd8ad482df 0x2d02326c1530a2a 0xee45418aa30bde 0x1df636588c28bdf) (w 0x110421d80230099 0x23dc600876a809b 0x4d43a5476b926e 0x19a446d477f8256)) (q (w 0x1b6437447938772 0x87e10f88748f3f 0xa8e2ea85430545 0x1c5c1518307141d) (w 0x161c00a42a38dd2 0x369238bc3a3060f 0x1ce419d8a2b062a 0x161c00a845f0746))) (q (q (w 0x4f41df896f0776 0xd540c08127030a 0x1cb418347a5823e 0x4f43d28a2f0f5f) (w 0x1e9608f8355030a 0xe8c1e586190029 0xd543d284770f73 0x222456e85f88f4b)) (q (w 0x28841fc86e11192 0xcec0d386bf049e 0x47c1aa845f0746 0x540ad80de8f8b) (w 0x2b042a38a2b0f8a 0x1d9a06fc2a30f4a 0x2ac279826f0c8a 0x257c1dd8b09128e))))) (q (q (q (q (w 0x15cc2c38955127e 0x1b844698b6d0b06 0xdec3a288590042 0x11dc1ac82d10796) (w 0xefc09380110e6a 0x15040bf8185002a 0x47c06f82390e7e 0x2ae151835501de)) (q (w 0x149c06fc74708dd 0xb461aa82390a82 0x29bc4b784ad0c31 0x1d9e36d88c71546) (w 0x1e962068ce51441 0xcda3e2c6d70a76 0x64c4a7824f0796 0x288c51083f90b0e))) (q (q (w 0x23444448b590f8a 0x1d9c36d858d1192 0x1b4283873d002a 0x1d9e1aa811702f6) (w 0x1f1622f83a30675 0x1f1438a87670e91 0x1b641aa81170646 0x1a42408d888ecf)) (q (w 0x1b945108767145e 0x2b0419187c5002a 0xb4444f81170a4e 0x12061aa82a30156) (w 0x4f2372c3cb0c31 0x5424087678b0e 0x227c08b83230f8a 0xd5405582a305a2)))) (q (q (q (w 0xcf41ec85268903 0x227c2408a2b0a8e 0xa8c1aa80ab05a2 0x1d0c0ee86188157) (w 0xd542a387391556 0x108e205842285a3 0x135c2068b7b1441 0x1614571448193fa)) (q (w 0x198433183030de6 0xeec344898b0e46 0x16341da87130c76 0x22e42408533162a) (w 0x23444678aa316b2 0x28a426b86db118e 0x28ac51289fd0e7a 0x1592181c3a308be))) (q (q (w 0x350451186d70846 0x14cc0ec858d001a 0x2ae438a8153084e 0xc0c39e8a290776) (w 0x54c0778767002a 0x2afc11082d11456 0xc0e11a890b027a 0xed6248848d08a5)) (q (w 0xc0c51787af0279 0x120638b813c8607 0x2aa246c6570dc1 0x1b82181c2a30606) (w 0x124613380831baa 0x93c1fc8d690325 0x1c5c5108355066e 0xb44515813d1446))))))) (q (q (q (q (q (q (w 0x1ab4361833a827b 0x186c17b80bc8327 0x64c248806b085a 0xd542408337049e) (w 0x10bc11a890b0442 0x5c40bb813d0dae 0x28ac0a983031582 0x2f615180ab05a2)) (q (w 0xcdc1ef824f0f51 0x1b8446987cb0f72 0x28ac1aa817b00da 0x185c34b8626827b) (w 0x5c623e842f0dae 0x1faa0bbc45f060d 0x99c190878f0896 0x28ac00b81710672))) (q (q (w 0x3461382f913fa 0x4744a783df02ee 0xb441aa8577027a 0x242a09ec7b902a6) (w 0x5c617c83091346 0x253c19081770671 0x93c48584a90896 0x9bc71882850106)) (q (w 0x234c3e582f906aa 0x234c3e581710db6 0x288c3dc83df0db6 0x15dc4fe8017027a) (w 0x4f61688a2b06aa 0x144c143858504e1 0xce4079824f1046 0x234c3e581770676)))) (q (q (q (w 0x5c637088c9159a 0x253c25486fb1441 0xc5435186a502e2 0x22241a8834b01ca) (w 0x1b8446988c916da 0x27f400b826f091a 0x28ac1d783550aee 0x1a4c51440e585a2)) (q (w 0x2af4145861b060a 0x16e485806d00b6 0x1ddc0bd8193049e 0x5c1aa811d0952) (w 0x5c621786d702a6 0x1ddc0bd819300b5 0x10bc36b815306aa 0x3cc4608a2080b7))) (q (q (w 0x1f2c464824f00b6 0x15dc4fe86e111a6 0x16e1688a2b06aa 0xd2c3d1827f057d) (w 0x2304352825b0b0a 0x3cc51083f91046 0x5c44a7805b034e 0x2db43e58acd16b2)) (q (w 0x1b8446988c911a2 0x288c1d78a25008e 0xd542bb89fd01ca 0x11e09e82d11456) (w 0x1b040c981730a6d 0x1b5c217861b00d6 0x1b4674405b82a6 0x1ac206848c81cb))))) (q (q (q (q (w 0xce2072c24f01ca 0x9bc0bb834b062a 0x3940d3811d129e 0x2db43e5805b1446) (w 0xbd417986db11a6 0xebc0a980471636 0xb445158355027a 0x1ee415180ab017a)) (q (w 0x24fc4a3895e808f 0x1d1c52d40bd8b0e 0x25ec53183bb09c2 0x3963a2837b017a) (w 0x196432d805b1489 0x296c18284d706de 0x298c1dd87471412 0x1843a2891512f6))) (q (q (w 0x16dc07280570112 0x47416f858d0b72 0x546a381530306 0x8e439f85410aee) (w 0x16e42db80bd06aa 0x60c16f811d0b1a 0x1cfc2a080151a8e 0x2ac0a980470472)) (q (w 0x267a023c2a306aa 0x15ec023405b9326 0x2ae1cf826280c3 0x23e205ecb8b0585) (w 0x2d641fc87bd0afa 0x1b84620894b11a2 0x1f12072c543008e 0x45e1aa81170646)))) (q (q (q (w 0x2e41e680af014d 0x29e11a800d0112 0xf4057c2e7055d 0x11bc23b80ab0a46) (w 0xe6c22583df014e 0x45c1d180470baa 0x2f1c07282350e7a 0x29e1aa8061002a)) (q (w 0x2ac01e80af07bd 0xc84237844b08ee 0x4741d584890eee 0x39411a873d014e) (w 0xe8c22f82a306aa 0x18400a8117178e 0x29e39e80a2807b 0x8ac073881b11f1))) (q (q (w 0x21dc62c857d046a 0x1cf401486db11a2 0xf421a80a70456 0xa8c0308015008e) (w 0xf603080150e5a 0x1860a6815313e1 0xf601e8551008d 0x8d4293853f0c1d)) (q (w 0x29e3a1854706aa 0xde2051c0a30c49 0x1b141ff40af8642 0xac1aa84b30302) (w 0x2e61e286d10a8e 0x3962b281d90845 0x54c3128acf0a66 0x8841ec833d08de)))))) (q (q (q (q (q (w 0x1b442a385d50146 0x56c015805b078a 0x13dc22940e78e86 0x111208bc52f03b2) (w 0x68408b86b90ad6 0xc8431286531822 0x11dc05c86bf0d8a 0x16c1e284e70a46)) (q (w 0x3c053815b0056 0xe408f83bf0156 0x151c3a181dd0e72 0xf64051400f86aa) (w 0xf143a180e7001e 0x1754151803d0056 0x18ec24b400f808e 0x15ec39680148073))) (q (q (w 0x28e11a8cae807b 0x3e023803d001d 0x53c3b7403d8a5a 0x29e000800e808f) (w 0xf6053803d1455 0x1cd4055c52d1455 0x29e053872f001e 0x1ea05cc027001d)) (q (w 0xac4b9895303fe 0x25c413787fc80f7 0x3c2ca807b0dce 0xd4a03dc00f0156) (w 0x288c18a88f516da 0x5142d48a6f0776 0x28ac4b7802b0966 0x15c42ef800f00f6)))) (q (q (q (w 0x405c80a7001e 0x152203dc543001e 0x2e600785150002 0x309c13288d507bd) (w 0x69c1aa8185006e 0xde03d8239014e 0x29c01b854d0171 0x161c0f1403780f6)) (q (w 0x88428a84af00f7 0xfc400787c5002a 0x19f205cc355006e 0x3c39f80150002) (w 0x12c423740e78e8a 0x2882023c0470a9e 0xbb44fe411f8a5a 0x49c08f857b1446))) (q (q (w 0x54127847702f6 0xc8c023802b0e72 0xf41aa82210172 0x3c0d380e7006e) (w 0x242c1828830823f 0x28a45178a2313fa 0x13d40bd806d0af6 0x11c08f846f029e)) (q (w 0xf40158739002a 0x88405c832301ce 0x29c1aa800f006e 0xdc3a1803c806f) (w 0x11e0008a62807b 0xde01b87470079 0xe8c00a83cb00f5 0x3c28a8745006e))))) (q (q (q (q (w 0xdc1d180150dca 0xdc1d180150af6 0xde2bd8618802b 0x288201ec0011455) (w 0x1ee182898b0c7a 0x15a2053c58712bd 0xdac4a740b98442 0x39c007811d0a5a)) (q (w 0x15ec511400f802a 0x292430e8a3c802b 0x1cbc0078a570056 0x9e40a5817e81cf) (w 0x2ad44fe80b91646 0x1bc208ec35b0e86 0x28a408e84150b3e 0x28944b7894f0e86))) (q (q (w 0x43401580ef1446 0x161c073819b0af6 0x39e3a2800f062e 0x4365248b071479) (w 0x28c208ecb070781 0x47608e895317da 0xac007872f0219 0x16345d5410d8aaa)) (q (w 0x28c16f80bd1812 0xf743c88bd310da 0xddc4b5822102a2 0x27f4500865b04de) (w 0x151c1ad802b001e 0xaf2051c5550cfe 0x2c8c2bb846f029a 0x434051811d0456)))) (q (q (q (w 0x151c1ad802b001e 0x19fc36c80e70dd2 0x28ba051c7450aaa 0x15ec073c7450e5e) (w 0x4445828602821b 0x11243cb8459110e 0xac0078745002a 0x1c2200ac10d0146)) (q (w 0x219200ac0150af6 0x25f41df80f30056 0x1ce42a3835b001e 0x5436c80270dd2) (w 0x291c2cb800e8147 0x2aac051859d0056 0x5455d80150e72 0x28e58281a4802b))) (q (q (w 0x1b2a00ac0150aa9 0x27f2086c10b04b2 0x16fc6ec411d991e 0xf4c0e4411f8b8a) (w 0x15dc6de413d8136 0xd120a5c0150456 0xac509414d8772 0x5c61d48bae829f)) (q (w 0x5ce48480011229 0x4660ca81190389 0x5de2de85c30a55 0x2baa0bfc73d08dd) (w 0x6060f682590212 0x14540c0873f113d 0x1cdc4f88867110a 0xc74172418188de))))))))) (q (q (q (q (q (q (q (q (w 0x119403b841d0fae 0x2d9c6758bfb1c76 0x15cc43385830bce 0x231c5b68889160a) (w 0x211437088d31192 0x220c137843507c2 0xfac28a846f04ee 0x60e2aa89ac80ef)) (q (w 0x10241f5808700ee 0x16c0ad818110f2 0xfac28a846f04ee 0x40c140778812) (w 0xfac04380771102 0x5fe0bf887880ef 0xbc20c0c01d0589 0xc941cb418389da))) (q (q (w 0x47e2dc811e8327 0x113203ec22500f9 0x170c13d419b8432 0x69626485f08343) (w 0x19ea0d3c5450539 0xf9412641dd8cce 0x9363168b26846b 0x97a131c21b05fd)) (q (w 0x198c187425f8222 0x70610c81c084e3 0x2a10cc63f0725 0x424121400b81de) (w 0x91e123817e8487 0x2c9213bc3e70929 0x9e61fc84fb0fca 0x68a08bc1170b9d)))) (q (q (q (w 0x73c1d881d7076e 0xc5c70e8b7f0dfa 0x1b245aa41a384de 0x1d8c58c41d7870a) (w 0x1df4464427b91a6 0x75443683f90dc2 0x1dc237817f00b6 0x2204007825902b6)) (q (w 0x21f202dc8670002 0x220a03bc2470b6e 0x1b5c093887d088e 0x1dc5a885330daa) (w 0x16c1f6824912d2 0x16e00088810a82 0x5fc02d857b113d 0x1de1dd8a9880b7))) (q (q (w 0x16e02d801513e1 0x219c02d85f71109 0x352433c86e2848f 0x27c4084817f04b2) (w 0x221412388830056 0x15520bfc86700b6 0x17d2043c9f1010e 0xa2e2c182478ae6)) (q (w 0x227c28a817f03d9 0x16e02d888501be 0x16c4408001010d 0x28d4180864e80b7) (w 0x24c206fc4a30d1e 0x230a14ec02b002a 0x1082151c3f90ee2 0x126c6cc882b0c06))))) (q (q (q (q (w 0xa1c220843d00a6 0xfe43e1882f1126 0x32a029c11104b2 0x1d420dcc20b0372) (w 0x33d413680dd000a 0x2e4c4cc8363182e 0x190433087bf06c2 0x1a446e882190d06)) (q (w 0x32c1028cf9158e 0x256c0e48097018e 0x22f46f180f30372 0x22245418aa30eea) (w 0x1f243e5837b15de 0x385445b87c30f82 0xc5c4f78a4f060a 0xdd2002c4d50106))) (q (q (w 0x1aac35d86bd00c6 0xe5432f81f503e2 0x85c0a886d50b8e 0xd342258b1c8107) (w 0x35204bc3150642 0x67a02bc0d900ae 0x49c03b40c78002 0x3d418d833080ef)) (q (w 0xdec11581c48197 0x36635e865e81ab 0x19643518cc50d8d 0x2a0c58281b11796) (w 0x4fc51141b984de 0xb040d8420b8056 0x28944ec8b0511da 0x12743d542178cb6)))) (q (q (q (w 0x1a1c38786070d12 0x22cc3058a791712 0x15cc10b88df0fd2 0x9bc51289d90b06) (w 0x1bb45978357062e 0x85e32d86f70766 0x2fd2105c20b1441 0x231c5b68aa30b26)) (q (w 0x86636e83bb11a6 0x7d203bc07712dd 0x21a031c53300c6 0x7d40ca8197016e) (w 0x5401e408783e2 0x296416e8b42807b 0xbc56d40b785fa 0xdfc44c402f8062))) (q (q (w 0x1474250851a8063 0x30ac12e846483e3 0x81a0fac5a70c86 0x28c463420780fe) (w 0x9ec37040a391a6 0x9ee458893a84bb 0x4c00e801902fd 0x64009805a82ff)) (q (w 0xeec70e4013803a 0x2994523897d0033 0xaf64d38a02803b 0x283a160c09d0969) (w 0x1444026403d807a 0x944f1404d81fa 0x4ec161c75905aa 0x23fc575851f0282)))))) (q (q (q (q (q (w 0x7bc2be8c6d009a 0x2db418b80ef0ada 0x234443b8b5911a6 0x11920f7c4d30dc2) (w 0x15e40268c930cba 0x73c1d882b70ada 0x23445ac8b6d01de 0x11a426988cf1172)) (q (w 0x234c3b1890301fa 0x197420842b78dc2 0x7446cc8c6d058b 0xadc54c804f039a) (w 0x2db446380ef1206 0x134c37088d30ec6 0xec41db87be856f 0x15b41618c6c85a3))) (q (q (w 0xb0c0268b868587 0x15b41628c6d05aa 0x13c0e681d10276 0xadc15682d11532) (w 0x232407781ef03fe 0x2d644698b6d118e 0x1b8446788b911a2 0xebc2e041cd89a6)) (q (w 0x13f422e844083a3 0xbc5758513004a 0x234c3b180ef0222 0x23445ac88c9159a) (w 0xe5400941118dc2 0x157419341ff8b42 0x143c18f8764856f 0x27c058852a8587)))) (q (q (q (w 0x20a058c05701ae 0x196436342c5878e 0x940118aea85ab 0x166a011c02f13c6) (w 0x49c32f4025898e 0x3bc2038db6805f 0xb7e36f88d30f2a 0x345a172c1831069)) (q (w 0x18242d842e789fe 0x5c02d42ed8ae6 0x7fa008c01b0022 0x8bc04e809f003e) (w 0x6e0988122802f 0x184c30b842f097d 0x1c5461b412385de 0xe940e781ee845f))) (q (q (w 0x234c5b68317069e 0xbe44eb42ef8dbe 0x3302178c68b0d12 0x36454f42f38af6) (w 0xbd61288aea81b3 0x15b46368ae31b32 0xedc0e780250af2 0x387438d89ed0762)) (q (w 0x3bc468887704de 0x1b8c4698b6d0d4e 0x963968d01062e 0x15ec4be808312b9) (w 0x2db470e83af0afa 0x362041c6e311a6 0x1c544be8cc10442 0x10340dc40d98daa))))) (q (q (q (q (w 0x1b5429a85330d7a 0x15142bd80d88373 0x49c70e83af0106 0x1b8c4698b6d0e36) (w 0x3662ab81b88107 0x6e638a86d905e6 0x18a4095813507c5 0x15ec18b893b05d2)) (q (w 0x1b545668763028e 0x232444488e70e36 0x2db413788c7160a 0x10d417986e311a6) (w 0x1c6c09380830372 0x234c5b6872d0e2a 0x9601286e3118e 0xb1432f85451b91))) (q (q (w 0x171c1e386d502a2 0x9468040838436 0x9639685c90e5a 0x25e42e3808301b1) (w 0x21dc38d81a3024e 0x25643948b6d0ec6 0x446988c711a2 0x297437084350b0e)) (q (w 0x27ac5218a4b0052 0x9636c872d004a 0x2c14041c8e71441 0x234c46488c71112) (w 0x1cd40128a230dc2 0x79417e8284804b 0x48c5d440d98d1a 0x4d63048cf68247)))) (q (q (q (w 0xcd20d1c229059d 0x104c21f41b980ce 0x2baa0e7c4c500ea 0x144462f422984fe) (w 0x234c3b18903065a 0xc5c37188d116b2 0x1dec217805a858b 0x68a167c52b0a12)) (q (w 0xb2e235809f0596 0xb2c2958701059d 0x4ec3a8883d0932 0xf5c54c835f0836) (w 0xdec15682d10f7e 0x245c2b68579058a 0x134c17782050e22 0x233c45c811103de))) (q (q (w 0x2db435381cb01de 0x294c18b86e311a6 0x4462be895d0456 0x694009811b06e1) (w 0x151412088c50342 0x8ac0888a0b084a 0x72c2be872d12ba 0x347c51d4111804a)) (q (w 0xc5c37188d30ec6 0x7be30a8a3a8343 0x234c5b6804f0486 0xab40f242058dc6) (w 0x134c38882050342 0x294c0a889051416 0x1c54088872d12fa 0x233c45c8515004a))))))) (q (q (q (q (q (q (w 0x6ea088c57b0dc6 0xa5407441a18e2a 0x6e46cc850d0fa2 0xb9c3a840e99206) (w 0xdfc38687d1051e 0xedc16d40e981d2 0x233c134870505fa 0xc5c37188d316da)) (q (w 0x964288826a8373 0x1a9c0dc80e90c2a 0x3bc4448b6d118e 0x1d8c37e81491192) (w 0x3a618b86e311a6 0x24144fe839d1441 0x28b4074896f02a2 0x17ec0888a250342))) (q (q (w 0x44637188c9004a 0x37c066850b0875 0x103420040cd848a 0x9645bd86271b76) (w 0x1d5c44e883d019a 0xd8c09d874b0ea2 0xb142b682ad0f7e 0x269c26982ef04ce)) (q (w 0x231c2fd86d9086a 0x22e44688b591112 0x52446480ef119e 0x1b8c4698b6d0d4e) (w 0x3360dc857d062e 0x63c1f980f30e81 0x151405f84530d9a 0x254275809f084a)))) (q (q (q (w 0x257448b8a0b0456 0x15f46c180cd0e5a 0x232456680250da6 0x163437188d110ee) (w 0x16f4009847b0b8e 0x330205fc1110b86 0x44438a80bf0e5a 0x3a451640bf8af6)) (q (w 0x2fc51281a112de 0x942fd81110b8e 0x15ec396893a804b 0x1b8c46987950036) (w 0xf24236401b804a 0xc48b8127078e 0x15f4403851f06f6 0x25f457585cd03be))) (q (q (w 0x24ec1748cc114a6 0x2db400887150e5a 0xc5c37188d30f2a 0x6c36c8025082e) (w 0x4ac32a40038af6 0x288200dc8391702 0x9400181890c2a 0xa8c07985588007)) (q (w 0x15ec001822e804b 0xe39a80031452 0x6c05fc50f14a1 0x172200dc0ef1072) (w 0x40018a0f0e5a 0xb52001c003018e 0x2db41a88de1075e 0x31e13786e311a6))))) (q (q (q (q (w 0x31a088c003001d 0x3682017c6d5005e 0x28b2063c46f159e 0x26ac28a872d03da) (w 0x68600181110e2a 0x58c1a7831f07c5 0x2e0403c807102c2 0x234c3e58b6d1c62)) (q (w 0x9bc37188c9159a 0x1ac00b8c0680f3 0x2b3c0ab808b015a 0x112c236813d08de) (w 0xf2c25681c1032e 0x1ae2bd81a0802f 0x5a4415865d1c71 0x4c43ac88d71bc2))) (q (q (w 0x1e546588ad10252 0xcfa094c6db11a6 0x367a090c1211786 0x4423780c70aae) (w 0x1af435f8121018f 0xf1c01784ad0d56 0x4a44b78099005f 0x276428a86d90796)) (q (w 0x24b436a8587129e 0x6840018a23001e 0x2d9c03c412180d6 0x1e613786db0602) (w 0x37842b985830c71 0x2db45c781310762 0x1e603c86db11a6 0xf2c03c802f12dd)))) (q (q (q (w 0x161c4a7812103f2 0x3c496826f028e 0x234c4638b6d160a 0xc36c8a230db6) (w 0x1ac4ec81a10daa 0x99c0b88bb0805f 0xc5436183211836 0xec41db87d08243)) (q (w 0x191409a414789e6 0x22ac0a3828d0602 0x4d6658812f0262 0x2862ff80a10eb9) (w 0x36dc4fe81271669 0xabc05083f510c2 0xc8c10880c706b2 0x1b6435f86c50642))) (q (q (w 0x24b436a80030022 0x66c48540a192de 0x55c4fe807f03fe 0x3cc19488610e76) (w 0x1ec3af890a818f 0x1b642ab89fd0b5a 0x1ee1e5896f0022 0x387c19f41618bfe)) (q (w 0x18d40b4824f024e 0x109400b890b00fe 0x31c1e586d50022 0x24b42ff8161078e) (w 0x4d4050861912de 0x27640d080030e2a 0x2db401785fb144a 0x22e446987cb0f2a)))))) (q (q (q (q (q (w 0x44449686db119e 0x56454e40a180d6 0x484212842f0aae 0xc84191809701d6) (w 0x4c40e580110d8a 0x4f419d40978796 0xf2c29a8d230d5e 0x1b543d28530818f)) (q (w 0x14ac24780ce81d7 0x16433a83db01ae 0xfbc363833b00be 0x1af435785050a0e) (w 0x11540b8801f01d6 0x7cc1e586d5018e 0x1b642ab89fd010a 0x31e001892d0022))) (q (q (w 0x27c275803905e1 0xe632c86750a56 0x1b5436389410c35 0xe2067c6c10d7a) (w 0xca4289808b07e6 0x15c1f7403981e6 0xe419d83db027a 0x19d4295809f09d6)) (q (w 0x1abc27c8507019e 0xf2c36a853b0ef6 0x130406940cf884a 0x18f452c868905f2) (w 0x113c1e880d681a7 0x196430d85d30d6a 0x19402c8a2101a6 0x109436a832900be)))) (q (q (q (w 0xf6c6a7868881a7 0x1b1c31e83370cb2 0x1642908a2104ca 0x166212805f00ca) (w 0x16402d80ed0389 0xf2c0088171003e 0x2b7c27c803880b3 0x34c03289f7192e)) (q (w 0x33c22a80590652 0x232456686d50022 0x31c21288cf1172 0x1b640018b6d012e) (w 0x7ec4a782011216 0x6840e5892d0262 0x2d6408880a103f2 0x1b6c469879511a2))) (q (q (w 0x82201cc02f00d6 0x99c5108a590cb2 0x1b54182807f0f1e 0x66c0ff4059884a) (w 0x242c00b832902ae 0xc008807b00b2 0x24b436d88cf1172 0xe44b783c703f2)) (q (w 0x1ac01781110142 0x1ac0d086190342 0xd3c3528078802f 0x24b413781290262) (w 0x1b6c4698b6d001e 0x25bc4ec85151446 0x7cc0e4402f8b8e 0x234c3ca8131010a))))) (q (q (q (q (w 0x70c5bc40398dc6 0x18f41db83f305da 0x288432981e1092e 0xd7c38180af030e) (w 0xc3422580a9003e 0x22c02b80d105f2 0x28944ec87070652 0x13ac04f83cb12de)) (q (w 0x27c01c89fd0392 0x7e4485894f0796 0x4c409a8ac90c02 0x1e9c44488e11172) (w 0x23244678b6d0f2a 0x3c49686e311a6 0x5dc4b7802f0bf6 0x289400b858d0b8e))) (q (q (w 0x1c540d0806b13b2 0xa1a00bc0030022 0x1cd400b401f80ea 0x1a3c3138372802f) (w 0xc1426b8b81191e 0x2d6446987cb0db2 0x1b7446788b911a2 0x3c0f68936805f)) (q (w 0x5c28a80031452 0xc2ea80688007 0xe00086cf002e 0x5e18f84ff117d) (w 0x1d8c18b816b01f1 0x2b6a01cc6dd11a6 0x4ec0058257102e 0x1f2c70e871b04de)))) (q (q (q (w 0x2db418b86a70ec6 0x1661f981a680af 0x1dfc0af87b50535 0x57c005405f902e) (w 0x1ccc001400b8092 0x1962be89528093 0x24ba034c3170df9 0xfec3e8406b801e)) (q (w 0x1ee034805680f3 0x25e52481cd12fd 0x286575877311fd 0x23fc57582b9071d) (w 0x1c92026c80f009a 0x372a054c3b90e0a 0xeec0508c17009e 0x2a405040af8af6))) (q (q (w 0x2a62ec857b1776 0x281c60480bd0d1d 0x2a8c5ff8760817b 0x31e46788b9118e) (w 0xe3a067c59d08f1 0x346197833104a2 0x15640aa81c31185 0x15b42bd888907f2)) (q (w 0x25c36b80cc81a7 0x233c45c82bd0396 0x25e0248a5f0dc6 0x42c2e0864101b1) (w 0x9641fc8615169e 0x234c3b187cb16da 0x28f437188c91112 0x12428a8a5f012e)))))))) (q (q (q (q (q (q (w 0x22e415e85790af6 0x2ea04bc6e3119e 0x28405785110986 0x15e42bd8c550e56) (w 0x13c3d186508177 0x1bd41d98c9f1c3a 0x2a8c46480a10152 0xc5c4688877118e)) (q (w 0x15e42b6857b0292 0x1b8c4698b6d0d06 0x229c06f8c6c8153 0x2d642698b75009a) (w 0x1b8c46788b911a2 0x7da026c5790af6 0x71429581950b8a 0x3363ce81510346))) (q (q (w 0xa0415380b3036e 0x25e448983a71896 0xecc3de804d14ba 0x3cc2e08511075e) (w 0x2ec2bd85150152 0x23445ac81ab0d06 0x234c5b688c71546 0x35fa06bc0110dc6)) (q (w 0x170434d86410182 0x185406983ad169e 0x1a0c05d80d707f2 0x3bc28a82bd012e) (w 0x232444488d316da 0x23445ac88c71546 0x6ac37188cf1172 0x30da04bc5790ada)))) (q (q (q (w 0x9b400f40d78cfe 0x35fc63682510eb2 0x1eb200fc5790ada 0x1104107807500ce) (w 0x1ef400f84c311f6 0x42407e85c10a22 0x232406980bb0152 0x2d644638aa30f96)) (q (w 0x1a0c0a488d110ee 0x1d637188d316da 0x25c33f80d70be6 0x222407785150af6) (w 0x25e0d586e31192 0x332069c0491479 0x312c14082a70166 0x198405740b38022))) (q (q (w 0x1942057cc550e56 0x1c6432d8661103e 0x302448380bd1a6e 0x42428689290166) (w 0xebc1d980a101e6 0xc5c46788b91192 0x15ec50583a70ada 0x15e450380af12d6)) (q (w 0x280c0248a0d0d06 0x2db44638aa30356 0x2f607786e311a6 0x1702054c6150151) (w 0x2a8c50380bd015e 0x234c5b68683118e 0x145437180a90af2 0x6ac5018049141a))))) (q (q (q (q (w 0x15ec505873d01de 0x2eb40604097812e 0x17041d9801f009a 0x1d405d80fd0a22) (w 0x15f434189550152 0x3bc024851518b2 0x222446987cb16da 0x2d644638aa31192)) (q (w 0x25c0a486e311a2 0x374200fc0971296 0xcc2026c66305fa 0x1c4a03ac32f0ef2) (w 0x1acc37c40978d5e 0x1552054c50503b6 0x42403a40af8cfe 0x1fa42bd80bb94a6))) (q (q (w 0xc5c61681ab11da 0x2f632d86f70772 0x1fb445c87970ffd 0x15ec05d85790212) (w 0x2f42c885d70b32 0x3bc18b86f70772 0x340432d8c2d0356 0x2ee67d8af90056)) (q (w 0x85a05ec3850665 0x28a40158a230a2a 0x1ce405d892d1556 0x1bbc51e40af815e) (w 0x4fc3968a488177 0x2694015810918fa 0x15ec09f8a3a8183 0x2be40158d010212)))) (q (q (q (w 0x82a057c0af0182 0x2be057892d0212 0x2dcc314850f0a3d 0x1e2c5778a8314f2) (w 0x33d463683410f1a 0x15f42bc85d90b32 0x26c09240c1862e 0xa9c0c981eb0502)) (q (w 0x86c1d3846d07be 0xd4150409b8022 0x71c0ca81e9024a 0xf0c21c8281013a) (w 0x30440689150136 0x80c20b897b0436 0x42438389ef149e 0x15f44ad83a71272))) (q (q (w 0x2bc5158a5b0022 0x2bdc3838ac70e7a 0x28e201ac0af1456 0x256c1c3809b91b2) (w 0xd439f8a6114b6 0x3063318934815f 0x178c48a84c10a49 0x1bbc504853d130a)) (q (w 0x1cfc530863d0466 0x1292066c25914b6 0x3342c68b4b0182 0x28e446c837f070a) (w 0x27bc5278a63015e 0xd439f8a611272 0x1d1c01a873514b6 0xd601a8745006a)))))) (q (q (w 0x1444320800b19cd 0x172c12f871b01fa 0xc5c09f819d0f06 0x96452785150bce) (w 0x2cc1e182808017 0x14155891501e6 0x8ac1d38a5b062e 0xfe412c857d12b6)) (w 0x72c01a851513f6 0x8fc00940af8022 0x1c4c11e848b0d76 0x59c0110dae)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991319),(1,17114726521),(2,5030433758790129594343313216282641),(3,1139513520733528116),(4,1135026966690889852),(5,74961333456552788543447093),(7,1253428),(8,163),(9,14631420108),(10,2039961),(11,227057339219987),(12,1396185710385864735),(13,402940847949824619740752186555758375280644),(14,93701123101156766030725173),(15,968383879168401461),(17,812181757523940812707095552005),(18,126036420360070792609341493),(19,1015895),(20,16107044936),(21,2040039),(23,594281041702307903952457506833),(24,1387177408666705940),(25,65288930955623952536486021),(26,118207701516341),(27,15033663613),(28,36573917050352873840549894),(29,8523364151435908554902),(30,123159664861280),(32,2072663),(33,14021128846212858257453),(34,999886538988003475),(35,139654620758103),(36,2089081),(37,1477236208013991943),(38,13577375657531823169583),(39,170428463489031),(40,1860034479557951510),(41,1029996641235550437841014267912),(42,124824173590529663033212935),(43,1072088114355775723627903967256),(44,72544072541028086879297605),(45,9798992004),(46,544994935452770372),(47,732890728837639914272332111893),(48,9150553418602596302968),(49,4665503919507254166315983365726358),(50,126454307012705),(51,1787965339506745350),(52,169333179719725),(53,6711312408),(55,945896811412547764048678862926),(57,15090697700326680821785),(58,6247289199093316013143160040685588),(59,93700015873130545694900277),(60,46525129951315658936051420838286655492),(61,8783045967228216124437329978056728),(62,1085478021786378375),(64,6288309585979060468621640930279449),(65,130879429445445003760107573),(67,36889930966756450204000665196936855672),(75,1139548160517628092),(76,88517128732700),(77,9150148076491640373301),(80,307045703659788632252475473940),(81,1697915340547989557),(83,139648446742653),(84,68010158000122903544438934),(85,136354475212887),(87,42041865998556481110360752797327826997),(88,4868318109604165922084120947654791),(89,42041784859019080251767627791700689053),(91,111232096440049602734235695),(92,7969898764533369086087),(93,1143983579484037145),(94,1387177408263987220),(95,279806487847947183248092880900),(96,314474553079813665481629843500),(98,14094708658023879139350),(99,62645001355165447753978590052039245897),(100,1396185706828914713),(101,1387137824704372755),(103,63477857651019558785397603789636403231),(104,782471196691524428381468983316),(105,8456708196),(106,707149814161375293),(112,572023679639347225),(113,10404368998033204142103),(114,23204081789217560466206122767340953598154540900484),(115,16711139424),(116,37783396483988038275735583),(119,67),(120,1657386791655301168),(125,6287809439160947273057043044573191),(127,314473343895676565283796131865),(133,169331569164341),(134,15385971734885251489845),(139,345766766175358964119881903029279402360968),(140,6936696435076882391092),(142,99140182250517321606545433),(143,1004420928095117408),(145,1508155222727579642996207386072931012796505126375840161928),(150,123705259687960),(151,14647975838707079176217),(153,9150490368207477612664),(155,123705259704344),(159,56631627259924),(161,32040297805993102333558828),(163,119695093600579740055552004),(164,8120606725),(165,64987179224152602748035192),(166,1720444884832100399),(167,136903559790678),(178,4686036011203349094429),(183,74357129229057803179991193),(185,136353804320784),(186,454911396019380244),(191,119860593524789),(192,119860929085644),(193,123709689569481),(196,1008889885857587221),(197,1032478867289171909012273487901),(199,8523368657784918974599),(200,117657945710616),(205,7564070381167729320071),(207,123709420413014),(209,7564011833272793464977),(210,72544072572557683256926340),(211,72544072541028086879649945),(212,981886983952621719),(215,117653516132377),(216,196819964190790),(217,139654956302432),(218,207264854876205),(220,544997680875954207),(222,85772107948053),(223,13134644792563942072373),(225,1603336997245001773),(231,1477242805486690311),(232,11437841560511306776597),(234,8892371098751414640836),(235,114858873907907283361570824),(236,1144037465621373086),(237,9076811514592278274198),(238,572024229798387759),(239,66524480446489),(241,136353804419100),(246,53332085735449),(247,1134975283938893844),(248,1540278906820091926),(250,3434484920534732918607459075565338182163775494),(254,123709420437590),(259,66522399842321),(262,15385147569556372922428),(266,17614218290707897049534109230584676396),(268,572023680511762457),(271,67103020796429785594249361),(273,69823768085953089964859545),(276,544964694587375625),(280,4203863351976861849847566870976291960747712558),(282,30830781591473527273463814),(285,8301971678658546483336),(286,1139544861982810300),(288,1040449724912705683),(290,222108194734179),(291,63473212974266446591027698333269868574),(292,1013428126947205273),(293,8301958157964865118341),(294,277332120254960645426268094510),(302,66524480446500),(304,1711436585125773363),(305,67101913865684573723173006),(312,314474553079813667132507963450),(313,446468079740244048973662164175008142229570),(314,4868313155727798286914064020045970),(315,7748194939520982125782423545937964),(316,463926292795432982),(317,1134990677303173173),(321,557140121105158536195325837472),(325,7748194943147759593631310160576542),(327,218259904036963),(328,16979460192),(329,7646782895129759540972849119903797),(331,186922480279572),(332,12027628456416746201094),(334,16710942744),(335,1008859097988505625),(338,1657386792527863825),(340,68628616134686107792886345349340626975),(341,3726548576804404494356),(342,1657386790648520749),(343,102266259734690),(345,16913375373),(347,227055728549938),(349,11363685274753373151252),(350,1657456617690325089),(351,12101519019351439081480),(352,62568405198181712555810952),(353,8458747753899353548149236982505476),(355,8892127869733161902228),(356,767606847874518218509843103762),(358,15385156583352697634861),(361,10920927395334150545433),(363,15385147569556372922388),(364,1004372544281583647),(367,14647259759219501637652),(369,1842008533156143110),(370,8302016736099055173791),(373,1072093856863950729423712567300),(376,911172231297010827590720405612),(378,66524010618900),(381,1783483730447704081),(389,138546787024920),(393,195719848542285),(405,136355548889175),(416,1842190519443390489),(418,14093884496544566591535),(430,14499438108649850052614),(433,170428396429334),(434,123159664631894),(435,972895723387936791),(436,1823994134646661126),(438,130870721258093759498174490),(448,933445177628144475216412164125),(449,66527366127638),(453,933445177628144475216412164149),(454,115464517409335317105287176),(460,572025880273862687),(462,15385147569556372922421),(464,1531393204875075589),(465,16980090932),(466,66524614664230),(474,8744729581171271843976),(478,202326246514768),(485,12684861492),(490,1603336999258267693),(491,846763051877277829),(497,841829452885139250918633553924),(500,34156213174253778937184276),(503,950348591616016516),(506,1008892088639291413),(507,13134590742770001485897),(510,210023767433310),(514,9150301217023463555192),(517,13691822212),(519,4685981949314176983048),(523,136351858229301),(527,56630687899673),(528,12027736550504854511622),(532,111234309995293603084910637),(536,1720444885033148487),(537,1035942826683719814),(539,1819512526996881452),(540,105014904504479),(545,7969961827575153287321),(548,1603338098971320373),(549,102266460979345),(552,8560262142083442729029),(557,61150492008485436597378994601032286216),(559,16980549684),(560,9150598493085333971064),(561,262474421858096359176795267092),(562,15053020595190753755202),(568,4103509998749526093514719156671925965243334660),(569,307041169819174324852864073756),(570,544975691784421401),(572,63477857651019558785384092990754291743),(578,59152937974807478921969944492704645165),(579,1878070867628875802),(597,508966136420270097),(598,968361341596360756),(603,9076770979996205965462),(604,572023680713678949),(605,13134644792563807584309),(614,1477234009259450376),(616,13577312605488041173069),(621,309517049233599241753842589702),(622,118478272461930267226472464),(623,2271892347914856037619194541916176),(633,11437458741348236705796),(640,1540300897656692758),(644,9224371949235441213587),(647,1787965337627713540),(651,3468379712770348843016),(652,1950098774047359001),(655,767560304968328314635841404950),(658,4169450593400995913745),(660,21761550277852453192908804),(661,131956026753228),(662,794711),(665,999917878962077846),(668,1013428127551529110),(676,1144050659156541560),(681,262472306053440095837630251038),(682,2039920),(684,55530236583956),(687,153933305774087),(688,202317723689008),(689,9076811512392851906713),(690,5152341173534668555024111376777366),(704,16913186940),(711,572017632392921147),(727,15348200035463169908804),(729,17047691390),(733,37783101282018769385177108),(736,11437368669356293341205),(749,1261048029985841174),(750,1711436585125765173),(756,963836846482563097),(757,33854018585804027250196524),(758,131955757547617),(759,1860056473280094255),(761,23892394091),(762,519972560685190730473846523740230540312606),(766,37782842924017844161134596),(767,88521222914078),(771,767561211662715545255193911321),(772,1657386792527716400),(773,14020088513050473570349),(774,2150173131189928875084353894891550),(778,66527231909908),(784,6287861445940965791774791132397574),(788,1387137825643896837),(792,227056332455986),(793,7785431311701242953865),(794,1333127614524760081),(795,314474553374970580062079631426),(803,65804250032558405567460275649654571066),(805,4612194983466175635509),(806,74961592138833777457561672),(820,572025880273395757),(821,13503521126143398363182),(822,1013428127551529120),(823,13503584176538181550126),(824,16980295780),(827,21104030033900734819367469795196289068),(833,170432825565231),(835,37782842924017846845816876),(847,139646433239127),(851,170427658002439),(852,38387859362268503788134425),(856,767560909431238121950898536470),(859,138553565610096),(869,15385147562957424009252),(883,4686036006804967432286),(891,572017632728301621),(901,572023676686557209),(909,170431214952470),(915,9076784491345179041942),(917,1720444883153936415),(925,544953148775759880),(934,1008885487810846729),(935,1769950938648330244),(936,1787965337157812228),(937,63140905975322333611884919348466761774),(938,153933305790469),(939,1823994134176776196),(940,1842008532686258180),(941,1720444885033164879),(943,6936696433976565342260),(945,3547445),(948,67103463518287554891948182),(949,111230030526327580238028824),(950,1040455223679312073),(953,37480611392548597034950684),(958,126035128835747217953693732),(959,1751936540608749572),(960,3252501),(962,3252503),(963,123315119551120690450546719),(964,13577312605487638372397),(967,66523675017224),(969,122106193817088749860282421),(970,3547417),(972,6287861445940965769256792995545094),(975,16711860310),(976,3350811),(977,3911083585281550499844),(984,3318049),(985,3350817),(987,1477242805083996177),(989,15100510308),(991,37480611392548597035008028),(997,3547433),(1000,1783483730447679532),(1002,1819512527466643500),(1003,1842030525603495980),(1004,14499618272979467206722),(1006,14942340130748496445506),(1008,210015244607582),(1017,2693503884329320914966),(1021,188022797295635),(1031,3350845),(1034,5030552625516973389041000359534712),(1038,262474119257666047147497807878),(1039,279807395833728110513388732462),(1040,7647077554179324191286885519458329),(1041,1531279404146696212),(1043,3252551),(1044,54500640001937255465276819704759074822),(1049,3481929),(1050,8302003221451882365087),(1053,1878068121400131634),(1054,14610298737421724516418),(1056,13577312605485356417069),(1057,3318109),(1070,139654687866976),(1072,544975689233932308),(1077,544975689233932295),(1081,65289410570969868984828037),(1083,3514721),(1085,1657386790648389669),(1092,3416421),(1093,14056927951404959326309),(1099,3481959),(1111,1603340848153247797),(1116,3481969),(1117,572024230469492798),(1119,1860053722890649650),(1132,563012082606768181),(1136,3416445),(1137,210560637878294),(1138,4612231013362706186300),(1139,15976492852219053121589),(1141,13909417050859333541989),(1142,1860056472676524126),(1150,16108069005),(1153,169328817643540),(1154,8523395679382079217814),(1158,572023680713678870),(1187,572025880273731615),(1195,66527836299334),(1200,8855504611857103298708),(1203,8302034751047589240992),(1211,1085487370991116421),(1216,1860038328989302806),(1221,4464621031974131597329),(1222,1540278906014343187),(1226,14610744602581732540482),(1239,1261055726097432584),(1257,9150553421901131186296),(1264,8302034751047790223517),(1265,12101573072442572177416),(1268,9076766467046702309459),(1270,66527634972710),(1276,1103503968993730758),(1277,977365239832690760),(1306,1657386792527716423),(1322,32038969451238373051219972),(1324,13577366650333441073200),(1334,1720444885033271358),(1335,1720444885033271327),(1340,169328817643545),(1342,3383639),(1343,26297162171447533184950280),(1345,3383607),(1347,1720444885033295903),(1349,421971238626495623837598853285389619216388),(1351,1477224663142137881),(1352,14093884498193834369086),(1353,2535563670041801901107178155163652),(1356,170428463489046),(1360,66523675017252),(1361,3383679),(1362,1333127614658977809),(1363,1333105625097601049),(1364,8523538463),(1365,138555176222816),(1367,1134995625105686558),(1376,977365238222078024),(1378,208924121587772),(1379,8456732792),(1380,1261024939771871249),(1382,3416405),(1383,7933005284632488460420),(1385,38387305766268417840873500),(1387,9076870067984168173734),(1388,139651399532613),(1389,169328347742228),(1393,262470492037476332793191841836),(1397,66524010545172),(1403,138555109081185),(1404,138548666441752),(1407,8560262142083645120710),(1410,3383655),(1411,563012082741321781),(1414,65287897924442826694877320),(1418,1130522268155822230),(1420,169328817643556),(1428,314473646385412919117069566022),(1429,3449161),(1437,14093884491595690663998),(1440,170428463489062),(1443,186923621056532),(1444,123315045764145495258267714),(1445,1855551773537509429),(1446,85772108308504),(1452,3514697),(1460,1477220814650114073),(1462,3547447),(1465,169328347742233),(1467,15053106172379766816834),(1471,170427859386390),(1472,1333105625097617433),(1474,1783494179029631042),(1480,1080950780511256639),(1484,1396185706023608345),(1488,6936696435076882399379),(1490,10920927395334150471705),(1498,1013413280788676748),(1500,14020097521898996146236),(1501,210015244501051),(1504,170430141087763),(1506,38388006967746293204910118),(1508,1720444885033213983),(1511,210015244632123),(1515,1612358493171146853),(1517,1333099027826524196),(1518,446468079598267178725527622712277674082348),(1520,572025880273731646),(1530,1396149972701011993),(1532,1612349146651205670),(1541,1720444885033402430),(1542,138551887888453),(1547,1720444883154198590),(1548,123314603042287727034376258),(1550,1603406268692201508),(1564,14094708658023879139353),(1573,1139531116677685405),(1575,196819494412358),(1578,1720444884026662943),(1582,170428463259667),(1585,9150589481488032718968),(1590,1837526928593633346),(1591,1477236208484032537),(1593,62871559003799854209179781),(1603,202317723689040),(1608,1603340847749963781),(1611,8523395679932775022793),(1613,1396143375564062729),(1615,115465402853049207104331808),(1626,14020088513049668231213),(1630,544953148775776264),(1635,1603340847884836932),(1638,195719848370212),(1642,1333121018260299781),(1645,66523675000840),(1646,117656066588758),(1653,196819494412367),(1654,72846304000439192561197192),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1664,138553900974177),(1667,14462706768234515324934),(1673,8560262138234951237764),(1675,1878068121400131637),(1681,69823657410009289765077124),(1682,1720444885033402462),(1684,4464621025928227135520),(1689,7748489604918071411913246125047870),(1690,14093884491595489370191),(1710,572025880273862718),(1724,10330613559580208341014),(1727,314468809833471633322033012780),(1728,14093884495994609451030),(1731,4612231016111485501508),(1737,1396185707030241305),(1740,1842008535035191302),(1742,2576128491667288936085707345477676),(1747,67628085788694),(1749,12986944728737794744337),(1758,9150292209824074612856),(1759,262463237744553761983627837444),(1767,13577375657530682368048),(1778,169331569106964),(1779,67103352950413652806238343),(1783,13577312605488510918735),(1784,13909417055807471452239),(1800,14093884496543895789647),(1802,1333121018596032520),(1806,170431215026229),(1811,2150173129678439523142843855552528),(1817,1261021641035636744),(1821,195719848542213),(1825,1842008534095642628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755172 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac30884bd02dd 0x5e41ed81230dae 0x20b2066c5450dae 0x14c4f188890552) (w 0x1abc066817b00da 0xeec2ce80b30d5a 0x2584030809d158e 0x3cc1eb81a30392)) (q (w 0xc5c00282ab122a 0x189c1fc80af12f6 0x3bc28a854513f6 0x256c1158a61074e) (w 0x291412c80350afa 0x28ac52d8a390016 0x245407981a280a7 0x2be11580050ab2))) (q (q (w 0x18cc1da8b15012d 0x282412084250076 0xcc0d28c63015e 0x8ac1d38a5b02a2) (w 0x4401a857d12b6 0x2cc35784b6812f 0x27439685670ba2 0x7244b08061034a)) (q (w 0x245407983d7038a 0x1405786270ab2 0x1b5c11583a7086a 0x25c01a857d12b6) (w 0x28e452d800b148a 0x3940d240059456 0x52c08d8dbd02da 0x6a204ec4250dae)))) (q (q (q (w 0x9d4389823d0dfe 0x1cb404e81c512c2 0x276120822b074e 0x72401f872d022d) (w 0x1846de83d70126 0x1abc4fc8537031e 0x145048425013a 0x291436b8053012e)) (q (w 0xe9c1158a390016 0xd452d857d12b6 0x298439e8a611456 0x2982002ca2b0af6) (w 0x2e002873f0b0e 0x19341f985e1034d 0x192c2dd8a451412 0x3cc6de8a39027e))) (q (q (w 0xc5c39f8a61149e 0x2c4ad874714b6 0x10ca01fc035000a 0x16e412485e31bce) (w 0x196c37b83bb12f6 0x150411c873514c6 0x1d1c52d8a45007e 0xb9201fc035000a)) (q (w 0xeec4bd81510152 0x1cd4531865b0dee 0x150411c8a45007e 0x2c4ad874714b6) (w 0xca01fc035000a 0x54411181a507a6 0x1d1c11c85410b72 0x30460540338022))))) (q (q (q (q (w 0x2364551837f070a 0x25ec1dd8a391696 0xfc39a8a630066 0x2c4ad874714b6) (w 0x293c002873f14c2 0xd400a803501de 0xdfc1c287d0800b 0x14e40ed80128017)) (q (w 0x4415740358a7a 0x14e0088438807f 0xfba030c0110895 0x4469140978022) (w 0x2be0088632813b 0xb1a059c0110505 0x4413140cd8022 0x3660088ace81af))) (q (q (w 0x162008c011010d 0x4ec3a840598982 0x138c57f40878282 0x283206fc61f08ce) (w 0xebc03140eb8176 0x9c50d40ed8b72 0xfa2088c00501f3 0x424060868705fa)) (q (w 0xdfc31e8a4f13de 0x45e53188d9070a 0x16946928aa31695 0x44451c81170cc2) (w 0x286c5318a5b1272 0x1cd45154117800a 0x28ac39a81168243 0x1450d804115ee)))) (q (q (q (w 0x4442bd8120822f 0x142968a1a8243 0x48c3a38a2a8247 0x295208bc117024b) (w 0x2a8c4c087fb1776 0x23c04b412994fa 0xab43df40898112 0x2f241dd88e2811f)) (q (w 0x28e204bc317028a 0x1cfc5308a4f0c96 0x282452d81231456 0x4d60918a2b0e8e) (w 0x256c002858701f1 0x2e41e7876881f3 0x2e608d8dbd080a 0x2e40c283d30389))) (q (q (w 0x1140c181330332 0x4d4116854b0bc6 0x11608b81231456 0x28e431e80c107d1) (w 0x3cc04d837f070a 0x9d204dca4f13de 0x236406a819503ce 0x25ec022809b1472)) (q (w 0x4d42a58111012e 0x296c0028a1b14c6 0x45c0918a2b045a 0x296c18280f9008b) (w 0x2c3204dc125122a 0xbe46398815080a 0x254277854b008a 0x28ac04d8237026a)))))) (q (q (q (q (q (w 0x11607c81170246 0x444022809712f5 0x1d1c0028a1b14c6 0x11609081231456) (w 0x1e7a04ac015126d 0x24ca04bc045000a 0x54497409b802a 0x25e0138096802b)) (q (w 0x5614e8b070029 0x4a05ccb0708c5 0x141b240d589ca 0x44629680f9812e) (w 0x1a1c6ce84191651 0x45e37684fb0b06 0x276451281890171 0x56c07c81111446))) (q (q (w 0x2e604b80450056 0x2e40228015012d 0x28a400285ec802b 0x1d140224005802a) (w 0x15540224005800a 0x1f72002c0050cfe 0x1f542bf856f1be2 0x56376837f0c7a)) (q (w 0x2a640c6850f0f35 0x2eec1d9836d0b22 0x3845b680ef0dea 0x3d40808b19005a) (w 0x1418b8763065e 0x143c2668cf4805b 0x25e15a8840808b 0x3bc2ed80451a51)))) (q (q (q (w 0x23445ac88d30f2a 0x282022c0850dc2 0x11205ccbbb0212 0x23445ac80230bb2) (w 0x22e415e88d30ec6 0x1421a86e1119e 0x1344638aa30172 0x22e415e80ef01fe)) (q (w 0x1421a86e1119e 0x2db40168080808b 0xdfc00d402d8ec6 0x1e540118045005a) (w 0x2a8c46987630f96 0x2d6421a82bd118e 0x233c45c804d11a2 0x2182011c0050dc2))) (q (q (w 0x116002802d8212 0x287c026c01f0009 0x8c00284350002 0x1040268a188047) (w 0x1d22040c43514ba 0x8c04080b98e0e 0x8e14f80050db2 0x24ec020804d1255)) (q (w 0x2e4011892d086a 0x1400180050db2 0x20639f8a528047 0x2e613d873f0045) (w 0x1d8c3ca803100f1 0xbac136862080f3 0x3d40ae8b7f069a 0x2db418b862900f2))))) (q (q (q (q (w 0x6c53c40e18ec6 0xc43e587950292 0x1b6c46987630212 0xf7a00dc0b9000a) (w 0xbe41d78099082e 0x5946ae8d9306f6 0x18b452b8ac50ac2 0x2e4383801b0c56)) (q (w 0x2db401185d50db2 0x22e446488e111a6 0xc00286db119e 0x9841974003800a) (w 0x2db434180e08037 0x26600286df11a6 0x292c4f58861017a 0x297c36f88d30ec6))) (q (q (w 0x297404280050092 0xc01181090e7e 0x13f40e78d7e8007 0x5c41d8a8b0592) (w 0xc40058785051e 0x231c077890315b6 0x182c4688b590ec6 0x2db434183170dda)) (q (w 0xe74470858311a6 0x52407486e11192 0x73c343400b800a 0x17043c983b30eae) (w 0x3a40a4800b01fa 0x2db449980ef0d06 0x182c4688b5911a6 0x2e4024893d0dda)))) (q (q (q (w 0x1437088c911c2 0x140008003126e 0x2e40df892e802f 0x1b844648889002e) (w 0xe0028003126e 0x22ba00bc04914c9 0x7a011c62b0c5e 0x36fa018c005086a)) (q (w 0x4140ae8363056a 0x42c70a826d0196 0x2e9412c861505a6 0x3bc01880451442) (w 0x1d8c3e58b6d010a 0x2324444802311a6 0x1cfc0d780050dc2 0x10d40268a2c8063))) (q (q (w 0xc3a38031143a 0x10d402480ea8063 0xc60138030808b 0x1bc33585910ced) (w 0x1be376857f193e 0x22a4455835d05bd 0x21dc551806f10d6 0x231c2f7866911a2)) (q (w 0x26437680050dbe 0x75c0778a3f00df 0x1f2c46488e1010a 0x2e600286df11a6) (w 0x2140eb80ef00dd 0x234c3e588c911c2 0x2082037c0050dbe 0x16342ec85d709f2))))))) (q (q (q (q (q (q (w 0x28543f086310dae 0x231c551831700de 0x19fc05c80050dbe 0xb2037c0310006) (w 0x3bc0378a250132 0x2384018808503ae 0x1b7c46987cb1192 0x1d1c001402d800a)) (q (w 0x40024003805a 0x1244bf40038006 0x12400180ba805b 0x1245174003800a) (w 0xe1415d801a8063 0x9bc4f686a88037 0x114037c0ef000a 0x12001c003000a))) (q (q (w 0x19945bb404585ea 0x4b4026892c8133 0x24ba05cc003086a 0xfe43be40bb8006) (w 0x1b7446480bb04b2 0xc49580b9000a 0xcba001c0050002 0x6ca05cc31906fa)) (q (w 0x28c200bc0170092 0x2ee00281090c2a 0x1439f801f13f9 0x8c545401f8006) (w 0x3bc05c8d790256 0x18a4464888916da 0x1e542af83170ec6 0x1457586df11a6)))) (q (q (q (w 0x2eec4f483e2817b 0x147c3df81270256 0x157c19780bd1466 0x1b5c001861515d6) (w 0x23245668795084a 0x2db434188c71546 0x1b7c46987630c52 0x2f60848317000a)) (q (w 0x42430a873f1441 0x7c05d8005017a 0x42430a80d2803f 0x7e00f80bb800a) (w 0x7e00f81090089 0x7ba05ec4eb01a9 0x7e00f80050212 0x1400f80410bd1))) (q (q (w 0x32e0248a1e8083 0x2dfc3ca8229135d 0x1b7c4698b6d0272 0x1042c040d5800a) (w 0xd84068401f803e 0x4242be81df100a 0x38741c186290efe 0x234c3b18b6d062e)) (q (w 0x7c00286df01de 0x34639f89fc8083 0x5a040c0811449 0x7c020800500de) (w 0x1f4639805a803f 0x2c2020c2250622 0x1be639805b0116 0x257a030c0bd00c2))))) (q (q (q (q (w 0x13c4020407d8092 0x2c62bf8b488083 0x238446987630035 0x2a4059401b9192) (w 0x120c3248cc68153 0x20d426083bc8167 0x1d1c36f88cf1172 0x89c5018005142a)) (q (w 0x1e413f860681c3 0x3844ba407996da 0x5242f78b7300f2 0x6c46988c70ec6) (w 0x1408486df01de 0x1c2c001801f0dda 0x1e45b940e1800a 0x42400d81490d06))) (q (q (w 0x1b7c469876316da 0x2dc00a401b800a 0x22e446987cb11b2 0x2324470860b119e) (w 0x289400d40158dda 0x7c070857b01de 0x6c08480d48037 0x1d4417d401b8176)) (q (w 0x1be05e806e803f 0xecc1dc87d718d9 0x3bc1c5407981de 0x1436e801b1266) (w 0x2bfc2498bb4816f 0x75407981bd06f6 0x379408584250c3e 0x234c05187631262)))) (q (q (q (w 0x14f4499892f0dba 0x6c49484ed000a 0x2dc09640a38006 0xd9c0d840b78036) (w 0x24ba05dc8ed0e36 0x24f40518937016e 0x6c49680050092 0x28e002801b0322)) (q (w 0x6c051870715f1 0x2dc39e893a816f 0x14a205ec01b126e 0x2a8406accdb04da) (w 0xf7c04782f909b2 0x170410d83af0766 0x233c45c8003123a 0x1a0c36c8417016e))) (q (q (w 0x42c1bd825916da 0x379407e80a30afa 0x232456687630742 0x24f436e88d31266) (w 0x6c00280bd0092 0xc1dd80ce8007 0x3bc12c8de5037a 0x222446987630146)) (q (w 0x1b744638aa31192 0x1405e8049127a 0x400d892f0036 0x5345ee4003800a) (w 0x1a741fb84fd04ee 0x43c02280b91046 0x2b34469876301de 0x231c55188c91112)))))) (q (q (q (q (q (w 0x1436d88d116b2 0x54403b401b87f2 0x1cfc4ae40458006 0xdf40c54077929e) (w 0xe409d87990dea 0xc5c1dd86a7069a 0x234c5b688c901de 0x16a01cc0050dba)) (q (w 0x2462049c0930482 0x28e024802d1b56 0xc4511801912dd 0x1a542294019800a) (w 0x2340068d130816 0x109c0a9853303b2 0x1402480030a8a 0x2e647380d2816f))) (q (q (w 0x109c05b86231a25 0x151436c800d011a 0x25c2046c0050006 0x2db470e88e70776) (w 0x2c14464888911a6 0x2de00286dd118e 0x2c144698b6d0175 0x196c00286dd118e)) (q (w 0x9445ed8b188177 0x295c016805704de 0x1454001815b016e 0x1b7446987630f96) (w 0x336a02bc0050092 0x1efc0be82b500da 0x1e6402d8b19022a 0x49c09d822b10e6)))) (q (q (q (w 0x1a0c0628953009e 0x1cac54380390776 0x25cc5248a3f0b3a 0x3bc00c808d00ae) (w 0x1d8c5b680030a8a 0x1b744638aa311a6 0x272027c0050092 0x1514006815301ca)) (q (w 0x3072006c4250dae 0x99c4b8861704b2 0x49c54c8b7f0776 0x37c22b856507e6) (w 0x22244698b6d0c3e 0x24c21286d71192 0x140248545001a 0x2b5c01d40578006))) (q (q (w 0x2d0432c812704ce 0x16741dd8c55018a 0x1b621286d70006 0x1efc04780590385) (w 0x542be85c10766 0x1b44b8810b1bca 0x2a8c3b1851501de 0x1a0c46788b9118e)) (q (w 0x10d401488d316da 0x232444480030046 0x11e200ac0050dba 0x9641dd89050b1a) (w 0x54510896f008a 0x10d407780570052 0x232444488d316da 0x1436e88c71546))))) (q (q (q (q (w 0x325a00ac04f0006 0x25dc05185050b1a 0x8e67684c109e2 0x23c04b849f0cdd) (w 0x22ac0938363028e 0x3794115806710e6 0x3a4069807d0216 0x8c01481b90afa)) (q (w 0x28bc01683170d4e 0x16c010801514ae 0x17ec120800d0126 0x151421a80ef009e) (w 0x234c3b18b6d0006 0x233c45c88d110ee 0x3600280490dba 0x1acc28440158e8e))) (q (q (w 0x21cc29c803501b2 0x163409389670a66 0xeec53789531532 0x2ec4b98a3f0072) (w 0x8e44638aa30a8a 0x2db400e80150052 0x1402486dd11a6 0x10d4001800d0e7e)) (q (w 0xb403d8a48802b 0x56c00e801514ae 0x234c3b18b6d0a2a 0x1cfc00280490dba) (w 0x34ca00ac003001a 0x241401d858d0d82 0x2d0454c8267024e 0x8621286d70006)))) (q (q (q (w 0xeec4b884bb12f9 0xa40d383f30042 0x234c5b684350e8e 0x231c55188c91112) (w 0xc39f80050dba 0x3400a876d0306 0x34c1f984ba8047 0x5c3a38029034e)) (q (w 0x543b681830046 0x2324444800d0baa 0xc21a80050dba 0x291c4738a3a801b) (w 0x2c14464888911a6 0x1b7439e857b118e 0x20c5114015800a 0x232444488d3002a))) (q (q (w 0x1436e88c7160a 0x3cc5d08274802b 0x15141d38a311bca 0xc006822102a2) (w 0x2ec51180651a02 0x234c3b180030a8a 0x10d401480050dba 0x2e45244015802a)) (q (w 0x222446980150047 0x1b744638b051192 0x1d200ac0050092 0x15f434180210af6) (w 0xc5c6f28a2101a6 0xff4469876316da 0x231c55189050b1a 0x5f407980050092)))))))) (q (q (q (q (q (q (q (w 0x54401d80af0442 0xc00685450482 0x5600286dd002a 0x254a010c5b90151) (w 0x1f201aca470b0e 0x151405d80170b0e 0x8401a80050006 0x9243a384250052)) (q (w 0x10d400a85d50e7e 0x3411081510a8a 0x56026800d8006 0x2db400e873f0032) (w 0x1402486dd11a6 0x28b40768e1c803b 0x544006804d148e 0x2882010c0030442))) (q (q (w 0x222401ac8e7002a 0x1cfc4638b051192 0x1b744698b6d0042 0x134511403b800a) (w 0x8439f803b008b 0x1b744698b6d001a 0x11245104021800a 0x150400a8ac11446)) (q (w 0x1454001801d0042 0x1436e88c91112 0x543a38018803b 0x1436e88d316da) (w 0xecc3eb80b08033 0x9bc70e8e1113da 0x1a44638aa301de 0x2db43418763000a)))) (q (q (q (w 0x262010c6ed11a6 0x163408f8d2508f6 0xebc1d980630fae 0x3bc1378e1d13da) (w 0x1a44638aa3001a 0x2db43418763000a 0xc110815111a6 0xec3a38a228077)) (q (w 0x19940d8404f802a 0x1a1c5518b050862 0x28945118e1d0766 0x640278541002a) (w 0x231c00180ef0d06 0x1d8c00e806916da 0x8c00286dd11a6 0x2c14464888911a6))) (q (q (w 0x1402486dd118e 0x387405d8b908033 0x1436e88d316da 0x239c05d8a36803b) (w 0x2c14464888911a6 0x13e00286dd118e 0x13c523873f0089 0x1a1a027c019001a)) (q (w 0x168c09d81f50bba 0x29bc3538a990b56 0x25cc51f8a430776 0x232447080ef003a) (w 0x6418b88c71546 0x1d8c0348b6d0d06 0x13c00286dd11a6 0x1b74010803a803b))))) (q (q (q (q (w 0x7440314021800a 0x13451185b90016 0x845008a3f1486 0x740e581510442) (w 0x1454001815b009e 0x1b744698b6d001a 0x234a00cc019000a 0x2c144648889006a)) (q (w 0x150400286dd118e 0x34022401d8006 0x6400e80030a82 0x232444488d30046) (w 0x12436e88c7160a 0x10ac2214019800a 0x8635b8a2c803b 0xa42011c73d1451))) (q (q (w 0x8600a8021002a 0x2437986611329 0x16342da87230e4a 0x10ac0c0400981de) (w 0x27429985350496 0x49c04381db0012 0xe41dd80771532 0xc0778a2d12fa)) (q (w 0x231c55188d316da 0x5c00c86d70dba 0x8400280150292 0x1bcc33086468013) (w 0x3bc5dd87230e4a 0x168c2108828806b 0x1d6441580350b56 0x1a9c54c813b010e)))) (q (q (q (w 0x34401ac96f0776 0x3407780090e7e 0x231c55188d316da 0x233c45c88d116b2) (w 0xc5c00c85fb0dba 0x540a48515002e 0x2b02004c021000a 0x840048541006a)) (q (w 0x234c5b6800301de 0x233c45c88d116b2 0x5c18b80190bf6 0x2a8c00a80810292) (w 0x1428a86dd118e 0x43c60685128013 0x158c27c803312ba 0x2324566800d145a))) (q (q (w 0x6436b80050dba 0xd60018009002a 0x242a00dc01b1441 0xfe401287b7013e) (w 0x34439f817f1442 0x35c1604025801a 0x87c05a808900a6 0xfe4510403b8442)) (q (w 0x141c01d890b0f6e 0x9421585c50a76 0x23445ac88c91896 0x6436b80050dba) (w 0x84004822102a2 0xd406880030e7e 0x253a004c015001a 0x1cfc06880090036)))))) (q (q (q (q (q (w 0x5c0408021006a 0x2600a8005001a 0x2a642d580871709 0x52400dc3bb128e) (w 0x3bc5178a2512de 0x1436e88d316da 0x297c525801a8043 0x234c5b680ef12f2)) (q (w 0x1d1c00281490dba 0x12400a80090042 0x13f46bf401b800a 0x1d5c14781cf1a2e) (w 0x3f41d987930fa2 0x25ac2c1800b0b82 0x56c077838b01d2 0x232400685150006))) (q (q (w 0x642fd88d116b2 0x52400d876300d2 0x1b744698b6d0d06 0x2e00486ed000a) (w 0x2c316839912e9 0xb2005c009000a 0x6c0058a5701d2 0x642fd80050092)) (q (w 0x3bc123400b8012 0x231c551838c8037 0x5fa010c8d116b2 0x54436b8727003a) (w 0x434510401d8006 0x234c3b1800d13fa 0x1b744648009002a 0xcc4ac400d800a)))) (q (q (q (w 0x642c3800d0e8e 0x96001800b0012 0x6c68b83b30285 0x1f414986830dda) (w 0x13e4019847b0c62 0x342a08563003a 0x2c0e580250b0e 0xc5c00a800900d2)) (q (w 0x2db428a800301de 0x2a8c46488d30ec6 0x17ec00286dd118e 0x3374004c0190dae) (w 0xf42bd80050002 0x140cf80090006 0x2e00280010012 0x295460c82ad04b9))) (q (q (w 0x28406e8d990f32 0x1cac1d28a99182e 0x3bc35383bb0072 0x233c45c88c71546) (w 0xc01e800b062e 0x287c3418149142a 0x1b744698b6d0092 0xa12006c0050012)) (q (w 0x23c15a84d901aa 0xc0ad87730f7e 0x233c45c88d30f96 0x5600580050dba) (w 0x6600486710b01 0x24001857d0079 0x23c26980148037 0x379407e85c10766))))) (q (q (q (q (w 0x3400d80190216 0x2c46788b90ec6 0x52450a8003007a 0x2db40248a1f0d06) (w 0x1400486dd11a6 0x24001803d0af6 0x240cf80050002 0xe0028001000a)) (q (w 0xd441a68269086d 0xec41db87d6800b 0x3bc23287dd000a 0x26340f882988013) (w 0x209c3a885031782 0x24aa005c13901de 0x1a006c003001e 0x312c03080078006))) (q (q (w 0x56001821b095a 0x66045809100b5 0xe4200dc0030225 0xc22f401d8006) (w 0xce00183a2804b 0x7b201ac0030959 0xc56940398006 0xf6001830a8077)) (q (w 0x1d7a022c0030795 0xc07d404d8006 0x3e001800e809f 0x1aa029c0030231) (w 0xc02f40578006 0xfe339803e8007 0x1666ae862d0be9 0x349202fc73f12f9)))) (q (q (q (w 0x160c2b9860d049a 0x25bc00a890a80c7 0x5633f8b99154a 0x128435082970c19) (w 0x23b44ab86050ab6 0x2e640018b050cb6 0x11c2001c26f121a 0x317413684a7063a)) (q (w 0x2fd410c85a30eaa 0x4c41dd8b991872 0x2a8c469879516da 0x1b6c46788b9118e) (w 0xe244c5821280cb 0x1d4c15a87b300e6 0x19841388d7f08ca 0x19e1dc83bb0766))) (q (q (w 0x282a034caab14c1 0x13146e7406b81a2 0x2184435836880db 0x1f5203ac7b10426) (w 0x32f203bc30105fa 0x1bcc109883b068e 0x1d443d1883d0f5a 0x1f5443d8253099e)) (q (w 0x2a9c5c0826d04d2 0x1f2c464807700da 0x1b7446788b911a6 0x1b60328075010a) (w 0x154a03dc12b1c65 0x160c6ae8be10cc2 0x1d4122806c80fb 0x9b42fe40838b0e))))))) (q (q (q (q (q (q (w 0x2e6462e85ab0eaa 0x2261dd89470262 0x234c3ca807b0105 0x2912041c6e1010a) (w 0x53c50d408d8e8a 0xae428c88bc811f 0x24601d8301012e 0x286a018c0311455)) (q (w 0x12449e40938196 0x1cd453140979272 0x4610e80108133 0x23242c182cd15c5) (w 0x16ac5fa831d0d46 0x360416e8c390b46 0xeec4638aa30262 0x1b7c4698b6d1732))) (q (q (w 0xe40078af8813b 0x1cf459d8936813f 0x38ec1898087107a 0x31460b87230d36) (w 0x24cc077859d0776 0x22244698b6d001e 0x1b844638aa31192 0x38c243408780ae)) (q (w 0x1e844078005003a 0x305c40f84650fba 0x1984320863f00f2 0x23dc3b582a50cc6) (w 0x3bc39e893700c2 0x234c5b688c91266 0x233c45c88c71546 0x6ac38380570dc2)))) (q (q (q (w 0x21c48e80070436 0x19840634007801e 0x134c2bc82730b32 0x15b439e893717ae) (w 0x312c003892907f2 0x3bc043891d006a 0x231c582800f1266 0x15c37088d116b2)) (q (w 0x27c01980250072 0x1e01c800f169a 0x2a8c34381b500c5 0xfc34c401d918e) (w 0xacc00984e9014a 0x7140e481970332 0x4e30f8045019a 0xa1c144825b003d))) (q (q (w 0x3cc2af81670692 0x242c03f807b0026 0x28944ec8a210082 0x288c08e800f125a) (w 0x1264218875b19d6 0x1641d983b9003a 0x234c3e587950ae6 0x2d644638aa3160a)) (q (w 0x25bc370858311a2 0x24b4516809d0bfe 0x28844ec8a25001e 0x18d426e40139452) (w 0x95415680670fb2 0x2ee401d86371be2 0x15cc00980590c7a 0x1f2c3ca81ab006a))))) (q (q (q (q (w 0x231c55188e111a6 0x160c37688cf1172 0x2744b786e11192 0x2894007892d145a) (w 0xdc0038a2113b2 0x1212009c007145a 0x19842d186a3063a 0x1d542798da7068a)) (q (w 0xeec10c8c3917ea 0x234c3ca8b6d0262 0x231c55188c91112 0x9f400a401d8dc2) (w 0x3334637869101a2 0x24b4510847f0c7e 0x1a3a00fc889001e 0x2f3c10980770996))) (q (q (w 0x210c33087b30682 0x162c239886910c6 0x186c2f282b6806b 0x109400a82670686) (w 0x288c36b800f125a 0x565828a2117ae 0x1a0403685e508b5 0x31bc017807b0d0a)) (q (w 0x544fe8627010a 0x2eec391871f0cb2 0x7c01a86f30ab6 0x1f2c3ca8b6d1192) (w 0x23445ac8aa311a6 0x6ac38388cf1172 0x2f5c51186d70cfe 0x7437088c7160a)))) (q (q (q (w 0x2894007892d0046 0x390a00aca2113b2 0x84c03f8aa500f6 0x119441e87b30682) (w 0x360405f80f0803f 0xd63308bcf0e4a 0x7e4112874d0e75 0xb0a01bc00f125a)) (q (w 0x6b466a87590f46 0x1f745dd834100ee 0x157c2a98465107a 0x38ea01fc5850aea) (w 0x222401a87210d36 0x22e44638aa31192 0xd633086e1119e 0x1062018b471c75))) (q (q (w 0xbc43ab80db0031 0x10a431d88fd0faa 0x94375869b0e26 0x326c03d40198cfe) (w 0x1f443ab850f063e 0x963c480f10faa 0x1c7c411801901a1 0xd41dc80251a6a)) (q (w 0x2db401f8661179e 0x22e44638aa30f96 0x234c3ca855f119e 0x2b344448041003a) (w 0x25bc01b86e11192 0x81c4858023003a 0xcc00a894f07ea 0x24b451289d90026)))))) (q (q (q (q (q (w 0x1e0038a21001e 0x1c0068039141d 0x24e401c8a2a800f 0x1554003c00f000e) (w 0x2f146798076801b 0x2f3c39c803d0dce 0x225c45988f309a2 0x2f5c32d826f160a)) (q (w 0x3bc02b829d0136 0x4e00680070072 0x22ec5e283010075 0x222c5dc86ed04de) (w 0x161c00ac65b0c7a 0x289451187391556 0xac00680131442 0x3bc1184007800e))) (q (q (w 0x9c003400d85c2 0x400340138af6 0x642aa8a2a8033 0xd0c54840198026) (w 0x2c1455188bf17f2 0x179c01386ed09f6 0x28ac0158a230cb6 0x4c51080070002)) (q (w 0x10a408b40238032 0x77401188871166 0x13ec51289d90b1e 0x196c2f380270dda) (w 0x4515802b1446 0x640098a21000e 0x1c3a38a36800f 0x663a380068027)))) (q (q (q (w 0x2b8a011c7451471 0x1d1c49b40258166 0x272019c00f000e 0xd607782190c5a) (w 0xc7416680250bd5 0x16ac2d182dd0d46 0x251c5cc80c90c5a 0x234c5b680ef0432)) (q (w 0x4c36e88c91112 0xde0cf8006804b 0x16600c84350051 0x160c006860d1a49) (w 0x214010828b0ae6 0x292c4f585d5004a 0x231c5518033140e 0x297400980590dba))) (q (q (w 0x3600c80070e7e 0x322010c73f00d1 0x2b3454188230d4a 0x4c40b3878d0f16) (w 0x1d3c1378d06804b 0xce0778cd50512 0x1c006874514b5 0x3c48e400d8032)) (q (w 0x186007891a80b3 0x4a2031c00f1265 0x29f4280883d0b4a 0x1a6007893880cf) (w 0x3203bc83318dd 0x9e203cc0190656 0x290c01480950272 0x3400c80790056))))) (q (q (q (q (w 0x19042fc400d8026 0x152c495401384aa 0x12e400640198a7a 0xf203cc0070f76) (w 0xfa01ec0070e7e 0x234c3e587950206 0x2a8c040801d1192 0x1eec2ea86dd118e)) (q (w 0xb9201fc00d000e 0x1a6c0a640878eda 0x231c551806d0faa 0x234c3ca808500f6) (w 0x1eec00e80750dba 0x1b600385d5001a 0xfc03685531775 0xbc00982bf099e))) (q (q (w 0x1ac606808518de 0x7402f8aaf010e 0x19fc01e873f148e 0x232444480ef03fa) (w 0x2a8c04088d116b2 0x1eec00686dd118e 0x8403c80070baa 0xa00ec0070baa)) (q (w 0x1f2c5b688c70baa 0x1b844648acd11a6 0x1c02b8a33001a 0x25c411382e48007) (w 0x1e545b6876d0112 0x28cc00e86e111a6 0xc518800700ae 0x20c1d9807c8043)))) (q (q (q (w 0x844ff802f00ca 0x28cc02b80031462 0x3433f80070baa 0x162001c01d01de) (w 0x14ac172896705b2 0x8cc498866d0eda 0x19fc0038019001e 0x66030801d001a)) (q (w 0x6c6bf80dd0009 0xb5c3658c9104aa 0x1e0400c800f1252 0x160c2b98b850fba) (w 0x2db407780630702 0x37c4475888911a6 0xc5dc86ed0c7a 0x7437088c911c2))) (q (q (w 0x41c0204005801a 0x160c01a8573003e 0x1f2c3ca80070baa 0x23244448acd11a6) (w 0xe04376863d1be2 0x14006801d0dc2 0x17ca001c00301de 0x13044ba8227106a)) (q (w 0xc3168c870432 0x233c44488b9000a 0x3400386e11192 0x16246f782148007) (w 0x156c5828cb51166 0x77400a888b178a 0x22ec13786e717ae 0x1bb400385d50cb6))))))))) (q (q (q (q (q (q (w 0x2952002c00d0c7a 0x1a8c18e83d51c76 0x2e645fa8c5d1772 0x23bc5b6888911c2) (w 0x16341dd8a6f11ea 0x8cc17285e312f6 0x293c006858712b6 0x1c0c1853d0e8a)) (q (w 0x293c002808d0eda 0x3bc011874500d2 0xac40084015800e 0x3041d785b913a6) (w 0x34945368bbb12f6 0x293c006800714de 0x1fe434280768023 0xb8c1368b990fe6))) (q (q (w 0x4c401287871816 0x342c180850776 0x1984048820c8033 0x6430685f50b5e) (w 0x160c2b985d50022 0xfe42558915009a 0x256c02282330c7a 0x28240778a4f0b0e)) (q (w 0x8c034800d002a 0x7400180070e8a 0x131402782348023 0x4c6378b690076) (w 0x222410682d71656 0x23d447788f116da 0x28241fc85870022 0x1a45278005002a)))) (q (q (q (w 0x3bc00180230e8a 0xe006801d000e 0x140474011806e 0x27545088a150022) (w 0x4001c01d0006 0x4e01380028023 0x13bc056808b0475 0x13bc0298814802b)) (q (w 0x3417c830502e6 0x89c00880030a2a 0x2a00cc045000e 0x22cc0338b6d14fa) (w 0x1a4412a825b117a 0x4e452780ef0a4a 0x78c00c84350b06 0x152451c863d0b0e))) (q (q (w 0x4c001851500d2 0x2e0088715001a 0x1f2c3aa8573003d 0x3bc2ea88bd0f2a) (w 0x160c09c8a4f000e 0xc03485871552 0x6e00680130022 0x1c743c5881d00a1)) (q (w 0x4e428b81670ae6 0x6c52c84db0006 0x293c002800b0996 0x6421a858301de) (w 0x152451c858703c6 0x3400980030a2a 0x44034807f0e2a 0xd4438e8a58800b))))) (q (q (q (q (w 0x1f2c5418981117a 0x141368aa50f82 0x161c0f180190272 0x145403485491472) (w 0x1c5400680130006 0x118406b40058022 0x1c056819b002a 0x13402d400b8022)) (q (w 0x140b9800b00a6 0x11438a8549044e 0x1c009858703c6 0x1600880030a2a) (w 0x3dc2078a9314fd 0x5d404283f9020e 0x28e427d80051412 0x440018069149e))) (q (q (w 0x1d14006801301de 0x160538003800e 0x361c0e186a30d61 0x1e001863d11ca) (w 0x24f2005c41f0071 0x2922006c003001e 0x2e0018a2f0016 0x174627862308a1)) (q (w 0x231c582867f0bf6 0xe401840118dba 0x11fc71340138006 0x5631e86090d22) (w 0xc51e80491471 0x43a380128033 0xc33f8555012e 0x1cc4009401b801e)))) (q (q (q (w 0x155400d8a63012e 0x14b4001800f0cfe 0x28ac0018098803b 0x19fc2aa801b003a) (w 0x2a9427789188037 0x234c3e5826f0022 0x4c049853d0dba 0x401c80170c7a)) (q (w 0xa400c8a63012e 0x3c00184350036 0x295403880548023 0x4bc1d881d30ea2) (w 0x51c27980db146a 0xbe4180806f0012 0x2b243aa8919002a 0x231c52b80ef0262))) (q (q (w 0x160c469879516da 0x1b742b988cf1172 0x6431e80050466 0x29243b68039002e) (w 0x24c04b80130022 0x6c0148a630002 0x560078003086a 0x5401685b913c1)) (q (w 0x44524876d0306 0x4c00b853d000a 0x298c00080930072 0x160078003012e) (w 0x25c008c0ab0025 0x3c00180050092 0x2172002c0050e6a 0x1cbc001800d0072)))))) (q (q (q (w 0x39c001869f000a 0x143978003000a 0x1cb457c892c800b 0x11a006c00f001a) (w 0x28bc00580390056 0xc0068005141a 0x124008800c8017 0x2e005872f0016)) (q (w 0x36001800f026e 0x11d43c7804b0065 0x1e5403d87cb0002 0x23445ac82bf11a6) (w 0x21400c8ad90dba 0x145068a63001a 0x4c400440018006 0x5740034009801a))) (q (q (w 0x30c26f82d70012 0x119403980010086 0x2d642b98a8f057e 0x1e5444488e10b06) (w 0x234c46488d116da 0x299453180850dba 0x3bc52b8a0d15b2 0x34005873f0baa)) (q (w 0x1cd40018019000a 0xc2d980018016 0x10e5e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h42 h44 h46 h52 h58 h59 h64 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,Z4107,Z782,Z782⟩,(R u42 Z1730 42),Z2613⟩,⟨⟨Z159,Z3769,Z159,Z159⟩,(R u20 Z995 20),(R u37 Z1908 37),Z2862⟩,⟨⟨Z471,Z3901,Z471,Z471⟩,(R u20 Z1195 20),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨⟨Z615,Z3983,Z615,Z615⟩,Z1510,(R u46 Z2345 46),Z3415⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R u96 Z809 96),(R Z4133 u114 114),(R u96 Z809 96),(R u96 Z809 96)⟩,Z1791,Z2681⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,(R u85 Z1062 85),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨Z502,Z3921,Z502,Z502⟩,(R u121 Z1268 121),Z2197,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4005,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1538 96),Z2395,Z3449⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1844 u44 44) u52 52),Z2766⟩,⟨⟨Z353,Z3835,Z353,Z353⟩,Z1102,Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z529 27),Z3941,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1340,Z2256,(R u128 Z3307 128)⟩,⟨⟨Z718,(R Z4042 u114 114),Z718,Z718⟩,(R u96 Z1583 96),Z2424,Z3508⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,Z4165,Z908,Z908⟩,(R u37 Z1880 37),Z2814⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1144 21),Z2042,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z570,Z3961,Z570,Z570⟩,(R u21 Z1449 21),(R u46 (R u37 Z2285 37) 46),Z3337⟩,⟨⟨Z750,Z4089,Z750,Z750⟩,Z1659,(R u128 Z2469 128),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3601,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,Z4111,Z790,Z790⟩,(R (R Z1762 u106 106) u114 114),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z172,Z3776,Z172,Z172⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u46 (R u37 Z1914 37) 46),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u42 Z475 42),Z3908,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u96 Z1216 96),(R u121 Z2109 121),(R u46 Z3166 46)⟩,⟨⟨Z619,Z3991,Z619,Z619⟩,Z1520,(R u46 Z2349 46),Z3430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z814,Z4137,Z814,Z814⟩,Z1801,Z2700⟩,⟨⟨Z300,Z3820,Z300,Z300⟩,(R u85 Z1068 85),(R u37 Z1973 37),(R u121 Z2930 121)⟩,⟨⟨Z513,Z3928,Z513,Z513⟩,Z1288,Z2205,Z3263⟩,⟨⟨(R Z670 u69 69),Z4010,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,Z2401,Z3469⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4153,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1852,Z2770⟩,⟨⟨Z377,Z3859,Z377,Z377⟩,(R u85 Z1110 85),Z2020,(R u121 Z2973 121)⟩,⟨⟨Z534,Z3948,Z534,Z534⟩,(R u27 Z1358 27),Z2266,(R u128 Z3311 128)⟩,⟨⟨(R Z723 u110 110),Z4046,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1595,Z2428,Z3514⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 (R u20 Z941 20) 27),(R u101 Z1890 101),Z2826⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),Z2049,Z3102⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3968,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3351⟩,⟨⟨Z764,Z4094,Z764,Z764⟩,(R u37 (R u1 Z1678 1) 37),Z2511,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z800 u32 32),(R Z4125 u114 114),(R Z800 u32 32),(R Z800 u32 32)⟩,Z1771,Z2641⟩,⟨⟨Z180,Z3784,Z180,Z180⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u42 Z479 42),Z3913,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1228 96),(R u46 (R u42 Z2135 42) 46),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1526 u32 32),Z2385,Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z818,(R Z4141 u114 114),Z818,Z818⟩,Z1813,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z333,Z3825,Z333,Z333⟩,Z1076,(R u101 Z1986 101),(R u121 Z2934 121)⟩,⟨⟨(R u27 Z518 27),Z3933,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1312 u28 28) u58 58),Z2217,(R u128 Z3298 128)⟩,⟨⟨(R u46 Z681 46),Z4014,(R u46 Z681 46),(R u46 Z681 46)⟩,(R u27 Z1565 27),Z2409,Z3473⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z894 20),Z4157,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1865,Z2799⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,Z1129,Z2025,(R u121 Z3028 121)⟩,⟨⟨Z545,(R Z3953 u114 114),Z545,Z545⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2270 u106 106),Z3321⟩,⟨⟨Z731,Z4079,Z731,Z731⟩,(R u128 (R u96 Z1641 96) 128),Z2432,Z3521⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3758,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u20 Z946 20),(R u101 Z1895 101),Z2837⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,(R u85 Z1168 85),Z2056,(R u57 Z3112 57)⟩,⟨⟨Z604,(R Z3973 u114 114),Z604,Z604⟩,(R u85 Z1481 85),(R u46 Z2333 46),Z3384⟩,⟨⟨Z773,Z4098,Z773,Z773⟩,(R u101 (R u65 Z1704 65) 101),Z2560,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z805,Z4129,Z805,Z805⟩,Z1782,Z2645⟩,⟨⟨(R Z272 u5 5),Z3791,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1053 21),Z1958,Z2908⟩,⟨⟨Z491,Z3917,Z491,Z491⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),Z3226⟩,⟨⟨Z648,(R Z4001 u114 114),Z648,Z648⟩,Z1532,Z2390,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z822 96),(R Z4145 u114 114),(R u96 Z822 96),(R u96 Z822 96)⟩,Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z344,Z3829,Z344,Z344⟩,(R u21 Z1081 21),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨(R u27 Z522 27),Z3937,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1336,Z2221,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z688,Z4037,Z688,Z688⟩,(R u27 Z1571 27),Z2415,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z898 20),Z4161,(R u20 Z898 20),(R u20 Z898 20)⟩,Z1869,Z2806⟩,⟨⟨Z405,Z3870,Z405,Z405⟩,(R u21 Z1140 21),Z2031,Z3052⟩,⟨⟨(R Z559 u91 91),Z3957,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1436,Z2276,Z3327⟩,⟨⟨Z746,Z4085,Z746,Z746⟩,(R u128 (R u96 Z1648 96) 128),(R u46 Z2439 46),Z3531⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3763,(R u20 Z155 20),(R u20 Z155 20)⟩,Z981,(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z465,Z3896,Z465,Z465⟩,Z1182,Z2064,Z3129⟩,⟨⟨Z611,Z3977,Z611,Z611⟩,Z1496,(R u46 (R u42 Z2340 42) 46),Z3401⟩,⟨⟨Z777,Z4102,Z777,Z777⟩,(R u42 Z1726 42),(R (R Z2567 u52 52) u58 58),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,Z4108,Z784,Z784⟩,(R u42 Z1732 42),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u20 Z160 20),Z3773,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u20 Z1001 20),(R u46 (R u37 Z1910 37) 46),Z2863⟩,⟨⟨(R u42 Z472 42),Z3904,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1198,(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨⟨Z616,Z3984,Z616,Z616⟩,Z1517,(R u46 (R u42 Z2346 42) 46),Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z4134,Z810,Z810⟩,Z1796,(R (R Z2695 u84 84) u114 114)⟩,⟨⟨Z291,Z3814,Z291,Z291⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨(R Z507 u106 106),Z3923,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1271 121),Z2198,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4007,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1539 96),Z2398,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4150,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1849,Z2767⟩,⟨⟨Z373,Z3841,Z373,Z373⟩,(R u85 Z1103 85),Z2016,(R u121 Z2943 121)⟩,⟨⟨Z530,Z3942,Z530,Z530⟩,(R u27 Z1352 27),Z2257,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R Z719 u110 110),Z4043,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u96 Z1587 96),Z2425,Z3509⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,Z4166,Z926,Z926⟩,(R u37 Z1885 37),Z2815⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1154,Z2043,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z576,Z3962,Z576,Z576⟩,(R u21 Z1452 21),(R u37 Z2296 37),Z3339⟩,⟨⟨Z754,Z4090,Z754,Z754⟩,(R u37 (R u1 Z1666 1) 37),(R Z2483 u110 110),Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z4112,Z792,Z792⟩,(R (R Z1763 u106 106) u114 114),Z2630⟩,⟨⟨Z174,Z3778,Z174,Z174⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1932 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z476,Z3909,Z476,Z476⟩,(R u96 Z1217 96),(R u46 (R u42 Z2122 42) 46),Z3167⟩,⟨⟨Z621,Z3992,Z621,Z621⟩,(R Z1521 u32 32),(R u46 Z2353 46),Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z815 96),Z4138,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z326 u5 5),Z3821,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1069 85),(R u37 Z1974 37),(R u121 Z2931 121)⟩,⟨⟨(R u27 Z515 27),Z3930,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1305,Z2209,(R u128 Z3291 128)⟩,⟨⟨Z671,Z4011,Z671,Z671⟩,Z1545,Z2402,Z3470⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4154,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1853,Z2771⟩,⟨⟨Z379,Z3860,Z379,Z379⟩,(R u85 Z1111 85),Z2021,(R u121 Z2976 121)⟩,⟨⟨Z539,Z3949,Z539,Z539⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2267,Z3317⟩,⟨⟨Z724,Z4047,Z724,Z724⟩,Z1599,Z2429,Z3515⟩⟩,⟨⟨⟨Z139,Z3752,Z139,Z139⟩,(R u20 Z943 20),(R u101 Z1891 101),Z2829⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1159 85),Z2050,Z3105⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3969,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1467 21),(R Z2325 u110 110),Z3352⟩,⟨⟨Z765,Z4095,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),Z2547,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z801 u32 32),Z4126,(R Z801 u32 32),(R Z801 u32 32)⟩,Z1772,Z2642⟩,⟨⟨Z182,Z3786,Z182,Z182⟩,(R u21 Z1048 21),(R u101 Z1938 101),(R u128 Z2890 128)⟩,⟨⟨Z480,Z3914,Z480,Z480⟩,(R Z1231 u84 84),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3209 u110 110)⟩,⟨⟨(R Z644 u5 5),Z3998,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1527 96),Z2387,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z819 96),(R Z4142 u114 114),(R u96 Z819 96),(R u96 Z819 96)⟩,Z1814,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨⟨Z519,Z3934,Z519,Z519⟩,(R (R Z1314 u28 28) u58 58),Z2218,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z683,Z4015,Z683,Z683⟩,(R u27 Z1566 27),Z2412,Z3475⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z895 20),Z4158,(R u20 Z895 20),(R u20 Z895 20)⟩,Z1866,(R Z2801 u114 114)⟩,⟨⟨Z402,Z3864,Z402,Z402⟩,(R u21 Z1130 21),Z2028,(R u121 Z3036 121)⟩,⟨⟨Z547,Z3954,Z547,Z547⟩,(R (R u27 Z1367 27) u59 59),(R Z2271 u106 106),Z3322⟩,⟨⟨Z732,Z4080,Z732,Z732⟩,(R u128 (R u96 Z1645 96) 128),Z2433,Z3522⟩⟩,⟨⟨⟨Z150,Z3760,Z150,Z150⟩,(R u27 Z953 27),(R u101 Z1896 101),Z2839⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,(R u85 Z1169 85),Z2058,(R u57 Z3117 57)⟩,⟨⟨Z606,Z3974,Z606,Z606⟩,(R u85 Z1487 85),(R u46 (R u42 Z2335 42) 46),Z3385⟩,⟨⟨Z774,Z4099,Z774,Z774⟩,Z1712,(R (R Z2562 u52 52) u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z806 96),Z4130,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1785,Z2646⟩,⟨⟨Z284,Z3792,Z284,Z284⟩,(R u21 Z1057 21),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),Z3227⟩,⟨⟨Z651,(R Z4002 u114 114),Z651,Z651⟩,Z1533,Z2391,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z823 96),(R Z4146 u114 114),(R u96 Z823 96),(R u96 Z823 96)⟩,(R (R Z1839 u44 44) u52 52),Z2753⟩,⟨⟨(R Z349 u69 69),Z3830,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨(R u27 Z524 27),Z3938,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1337,Z2222,(R u128 Z3304 128)⟩,⟨⟨(R u46 Z689 46),Z4038,(R u46 Z689 46),(R u46 Z689 46)⟩,(R u27 Z1572 27),Z2417,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z899 20),Z4162,(R u20 Z899 20),(R u20 Z899 20)⟩,(R u37 Z1873 37),Z2811⟩,⟨⟨Z406,Z3871,Z406,Z406⟩,(R u21 Z1141 21),Z2032,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z565,Z3958,Z565,Z565⟩,(R u96 Z1439 96),(R u46 (R u37 Z2278 37) 46),Z3328⟩,⟨⟨Z747,Z4086,Z747,Z747⟩,(R u128 (R u96 Z1650 96) 128),Z2444,Z3540⟩⟩,⟨⟨⟨Z156,Z3764,Z156,Z156⟩,(R (R Z983 u84 84) u91 91),Z1905,Z2855⟩,⟨⟨(R u42 Z466 42),Z3897,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u20 Z1188 20),(R u57 (R u42 Z2067 42) 57),(R u121 Z3132 121)⟩,⟨⟨Z612,Z3978,Z612,Z612⟩,Z1500,(R u46 (R u42 Z2341 42) 46),Z3403⟩,⟨⟨Z778,Z4104,Z778,Z778⟩,(R u42 Z1727 42),Z2594,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z786,Z4109,Z786,Z786⟩,Z1735,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u20 Z161 20),Z3774,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 Z1911 37),Z2869⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R u20 Z1201 20),(R u121 Z2102 121),Z3155⟩,⟨⟨Z617,Z3989,Z617,Z617⟩,Z1518,(R u46 (R u42 Z2347 42) 46),Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z811 96),Z4135,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1799,(R (R Z2696 u84 84) u114 114)⟩,⟨⟨Z293,Z3816,Z293,Z293⟩,(R u85 Z1065 85),(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨⟨(R Z509 u106 106),Z3926,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1280 121),Z2201,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4008,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1540 96),Z2399,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4151,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1850,Z2768⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,(R u85 Z1107 85),Z2017,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z531 27),Z3944,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1353 27),Z2258,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R Z720 u110 110),Z4044,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u96 Z1588 96),Z2426,Z3510⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z932 u84 84) u114 114),Z4167,(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨(R u1 Z420 1),Z3876,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1156 85),Z2044,(R u128 Z3090 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3964,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1456 21),(R u101 Z2313 101),Z3340⟩,⟨⟨Z761,Z4092,Z761,Z761⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,Z4113,Z795,Z795⟩,Z1765,Z2636⟩,⟨⟨Z176,Z3780,Z176,Z176⟩,(R u21 Z1044 21),(R u101 Z1934 101),(R Z2882 u52 52)⟩,⟨⟨(R u42 Z477 42),(R Z3910 u114 114),(R u42 Z477 42),(R u42 Z477 42)⟩,(R u96 Z1222 96),(R u46 (R u42 Z2124 42) 46),(R u46 Z3168 46)⟩,⟨⟨(R Z640 u5 5),Z3993,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1523 u32 32),Z2382,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z816,Z4139,Z816,Z816⟩,Z1810,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,(R u85 Z1073 85),Z1983,(R u121 Z2932 121)⟩,⟨⟨Z516,Z3931,Z516,Z516⟩,(R (R Z1310 u28 28) u58 58),Z2211,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u46 Z675 46),Z4012,(R u46 Z675 46),(R u46 Z675 46)⟩,Z1546,Z2404,Z3471⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4155,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1854,Z2777⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,(R u85 Z1112 85),Z2022,(R u121 Z2979 121)⟩,⟨⟨Z542,Z3951,Z542,Z542⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2268,Z3318⟩,⟨⟨Z729,Z4048,Z729,Z729⟩,(R Z1605 u91 91),Z2430,Z3517⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,(R u27 (R u20 Z944 20) 27),(R u101 Z1892 101),Z2830⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z2054,(R u57 Z3106 57)⟩,⟨⟨Z594,Z3971,Z594,Z594⟩,Z1470,(R u46 (R u42 Z2330 42) 46),Z3372⟩,⟨⟨Z769,Z4096,Z769,Z769⟩,(R u101 (R u65 Z1698 65) 101),Z2548,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z802 u32 32),Z4127,(R Z802 u32 32),(R Z802 u32 32)⟩,Z1773,Z2643⟩,⟨⟨Z185,Z3787,Z185,Z185⟩,(R u21 Z1049 21),(R u101 Z1941 101),(R u128 Z2902 128)⟩,⟨⟨Z486,Z3915,Z486,Z486⟩,Z1235,Z2170,Z3211⟩,⟨⟨Z645,Z3999,Z645,Z645⟩,(R u96 Z1529 96),Z2388,Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z820 96),(R Z4143 u114 114),(R u96 Z820 96),(R u96 Z820 96)⟩,Z1818,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z335,Z3827,Z335,Z335⟩,(R u21 Z1078 21),(R u101 Z1988 101),(R u121 Z2936 121)⟩,⟨⟨(R u27 Z520 27),Z3935,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1317,Z2219,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u46 Z684 46),Z4016,(R u46 Z684 46),(R u46 Z684 46)⟩,Z1569,Z2413,Z3488⟩⟩,⟨⟨⟨Z113,Z3716,Z113,Z113⟩,⟨(R u20 Z896 20),Z4159,(R u20 Z896 20),(R u20 Z896 20)⟩,Z1867,(R Z2802 u114 114)⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,(R u21 Z1131 21),Z2029,(R u121 Z3037 121)⟩,⟨⟨Z551,Z3955,Z551,Z551⟩,(R u96 Z1432 96),(R Z2273 u106 106),Z3323⟩,⟨⟨Z734,Z4083,Z734,Z734⟩,(R u96 Z1646 96),Z2435,Z3524⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3761,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u27 Z954 27),(R u101 Z1898 101),Z2849⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,(R u85 Z1170 85),Z2060,(R u57 Z3118 57)⟩,⟨⟨Z607,Z3975,Z607,Z607⟩,(R u85 Z1490 85),(R u46 (R u42 Z2336 42) 46),Z3397⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,(R u42 Z1723 42),(R (R Z2563 u52 52) u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z807,Z4131,Z807,Z807⟩,Z1787,Z2678⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨Z497,Z3919,Z497,Z497⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2194 u44 44) u59 59),Z3231⟩,⟨⟨Z656,Z4003,Z656,Z656⟩,Z1536,Z2392,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,(R Z4147 u114 114),Z830,Z830⟩,(R (R Z1842 u44 44) u52 52),Z2764⟩,⟨⟨(R Z350 u69 69),Z3832,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1084 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z525,Z3939,Z525,Z525⟩,Z1338,Z2254,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z692,Z4040,Z692,Z692⟩,(R Z1577 u32 32),Z2420,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z901,Z4163,Z901,Z901⟩,(R u37 Z1875 37),Z2812⟩,⟨⟨(R u1 Z408 1),Z3872,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),Z2033,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z566,Z3959,Z566,Z566⟩,(R (R Z1444 u84 84) u91 91),(R u46 (R u37 Z2281 37) 46),Z3331⟩,⟨⟨Z748,(R Z4087 u114 114),Z748,Z748⟩,(R u128 (R u96 Z1651 96) 128),(R u46 Z2450 46),Z3543⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3765,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u20 Z990 20),(R u37 Z1906 37),Z2856⟩,⟨⟨(R u42 Z469 42),Z3898,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u20 Z1189 20),(R u57 (R u42 Z2070 42) 57),(R u121 Z3137 121)⟩,⟨⟨Z613,Z3979,Z613,Z613⟩,Z1506,(R u46 (R u42 Z2342 42) 46),Z3408⟩,⟨⟨Z779,Z4105,Z779,Z779⟩,Z1728,Z2606,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3599,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z788,Z4110,Z788,Z788⟩,Z1751,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z163,Z3775,Z163,Z163⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u46 (R u37 Z1913 37) 46),Z2875⟩,⟨⟨(R u42 Z474 42),Z3906,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1206 u32 32),(R u121 Z2106 121),Z3158⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,Z1519,(R u46 (R u42 Z2348 42) 46),Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z813 96),Z4136,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1800,(R (R Z2699 u84 84) u114 114)⟩,⟨⟨(R Z298 u69 69),Z3817,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z512,Z3927,Z512,Z512⟩,(R Z1282 u91 91),Z2202,(R Z3237 u59 59)⟩,⟨⟨(R Z669 u69 69),Z4009,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1542 96),Z2400,Z3467⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R u85 (R u65 Z862 65) 85),Z4152,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1851,Z2769⟩,⟨⟨Z376,Z3858,Z376,Z376⟩,(R u85 Z1108 85),Z2019,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z532 27),Z3947,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1355 27),Z2259,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R Z721 u110 110),Z4045,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u96 Z1589 96),Z2427,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R u101 Z1889 101),Z2824⟩,⟨⟨Z429,Z3877,Z429,Z429⟩,(R u85 Z1157 85),Z2048,(R u128 Z3091 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3967,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1461 21),(R u101 Z2317 101),Z3341⟩,⟨⟨Z763,Z4093,Z763,Z763⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z798 u32 32),Z4124,(R Z798 u32 32),(R Z798 u32 32)⟩,Z1770,Z2640⟩,⟨⟨Z178,Z3783,Z178,Z178⟩,(R u21 Z1045 21),(R u101 Z1935 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u42 Z478 42),Z3911,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1223 96),(R u42 Z2126 42),(R u46 Z3178 46)⟩,⟨⟨(R Z642 u5 5),Z3994,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1524 u32 32),Z2383,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z817 96),Z4140,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1811,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z332,Z3824,Z332,Z332⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨⟨Z517,(R Z3932 u114 114),Z517,Z517⟩,(R (R Z1311 u28 28) u58 58),Z2214,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u46 Z680 46),Z4013,(R u46 Z680 46),(R u46 Z680 46)⟩,Z1553,Z2406,Z3472⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3712,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z4156,Z883,Z883⟩,Z1861,Z2778⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,Z1128,Z2023,(R u121 Z3027 121)⟩,⟨⟨Z543,Z3952,Z543,Z543⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2269,Z3319⟩,⟨⟨Z730,Z4049,Z730,Z730⟩,(R u128 (R u96 Z1639 96) 128),Z2431,Z3519⟩⟩,⟨⟨⟨Z146,Z3757,Z146,Z146⟩,(R u27 (R u20 Z945 20) 27),(R u101 Z1894 101),Z2832⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1167 85),Z2055,(R u57 Z3111 57)⟩,⟨⟨Z601,Z3972,Z601,Z601⟩,(R u85 Z1475 85),(R u46 Z2332 46),Z3375⟩,⟨⟨Z772,Z4097,Z772,Z772⟩,(R u101 (R u65 Z1703 65) 101),Z2551,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,Z4128,Z804,Z804⟩,Z1774,Z2644⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,(R u21 Z1050 21),(R Z1957 u110 110),(R u128 Z2903 128)⟩,⟨⟨Z488,Z3916,Z488,Z488⟩,(R u57 (R u27 Z1239 27) 57),Z2188,Z3225⟩,⟨⟨Z647,Z4000,Z647,Z647⟩,(R u96 Z1530 96),Z2389,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z821,(R Z4144 u114 114),Z821,Z821⟩,Z1822,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z343,Z3828,Z343,Z343⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨⟨Z521,Z3936,Z521,Z521⟩,Z1335,Z2220,(R u128 Z3301 128)⟩,⟨⟨(R u46 Z687 46),Z4036,(R u46 Z687 46),(R u46 Z687 46)⟩,(R u27 Z1570 27),Z2414,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z897 20),Z4160,(R u20 Z897 20),(R u20 Z897 20)⟩,Z1868,(R Z2804 u114 114)⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,(R u21 Z1133 21),Z2030,(R u121 Z3039 121)⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,(R u96 Z1433 96),(R Z2275 u106 106),Z3325⟩,⟨⟨Z743,Z4084,Z743,Z743⟩,(R u128 (R u96 Z1647 96) 128),(R u46 Z2437 46),Z3525⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3762,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u27 Z956 27),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u42 Z463 42),Z3895,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1171 85),Z2061,(R u57 Z3124 57)⟩,⟨⟨Z609,Z3976,Z609,Z609⟩,(R u85 Z1493 85),(R u46 Z2339 46),Z3399⟩,⟨⟨Z776,Z4101,Z776,Z776⟩,Z1724,(R (R Z2565 u52 52) u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3637,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z808,Z4132,Z808,Z808⟩,Z1788,Z2679⟩,⟨⟨Z288,Z3811,Z288,Z288⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z499,Z3920,Z499,Z499⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2195 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z657,Z4004,Z657,Z657⟩,(R u96 Z1537 96),Z2394,Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1843 u44 44) u52 52),Z2765⟩,⟨⟨(R Z352 u69 69),Z3833,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨(R u27 Z528 27),Z3940,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1339,Z2255,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z708,Z4041,Z708,Z708⟩,(R u96 Z1582 96),Z2421,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z903,Z4164,Z903,Z903⟩,(R u37 Z1879 37),Z2813⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1143 21),Z2035,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z567,Z3960,Z567,Z567⟩,Z1447,(R u46 (R u37 Z2284 37) 46),Z3333⟩,⟨⟨Z749,(R Z4088 u114 114),Z749,Z749⟩,(R u96 Z1653 96),(R (R Z2460 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3767,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u20 Z992 20),(R u46 (R u37 Z1907 37) 46),Z2859⟩,⟨⟨Z470,Z3899,Z470,Z470⟩,(R u20 Z1194 20),(R u57 (R u42 Z2074 42) 57),(R u121 Z3138 121)⟩,⟨⟨Z614,Z3980,Z614,Z614⟩,Z1507,(R u46 Z2343 46),Z3412⟩,⟨⟨Z781,(R Z4106 u114 114),Z781,Z781⟩,(R u42 Z1729 42),Z2607,Z3589⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
